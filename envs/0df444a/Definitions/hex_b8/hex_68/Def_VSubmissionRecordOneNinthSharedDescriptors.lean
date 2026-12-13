-- Prove2me | Definitions.hex_b8.hex_68.Def_VSubmissionRecordOneNinthSharedDescriptors
-- name    : VSubmissionRecordOneNinthSharedDescriptors
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T09:17:33.237059+00:00
-- url     : https://prove2.me/theorems/b86896cb-639b-5d80-a157-b4fb865acf3a
-- title:
--   Van der Waerden module Submission.Record.OneNinthSharedDescriptors
-- statement:
--   Module `Submission.Record.OneNinthSharedDescriptors` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_10.hex_ad.Def_VSubmissionRecordOneNinthCertificateCount
import Definitions.hex_c8.hex_f5.Def_VSubmissionRecordOneNinthRankProbability
import Definitions.hex_4e.hex_ac.Def_VSubmissionRecordOneNinthCyclicClosure
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

set_option linter.unusedSectionVars false
variable [cfg : FixedCoeff]

open Filter FiniteProbability

/-- Use the same finite descriptor family for the start-free certificate count
and for the fallback progression count. -/
theorem oneNinth_descriptor_realization_fiber_bound {k : ℕ}
    (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k)
    (hscale : fixedScale k < k)
    (C : CollisionCarryDescriptor s.mesh.Label k s.D)
    (a : CyclicGroup s.q s.D) (S : Finset (CyclicGroup s.q s.D))
    (hS : ∀ d ∈ S, C.Realizes s.mesh (dilation := oneNinthSourceDilation k) a d) :
    S.card ≤ (2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
      (9 ^ C.splitDigitRank * (3 * s.q) ^ (s.D - C.splitDigitRank)) := by
  by_cases hne : S.Nonempty
  · obtain ⟨d₀, hd₀⟩ := hne
    have H₀ := hS d₀ hd₀
    have hleft : C.left.Nonempty := H₀.2.2.2.2.2.2.1
    obtain ⟨i₀, hi₀, hanchor⟩ := C.exists_classStart_eq_anchor hleft
    have hcount := s.card_steps_of_realized_descriptor_vertices h32D hscale
      C a d₀ H₀ S hS hleft i₀ hi₀ hanchor
    exact (show S.card ≤ oneNinthDescriptorFiberBound s C by
      simpa [oneNinthDescriptorFiberBound, CollisionCarryDescriptor.digitRank] using hcount).trans
      (oneNinthDescriptorFiberBound_le_split_rank_scale s h32D C)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- Rank strata for all realizations of a prescribed descriptor family. The
witness retained by the bound belongs to that very family. -/
theorem oneNinth_ranked_pairs_of_descriptor_family {k : ℕ}
    (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k)
    (hscale : fixedScale k < k)
    (F : Finset (CollisionCarryDescriptor s.mesh.Label k s.D))
    (hF : F.card ≤ certificateDescriptorBudget k s.D (Fintype.card s.mesh.Label)) :
    ∃ pairs : Fin (s.D + 1) → Finset (OneNinthRankPair s),
      (∀ r ad, ad ∈ pairs r ↔ ∃ C ∈ F, C.splitDigitRank = r.val ∧
        C.Realizes s.mesh (dilation := oneNinthSourceDilation k) ad.1 ad.2) ∧
      ∀ r, (pairs r).card ≤ oneNinthRankProgressionOverhead s * s.q ^ (2 * s.D - r.val) := by
  classical
  let fiber (C : CollisionCarryDescriptor s.mesh.Label k s.D) (a : CyclicGroup s.q s.D) :=
    Finset.univ.filter fun d => C.Realizes s.mesh (dilation := oneNinthSourceDilation k) a d
  let desc (r : Fin (s.D + 1)) := F.filter fun C => C.splitDigitRank = r.val
  let steps (r : Fin (s.D + 1)) (a : CyclicGroup s.q s.D) := (desc r).biUnion fun C => fiber C a
  let pairs (r : Fin (s.D + 1)) : Finset (OneNinthRankPair s) :=
    Finset.univ.biUnion fun a => (steps r a).image fun d => (a, d)
  refine ⟨pairs, ?_, ?_⟩
  · intro r ad
    simp [pairs, steps, desc, fiber, Prod.ext_iff, and_assoc]
  · intro r
    let B := (2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2
    let Q := 9 ^ r.val * (3 * s.q) ^ (s.D - r.val)
    let A := certificateDescriptorBudget k s.D (Fintype.card s.mesh.Label)
    have hsteps (a : CyclicGroup s.q s.D) : (steps r a).card ≤ A * (B * Q) := by
      apply (Finset.card_biUnion_le_card_mul (desc r) (fun C => fiber C a) (B * Q) ?_).trans
      · exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans hF)
      · intro C hC
        have hrank := (Finset.mem_filter.mp hC).2
        have hbound := oneNinth_descriptor_realization_fiber_bound s h32D hscale C a (fiber C a)
          (fun d hd => (Finset.mem_filter.mp hd).2)
        simpa [B, Q, hrank] using hbound
    have hpair : (pairs r).card ≤ Fintype.card (CyclicGroup s.q s.D) * (A * (B * Q)) := by
      calc
        _ ≤ ∑ a : CyclicGroup s.q s.D, ((steps r a).image fun d => (a, d)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _a : CyclicGroup s.q s.D, A * (B * Q) :=
          Finset.sum_le_sum fun a _ => Finset.card_image_le.trans (hsteps a)
        _ = _ := by simp
    calc
      _ ≤ A * (B * (s.q ^ s.D * Q)) := by
        rw [oneNinth_cyclicGroup_card] at hpair
        exact hpair.trans_eq (by ac_rfl)
      _ ≤ A * (B * (9 ^ s.D * s.q ^ (2 * s.D - r.val))) :=
        Nat.mul_le_mul_left A (Nat.mul_le_mul_left B (oneNinth_rank_scale_le (Nat.le_of_lt_succ r.isLt)))
      _ = _ := by
        dsimp only [A, B, certificateDescriptorBudget, oneNinthRankProgressionOverhead]
        ac_rfl

/-- The actual certificate and fallback strata share one geometric family,
so the rank used by the split is valid for both counts. -/
theorem oneNinth_repeatedRich_probability_le_actual_rank_sum {k : ℕ}
    (s : OneNinthPrimeScale k) (hk : 4 < k) (hD : s.D ≤ k)
    (hlabel : Fintype.card s.mesh.Label ≤ k ^ 4) (h32D : 32 * s.D < k)
    (hscale : fixedScale k < k)
    (o : OneNinthOuterChoice s) (hU : 0 < oneNinthSourceUniformCount s)
    (b : Bool) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    prob (bernoulliWeight p) (oneNinthRepeatedRichEvent s o hU b) ≤
      oneNinthRankProbabilitySum s (s.q ^ 17 * k ^ (300 * s.D + 300) * 2048 ^ k) p := by
  classical
  have hmesh : s.mesh.H = 1 / (k : ℝ) ^ 2 := by
    simp [OneNinthPrimeScale.mesh, Parameters.meshScale]
  have hkR : (4 : ℝ) < k := by exact_mod_cast hk
  have hsmall : 4 * (k : ℝ) * s.mesh.H < 1 := by
    rw [hmesh, show 4 * (k : ℝ) * (1 / (k : ℝ) ^ 2) = 4 / k by field_simp]
    exact (div_lt_one (by positivity)).mpr hkR
  have hq : (1 : ℝ) ≤ s.q := by exact_mod_cast (show 1 ≤ s.q by have := s.two_le; omega)
  have hpow : (s.q : ℝ) ^ s.D ≤ (s.q : ℝ) ^ (s.D + 1) :=
    pow_le_pow_right₀ hq (Nat.le_succ _)
  have halpha : s.mesh.alpha ≤ 1 / (s.q : ℝ) ^ s.D := by
    simpa [OneNinthPrimeScale.mesh] using one_div_le_one_div_of_le (by positivity) hpow
  obtain ⟨F, hFcover, hF⟩ := exists_collisionCarryDescriptor_family s.mesh
    (dilation := oneNinthSourceDilation k) (q := s.q) (k := k) (D := s.D)
    (by have := s.two_le; omega) hsmall halpha
  obtain ⟨ranked, hrank, hcount⟩ := oneNinth_ranked_pairs_of_descriptor_family s h32D hscale F hF
  have hW (r : Fin (s.D + 1)) := exists_certificateKeyset_rank_family
    (ρ := r.val) (dilation := oneNinthSourceDilation k) s.mesh s.two_le s.q_odd hsmall halpha F
  choose W hWcount hWcover using hW
  let overhead := s.q ^ 17 * k ^ (300 * s.D + 300) * 2048 ^ k
  have hcounts (r : Fin (s.D + 1)) : (W r).card ≤ overhead * s.q ^ r.val := by
    calc
      _ ≤ certificateDescriptorBudget k s.D (Fintype.card s.mesh.Label) *
        certificateSplitBudget k s.D s.q r.val :=
        (hWcount r).trans (Nat.mul_le_mul_right _ hF)
      _ ≤ s.q ^ r.val * (s.q ^ 17 * (k ^ (300 * (s.D + 1)) * 2048 ^ k)) :=
        certificateRankBudget_le (by omega) (by have := s.two_le; omega) hD hlabel
      _ = _ := by rw [Nat.mul_add, Nat.mul_one]; dsimp [overhead]; ac_rfl
  let cert := OneNinthRankCertificateFamily.of_literal s o hU b overhead (· ∈ F) W hcounts
    (fun r ad C hCF _ hR hC J hJ _ => hWcover r C hCF hR ad.1 ad.2 hC J hJ)
  apply oneNinth_repeatedRich_probability_le s hscale o hU b overhead cert ranked ?_ hcount ?_ p hp hp1
  · rintro ad ⟨i, j, hij, heq⟩
    obtain ⟨C, hCF, hReal⟩ := hFcover ad.1 ad.2 ⟨i, j, hij, congrArg Subtype.val heq⟩
    obtain ⟨hle, _, hdim⟩ := C.certificate_rank_bounds
    let r : Fin (s.D + 1) := ⟨C.splitDigitRank, Nat.lt_succ_of_le (hle.trans hdim)⟩
    exact ⟨r, (hrank r ad).2 ⟨C, hCF, rfl, hReal⟩⟩
  · intro r ad had
    exact (hrank r ad).1 had

/-- The repeated-rich premise of the all-step assembly is unconditional. -/
theorem oneNinth_repeatedRichBudget : OneNinthRepeatedRichBudget := by
  classical
  unfold OneNinthRepeatedRichBudget
  filter_upwards [eventually_oneNinth_repeatedRich_probability_lt_sixteenth 17 300 300 2048,
    OneNinthPrimeScale.eventually_mesh_label_card_le, OneNinthPrimeScale.eventually_dimension_le_k,
    OneNinthPrimeScale.eventually_32_dimension_lt_k, OneNinthPrimeScale.eventually_fixedScale_lt_k,
    eventually_oneNinth_rank_tails, eventually_ge_atTop (5 : ℕ)]
      with k htail hlabel hD h32D hscale hp hk
  intro s o _
  let p := 2 * (k : ℝ) ^ (-fcB : ℝ)
  let hU := oneNinthSourceUniformCount_pos s
  obtain ⟨⟨hp0, hp1⟩, _⟩ := hp s (0 : Fin (s.D + 1))
  have hw := bernoulliWeight_nonneg (Key := OneNinthRankKey s) hp0 hp1
  have h (b : Bool) := htail s o hU b (s.q ^ 17 * k ^ (300 * s.D + 300) * 2048 ^ k) le_rfl
    (oneNinth_repeatedRich_probability_le_actual_rank_sum s (by omega) (hD s) (hlabel s)
      (h32D s) hscale o hU b p hp0 hp1)
  have hsubset : oneNinthRepeatedRichEvents s o ⊆
      oneNinthRepeatedRichEvent s o hU false ∪ oneNinthRepeatedRichEvent s o hU true := by
    intro ξ hξ
    obtain ⟨a, d, hd, _, b, ⟨hrich, hkeys⟩, hevent⟩ := mem_oneNinthRepeatedRichEvents.mp hξ
    let σ := oneNinthProgressionSignature s o hU a d
    have hrep : ∃ i j : Fin k, i.val < j.val ∧ (σ i).2 = (σ j).2 := by
      by_contra hn
      apply hkeys
      intro key
      apply Finset.card_le_one.mpr
      intro i hi j hj
      have he := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
      by_contra hij
      rcases lt_or_gt_of_ne (fun hv => hij (Fin.ext hv)) with hlt | hgt
      · exact hn ⟨i, j, hlt, he⟩
      · exact hn ⟨j, i, hgt, he.symm⟩
    have hmem : ξ ∈ oneNinthRepeatedRichEvent s o hU b := by
      apply Finset.mem_biUnion.mpr
      exact ⟨(a, d), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, hrep, hrich⟩, hevent⟩
    cases b
    · exact Finset.mem_union_left _ hmem
    · exact Finset.mem_union_right _ hmem
  refine (prob_mono hw hsubset).trans ((prob_union_le hw _ _).trans ?_)
  linarith [h false, h true]

/-- After discharging the rank budget, only the outer-coloring condition
is required to construct the uniform witness at `fcC`. -/
theorem uniformTarget_fortySevenOverFourHundred_of_sharp_outer
    (houter : ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      ∃ o : OneNinthOuterChoice s, OneNinthShortAvoids s o ∧
        ∀ a d : CyclicGroup s.q s.D, d ≠ 0 →
          (a, d) ∉ CyclicColoring.affineProgressions s.q s.D (oneNinthSourceDilation k) k →
          ∀ b : Bool, OneNinthTargetRich s o a d b) :
    UniformTarget (fcC : ℝ) :=
  uniformTarget_fortySevenOverFourHundred_of_rank_and_sharp_outer oneNinth_repeatedRichBudget houter

end OAI.QuantitativeVanDerWaerden


