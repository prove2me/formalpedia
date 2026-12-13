-- Prove2me | Definitions.hex_c8.hex_f5.Def_VSubmissionRecordOneNinthRankProbability
-- name    : VSubmissionRecordOneNinthRankProbability
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T09:03:17.550083+00:00
-- url     : https://prove2.me/theorems/c8f5c69c-a514-5042-87a3-b73191ebea68
-- title:
--   Van der Waerden module Submission.Record.OneNinthRankProbability
-- statement:
--   Module `Submission.Record.OneNinthRankProbability` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_d0.hex_fc.Def_VSubmissionRecordNoRepeatAsymptotics
import Definitions.hex_3e.hex_4a.Def_VSubmissionRecordRankedRichBound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

set_option linter.unusedSectionVars false
variable [cfg : FixedCoeff]

open FiniteProbability Filter Topology
open scoped BigOperators

/-- The balanced certificate fraction for digit rank `ρ` in dimension `D`.
The complementary fraction is `fcG - θ`. -/
def oneNinthRankTheta (D ρ : ℕ) : ℚ :=
  let κ : ℚ := (ρ : ℚ) / D
  (κ * (fcCq) + (fcGq) * (fcBq) - (2 - κ) * (fcCq)) /
    (2 * (fcBq))

noncomputable def oneNinthRankCertThreshold (k D ρ : ℕ) : ℕ :=
  ⌈((oneNinthRankTheta D ρ : ℚ) : ℝ) * (k : ℝ)⌉₊

noncomputable def oneNinthRankFallbackThreshold (k D ρ : ℕ) : ℕ :=
  ⌈((fcG : ℝ) - ((oneNinthRankTheta D ρ : ℚ) : ℝ)) * (k : ℝ)⌉₊

abbrev OneNinthRankKey {k : ℕ} (s : OneNinthPrimeScale k) :=
  GlobalKeySpace (perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k))

abbrev OneNinthRankPair {k : ℕ} (s : OneNinthPrimeScale k) :=
  CyclicGroup s.q s.D × CyclicGroup s.q s.D

/-- Literal ambient keys opposite the target in the realized descriptor's
collision residue classes. This can include singleton keys in such a class. -/
noncomputable def oneNinthDescriptorOppositeKeys {k : ℕ} (s : OneNinthPrimeScale k)
    (C : CollisionCarryDescriptor s.mesh.Label k s.D)
    (σ : SparsePerturbation.Signature (OneNinthRankKey s) k) (b : Bool) :
    Finset (OneNinthRankKey s) :=
  collisionOppositeKeys σ b (collisionPositionKeys σ
    (residueCollisionPositions (h := C.gap.val) fun i => (σ i).2))

/-- The ambient certificate keys are represented by selected positions in the
literal collision classes used by the geometric counting lemmas. -/
theorem oneNinth_descriptorCertificate_literal_image {k : ℕ} (s : OneNinthPrimeScale k)
    (o : OneNinthOuterChoice s) (hU : 0 < oneNinthSourceUniformCount s)
    (ad : OneNinthRankPair s) (C : CollisionCarryDescriptor s.mesh.Label k s.D)
    (b : Bool) (S : Finset (OneNinthRankKey s))
    (hS : S ⊆ oneNinthDescriptorOppositeKeys s C
      (oneNinthProgressionSignature s o hU ad.1 ad.2) b) :
    let raw := fun i : Fin k => perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
      (ad.1 + (i.val : CyclicGroup s.q s.D) * ad.2)
    ∃ J ⊆ finiteWordResidueCollisionPositions (h := C.gap.val) raw,
      S.image Subtype.val = J.image raw := by
  classical
  dsimp only
  let σ := oneNinthProgressionSignature s o hU ad.1 ad.2
  let raw : Fin k → (Fin s.D → s.mesh.Label) × ℤ := fun i => (σ i).2.val
  let H := residueCollisionPositions (h := C.gap.val) (fun i => (σ i).2)
  have hfiber (i : Fin k) :
      (Finset.univ.filter fun j : Fin k => (σ j).2 = (σ i).2) =
        (Finset.univ.filter fun j : Fin k => raw j = raw i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨congrArg Subtype.val, Subtype.ext⟩
  have hr : repeatedKeyPositions (fun i => (σ i).2) = finiteWordRepeatedKeyPositions raw := by
    ext i
    simp only [repeatedKeyPositions, finiteWordRepeatedKeyPositions, Finset.mem_filter,
      Finset.mem_univ, true_and, hfiber]
  have hH : H = finiteWordResidueCollisionPositions (h := C.gap.val) raw := by
    simp only [H, residueCollisionPositions, repeatedKeyResidues,
      finiteWordResidueCollisionPositions, hr]
  refine ⟨H.filter (fun i => (σ i).2 ∈ S), ?_, ?_⟩
  · change (H.filter fun i => (σ i).2 ∈ S) ⊆
      finiteWordResidueCollisionPositions (h := C.gap.val) raw
    rw [← hH]
    exact Finset.filter_subset _ _
  · ext a
    constructor
    · intro ha
      obtain ⟨key, hk, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨i, hi, hki⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hS hk)).2
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hki ▸ hk⟩,
        congrArg Subtype.val hki⟩
    · intro ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨(σ i).2, (Finset.mem_filter.mp hi).2, rfl⟩

/-- A realized descriptor supplies both the carry subspace of the split and
its exact box-return residue modulus. All keys in this split are ambient. -/
theorem oneNinth_realizedDescriptor_rich_split {k : ℕ} (s : OneNinthPrimeScale k)
    (hscale : fixedScale k < k) (o : OneNinthOuterChoice s)
    (hU : 0 < oneNinthSourceUniformCount s) (ad : OneNinthRankPair s)
    (hd : ad.2 ≠ 0) (C : CollisionCarryDescriptor s.mesh.Label k s.D)
    (hC : C.Realizes s.mesh (dilation := oneNinthSourceDilation k) ad.1 ad.2)
    (b : Bool)
    (hrich : (fcG : ℝ) * k ≤ (SparsePerturbation.oppositePositions
      (oneNinthProgressionSignature s o hU ad.1 ad.2) b).card) :
    let σ := oneNinthProgressionSignature s o hU ad.1 ad.2
    (∃ S ⊆ oneNinthDescriptorOppositeKeys s C σ b,
      S.card = oneNinthRankCertThreshold k s.D C.splitDigitRank) ∨
    oneNinthRankFallbackThreshold k s.D C.splitDigitRank ≤
      (SparsePerturbation.oppositeKeys σ b).card := by
  classical
  let σ := oneNinthProgressionSignature s o hU ad.1 ad.2
  let g := perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
  let point : Fin k → CyclicGroup s.q s.D :=
    fun i => ad.1 + (i.val : CyclicGroup s.q s.D) * ad.2
  let rawKey : Fin k → (Fin s.D → s.mesh.Label) × ℤ := g ∘ point
  have hraw : ∀ i j, (σ i).2 = (σ j).2 → rawKey i = rawKey j := by
    intro i j hij
    exact congrArg Subtype.val hij
  have hmult : ∀ a : OneNinthRankKey s,
      (Finset.univ.filter fun j => (σ j).2 = a).card ≤ 2 := by
    intro a
    change (Finset.univ.filter fun j => globalKeyOf g (point j) = a).card ≤ 2
    rw [globalKeyWord_fiber_card_eq]
    exact s.runCode_dilation_key_fiber_card_le_two hscale ad.1 ad.2 hd a.val
  have hbox : ∀ i, (rawKey i).1 = C.boxes i := fun i => (hC.2.2.1 i).symm
  have hgap := C.gap_eq_first_coordinate_collision_gcd s.mesh rawKey hbox ad.1 ad.2 hC
  let V := Submodule.span ℚ (Set.range fun i : {i // i ∈ C.left} =>
    fun v => (C.delta i.val v : ℚ))
  have hD : 0 < s.D := by
    rw [s.hD]
    have hk := s.k_lower
    have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hkR _)
  have hsplit := oneNinth_ranked_rich_flip_split_of_box_return_gcd (k := k)
    hD V 0 le_rfl zero_le_one σ b rawKey hraw hmult hrich
  dsimp only at hsplit
  rw [← hgap] at hsplit
  rcases hsplit with ⟨S, hS, hsize, _⟩ | hB
  · exact Or.inl ⟨S, hS, hsize⟩
  · exact Or.inr hB

/-- The rank-independent prefactor in the checked descriptor progression count. -/
noncomputable def oneNinthRankProgressionOverhead {k : ℕ} (s : OneNinthPrimeScale k) : ℕ :=
  (k ^ (s.D + 1) *
    ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
      (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D * (2 ^ k * 2 ^ k)) *
    ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 * 9 ^ s.D)

/-- The certificate lane's input. Only one covered subset is required in the
non-fallback case; a geometric enumeration of all threshold-sized subsets of
collision-class keys implies this cover. The prefactor is explicit input and
must be controlled separately to obtain a small probability. -/
structure OneNinthRankCertificateFamily {k : ℕ} (s : OneNinthPrimeScale k)
    (o : OneNinthOuterChoice s) (hU : 0 < oneNinthSourceUniformCount s)
    (b : Bool) (overhead : ℕ) (admissible : CollisionCarryDescriptor s.mesh.Label k s.D → Prop) where
  keys : Fin (s.D + 1) → Finset (Finset (OneNinthRankKey s))
  size : ∀ r S, S ∈ keys r → S.card = oneNinthRankCertThreshold k s.D r.val
  count : ∀ r, (keys r).card ≤ overhead * s.q ^ r.val
  cover : ∀ (r : Fin (s.D + 1)) (ad : OneNinthRankPair s)
    (C : CollisionCarryDescriptor s.mesh.Label k s.D),
    admissible C → ad.2 ≠ 0 → C.splitDigitRank = r.val →
    C.Realizes s.mesh (dilation := oneNinthSourceDilation k) ad.1 ad.2 →
    let σ := oneNinthProgressionSignature s o hU ad.1 ad.2
    let K := oneNinthDescriptorOppositeKeys s C σ b
    (fcG : ℝ) * k ≤ (SparsePerturbation.oppositePositions σ b).card →
    oneNinthRankCertThreshold k s.D r.val ≤ K.card →
    (SparsePerturbation.oppositeKeys σ b).card < oneNinthRankFallbackThreshold k s.D r.val →
    ∃ S ∈ keys r, S ⊆ K

/-- An outer-color-independent literal-key count suffices for the certificate
input. The ambient lift discards sets with the wrong lifted cardinality, so
`literal` may enumerate all selected collision-class keysets, not just those
of the threshold size. The only size restriction on the geometric cover is
on the number of *different* keys in the selected image. -/
noncomputable def OneNinthRankCertificateFamily.of_literal {k : ℕ}
    (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (hU : 0 < oneNinthSourceUniformCount s) (b : Bool) (overhead : ℕ)
    (admissible : CollisionCarryDescriptor s.mesh.Label k s.D → Prop)
    (literal : Fin (s.D + 1) → Finset (Finset ((Fin s.D → s.mesh.Label) × ℤ)))
    (hcount : ∀ r, (literal r).card ≤ overhead * s.q ^ r.val)
    (hcover : ∀ (r : Fin (s.D + 1)) (ad : OneNinthRankPair s)
      (C : CollisionCarryDescriptor s.mesh.Label k s.D),
      admissible C → ad.2 ≠ 0 → C.splitDigitRank = r.val →
      C.Realizes s.mesh (dilation := oneNinthSourceDilation k) ad.1 ad.2 →
      let raw := fun i : Fin k => perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
        (ad.1 + (i.val : CyclicGroup s.q s.D) * ad.2)
      ∀ J ⊆ finiteWordResidueCollisionPositions (h := C.gap.val) raw,
        (J.image raw).card = oneNinthRankCertThreshold k s.D r.val → J.image raw ∈ literal r) :
    OneNinthRankCertificateFamily s o hU b overhead admissible := by
  classical
  let lift (T : Finset ((Fin s.D → s.mesh.Label) × ℤ)) : Finset (OneNinthRankKey s) :=
    Finset.univ.filter fun a => a.val ∈ T
  let keys (r : Fin (s.D + 1)) := ((literal r).image lift).filter fun S =>
    S.card = oneNinthRankCertThreshold k s.D r.val
  refine ⟨keys, fun r S h => (Finset.mem_filter.mp h).2, ?_, ?_⟩
  · intro r
    exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (hcount r))
  · intro r ad C hAdm hd hrank hC
    dsimp only
    intro _ hA _
    obtain ⟨S, hS, hs⟩ := Finset.exists_subset_card_eq hA
    obtain ⟨J, hJ, hEq⟩ := oneNinth_descriptorCertificate_literal_image s o hU ad C b S hS
    let L := S.image Subtype.val
    have hLift : lift L = S := by
      ext a
      simp only [lift, Finset.mem_filter, Finset.mem_univ, true_and, L, Finset.mem_image]
      constructor
      · rintro ⟨z, hz, hza⟩
        exact (Subtype.ext hza : z = a) ▸ hz
      · intro ha
        exact ⟨a, ha, rfl⟩
    have hsz : L.card = oneNinthRankCertThreshold k s.D r.val :=
      (Finset.card_image_of_injective _ Subtype.val_injective).trans hs
    have hL : L ∈ literal r := by
      change S.image Subtype.val ∈ literal r
      rw [hEq]
      exact hcover r ad C hAdm hd hrank hC J hJ (hEq ▸ hsz)
    refine ⟨S, Finset.mem_filter.mpr ⟨?_, hs⟩, hS⟩
    exact Finset.mem_image.mpr ⟨L, hL, hLift⟩

/-- Actual nonzero-step rich pairs with a repeated literal perturbation key. -/
noncomputable def oneNinthRepeatedRichPairs {k : ℕ} (s : OneNinthPrimeScale k)
    (o : OneNinthOuterChoice s) (hU : 0 < oneNinthSourceUniformCount s)
    (b : Bool) : Finset (OneNinthRankPair s) := by
  classical
  exact Finset.univ.filter fun ad =>
    ad.2 ≠ 0 ∧
    (∃ i j : Fin k, i.val < j.val ∧
      (oneNinthProgressionSignature s o hU ad.1 ad.2 i).2 =
      (oneNinthProgressionSignature s o hU ad.1 ad.2 j).2) ∧
    (fcG : ℝ) * k ≤ (SparsePerturbation.oppositePositions
      (oneNinthProgressionSignature s o hU ad.1 ad.2) b).card

/-- The actual repeated-key rich bad event on the common perturbation space. -/
noncomputable def oneNinthRepeatedRichEvent {k : ℕ} (s : OneNinthPrimeScale k)
    (o : OneNinthOuterChoice s) (hU : 0 < oneNinthSourceUniformCount s) (b : Bool) :
    Finset (OneNinthRankKey s → Bool) := by
  classical
  exact (oneNinthRepeatedRichPairs s o hU b).biUnion fun ad =>
    SparsePerturbation.targetEvent (oneNinthProgressionSignature s o hU ad.1 ad.2) b

/-- Actual repeated-key rich-event bound, conditional only on the stated
certificate cover and count. The direction strata are from the checked carry
count; the certificate cylinders and all progression events use the same
product measure. No certificate is charged once per progression. -/
theorem oneNinth_repeatedRich_probability_le {k : ℕ} (s : OneNinthPrimeScale k)
    (hscale : fixedScale k < k)
    (o : OneNinthOuterChoice s) (hU : 0 < oneNinthSourceUniformCount s) (b : Bool)
    (overhead : ℕ) {admissible : CollisionCarryDescriptor s.mesh.Label k s.D → Prop}
    (cert : OneNinthRankCertificateFamily s o hU b overhead admissible)
    (ranked : Fin (s.D + 1) → Finset (OneNinthRankPair s))
    (hcover : ∀ ad : OneNinthRankPair s, (∃ i j : Fin k, i.val < j.val ∧
      (oneNinthProgressionSignature s o hU ad.1 ad.2 i).2 =
      (oneNinthProgressionSignature s o hU ad.1 ad.2 j).2) → ∃ r, ad ∈ ranked r)
    (hcount : ∀ r, (ranked r).card ≤ oneNinthRankProgressionOverhead s * s.q ^ (2 * s.D - r.val))
    (hreal : ∀ r ad, ad ∈ ranked r → ∃ C, admissible C ∧ C.splitDigitRank = r.val ∧
      C.Realizes s.mesh (dilation := oneNinthSourceDilation k) ad.1 ad.2)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    prob (bernoulliWeight p) (oneNinthRepeatedRichEvent s o hU b) ≤
      ∑ r : Fin (s.D + 1),
        (((overhead * s.q ^ r.val : ℕ) : ℝ) * p ^ oneNinthRankCertThreshold k s.D r.val +
          ((oneNinthRankProgressionOverhead s * s.q ^ (2 * s.D - r.val) : ℕ) : ℝ) *
            p ^ oneNinthRankFallbackThreshold k s.D r.val) := by
  classical
  let σ (ad : OneNinthRankPair s) := oneNinthProgressionSignature s o hU ad.1 ad.2
  let E (ad : OneNinthRankPair s) := SparsePerturbation.targetEvent (σ ad) b
  let F (r : Fin (s.D + 1)) := (ranked r).filter fun ad =>
    oneNinthRankFallbackThreshold k s.D r.val ≤ (SparsePerturbation.oppositeKeys (σ ad) b).card
  let CE (S : Finset (OneNinthRankKey s)) := cylinder S (fun _ => true)
  let certPool := Finset.univ.biUnion cert.keys
  let fallbackPool := Finset.univ.biUnion F
  have hw := bernoulliWeight_nonneg (Key := OneNinthRankKey s) hp hp1
  have hsubset : oneNinthRepeatedRichEvent s o hU b ⊆
      certPool.biUnion CE ∪ fallbackPool.biUnion E := by
    intro ξ hξ
    change ξ ∈ (oneNinthRepeatedRichPairs s o hU b).biUnion E at hξ
    obtain ⟨ad, had, hξad⟩ := Finset.mem_biUnion.mp hξ
    have had' : ad.2 ≠ 0 ∧
        (∃ i j : Fin k, i.val < j.val ∧ (σ ad i).2 = (σ ad j).2) ∧
        (fcG : ℝ) * k ≤ (SparsePerturbation.oppositePositions (σ ad) b).card := by
      unfold oneNinthRepeatedRichPairs at had
      exact (Finset.mem_filter.mp had).2
    obtain ⟨hd, ⟨i, j, hij, hkey⟩, hrich⟩ := had'
    obtain ⟨r, hr⟩ := hcover ad ⟨i, j, hij, hkey⟩
    by_cases hB : oneNinthRankFallbackThreshold k s.D r.val ≤
        (SparsePerturbation.oppositeKeys (σ ad) b).card
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨ad,
        Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hr, hB⟩⟩, hξad⟩)
    · obtain ⟨C, hAdm, hrank, hC⟩ := hreal r ad hr
      have hsplit := oneNinth_realizedDescriptor_rich_split s hscale o hU ad hd C hC b hrich
      dsimp only at hsplit
      rw [hrank] at hsplit
      obtain ⟨S, hS, hsize⟩ := hsplit.resolve_right hB
      obtain ⟨T, hT, hTopp⟩ := cert.cover r ad C hAdm hd hrank hC hrich
        (hsize ▸ Finset.card_le_card hS) (lt_of_not_ge hB)
      apply Finset.mem_union_left
      refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hT⟩,
        (mem_cylinder T (fun _ => true) ξ).2 ?_⟩
      intro a ha
      have hforced := SparsePerturbation.targetEvent_subset_opposite_cylinder (σ ad) b hξad
      have ha' : a ∈ SparsePerturbation.oppositeKeys (σ ad) b :=
        (Finset.mem_filter.mp (hTopp ha)).1
      exact (Finset.mem_filter.mp hforced).2 a ha'
  have hcert := finiteProbability_rankStratified_union_bound (bernoulliWeight p) hw
    certPool cert.keys CE (fun r => (overhead * s.q ^ r.val : ℕ))
    (fun r => p ^ oneNinthRankCertThreshold k s.D r.val)
    (fun _ h => by obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp h; exact ⟨r, hr⟩)
    (fun r => by exact_mod_cast cert.count r)
    (fun r S hS => by simp [CE, prob_bernoulli_cylinder, cert.size r S hS])
    (fun _ => pow_nonneg hp _)
  have hfallCount (r : Fin (s.D + 1)) : (F r).card ≤
      oneNinthRankProgressionOverhead s * s.q ^ (2 * s.D - r.val) := by
    exact (Finset.card_filter_le _ _).trans (hcount r)
  have hfall := finiteProbability_rankStratified_union_bound (bernoulliWeight p) hw
    fallbackPool F E (fun r => (oneNinthRankProgressionOverhead s * s.q ^ (2 * s.D - r.val) : ℕ))
    (fun r => p ^ oneNinthRankFallbackThreshold k s.D r.val)
    (fun _ h => by obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp h; exact ⟨r, hr⟩)
    (fun r => by exact_mod_cast hfallCount r)
    (fun _ ad had => (SparsePerturbation.target_probability_le_flip_pow hp hp1 (σ ad) b).trans
      (pow_le_pow_of_le_one hp hp1 (Finset.mem_filter.mp had).2))
    (fun _ => pow_nonneg hp _)
  rw [Finset.sum_add_distrib]
  exact (prob_mono hw hsubset).trans ((prob_union_le hw _ _).trans (add_le_add hcert hfall))

/-- The two bare rank-volume terms have a uniform exponential margin at the
actual prime scale. Rank-independent prefactors are not included. -/
theorem eventually_oneNinth_rank_tails :
    ∀ᶠ k : ℕ in atTop, ∀ (s : OneNinthPrimeScale k) (r : Fin (s.D + 1)),
      let p := 2 * (k : ℝ) ^ (-fcB : ℝ)
      let e := Real.exp (-(((30 * fcLoss) : ℝ) * k * Real.log k))
      p ∈ Set.Icc (0 : ℝ) 1 ∧
      (s.q ^ r.val : ℝ) * p ^ oneNinthRankCertThreshold k s.D r.val ≤ e ∧
      (s.q ^ (2 * s.D - r.val) : ℝ) * p ^ oneNinthRankFallbackThreshold k s.D r.val ≤ e := by
  have hDscale := Scaling.eventually_le_nat_rpow
    fcApos (1 / fcLoss)
  have hlogscale := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)).eventually
      (eventually_ge_atTop (Real.log 2 / (fcLoss : ℝ)))
  have hqlog := OneNinthPrimeScale.eventually_log_upper
    (η := (fcLoss : ℝ)) fcLoss_pos
  filter_upwards [hDscale, hlogscale, hqlog] with k hDscale hlogscale hqlog
  intro s r
  have hk := s.k_lower
  have hkR : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hkpos : (0 : ℝ) < k := by linarith
  have hlogk := Real.log_pos hkR
  have hq : 1 ≤ s.q := s.two_le.trans' (by decide)
  let p := 2 * (k : ℝ) ^ (-fcB : ℝ)
  have hp : 0 < p := by positivity
  have hplog : Real.log p ≤ -((fcB : ℝ) - fcLoss) * Real.log k := by
    have h₂ : (2 : ℝ) ≠ 0 := by norm_num
    have hp₀ := (Real.rpow_pos_of_pos hkpos (-fcB : ℝ)).ne'
    change Real.log 2 / (fcLoss : ℝ) ≤ Real.log k at hlogscale
    have hlog : Real.log 2 ≤ (fcLoss : ℝ) * Real.log k :=
      (div_le_iff₀ fcLoss_pos).mp hlogscale |>.trans_eq (by ring)
    dsimp [p]
    rw [Real.log_mul h₂ hp₀, Real.log_rpow hkpos]
    linarith
  have hp1 : p ≤ 1 := by
    apply (Real.log_le_log_iff hp (by norm_num)).mp
    rw [Real.log_one]
    exact hplog.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith [fcLoss_lt]) hlogk.le)
  have hDpos : 0 < s.D := by
    rw [s.hD]
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hkpos _)
  have hDceil : (s.D : ℝ) < (k : ℝ) ^ (fcA : ℝ) + 1 := by
    rw [s.hD]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg hkpos.le _)
  have hD : (s.D : ℝ) ≤ ((1 + fcLoss) : ℝ) * (k : ℝ) ^ (fcA : ℝ) := by
    have hx := (div_le_iff₀ fcLoss_pos).mp hDscale
    linarith
  let κ : ℚ := (r.val : ℚ) / s.D
  let θ : ℚ := oneNinthRankTheta s.D r.val
  have hr : r.val ≤ s.D := Nat.le_of_lt_succ r.isLt
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 := (div_le_one (by exact_mod_cast hDpos)).mpr (by exact_mod_cast hr)
  have hθ := oneNinth_ranked_split_theta_range κ hκ0 hκ1
  change 0 < θ ∧ θ < fcGq at hθ
  have hK0 : 0 ≤ (κ : ℝ) := by exact_mod_cast hκ0
  have hK1 : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ1
  have hT0 : 0 < (θ : ℝ) := by exact_mod_cast hθ.1
  have hT1 : (θ : ℝ) < fcG := by
    have h : (θ : ℝ) < ((fcGq : ℚ) : ℝ) := Rat.cast_lt.mpr hθ.2
    exact h
  have hμ := oneNinth_ranked_split_margin_identity κ
  change (fcBq : ℚ) * θ - κ * (fcCq) = ((fcGq) * (fcBq) - 2 * (fcCq)) / 2 ∧
    (fcBq : ℚ) * ((fcGq) - θ) - (2 - κ) * (fcCq) =
      ((fcGq) * (fcBq) - 2 * (fcCq)) / 2 at hμ
  have hm₁ : (fcB : ℝ) * (θ : ℝ) - (κ : ℝ) * (fcC) = fcMu := by
    have h : (fcBq : ℚ) * θ - κ * (fcCq) = fcMuQ := hμ.1
    simpa [fcMu,fcB,fcC,fcG] using congrArg (fun x : ℚ => (x : ℝ)) h
  have hm₂ : (fcB : ℝ) * (fcG - (θ : ℝ)) -
      (2 - (κ : ℝ)) * (fcC) = fcMu := by
    have h : (fcBq : ℚ) * ((fcGq) - θ) - (2 - κ) * (fcCq) =
        fcMuQ := hμ.2
    simpa [fcMu,fcB,fcC,fcG] using congrArg (fun x : ℚ => (x : ℝ)) h
  have hscale (η : ℝ) (hη : 0 ≤ η) : η * (s.D : ℝ) ≤
      η * ((1 + fcLoss) : ℝ) * (k : ℝ) ^ (fcA : ℝ) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hD hη
  have hρ : (r.val : ℝ) = (κ : ℝ) * (s.D : ℝ) := by
    have h : (r.val : ℚ) = κ * (s.D : ℚ) := by
      dsimp [κ]
      field_simp [show (s.D : ℚ) ≠ 0 by exact_mod_cast hDpos.ne']
    exact_mod_cast h
  have hν : ((2 * s.D - r.val : ℕ) : ℝ) = (2 - (κ : ℝ)) * (s.D : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [hρ]
    ring
  have htail (R n : ℕ) (η τ : ℝ) (hη0 : 0 ≤ η) (hη2 : η ≤ 2)
      (hτ0 : 0 < τ) (hτ1 : τ ≤ fcG)
      (hM : (fcB : ℝ) * τ - η * (fcC) = fcMu)
      (hR : (R : ℝ) = η * s.D) (hn : τ * k ≤ (n : ℝ)) :
      (s.q ^ R : ℝ) * p ^ n ≤ Real.exp (-(((30 * fcLoss) : ℝ) * k * Real.log k)) := by
    let α : ℝ := fcC + fcLoss
    let β : ℝ := (1 + fcLoss)
    have hgap : (30 * fcLoss) ≤ τ * (fcB - fcLoss) - β * α * η := by
      exact fc_rank_gap hτ1 hη0 hη2 hM
    have h := cyclicRankVolume_mul_bernoulliTail_lt_one
      (k := k) (q := s.q) (R := R) (n := n) (p := p) (α := α) (β := β)
      (κ := η) (θ := τ) (γ := fcB) (δ := fcLoss)
      (by omega) hq hp (by dsimp [β]; linarith [fcLoss_pos]) hη0 hτ0 fcLoss_lt
      (by linarith [fcLoss_pos]) (hR.trans_le (hscale η hη0)) (hqlog s) hn hplog
    rw [Nat.cast_pow] at h
    refine h.2.trans (Real.exp_le_exp.mpr ?_)
    exact neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hgap hkpos.le) hlogk.le)
  refine ⟨⟨hp.le, hp1⟩, ?_, ?_⟩
  · exact htail r.val _ (κ : ℝ) (θ : ℝ) hK0 (by linarith) hT0 hT1.le hm₁ hρ (Nat.le_ceil _)
  · exact htail (2 * s.D - r.val) _ (2 - (κ : ℝ)) (fcG - (θ : ℝ))
      (by linarith) (by linarith) (by linarith) (by linarith) hm₂ hν (Nat.le_ceil _)

/-- A sufficient overhead envelope for both geometric counts. Any fixed
constants in `q^a * k^(b*D+c) * m^k` are absorbed into an arbitrarily small
positive multiple of `k log k` at this scale. -/
theorem eventually_oneNinth_rank_overhead_envelope (a b c m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      ((s.q ^ a * k ^ (b * s.D + c) * m ^ k : ℕ) : ℝ) ≤
        Real.exp (ε * k * Real.log k) := by
  have hDsmall := Scaling.eventually_rpow_le (a := fcA) (b := 1)
    (C := 2 * ((b : ℝ) + c)) (eps := ε / 3) (by linarith [fcAlt]) (by positivity) (by positivity)
  have hqsmall := Scaling.eventually_rpow_le (a := (1 - fcA)) (b := 1)
    (C := a) (eps := ε / 3) (by linarith [fcApos]) (by positivity) (by positivity)
  have hqlog := OneNinthPrimeScale.eventually_log_upper (η := fcLoss) fcLoss_pos
  have hlogM := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)).eventually
      (eventually_ge_atTop (Real.log m / (ε / 3)))
  filter_upwards [hDsmall, hqsmall, hqlog, hlogM] with k hDsmall hqsmall hqlog hlogM
  intro s
  have hk := s.k_lower
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkpos : (0 : ℝ) < k := by linarith
  have hDpos : (1 : ℝ) ≤ s.D := by
    rw [s.hD]
    exact (Real.one_le_rpow hk1 fcApos.le).trans (Nat.le_ceil _)
  have hD : (s.D : ℝ) ≤ 2 * (k : ℝ) ^ (fcA : ℝ) := by
    have hceil : (s.D : ℝ) < (k : ℝ) ^ (fcA : ℝ) + 1 := by
      rw [s.hD]; exact Nat.ceil_lt_add_one (Real.rpow_nonneg hkpos.le _)
    linarith [Real.one_le_rpow hk1 fcApos.le]
  have hlogk := Real.log_nonneg hk1
  have hqpos : (0 : ℝ) < s.q := by have := s.two_le; exact_mod_cast (show 0 < s.q by omega)
  by_cases hm : m = 0
  · simp [hm, show k ≠ 0 by omega, Real.exp_nonneg]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero hm)
  have hDlog : ((b : ℝ) * (s.D : ℝ) + c) * Real.log k ≤ (ε / 3) * k * Real.log k := by
    apply mul_le_mul_of_nonneg_right _ hlogk
    calc
      _ ≤ ((b : ℝ) + c) * (s.D : ℝ) := by
        rw [add_mul]
        exact add_le_add_right (le_mul_of_one_le_right (Nat.cast_nonneg c) hDpos) _
      _ ≤ ((b : ℝ) + c) * (2 * (k : ℝ) ^ (fcA : ℝ)) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
      _ = (2 * ((b : ℝ) + c)) * (k : ℝ) ^ (fcA : ℝ) := by ring
      _ ≤ _ := by simpa only [Real.rpow_one] using hDsmall
  have hqlog' : (a : ℝ) * Real.log s.q ≤ (ε / 3) * k * Real.log k := by
    have hqle : Real.log (s.q : ℝ) ≤ (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k := by
      apply (hqlog s).trans
      have hcoef : (fcC + fcLoss : ℝ) ≤ 1 := by linarith [fcClt,fcLoss_lt,fcBlt,fcAlt]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) hlogk).trans_eq
        (by rw [one_mul])
    calc
      _ ≤ (a : ℝ) * ((k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k) :=
        mul_le_mul_of_nonneg_left hqle (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by simpa only [Real.rpow_one] using hqsmall) hlogk
  have hm' : (k : ℝ) * Real.log m ≤ (ε / 3) * k * Real.log k := by
    change Real.log m / (ε / 3) ≤ Real.log k at hlogM
    have h := (div_le_iff₀ (by positivity : 0 < ε / 3)).mp hlogM
    nlinarith only [mul_le_mul_of_nonneg_left h hkpos.le]
  push_cast
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp]
  push_cast
  linarith only [hDlog, hqlog', hm']

/-- The checked progression prefactor has only fixed-power `q` loss,
`k^{O(D)}` descriptor loss, and `4^k` marker loss. -/
theorem oneNinth_rankProgressionOverhead_le {k : ℕ} (s : OneNinthPrimeScale k)
    (hLabel : Fintype.card s.mesh.Label ≤ k ^ 4) (hD : s.D ≤ k) :
    oneNinthRankProgressionOverhead s ≤ s.q ^ 4 * k ^ (81 * s.D + 9) * 4 ^ k := by
  have hk := s.k_lower
  have hq := s.two_le
  have h5 : 5 ≤ k ^ 2 := by nlinarith
  have h16 : 16 ≤ k ^ 3 := by nlinarith [Nat.pow_le_pow_left hk 3]
  have h9 : 9 ≤ k ^ 2 := by nlinarith [Nat.pow_le_pow_left hk 2]
  have hA : 3 * k ^ 2 * Fintype.card s.mesh.Label + 1 ≤ k ^ 8 := by
    have hy : 3 * k ^ 2 * Fintype.card s.mesh.Label ≤ 3 * k ^ 6 := by
      calc
        _ ≤ 3 * k ^ 2 * k ^ 4 := Nat.mul_le_mul_left _ hLabel
        _ = _ := by ring
    have hkp : 1 ≤ k ^ 6 := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ 5 * k ^ 6 := by omega
      _ ≤ k ^ 2 * k ^ 6 := Nat.mul_le_mul_right _ h5
      _ = _ := by ring
  have hB : k * (2 * k) + 1 ≤ k ^ 4 := by
    have hkp : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ 5 * k ^ 2 := by nlinarith
      _ ≤ k ^ 2 * k ^ 2 := Nat.mul_le_mul_right _ h5
      _ = _ := by ring
  have hblocks : (16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
      (16 * (k * (2 * k) + 1) ^ 6) ≤ k ^ 78 := by
    calc
      _ ≤ (k ^ 3 * (k ^ 8) ^ 6) * (k ^ 3 * (k ^ 4) ^ 6) :=
        Nat.mul_le_mul (Nat.mul_le_mul h16 (Nat.pow_le_pow_left hA 6))
          (Nat.mul_le_mul h16 (Nat.pow_le_pow_left hB 6))
      _ = _ := by ring
  have hCell : 2 * (s.q ^ 2 * s.D * (k + 1)) + 1 ≤ s.q ^ 2 * k ^ 4 := by
    have hmul : s.q ^ 2 * s.D * (k + 1) ≤ s.q ^ 2 * k * (2 * k) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hD) (by omega)
    have hqkp : 1 ≤ s.q ^ 2 * k ^ 2 :=
      Nat.mul_le_mul (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
    calc
      _ ≤ (s.q ^ 2 * k ^ 2) * 5 := by nlinarith
      _ ≤ (s.q ^ 2 * k ^ 2) * k ^ 2 := Nat.mul_le_mul_left _ h5
      _ = _ := by ring
  calc
    oneNinthRankProgressionOverhead s ≤
        (k ^ (s.D + 1) * (k ^ 78) ^ s.D * (2 ^ k * 2 ^ k)) *
          ((s.q ^ 2 * k ^ 4) ^ 2 * (k ^ 2) ^ s.D) := by
      exact Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hblocks _)))
        (Nat.mul_le_mul (Nat.pow_le_pow_left hCell _) (Nat.pow_le_pow_left h9 _))
    _ = _ := by
      rw [show 2 ^ k * 2 ^ k = 4 ^ k by rw [← mul_pow]; rfl,
        show 81 * s.D + 9 = (s.D + 1) + 78 * s.D + 8 + 2 * s.D by omega]
      simp only [mul_pow, ← pow_mul, pow_add]
      ring

noncomputable def oneNinthRankProbabilitySum {k : ℕ} (s : OneNinthPrimeScale k)
    (overhead : ℕ) (p : ℝ) : ℝ :=
  ∑ r : Fin (s.D + 1),
    (((overhead * s.q ^ r.val : ℕ) : ℝ) * p ^ oneNinthRankCertThreshold k s.D r.val +
      ((oneNinthRankProgressionOverhead s * s.q ^ (2 * s.D - r.val) : ℕ) : ℝ) *
        p ^ oneNinthRankFallbackThreshold k s.D r.val)

/-- The sum bound, with both prefactors included, fits the budget for one bit. -/
theorem eventually_oneNinth_repeatedRich_probability_lt_sixteenth (a b c m : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
      (hU : 0 < oneNinthSourceUniformCount s) (target : Bool) (overhead : ℕ),
        overhead ≤ s.q ^ a * k ^ (b * s.D + c) * m ^ k →
        (let p := 2 * (k : ℝ) ^ (-fcB : ℝ)
         prob (bernoulliWeight p) (oneNinthRepeatedRichEvent s o hU target) ≤
          oneNinthRankProbabilitySum s overhead p) →
        prob (bernoulliWeight (2 * (k : ℝ) ^ (-fcB : ℝ)))
          (oneNinthRepeatedRichEvent s o hU target) < 1 / 16 := by
  filter_upwards [eventually_oneNinth_rank_tails,
    eventually_oneNinth_rank_overhead_envelope a b c m (ε := fcLoss) fcLoss_pos,
    eventually_oneNinth_rank_overhead_envelope 4 81 9 4 (ε := fcLoss) fcLoss_pos,
    OneNinthPrimeScale.eventually_mesh_label_card_le, OneNinthPrimeScale.eventually_dimension_le_k,
    eventually_ge_atTop (max 25 ⌈2 / fcLoss⌉₊)] with k ht hcp hpp hLabel hD hk
  intro s o hU target overhead hoc hbound
  let p := 2 * (k : ℝ) ^ (-fcB : ℝ)
  let x := (fcLoss : ℝ) * k * Real.log k
  have hkR : (25 : ℝ) ≤ k := by exact_mod_cast ((le_max_left _ _).trans hk : 25 ≤ k)
  have hscale₂ : 2 ≤ (k : ℝ) * fcLoss := (div_le_iff₀ fcLoss_pos).mp
    ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk))
  have hx : Real.log 4 ≤ x := by
    have hlog : Real.log 4 ≤ Real.log k := Real.log_le_log (by norm_num) (by linarith)
    exact hlog.trans (le_mul_of_one_le_left (Real.log_nonneg (by linarith)) (by linarith))
  have he₄ : 4 ≤ Real.exp x := by
    have := Real.exp_le_exp.mpr hx
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 4)] at this
  have hcost₁ : (overhead : ℝ) ≤ Real.exp x :=
    (by exact_mod_cast hoc : (overhead : ℝ) ≤ _).trans (hcp s)
  have hcost₂ : (oneNinthRankProgressionOverhead s : ℝ) ≤ Real.exp x :=
    (by exact_mod_cast oneNinth_rankProgressionOverhead_le s (hLabel s) (hD s) :
      (oneNinthRankProgressionOverhead s : ℝ) ≤ _).trans (hpp s)
  have hterm (r : Fin (s.D + 1)) :
      ((overhead * s.q ^ r.val : ℕ) : ℝ) * p ^ oneNinthRankCertThreshold k s.D r.val +
      ((oneNinthRankProgressionOverhead s * s.q ^ (2 * s.D - r.val) : ℕ) : ℝ) *
        p ^ oneNinthRankFallbackThreshold k s.D r.val ≤ (1 / 2 : ℝ) * Real.exp (-x) := by
    obtain ⟨_, ht₁, ht₂⟩ := ht s r
    have harg : -(((30 * fcLoss) : ℝ) * k * Real.log k) = -30 * x := by dsimp [x]; ring
    rw [harg] at ht₁ ht₂
    push_cast
    rw [mul_assoc, mul_assoc]
    calc
      _ ≤ Real.exp x * Real.exp (-30 * x) + Real.exp x * Real.exp (-30 * x) :=
        add_le_add (mul_le_mul hcost₁ ht₁ (by positivity) (Real.exp_nonneg _))
          (mul_le_mul hcost₂ ht₂ (by positivity) (Real.exp_nonneg _))
      _ = 2 * Real.exp (-29 * x) := by rw [← Real.exp_add]; ring_nf
      _ ≤ ((1 / 2 : ℝ) * Real.exp x) * Real.exp (-29 * x) :=
        mul_le_mul_of_nonneg_right (by linarith [he₄]) (Real.exp_nonneg _)
      _ = (1 / 2 : ℝ) * Real.exp (-28 * x) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ (1 / 2 : ℝ) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by
            have hx0 : 0 ≤ x := by
              dsimp [x]; have := fcLoss_pos; positivity
            linarith)) (by norm_num)
  have hsum := oneNinth_actual_rank_strata_exponential_sum_lt_eighth s hk
  have hsum' : (∑ _r : Fin (s.D + 1), Real.exp (-x)) < 1 / 8 := by
    simpa [x] using hsum
  refine (hbound.trans (Finset.sum_le_sum fun r _ => hterm r)).trans_lt ?_
  rw [← Finset.mul_sum]
  linarith

/-- The two rich families in the same ambient space, for one target bit. -/
noncomputable def oneNinthRichEvent {k : ℕ} (s : OneNinthPrimeScale k)
    (o : OneNinthOuterChoice s) (hU : 0 < oneNinthSourceUniformCount s) (b : Bool) :
    Finset (OneNinthRankKey s → Bool) := by
  classical
  exact oneNinthRepeatedRichEvent s o hU b ∪
    ((oneNinthNoRepeatRichSignatures s o hU (fcG) b).biUnion
      fun σ => SparsePerturbation.targetEvent σ b)

/-- Every actual nonzero-step rich progression contributes to the combined
rich event, regardless of whether its key word is injective. -/
theorem oneNinth_actual_rich_targetEvent_subset {k : ℕ} (s : OneNinthPrimeScale k)
    (o : OneNinthOuterChoice s) (hU : 0 < oneNinthSourceUniformCount s)
    (a d : CyclicGroup s.q s.D) (hd : d ≠ 0) (b : Bool)
    (hrich : (fcG : ℝ) * k ≤ (SparsePerturbation.oppositePositions
      (oneNinthProgressionSignature s o hU a d) b).card) :
    SparsePerturbation.targetEvent (oneNinthProgressionSignature s o hU a d) b ⊆
      oneNinthRichEvent s o hU b := by
  classical
  let σ := oneNinthProgressionSignature s o hU a d
  intro ξ hξ
  unfold oneNinthRichEvent
  by_cases hrep : ∃ i j : Fin k, i.val < j.val ∧ (σ i).2 = (σ j).2
  · apply Finset.mem_union_left
    refine Finset.mem_biUnion.mpr ⟨(a, d), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hξ⟩
    exact ⟨hd, hrep, hrich⟩
  · have hmult (key : OneNinthRankKey s) :
        (Finset.univ.filter fun j => (σ j).2 = key).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      have hkey := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
      by_contra hne
      have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hv with hlt | hgt
      · exact hrep ⟨i, j, hlt, hkey⟩
      · exact hrep ⟨j, i, hgt, hkey.symm⟩
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨σ,
      oneNinthProgressionSignature_mem_noRepeatRichSignatures s o hU a d (fcG) b
        hmult hrich, hξ⟩

/-- A single ambient assignment avoids all nonzero-step rich progressions
(for both target bits) and any additional event of probability at most `1/2`.
The additional event is an explicit interface for the separate non-rich
analysis; this theorem does not supply its budget. -/
theorem eventually_exists_oneNinth_rich_avoider_with_extra_event (a b c m : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
      (hU : 0 < oneNinthSourceUniformCount s) (extra : Finset (OneNinthRankKey s → Bool)),
      (∀ target : Bool, ∃ overhead ≤ s.q ^ a * k ^ (b * s.D + c) * m ^ k,
        (let p := 2 * (k : ℝ) ^ (-fcB : ℝ)
         prob (bernoulliWeight p) (oneNinthRepeatedRichEvent s o hU target) ≤
          oneNinthRankProbabilitySum s overhead p)) →
      prob (bernoulliWeight (2 * (k : ℝ) ^ (-fcB : ℝ))) extra ≤ 1 / 2 →
      ∃ ξ : OneNinthRankKey s → Bool, ξ ∉ extra ∧
        ∀ target : Bool, ξ ∉ oneNinthRichEvent s o hU target := by
  classical
  filter_upwards [eventually_oneNinth_repeatedRich_probability_lt_sixteenth a b c m,
    eventually_oneNinth_noRepeat_rich_union_probability_lt_one, eventually_oneNinth_rank_tails]
    with k hrep hno ht
  intro s o hU extra hcert hextra
  let p := 2 * (k : ℝ) ^ (-fcB : ℝ)
  obtain ⟨⟨hp, hp1⟩, _⟩ := ht s (0 : Fin (s.D + 1))
  have hw := bernoulliWeight_nonneg (Key := OneNinthRankKey s) hp hp1
  have hrich (target : Bool) : prob (bernoulliWeight p) (oneNinthRichEvent s o hU target) < 1 / 4 := by
    obtain ⟨overhead, hcost, hbound⟩ := hcert target
    have hr := hrep s o hU target overhead hcost hbound
    have hn := hno s o hU target
    unfold oneNinthRichEvent
    exact (prob_union_le hw _ _).trans_lt (by linarith)
  let bad := extra ∪ (oneNinthRichEvent s o hU false ∪ oneNinthRichEvent s o hU true)
  have hbad : prob (bernoulliWeight p) bad < 1 := by
    have hu := prob_union_le hw (oneNinthRichEvent s o hU false) (oneNinthRichEvent s o hU true)
    dsimp only [p] at hrich
    exact (prob_union_le hw _ _).trans_lt (by linarith [hrich false, hrich true])
  obtain ⟨ξ, hξ⟩ := exists_not_mem_of_prob_lt_one (sum_bernoulliWeight p) bad hbad
  refine ⟨ξ, fun h => hξ (Finset.mem_union_left _ h), ?_⟩
  intro target h
  apply hξ
  apply Finset.mem_union_right
  cases target
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ h

end OAI.QuantitativeVanDerWaerden


