-- Prove2me | solution 1 for QStateSearch.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:53:09.613492+00:00
-- url     : https://prove2.me/submissions/6a3dca9d-33c1-4fae-86f8-25daf9c8d5e3

import Mathlib
import Definitions.hex_96.hex_91.Def_OptimalSpectrum_Entangled_uniformSphere
import Definitions.hex_17.hex_21.Def_QStateSearch_Verifier
import Definitions.hex_65.hex_55.Def_QStateSearch_numQueries
import Definitions.hex_44.hex_8f.Def_QStateSearch_bitsBefore
import Definitions.hex_74.hex_3a.Def_QStateSearch_prefixTranscripts
import Definitions.hex_2b.hex_8c.Def_QStateSearch_prefixBranch
import Definitions.hex_83.hex_65.Def_QStateSearch_consistent
import Definitions.hex_8b.hex_fd.Def_QStateSearch_IsMeasurableProverFamily
import Theorems.hex_4b.hex_1f.Thm_QStateSearch_entropy_step
import Definitions.hex_54.hex_60.Def_QStateSearch_overlap
import Definitions.hex_3f.hex_f6.Def_QStateSearch_IsPUniform
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Theorems.hex_7e.hex_72.Thm_QStateSearch_lemma_2
import Theorems.hex_85.hex_6f.Thm_QStateSearch_eq_2

-- ===== from Solutions/QS4_Eq2_lib.lean =====

open Matrix MeasureTheory OptimalSpectrum.Entangled

set_option linter.unusedSectionVars false

namespace QStateSearch.QS4E

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- squared norm of a vector -/
noncomputable def nsq (v : Reg D W → ℂ) : ℝ := ∑ x, ‖v x‖ ^ 2

theorem nsq_eq_re (v : Reg D W → ℂ) : nsq v = (star v ⬝ᵥ v).re := by
  unfold nsq
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

theorem nsq_nonneg (v : Reg D W → ℂ) : 0 ≤ nsq v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem star_mulVec_dot (M : Matrix (Reg D W) (Reg D W) ℂ) (v : Reg D W → ℂ) :
    star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

theorem nsq_unitary (U : Matrix.unitaryGroup (Reg D W) ℂ) (v : Reg D W → ℂ) :
    nsq ((U : Matrix (Reg D W) (Reg D W) ℂ) *ᵥ v) = nsq v := by
  rw [nsq_eq_re, nsq_eq_re, star_mulVec_dot]
  have : (U : Matrix (Reg D W) (Reg D W) ℂ)ᴴ * (U : Matrix (Reg D W) (Reg D W) ℂ) = 1 := by
    have := (Matrix.mem_unitaryGroup_iff'.mp U.2)
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [this, one_mulVec]

theorem nsq_kraus {m : ℕ} (K : Fin m → Matrix (Reg D W) (Reg D W) ℂ)
    (hK : ∑ a, (K a)ᴴ * K a = 1) (v : Reg D W → ℂ) :
    ∑ a, nsq (K a *ᵥ v) = nsq v := by
  simp_rw [nsq_eq_re, star_mulVec_dot]
  rw [← Complex.re_sum, ← dotProduct_sum, ← sum_mulVec, hK, one_mulVec]

theorem ctrlQuery_one : ctrlQuery (W := W) (1 : Matrix (Fin D) (Fin D) ℂ) = 1 := by
  ext x y
  obtain ⟨c, i, w⟩ := x
  obtain ⟨c', i', w'⟩ := y
  simp only [ctrlQuery, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hc : c = c' <;> by_cases hw : w = w' <;> by_cases hi : i = i' <;> simp [hc, hw, hi]

/-- Kraus completeness for a step list -/
def KrausOK (l : List (Step D W)) : Prop :=
  ∀ (m : ℕ) (K : Fin m → Matrix (Reg D W) (Reg D W) ℂ), Step.vmsg m K ∈ l → ∑ a, (K a)ᴴ * K a = 1

theorem KrausOK.tail {s : Step D W} {l : List (Step D W)} (h : KrausOK (s :: l)) : KrausOK l :=
  fun m K hm => h m K (List.mem_cons_of_mem _ hm)

theorem mem_pT_prefix : ∀ {l : List (Step D W)} {t : ℕ} {h g : List ℕ},
    g ∈ prefixTranscripts l t h → h <+: g
  | [], t, h, g, hg => by simp [prefixTranscripts] at hg; subst hg; exact List.prefix_refl _
  | .query :: rest, 0, h, g, hg => by simp [prefixTranscripts] at hg; subst hg; exact List.prefix_refl _
  | .query :: rest, t + 1, h, g, hg => by
      simp only [prefixTranscripts] at hg; exact mem_pT_prefix hg
  | .unitary _ :: rest, t, h, g, hg => by
      simp only [prefixTranscripts] at hg; exact mem_pT_prefix hg
  | .vmsg m _ :: rest, t, h, g, hg => by
      simp only [prefixTranscripts, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg
      obtain ⟨a, ha⟩ := hg
      exact (List.prefix_append _ _).trans (mem_pT_prefix ha)
  | .pmsg b _ :: rest, t, h, g, hg => by
      simp only [prefixTranscripts, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg
      obtain ⟨a, ha⟩ := hg
      exact (List.prefix_append _ _).trans (mem_pT_prefix ha)

theorem pB_eq_zero : ∀ (l : List (Step D W)) (t : ℕ) (φ : Reg D W → ℂ) (h g : List ℕ),
    g ∉ prefixTranscripts l t h → prefixBranch l t φ h g = 0
  | [], t, φ, h, g, hg => by
      simp only [prefixTranscripts, Finset.mem_singleton] at hg; simp [prefixBranch, hg]
  | .query :: rest, 0, φ, h, g, hg => by
      simp only [prefixTranscripts, Finset.mem_singleton] at hg; simp [prefixBranch, hg]
  | .query :: rest, t + 1, φ, h, g, hg => by
      simp only [prefixTranscripts] at hg; simp only [prefixBranch]; exact pB_eq_zero rest t _ h g hg
  | .unitary _ :: rest, t, φ, h, g, hg => by
      simp only [prefixTranscripts] at hg; simp only [prefixBranch]; exact pB_eq_zero rest t _ h g hg
  | .vmsg m K :: rest, t, φ, h, g, hg => by
      simp only [prefixTranscripts, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hg
      simp only [prefixBranch]
      exact Finset.sum_eq_zero fun a _ => pB_eq_zero rest t _ _ g (hg a)
  | .pmsg b U :: rest, t, φ, h, g, hg => by
      simp only [prefixTranscripts, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hg
      simp only [prefixBranch]
      exact Finset.sum_eq_zero fun a _ => pB_eq_zero rest t _ _ g (hg a)

theorem prefix_ext_eq {h g : List ℕ} {a a' : ℕ} (h1 : h ++ [a] <+: g) (h2 : h ++ [a'] <+: g) :
    a = a' := by
  obtain ⟨r1, hr1⟩ := h1
  obtain ⟨r2, hr2⟩ := h2
  have := hr1.trans hr2.symm
  simp only [List.append_assoc, List.singleton_append, List.append_cancel_left_eq,
    List.cons.injEq] at this
  exact this.1

/-- consistency on an extended prefix: drop structure -/
theorem drop_of_prefix_ext {h g : List ℕ} {a : ℕ} (hp : h ++ [a] <+: g) :
    g.drop h.length = a :: g.drop (h ++ [a]).length := by
  obtain ⟨r, rfl⟩ := hp
  simp

theorem consistent_query (P : Prover) (rest : List (Step D W)) (hp hr : List ℕ) :
    consistent P (.query :: rest) hp hr = consistent P rest hp hr := by
  cases hr <;> simp [consistent]

theorem consistent_unitary (P : Prover) (U : Matrix.unitaryGroup (Reg D W) ℂ) (rest : List (Step D W))
    (hp hr : List ℕ) : consistent P (.unitary U :: rest) hp hr = consistent P rest hp hr := by
  cases hr <;> simp [consistent]

theorem sum_part {l : List (Step D W)} {t n : ℕ} {h g : List ℕ} (F : Fin n → Reg D W → ℂ) (z : Fin n)
    (hg : g ∈ prefixTranscripts l t (h ++ [z.val])) :
    (∑ z' : Fin n, prefixBranch l t (F z') (h ++ [z'.val]) g) = prefixBranch l t (F z) (h ++ [z.val]) g := by
  refine Finset.sum_eq_single z (fun z' _ hz' => pB_eq_zero _ _ _ _ _ (fun hg' => hz' ?_)) (by simp)
  exact Fin.ext (prefix_ext_eq (mem_pT_prefix hg') (mem_pT_prefix hg))

theorem pairwise_part (l : List (Step D W)) (t n : ℕ) (h : List ℕ) :
    ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun z : Fin n => prefixTranscripts l t (h ++ [z.val])) := by
  intro z _ z' _ hne
  refine Finset.disjoint_left.mpr fun g hg hg' => hne ?_
  exact Fin.ext (prefix_ext_eq (mem_pT_prefix hg) (mem_pT_prefix hg'))

section Entropy

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]

/-- `m(S) log(1/m(S))` -/
noncomputable def ent (S : Set α) : ℝ := (μ S).toReal * Real.log (1 / (μ S).toReal)

theorem entropy_mul (C : Set α) (hC : MeasurableSet C) (b : ℕ) (f : α → Fin (2 ^ b))
    (hf : ∀ z, MeasurableSet (f ⁻¹' {z})) :
    ∑ z, ent μ (C ∩ f ⁻¹' {z}) ≤ ent μ C + (μ C).toReal * b * Real.log 2 := by
  by_cases h0 : μ C = 0
  · have : ∀ z, μ (C ∩ f ⁻¹' {z}) = 0 := fun z => measure_mono_null Set.inter_subset_left h0
    simp [ent, this, h0]
  · have hpos : 0 < μ C := pos_iff_ne_zero.mpr h0
    have hm : 0 < (μ C).toReal := ENNReal.toReal_pos h0 (measure_ne_top μ C)
    have h2 := (QStateSearch.entropy_step μ C hC hpos b f hf).2
    have h3 := mul_le_mul_of_nonneg_left h2 hm.le
    rw [Finset.mul_sum] at h3
    unfold ent
    calc ∑ z, (μ (C ∩ f ⁻¹' {z})).toReal * Real.log (1 / (μ (C ∩ f ⁻¹' {z})).toReal)
        = ∑ z, (μ C).toReal * ((μ (C ∩ f ⁻¹' {z})).toReal / (μ C).toReal *
            Real.log (1 / (μ (C ∩ f ⁻¹' {z})).toReal)) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          field_simp
      _ ≤ _ := h3
      _ = _ := by ring

theorem sum_measure_part (C : Set α) (hC : MeasurableSet C) (b : ℕ) (f : α → Fin (2 ^ b))
    (hf : ∀ z, MeasurableSet (f ⁻¹' {z})) :
    ∑ z, (μ (C ∩ f ⁻¹' {z})).toReal = (μ C).toReal := by
  rw [← ENNReal.toReal_sum (fun z _ => measure_ne_top μ _)]
  congr 1
  have := MeasureTheory.sum_measure_preimage_singleton (μ := μ.restrict C) (Finset.univ) (f := f)
    (fun z _ => hf z)
  simp only [Finset.coe_univ, Set.preimage_univ, Measure.restrict_apply_univ] at this
  rw [← this]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Measure.restrict_apply (hf z), Set.inter_comm]

theorem eq2_gen (P : α → Prover)
    (hP : ∀ (h : List ℕ) (b : ℕ) (z : Fin (2 ^ b)), MeasurableSet {ψ | P ψ h b = z}) :
    ∀ (l : List (Step D W)), KrausOK l → ∀ (t : ℕ) (φ : Reg D W → ℂ) (h : List ℕ) (C : Set α),
    MeasurableSet C →
    ∑ g ∈ prefixTranscripts l t h, nsq (prefixBranch l t φ h g) *
      ent μ (C ∩ {ψ | consistent (P ψ) l h (g.drop h.length) = true})
    ≤ nsq φ * (ent μ C + (μ C).toReal * bitsBefore l t * Real.log 2)
  | [], _, t, φ, h, C, hC => by
      simp [prefixTranscripts, prefixBranch, bitsBefore, consistent]
  | .query :: rest, _, 0, φ, h, C, hC => by
      simp [prefixTranscripts, prefixBranch, bitsBefore, consistent]
  | .query :: rest, hK, t + 1, φ, h, C, hC => by
      have ih := eq2_gen P hP rest hK.tail t (ctrlQuery 1 *ᵥ φ) h C hC
      simp only [prefixTranscripts, prefixBranch, bitsBefore]
      rw [ctrlQuery_one, one_mulVec] at ih ⊢
      simpa only [consistent_query] using ih
  | .unitary U :: rest, hK, t, φ, h, C, hC => by
      have ih := eq2_gen P hP rest hK.tail t ((U : Matrix (Reg D W) (Reg D W) ℂ) *ᵥ φ) h C hC
      simp only [prefixTranscripts, prefixBranch, bitsBefore]
      rw [nsq_unitary] at ih
      simpa only [consistent_unitary] using ih
  | .vmsg m K :: rest, hK, t, φ, h, C, hC => by
      have hKm : ∑ a, (K a)ᴴ * K a = 1 := hK m K (List.mem_cons_self ..)
      simp only [prefixTranscripts, bitsBefore]
      rw [Finset.sum_biUnion (pairwise_part rest t m h)]
      calc _ = ∑ a : Fin m, ∑ g ∈ prefixTranscripts rest t (h ++ [a.val]),
              nsq (prefixBranch rest t (K a *ᵥ φ) (h ++ [a.val]) g) *
                ent μ (C ∩ {ψ | consistent (P ψ) rest (h ++ [a.val])
                  (g.drop (h ++ [a.val]).length) = true}) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g hg => ?_
            simp only [prefixBranch]
            rw [sum_part (fun a => K a *ᵥ φ) a hg, drop_of_prefix_ext (mem_pT_prefix hg)]
            simp only [consistent]
        _ ≤ ∑ a : Fin m, nsq (K a *ᵥ φ) *
              (ent μ C + (μ C).toReal * bitsBefore rest t * Real.log 2) :=
            Finset.sum_le_sum fun a _ => eq2_gen P hP rest hK.tail t _ _ C hC
        _ = _ := by rw [← Finset.sum_mul, nsq_kraus K hKm]
  | .pmsg b U :: rest, hK, t, φ, h, C, hC => by
      set f : α → Fin (2 ^ b) := fun ψ => P ψ h b with hfdef
      have hf : ∀ z, MeasurableSet (f ⁻¹' {z}) := fun z => hP h b z
      simp only [prefixTranscripts, bitsBefore]
      rw [Finset.sum_biUnion (pairwise_part rest t (2 ^ b) h)]
      calc _ = ∑ z : Fin (2 ^ b), ∑ g ∈ prefixTranscripts rest t (h ++ [z.val]),
              nsq (prefixBranch rest t ((U z : Matrix (Reg D W) (Reg D W) ℂ) *ᵥ φ) (h ++ [z.val]) g) *
                ent μ ((C ∩ f ⁻¹' {z}) ∩ {ψ | consistent (P ψ) rest (h ++ [z.val])
                  (g.drop (h ++ [z.val]).length) = true}) := by
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun g hg => ?_
            simp only [prefixBranch]
            rw [sum_part (fun z => (U z : Matrix (Reg D W) (Reg D W) ℂ) *ᵥ φ) z hg,
              drop_of_prefix_ext (mem_pT_prefix hg)]
            congr 2
            ext ψ
            simp only [consistent, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
              Set.mem_singleton_iff, Bool.and_eq_true, decide_eq_true_eq, hfdef, Fin.val_inj]
            tauto
        _ ≤ ∑ z : Fin (2 ^ b), nsq φ *
              (ent μ (C ∩ f ⁻¹' {z}) + (μ (C ∩ f ⁻¹' {z})).toReal * bitsBefore rest t * Real.log 2) := by
            refine Finset.sum_le_sum fun z _ => ?_
            have := eq2_gen P hP rest hK.tail t ((U z : Matrix (Reg D W) (Reg D W) ℂ) *ᵥ φ)
              (h ++ [z.val]) (C ∩ f ⁻¹' {z}) (hC.inter (hf z))
            rwa [nsq_unitary] at this
        _ ≤ _ := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
              sum_measure_part μ C hC b f hf]
            have he := entropy_mul μ C hC b f hf
            have hn := nsq_nonneg φ
            push_cast
            nlinarith [mul_le_mul_of_nonneg_left he hn]

end Entropy

end QStateSearch.QS4E

namespace QStateSearch.QS4E

theorem uniformSphere_univ (D : ℕ) :
    uniformSphere D Set.univ = 0 ∨ uniformSphere D Set.univ = 1 := by
  unfold uniformSphere
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
    Measure.smul_apply, smul_eq_mul]
  set c := (volume : Measure (EuclideanSpace ℂ (Fin D))).toSphere Set.univ with hc
  by_cases h0 : c = 0
  · left; simp [h0]
  · right
    have htop : c ≠ ⊤ := by
      rw [hc, Measure.toSphere_apply_univ]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne
    exact ENNReal.inv_mul_cancel h0 htop

instance (D : ℕ) : IsFiniteMeasure (uniformSphere D) :=
  ⟨by rcases uniformSphere_univ D with h | h <;> simp [h]⟩

theorem ent_univ (D : ℕ) : ent (uniformSphere D) Set.univ = 0 := by
  unfold ent
  rcases uniformSphere_univ D with h | h <;> simp [h]

end QStateSearch.QS4E


-- ===== from Solutions/QS4_L3body.lean =====

open Matrix MeasureTheory OptimalSpectrum.Entangled
open scoped ComplexOrder

namespace QStateSearch.QS4E

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-! ## identity-prefix weights against a fixed prover -/

theorem weights_gen (P : Prover) :
    ∀ (l : List (Step D W)), KrausOK l → ∀ (t : ℕ) (φ : Reg D W → ℂ) (h : List ℕ),
    ∑ g ∈ prefixTranscripts l t h,
      (if consistent P l h (g.drop h.length) = true then nsq (prefixBranch l t φ h g) else 0)
    = nsq φ
  | [], _, t, φ, h => by
      simp [prefixTranscripts, prefixBranch, consistent]
  | .query :: rest, _, 0, φ, h => by
      simp [prefixTranscripts, prefixBranch, consistent]
  | .query :: rest, hK, t + 1, φ, h => by
      have ih := weights_gen P rest hK.tail t (ctrlQuery 1 *ᵥ φ) h
      simp only [prefixTranscripts, prefixBranch]
      rw [ctrlQuery_one, one_mulVec] at ih ⊢
      simpa only [consistent_query] using ih
  | .unitary U :: rest, hK, t, φ, h => by
      have ih := weights_gen P rest hK.tail t ((U : Matrix (Reg D W) (Reg D W) ℂ) *ᵥ φ) h
      simp only [prefixTranscripts, prefixBranch]
      rw [nsq_unitary] at ih
      simpa only [consistent_unitary] using ih
  | .vmsg m K :: rest, hK, t, φ, h => by
      have hKm : ∑ a, (K a)ᴴ * K a = 1 := hK m K (List.mem_cons_self ..)
      simp only [prefixTranscripts]
      rw [Finset.sum_biUnion (pairwise_part rest t m h)]
      calc _ = ∑ a : Fin m, ∑ g ∈ prefixTranscripts rest t (h ++ [a.val]),
              (if consistent P rest (h ++ [a.val]) (g.drop (h ++ [a.val]).length) = true then
                nsq (prefixBranch rest t (K a *ᵥ φ) (h ++ [a.val]) g) else 0) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g hg => ?_
            simp only [prefixBranch]
            rw [sum_part (fun a => K a *ᵥ φ) a hg, drop_of_prefix_ext (mem_pT_prefix hg)]
            by_cases hc : consistent P rest (h ++ [a.val]) (g.drop (h ++ [a.val]).length) = true <;>
              simp [consistent, hc]
        _ = ∑ a : Fin m, nsq (K a *ᵥ φ) :=
            Finset.sum_congr rfl fun a _ => weights_gen P rest hK.tail t _ _
        _ = _ := nsq_kraus K hKm φ
  | .pmsg b U :: rest, hK, t, φ, h => by
      simp only [prefixTranscripts]
      rw [Finset.sum_biUnion (pairwise_part rest t (2 ^ b) h)]
      calc _ = ∑ z : Fin (2 ^ b), (if P h b = z then ∑ g ∈ prefixTranscripts rest t (h ++ [z.val]),
              (if consistent P rest (h ++ [z.val]) (g.drop (h ++ [z.val]).length) = true then
                nsq (prefixBranch rest t ((U z : Matrix (Reg D W) (Reg D W) ℂ) *ᵥ φ) (h ++ [z.val]) g)
                else 0) else 0) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            split_ifs with hz
            · refine Finset.sum_congr rfl fun g hg => ?_
              simp only [prefixBranch]
              rw [sum_part (fun z => (U z : Matrix (Reg D W) (Reg D W) ℂ) *ᵥ φ) z hg,
                drop_of_prefix_ext (mem_pT_prefix hg)]
              simp [consistent, hz]
            · refine Finset.sum_eq_zero fun g hg => ?_
              rw [drop_of_prefix_ext (mem_pT_prefix hg)]
              have : (P h b).val ≠ z.val := fun e => hz (Fin.ext e)
              simp [consistent, this]
        _ = ∑ z : Fin (2 ^ b), (if P h b = z then nsq φ else 0) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            split_ifs
            · rw [weights_gen P rest hK.tail t _ _, nsq_unitary]
            · rfl
        _ = nsq φ := by simp

/-! ## overlap facts -/

theorem overlap_nonneg (ψ : EuclideanSpace ℂ (Fin D)) (φ : Reg D W → ℂ) : 0 ≤ overlap ψ φ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

theorem overlap_le (ψ : EuclideanSpace ℂ (Fin D)) (φ : Reg D W → ℂ) :
    overlap ψ φ ≤ ‖ψ‖ ^ 2 * nsq φ := by
  unfold overlap nsq
  rw [EuclideanSpace.norm_sq_eq]
  have key : ∀ (c : Fin 2) (w : W), ‖∑ i : Fin D, star (ψ i) * φ (c, i, w)‖ ^ 2 ≤
      (∑ i, ‖ψ i‖ ^ 2) * ∑ i, ‖φ (c, i, w)‖ ^ 2 := by
    intro c w
    calc ‖∑ i : Fin D, star (ψ i) * φ (c, i, w)‖ ^ 2
        ≤ (∑ i : Fin D, ‖ψ i‖ * ‖φ (c, i, w)‖) ^ 2 := by
          gcongr
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  calc ∑ c : Fin 2, ∑ w : W, ‖∑ i : Fin D, star (ψ i) * φ (c, i, w)‖ ^ 2
      ≤ ∑ c : Fin 2, ∑ w : W, (∑ i, ‖ψ i‖ ^ 2) * ∑ i, ‖φ (c, i, w)‖ ^ 2 :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun w _ => key c w
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]

theorem continuous_overlap (φ : Reg D W → ℂ) :
    Continuous fun ψ : EuclideanSpace ℂ (Fin D) => overlap ψ φ := by
  unfold overlap
  have hc : ∀ i : Fin D, Continuous fun ψ : EuclideanSpace ℂ (Fin D) => ψ i :=
    fun i => (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin D) →L[ℂ] ℂ).continuous
  fun_prop

/-! ## the uniform sphere measure -/

theorem ae_norm_one (D : ℕ) : ∀ᵐ ψ ∂(uniformSphere D), ‖ψ‖ = 1 := by
  unfold uniformSphere
  rw [ae_map_iff measurable_subtype_coe.aemeasurable
    (measurableSet_eq_fun continuous_norm.measurable measurable_const)]
  exact Filter.Eventually.of_forall fun y => by simpa using y.2

theorem measurableSet_consistent (P : EuclideanSpace ℂ (Fin D) → Prover)
    (hP : IsMeasurableProverFamily P) :
    ∀ (l : List (Step D W)) (hp hr : List ℕ), MeasurableSet {ψ | consistent (P ψ) l hp hr = true}
  | _, _, [] => by simp [consistent]
  | [], _, _ :: _ => by simp [consistent]
  | .unitary _ :: rest, hp, x :: hr => by
      simpa [consistent] using measurableSet_consistent P hP rest hp (x :: hr)
  | .query :: rest, hp, x :: hr => by
      simpa [consistent] using measurableSet_consistent P hP rest hp (x :: hr)
  | .vmsg _ _ :: rest, hp, x :: hr => by
      simpa [consistent] using measurableSet_consistent P hP rest (hp ++ [x]) hr
  | .pmsg b U :: rest, hp, x :: hr => by
      have h1 : {ψ | (P ψ hp b).val = x} = ⋃ z ∈ {z : Fin (2 ^ b) | z.val = x}, {ψ | P ψ hp b = z} := by
        ext ψ; simp
      have h2 : MeasurableSet {ψ | (P ψ hp b).val = x} := by
        rw [h1]; exact MeasurableSet.biUnion (Set.to_countable _) fun z _ => hP hp b z
      have : {ψ | consistent (P ψ) (.pmsg b U :: rest) hp (x :: hr) = true} =
          {ψ | (P ψ hp b).val = x} ∩ {ψ | consistent (P ψ) rest (hp ++ [x]) hr = true} := by
        ext ψ; simp [consistent]
      rw [this]
      exact h2.inter (measurableSet_consistent P hP rest (hp ++ [x]) hr)

theorem integrable_overlap (φ : Reg D W → ℂ) :
    Integrable (fun ψ => overlap ψ φ) (uniformSphere D) := by
  refine Integrable.mono' (integrable_const (nsq φ)) (continuous_overlap φ).aestronglyMeasurable ?_
  filter_upwards [ae_norm_one D] with ψ hψ
  rw [Real.norm_of_nonneg (overlap_nonneg ψ φ)]
  simpa [hψ] using overlap_le ψ φ

end QStateSearch.QS4E

-- ===== from Solutions/QS4_L3main.lean =====

open Matrix MeasureTheory OptimalSpectrum.Entangled
open scoped ComplexOrder

namespace QStateSearch.QS4E

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- unnormalized reduced density of the oracle-input register -/
noncomputable def rmat (φ : Reg D W → ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  ∑ c : Fin 2, ∑ w : W, vecMulVec (fun i => φ (c, i, w)) (star fun i => φ (c, i, w))

/-- normalized reduced density -/
noncomputable def rdens (φ : Reg D W → ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  ((nsq φ : ℂ)⁻¹) • rmat φ

theorem quad_vecMulVec (ψ v : Fin D → ℂ) :
    (star ψ ⬝ᵥ (vecMulVec v (star v) *ᵥ ψ)).re = ‖∑ i, star (ψ i) * v i‖ ^ 2 := by
  rw [dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct, smul_eq_mul]
  have h1 : star v ⬝ᵥ ψ = star (star ψ ⬝ᵥ v) := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h1, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rfl

theorem quad_rmat (ψ : EuclideanSpace ℂ (Fin D)) (φ : Reg D W → ℂ) :
    (star (⇑ψ) ⬝ᵥ (rmat φ *ᵥ ⇑ψ)).re = overlap ψ φ := by
  unfold rmat overlap
  simp_rw [sum_mulVec, dotProduct_sum, Complex.re_sum, quad_vecMulVec]

theorem quad_rdens (ψ : EuclideanSpace ℂ (Fin D)) (φ : Reg D W → ℂ) :
    (star (⇑ψ) ⬝ᵥ (rdens φ *ᵥ ⇑ψ)).re = (nsq φ)⁻¹ * overlap ψ φ := by
  unfold rdens
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, quad_rmat]

theorem trace_rmat (φ : Reg D W → ℂ) : (rmat φ).trace = (nsq φ : ℂ) := by
  unfold rmat nsq
  simp only [trace_sum, trace_vecMulVec, dotProduct, Pi.star_apply]
  push_cast
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

theorem rdens_density (φ : Reg D W → ℂ) (hw : nsq φ ≠ 0) :
    WildeQIT.IsDensityOperator (rdens φ) := by
  refine ⟨?_, ?_⟩
  · unfold rdens rmat
    refine PosSemidef.smul (posSemidef_sum _ fun c _ => posSemidef_sum _ fun w _ =>
      posSemidef_vecMulVec_self_star _) ?_
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (nsq_nonneg φ))
  · unfold rdens
    rw [trace_smul, trace_rmat, smul_eq_mul]
    exact inv_mul_cancel₀ (by exact_mod_cast hw)

theorem overlap_eq_zero_of_nsq (ψ : EuclideanSpace ℂ (Fin D)) (φ : Reg D W → ℂ) (hw : nsq φ = 0) :
    overlap ψ φ = 0 :=
  le_antisymm ((overlap_le ψ φ).trans (by simp [hw])) (overlap_nonneg ψ φ)

theorem term_bound (hD : 2 ≤ D) (S : Set (EuclideanSpace ℂ (Fin D))) (hS : MeasurableSet S)
    (φ : Reg D W → ℂ) :
    ∫ ψ in S, overlap ψ φ ∂(uniformSphere D) ≤
      nsq φ * ((uniformSphere D S).toReal * (1 + Real.log (1 / (uniformSphere D S).toReal))) / D := by
  set μ := uniformSphere D with hμ
  by_cases h0 : μ S = 0
  · rw [Measure.restrict_eq_zero.mpr h0]; simp [h0]
  by_cases hw : nsq φ = 0
  · simp [overlap_eq_zero_of_nsq _ φ hw, hw]
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hfin : μ S ≠ ⊤ := measure_ne_top μ S
  have hm : 0 < (μ S).toReal := ENNReal.toReal_pos h0 hfin
  have huniv : μ Set.univ = 1 := by
    rcases uniformSphere_univ D with h | h
    · exact absurd (measure_mono_null (Set.subset_univ S) h) h0
    · exact h
  have hm1 : (μ S).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (huniv ▸ measure_mono (Set.subset_univ S))
    simpa using this
  set ν := (μ S)⁻¹ • μ.restrict S with hν
  have hνprob : IsProbabilityMeasure ν := ⟨by
    rw [hν, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h0 hfin⟩
  have hrestr : μ.restrict S = μ S • ν := by
    rw [hν, smul_smul, ENNReal.mul_inv_cancel h0 hfin, one_smul]
  have hpu : IsPUniform μ ν (μ S).toReal := by
    refine ⟨hm, hm1, hνprob, ?_⟩
    rw [ENNReal.ofReal_toReal hfin, ← hrestr]
    exact Measure.restrict_le_self
  have L2 := (QStateSearch.lemma_2 D hD (μ S).toReal ν hpu (rdens φ) (rdens_density φ hw)).2
  have hov : ∀ ψ : EuclideanSpace ℂ (Fin D), overlap ψ φ =
      nsq φ * (star (⇑ψ) ⬝ᵥ (rdens φ *ᵥ ⇑ψ)).re := by
    intro ψ; rw [quad_rdens]; field_simp
  rw [hrestr, integral_smul_measure]
  simp_rw [hov]
  rw [integral_const_mul, smul_eq_mul]
  have hn := nsq_nonneg φ
  calc (μ S).toReal * (nsq φ * ∫ ψ, (star (⇑ψ) ⬝ᵥ (rdens φ *ᵥ ⇑ψ)).re ∂ν)
      ≤ (μ S).toReal * (nsq φ * ((1 + Real.log (1 / (μ S).toReal)) / D)) := by
        gcongr
    _ = _ := by ring

theorem term_bound_one (S : Set (EuclideanSpace ℂ (Fin D))) (φ : Reg D W → ℂ) :
    ∫ ψ in S, overlap ψ φ ∂(uniformSphere D) ≤ nsq φ * (uniformSphere D S).toReal := by
  have h := integral_mono_ae (μ := (uniformSphere D).restrict S) (f := fun ψ => overlap ψ φ)
    (g := fun _ => nsq φ) (integrable_overlap φ).integrableOn (integrable_const _) ?_
  · simpa [setIntegral_const, Measure.real, mul_comm] using h
  · filter_upwards [ae_restrict_of_ae (ae_norm_one D)] with ψ hψ
    simpa [hψ] using overlap_le ψ φ

end QStateSearch.QS4E

open QStateSearch QStateSearch.QS4E in
theorem solution {D : ℕ} {W : Type} [Fintype W] [DecidableEq W] (V : Verifier D W) (t : ℕ)
    (ht : t < numQueries V) (P : EuclideanSpace ℂ (Fin D) → Prover)
    (hP : IsMeasurableProverFamily P) :
    Integrable (fun ψ => ∑ h ∈ prefixTranscripts V.steps t [],
        if consistent (P ψ) V.steps [] h then overlap ψ (prefixBranch V.steps t V.init [] h)
        else 0) (uniformSphere D) ∧
    ∫ ψ, (∑ h ∈ prefixTranscripts V.steps t [],
        if consistent (P ψ) V.steps [] h then overlap ψ (prefixBranch V.steps t V.init [] h)
        else 0) ∂(uniformSphere D)
      ≤ (1 + bitsBefore V.steps t * Real.log 2) / D := by
  set μ := uniformSphere D with hμ
  set T := prefixTranscripts V.steps t [] with hT
  set S : List ℕ → Set (EuclideanSpace ℂ (Fin D)) :=
    fun g => {ψ | consistent (P ψ) V.steps [] g = true} with hSdef
  have hS : ∀ g, MeasurableSet (S g) := fun g => measurableSet_consistent P hP V.steps [] g
  set φ : List ℕ → Reg D W → ℂ := fun g => prefixBranch V.steps t V.init [] g with hφ
  have hF : (fun ψ => ∑ g ∈ T, if consistent (P ψ) V.steps [] g then overlap ψ (φ g) else 0) =
      fun ψ => ∑ g ∈ T, (S g).indicator (fun ψ => overlap ψ (φ g)) ψ := by
    funext ψ; refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hc : consistent (P ψ) V.steps [] g = true <;> simp [Set.indicator_apply, S, hc]
  have hint : ∀ g, Integrable ((S g).indicator fun ψ => overlap ψ (φ g)) μ :=
    fun g => (integrable_overlap _).indicator (hS g)
  refine ⟨?_, ?_⟩
  · rw [hF]; exact integrable_finsetSum _ fun g _ => hint g
  rw [hF, integral_finsetSum _ fun g _ => hint g]
  simp_rw [integral_indicator (hS _)]
  have hRHS : 0 ≤ (1 + bitsBefore V.steps t * Real.log 2) / D := by positivity
  rcases uniformSphere_univ D with h0 | h1
  · have : μ = 0 := Measure.measure_univ_eq_zero.mp h0
    simp only [this, Measure.restrict_zero, integral_zero_measure, Finset.sum_const_zero]
    exact hRHS
  -- the weights of the identity-prefix execution
  have hw1 : ∀ ψ, ∑ g ∈ T, (S g).indicator (fun _ => nsq (φ g)) ψ = 1 := by
    intro ψ
    have := weights_gen (P ψ) V.steps V.kraus_complete t V.init []
    have hn : nsq V.init = 1 := V.init_norm
    simp only [List.length_nil, List.drop_zero, hn] at this
    rw [← this]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hc : consistent (P ψ) V.steps [] g = true <;> simp [Set.indicator_apply, S, hc, φ]
  have hw : ∑ g ∈ T, nsq (φ g) * (μ (S g)).toReal = 1 := by
    have hi : ∀ g, Integrable ((S g).indicator fun _ => nsq (φ g)) μ :=
      fun g => (integrable_const _).indicator (hS g)
    have key : ∫ ψ, ∑ g ∈ T, (S g).indicator (fun _ => nsq (φ g)) ψ ∂μ =
        ∑ g ∈ T, nsq (φ g) * (μ (S g)).toReal := by
      rw [integral_finsetSum _ (fun g _ => hi g)]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [integral_indicator_const _ (hS g), smul_eq_mul, Measure.real, mul_comm]
    have key2 : ∫ ψ, ∑ g ∈ T, (S g).indicator (fun _ => nsq (φ g)) ψ ∂μ = 1 := by
      simp_rw [hw1]
      rw [integral_const]
      simp [Measure.real, hμ, h1]
    rw [← key, key2]
  by_cases hD2 : 2 ≤ D
  · have e2 := QStateSearch.eq_2 V t ht P hP
    have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    calc ∑ g ∈ T, ∫ ψ in S g, overlap ψ (φ g) ∂μ
        ≤ ∑ g ∈ T, nsq (φ g) * ((μ (S g)).toReal * (1 + Real.log (1 / (μ (S g)).toReal))) / D :=
          Finset.sum_le_sum fun g _ => term_bound hD2 (S g) (hS g) (φ g)
      _ = (∑ g ∈ T, nsq (φ g) * (μ (S g)).toReal +
            ∑ g ∈ T, nsq (φ g) * ((μ (S g)).toReal * Real.log (1 / (μ (S g)).toReal))) / D := by
          rw [← Finset.sum_div, ← Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun g _ => by ring
      _ ≤ (1 + bitsBefore V.steps t * Real.log 2) / D := by
          gcongr
          rw [hw]
          have : ∑ g ∈ T, nsq (φ g) * ((μ (S g)).toReal * Real.log (1 / (μ (S g)).toReal)) ≤
              bitsBefore V.steps t * Real.log 2 := e2
          linarith
  · have hD1 : D = 1 := by
      rcases Nat.lt_or_ge D 1 with h | h
      · exfalso
        have hD0 : D = 0 := by omega
        subst hD0
        have hae := ae_norm_one 0
        rw [ae_iff] at hae
        have : {ψ : EuclideanSpace ℂ (Fin 0) | ¬‖ψ‖ = 1} = Set.univ := by
          ext ψ; simp [EuclideanSpace.norm_eq]
        rw [this] at hae
        rw [hae] at h1
        exact zero_ne_one h1
      · omega
    calc ∑ g ∈ T, ∫ ψ in S g, overlap ψ (φ g) ∂μ
        ≤ ∑ g ∈ T, nsq (φ g) * (μ (S g)).toReal :=
          Finset.sum_le_sum fun g _ => term_bound_one (S g) (φ g)
      _ = 1 := hw
      _ ≤ (1 + bitsBefore V.steps t * Real.log 2) / D := by
          have hD1' : (D : ℝ) = 1 := by exact_mod_cast hD1
          rw [hD1', div_one]
          have : (0 : ℝ) ≤ bitsBefore V.steps t * Real.log 2 := by positivity
          linarith
