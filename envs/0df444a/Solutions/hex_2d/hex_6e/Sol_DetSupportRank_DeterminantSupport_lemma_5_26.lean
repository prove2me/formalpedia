-- Prove2me | solution 1 for DetSupportRank.DeterminantSupport.lemma_5_26
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:27:31.24301+00:00
-- url     : https://prove2.me/submissions/46e56490-274d-429f-9df2-f113d8e64477

import Definitions.hex_d6.hex_0f.Def_DetSupportRank_DeterminantSupport_Regrading

noncomputable section
open scoped BigOperators

open DetSupportRank.DeterminantSupport

namespace P2M_2d6e66df

section Lift

variable {S : Type*} [CommRing S] {M N P : Type*} [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N] [AddCommGroup P] [Module S P]

open Classical in
/-- A chosen lift of `g` through `d` (or `0` if none exists). -/
def liftThrough (d : M →ₗ[S] N) (g : P →ₗ[S] N) : P →ₗ[S] M :=
  if h : ∃ k : P →ₗ[S] M, d ∘ₗ k = g then h.choose else 0

lemma liftThrough_spec (d : M →ₗ[S] N) (g : P →ₗ[S] N) (h : ∃ k : P →ₗ[S] M, d ∘ₗ k = g) :
    d ∘ₗ liftThrough d g = g := by
  classical
  unfold liftThrough
  rw [dif_pos h]
  exact h.choose_spec

lemma exists_lift [Module.Projective S P] (d : M →ₗ[S] N) (g : P →ₗ[S] N)
    (hg : ∀ y, g y ∈ LinearMap.range d) : ∃ k : P →ₗ[S] M, d ∘ₗ k = g := by
  obtain ⟨k, hk⟩ := Module.projective_lifting_property (LinearMap.rangeRestrict d)
    (LinearMap.codRestrict (LinearMap.range d) g hg) (LinearMap.surjective_rangeRestrict d)
  refine ⟨k, LinearMap.ext fun y => ?_⟩
  have := congrArg Subtype.val (LinearMap.congr_fun hk y)
  simpa using this

end Lift

section Main

variable {K : Type*} [Field K] {m d : ℕ}
  {B : GradedModuleData K (Fin m) (Fin d)} (R : FreeResolutionData B)
  (f : MvPolynomial (Fin m) K)

/-- The null-homotopy of multiplication by `f`. -/
def homot : (i : ℕ) → (R.term i).Carrier →ₗ[MvPolynomial (Fin m) K] (R.term (i + 1)).Carrier
  | 0 => liftThrough (R.differential 0) (f • LinearMap.id)
  | i + 1 => liftThrough (R.differential (i + 1))
      (f • LinearMap.id - homot i ∘ₗ R.differential i)

lemma dd_zero (i : ℕ) (x : (R.term (i + 2)).Carrier) :
    R.differential i (R.differential (i + 1) x) = 0 := by
  have h : R.differential (i + 1) x ∈ LinearMap.range (R.differential (i + 1)) := ⟨x, rfl⟩
  rw [R.exact i] at h
  exact h

lemma aug_d_zero (x : (R.term 1).Carrier) : R.augmentation (R.differential 0 x) = 0 := by
  have h : R.differential 0 x ∈ LinearMap.range (R.differential 0) := ⟨x, rfl⟩
  rw [R.exact_aug] at h
  exact h

lemma homot_zero_spec (hf : Annihilates f B) :
    R.differential 0 ∘ₗ homot R f 0 = f • LinearMap.id := by
  have := R.free 0
  apply liftThrough_spec
  apply exists_lift
  intro y
  rw [R.exact_aug, LinearMap.mem_ker]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  exact hf _

lemma homot_key (hf : Annihilates f B) : ∀ i : ℕ,
    R.differential i ∘ₗ homot R f i ∘ₗ R.differential i = f • R.differential i ∧
    (∀ y, R.differential i (homot R f i (R.differential i y)) = f • R.differential i y)
  | 0 => by
    have h0 := homot_zero_spec R f hf
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.comp_assoc, h0]
      rfl
    · intro y
      have := LinearMap.congr_fun h0 (R.differential 0 y)
      simpa using this
  | i + 1 => by
    have ih := (homot_key hf i).2
    have := R.free (i + 1)
    have hspec : R.differential (i + 1) ∘ₗ homot R f (i + 1) =
        f • LinearMap.id - homot R f i ∘ₗ R.differential i := by
      apply liftThrough_spec
      apply exists_lift
      intro y
      rw [R.exact i, LinearMap.mem_ker]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.comp_apply, map_sub, map_smul]
      rw [ih y, sub_self]
    have hpt : ∀ y, R.differential (i + 1) (homot R f (i + 1) (R.differential (i + 1) y)) =
        f • R.differential (i + 1) y := by
      intro y
      have := LinearMap.congr_fun hspec (R.differential (i + 1) y)
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply] at this
      rw [this, dd_zero R i y, map_zero, sub_zero]
    refine ⟨LinearMap.ext fun y => ?_, hpt⟩
    simpa using hpt y

lemma homot_succ_spec (hf : Annihilates f B) (i : ℕ) :
    R.differential (i + 1) ∘ₗ homot R f (i + 1) =
        f • LinearMap.id - homot R f i ∘ₗ R.differential i := by
  have ih := (homot_key R f hf i).2
  have := R.free (i + 1)
  apply liftThrough_spec
  apply exists_lift
  intro y
  rw [R.exact i, LinearMap.mem_ker]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.comp_apply, map_sub, map_smul]
  rw [ih y, sub_self]

end Main

section Spec

variable {K : Type*} [Field K] {V D : Type}

lemma spec_mk (M N : GradedModuleData K V D) (c : V → K)
    (φ : M.Carrier →ₗ[MvPolynomial V K] N.Carrier) (x : M.Carrier) :
    specializeLinearMap M N c φ (Submodule.Quotient.mk x) = Submodule.Quotient.mk (φ x) :=
  rfl

lemma mk_smul_eval (M : GradedModuleData K V D) (c : V → K) (g : MvPolynomial V K)
    (x : M.Carrier) :
    (Submodule.Quotient.mk (g • x) : specializedSpace M c) =
      (MvPolynomial.eval c g) • (Submodule.Quotient.mk x : specializedSpace M c) := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨g, x, rfl⟩

end Spec

end P2M_2d6e66df

open P2M_2d6e66df

attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution {K : Type*} [Field K] {m d : ℕ}
    (B : GradedModuleData K (Fin m) (Fin d)) (R : FreeResolutionData B)
    (f : MvPolynomial (Fin m) K) (hf : Annihilates f B)
    (c : Fin m → K) (hc : MvPolynomial.eval c f ≠ 0) :
    ExactSpecialization R c := by
  -- the specialization of `B` vanishes
  have hB : Subsingleton (specializedSpace B c) := by
    constructor
    have h0 : ∀ z : specializedSpace B c, z = 0 := by
      intro z
      induction z using Submodule.Quotient.induction_on with
      | H x =>
        have h1 := mk_smul_eval B c f x
        rw [hf x, Submodule.Quotient.mk_zero] at h1
        exact (smul_eq_zero.mp h1.symm).resolve_left hc
    intro a b
    rw [h0 a, h0 b]
  -- surjectivity of a specialized map from the homotopy identity
  refine ⟨hB, ?_, ?_, ?_⟩
  · -- exactness at the zeroth term
    have hker : LinearMap.ker (specializeLinearMap (R.term 0) B c R.augmentation) = ⊤ := by
      rw [LinearMap.ker_eq_top]
      ext z
      exact Subsingleton.elim _ _
    rw [hker, LinearMap.range_eq_top]
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H y =>
      have h0 := LinearMap.congr_fun (homot_zero_spec R f hf) y
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h0
      refine ⟨(MvPolynomial.eval c f)⁻¹ • Submodule.Quotient.mk (homot R f 0 y), ?_⟩
      rw [map_smul, spec_mk, h0, mk_smul_eval, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · -- surjectivity of the specialized augmentation
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H x =>
      obtain ⟨y, rfl⟩ := R.surjective x
      exact ⟨Submodule.Quotient.mk y, rfl⟩
  · -- exactness at the higher terms
    intro i
    apply le_antisymm
    · rintro z ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      induction w using Submodule.Quotient.induction_on with
      | H x =>
        rw [spec_mk, spec_mk, dd_zero R i x, Submodule.Quotient.mk_zero]
    · intro z hz
      rw [LinearMap.mem_ker] at hz
      induction z using Submodule.Quotient.induction_on with
      | H y =>
        rw [spec_mk] at hz
        have h1 := LinearMap.congr_fun (homot_succ_spec R f hf i) y
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply] at h1
        -- f • y = d (h y) + h' (d y)
        have h2 : f • y = R.differential (i + 1) (homot R f (i + 1) y) +
            homot R f i (R.differential i y) := by
          rw [h1, sub_add_cancel]
        have h3 : (Submodule.Quotient.mk (homot R f i (R.differential i y)) :
            specializedSpace (R.term (i + 1)) c) = 0 := by
          rw [← spec_mk (R.term i) (R.term (i + 1)) c (homot R f i), hz, map_zero]
        refine ⟨(MvPolynomial.eval c f)⁻¹ • Submodule.Quotient.mk (homot R f (i + 1) y), ?_⟩
        rw [map_smul, spec_mk]
        have h4 : (Submodule.Quotient.mk (R.differential (i + 1) (homot R f (i + 1) y)) :
            specializedSpace (R.term (i + 1)) c) =
            (MvPolynomial.eval c f) • Submodule.Quotient.mk y := by
          rw [← mk_smul_eval, h2, Submodule.Quotient.mk_add, h3, add_zero]
        rw [h4, smul_smul, inv_mul_cancel₀ hc, one_smul]
