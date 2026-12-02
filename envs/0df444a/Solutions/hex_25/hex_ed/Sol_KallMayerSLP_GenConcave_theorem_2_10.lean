-- Prove2me | solution 1 for KallMayerSLP.GenConcave.theorem_2_10
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:02:19.902341+00:00
-- url     : https://prove2.me/submissions/d431b2ca-470e-4c4e-83e6-d4d3e5f3aaf3

import Mathlib
import Definitions.hex_ca.hex_43.Def_KallMayerSLP_GenConcave_IsGammaConcaveFun
import Definitions.hex_bc.hex_3f.Def_KallMayerSLP_GenConcave_IsGammaConcaveMeasure

open MeasureTheory
set_option autoImplicit false
open MeasureTheory KallMayerSLP.GenConcave
open scoped Pointwise

theorem solution {n r m : ℕ} (g : Fin m → (Fin n → ℝ) → (Fin r → ℝ) → ℝ)
    (hqc : ∀ i, QuasiconcaveOn ℝ Set.univ
      (fun p : (Fin n → ℝ) × (Fin r → ℝ) => g i p.1 p.2))
    (hcont : ∀ i, Continuous (fun p : (Fin n → ℝ) × (Fin r → ℝ) => g i p.1 p.2))
    (γ : EReal) (μ : Measure (Fin r → ℝ)) (hμ : IsGammaConcaveMeasure γ μ) :
    IsGammaConcaveFun γ (fun x : Fin n → ℝ => (μ {ξ | ∀ i, 0 ≤ g i x ξ}).toReal) := by
  classical
  letI : IsProbabilityMeasure μ := hμ.1
  let S : (Fin n → ℝ) → Set (Fin r → ℝ) := fun x => {ξ | ∀ i, 0 ≤ g i x ξ}
  have hclosed (x : Fin n → ℝ) : IsClosed (S x) := by
    have hset : S x = ⋂ i, {ξ | 0 ≤ g i x ξ} := by
      ext ξ
      simp [S]
    rw [hset]
    apply isClosed_iInter
    intro i
    exact isClosed_le continuous_const
      ((hcont i).comp (continuous_const.prodMk continuous_id))
  have hconvex (x : Fin n → ℝ) : Convex ℝ (S x) := by
    intro u hu v hv a b ha hb hab
    change ∀ i, 0 ≤ g i x (a • u + b • v)
    intro i
    have h := ((hqc i) 0) (x := (x,u)) ⟨Set.mem_univ _, hu i⟩
      (y := (x,v)) ⟨Set.mem_univ _, hv i⟩ ha hb hab
    have h' := h.2
    change 0 ≤ g i (a • x + b • x) (a • u + b • v) at h'
    simpa only [← add_smul, hab, one_smul] using h'
  refine ⟨fun _ => ENNReal.toReal_nonneg, ?_⟩
  intro x y lam hlam
  have hsig : IsSigmaCompact ((S x) ×ˢ (S y)) :=
    isSigmaCompact_univ.of_isClosed_subset ((hclosed x).prod (hclosed y)) (Set.subset_univ _)
  have hsig_image : IsSigmaCompact
      ((fun p : (Fin r → ℝ) × (Fin r → ℝ) => lam • p.1 + (1-lam) • p.2) ''
        ((S x) ×ˢ (S y))) :=
    hsig.image ((continuous_fst.const_smul lam).add (continuous_snd.const_smul (1-lam)))
  have himage :
      (fun p : (Fin r → ℝ) × (Fin r → ℝ) => lam • p.1 + (1-lam) • p.2) ''
        ((S x) ×ˢ (S y)) = lam • S x + (1-lam) • S y := by
    ext z
    constructor
    · rintro ⟨⟨u,v⟩, huv, rfl⟩
      exact Set.add_mem_add (Set.smul_mem_smul_set huv.1) (Set.smul_mem_smul_set huv.2)
    · rintro hz
      rcases Set.mem_add.mp hz with ⟨u,hu,v,hv,huv⟩
      rcases Set.mem_smul_set.mp hu with ⟨u',hu',rfl⟩
      rcases Set.mem_smul_set.mp hv with ⟨v',hv',rfl⟩
      exact ⟨(u',v'), ⟨hu',hv'⟩, huv⟩
  rw [himage] at hsig_image
  have hmeas : MeasurableSet (lam • S x + (1-lam) • S y) := by
    obtain ⟨K,hK,hunion⟩ := hsig_image
    rw [← hunion]
    exact MeasurableSet.iUnion (fun k => (hK k).isClosed.measurableSet)
  have hbound := hμ.2 (S x) (S y) (hconvex x) (hconvex y)
    (hclosed x).measurableSet (hclosed y).measurableSet lam hlam hmeas
  have hsub : lam • S x + (1-lam) • S y ⊆ S (lam • x + (1-lam) • y) := by
    intro z hz
    rcases Set.mem_add.mp hz with ⟨u,hu,v,hv,rfl⟩
    rcases Set.mem_smul_set.mp hu with ⟨u',hu',rfl⟩
    rcases Set.mem_smul_set.mp hv with ⟨v',hv',rfl⟩
    change ∀ i, 0 ≤ g i (lam • x + (1-lam) • y) (lam • u' + (1-lam) • v')
    intro i
    have h := ((hqc i) 0) (x := (x,u')) ⟨Set.mem_univ _,hu' i⟩
      (y := (y,v')) ⟨Set.mem_univ _,hv' i⟩ hlam.1 (sub_nonneg.mpr hlam.2)
      (show lam + (1-lam) = 1 by ring)
    exact h.2
  exact hbound.trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub))
