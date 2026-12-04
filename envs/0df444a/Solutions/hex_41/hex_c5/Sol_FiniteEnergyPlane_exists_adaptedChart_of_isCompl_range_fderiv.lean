-- Prove2me | solution 1 for FiniteEnergyPlane.exists_adaptedChart_of_isCompl_range_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T19:08:54.657668+00:00
-- url     : https://prove2.me/submissions/c8953a20-e587-4b27-b4ee-edf15c766b2b

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Theorems.hex_45.hex_42.Thm_FiniteEnergyPlane_exists_contDiffOn_inverse_of_injOn_of_bijective_fderiv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul



set_option autoImplicit false

namespace FiniteEnergyPlane

open Topology
open scoped ContDiff

/-- Coordinates `(v, w) ↦ (re v, im v, re w, im w)`. -/
noncomputable def chMk (v w : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![v.re, v.im, w.re, w.im]

/-- First complex coordinate. -/
noncomputable def chPi1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => ⟨p 0, p 1⟩
      map_add' := by intro p q; apply Complex.ext <;> simp
      map_smul' := by intro c p; apply Complex.ext <;> simp }

/-- Second complex coordinate. -/
noncomputable def chPi2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => ⟨p 2, p 3⟩
      map_add' := by intro p q; apply Complex.ext <;> simp
      map_smul' := by intro c p; apply Complex.ext <;> simp }

/-- Inclusion of the first factor. -/
noncomputable def chIota : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => chMk z 0
      map_add' := by
        intro p q; ext i; fin_cases i <;> simp [chMk]
      map_smul' := by
        intro c p; ext i; fin_cases i <;> simp [chMk] }

/-- The structure `(v, w) ↦ (-w, v)`. -/
noncomputable def chJ0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => WithLp.toLp 2 ![-q 2, -q 3, q 0, q 1]
      map_add' := by
        intro p q; ext i; fin_cases i <;> simp <;> ring
      map_smul' := by
        intro c p; ext i; fin_cases i <;> simp }

lemma chPi1_mk (v w : ℂ) : chPi1 (chMk v w) = v := by
  apply Complex.ext <;> simp [chPi1, chMk]

lemma chPi2_mk (v w : ℂ) : chPi2 (chMk v w) = w := by
  apply Complex.ext <;> simp [chPi2, chMk]

lemma chPi1_iota (z : ℂ) : chPi1 (chIota z) = z := chPi1_mk z 0

lemma chPi2_iota (z : ℂ) : chPi2 (chIota z) = 0 := chPi2_mk z 0

lemma chPi1_J0 (q : EuclideanSpace ℝ (Fin 4)) : chPi1 (chJ0 q) = -chPi2 q := by
  apply Complex.ext <;> simp [chPi1, chPi2, chJ0]

lemma chPi2_J0 (q : EuclideanSpace ℝ (Fin 4)) : chPi2 (chJ0 q) = chPi1 q := by
  apply Complex.ext <;> simp [chPi1, chPi2, chJ0]

lemma ch_eq_zero (q : EuclideanSpace ℝ (Fin 4)) (h1 : chPi1 q = 0) (h2 : chPi2 q = 0) :
    q = 0 := by
  have a0 : q 0 = 0 := by simpa [chPi1] using congrArg Complex.re h1
  have a1 : q 1 = 0 := by simpa [chPi1] using congrArg Complex.im h1
  have a2 : q 2 = 0 := by simpa [chPi2] using congrArg Complex.re h2
  have a3 : q 3 = 0 := by simpa [chPi2] using congrArg Complex.im h2
  ext i; fin_cases i <;> simp [a0, a1, a2, a3]

lemma ch_inner_J0 (a b : EuclideanSpace ℝ (Fin 4)) (ha : chPi2 a = 0) (hb : chPi2 b = 0) :
    inner ℝ (chJ0 a) b = 0 := by
  have a2 : a 2 = 0 := by simpa [chPi2] using congrArg Complex.re ha
  have a3 : a 3 = 0 := by simpa [chPi2] using congrArg Complex.im ha
  have b2 : b 2 = 0 := by simpa [chPi2] using congrArg Complex.re hb
  have b3 : b 3 = 0 := by simpa [chPi2] using congrArg Complex.im hb
  simp [PiLp.inner_apply, Fin.sum_univ_four, chJ0, a2, a3, b2, b3]

theorem exists_adaptedChart_of_isCompl_range_fderiv_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (W₀ : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J W₀) (e : ℂ → E) (he : ContDiff ℝ ∞ e)
    (K : Set ℂ) (hK : IsCompact K) (hKW : Set.MapsTo e K W₀) (hinj : Set.InjOn e K)
    (hdinj : ∀ z ∈ K, Function.Injective (fderiv ℝ e z))
    (htr : ∀ z ∈ K, IsCompl (LinearMap.range (fderiv ℝ e z : ℂ →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ e z : ℂ →ₗ[ℝ] E)).map (J (e z) : E →ₗ[ℝ] E))) :
    ∃ (O : Set (EuclideanSpace ℝ (Fin 4))) (W : Set E) (Φ : EuclideanSpace ℝ (Fin 4) → E)
      (Ψ : E → EuclideanSpace ℝ (Fin 4)) (L : Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
      (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)),
      IsOpen O ∧ IsOpen W ∧ ContDiffOn ℝ ∞ Φ O ∧ ContDiffOn ℝ ∞ Ψ W ∧
      Set.MapsTo Φ O (W ∩ W₀) ∧ Set.MapsTo Ψ W O ∧ (∀ y ∈ W, Φ (Ψ y) = y) ∧
      (∀ p ∈ O, Ψ (Φ p) = p) ∧ (∀ p ∈ O, Function.Bijective (fderiv ℝ Φ p)) ∧
      e '' K ⊆ W ∧ (∀ z ∈ K, Ψ (e z) ∈ L) ∧
      (∀ p ∈ O, p ∈ L → (fderiv ℝ Φ p).inverse.comp ((J (Φ p)).comp (fderiv ℝ Φ p)) = J₀) ∧
      ∀ a ∈ L, ∀ b ∈ L, inner ℝ (J₀ a) b = 0 := by
  obtain ⟨hW₀o, hJs, hJ2⟩ := hJ
  have hJJ : ∀ x ∈ W₀, ∀ y : E, J x (J x y) = -y := by
    intro x hx y
    have := congrArg (fun T : E →L[ℝ] E => T y) (hJ2 x hx)
    simpa using this
  set M : ℂ → ℂ →L[ℝ] E := fun a => (J (e a)).comp (fderiv ℝ e a) with hMdef
  set U₀ : Set ℂ := e ⁻¹' W₀ with hU₀
  have hU₀o : IsOpen U₀ := hW₀o.preimage he.continuous
  have hde : ContDiff ℝ ∞ (fderiv ℝ e) := (contDiff_infty_iff_fderiv.1 he).2
  have hM : ContDiffOn ℝ ∞ M U₀ :=
    (hJs.comp he.contDiffOn (fun a ha => ha)).clm_comp hde.contDiffOn
  set Φ : EuclideanSpace ℝ (Fin 4) → E := fun p => e (chPi1 p) + M (chPi1 p) (chPi2 p) with hΦdef
  have hΦs : ContDiffOn ℝ ∞ Φ (chPi1 ⁻¹' U₀) :=
    (he.comp chPi1.contDiff).contDiffOn.add
      ((hM.comp chPi1.contDiff.contDiffOn (fun p hp => hp)).clm_apply chPi2.contDiff.contDiffOn)
  have hΦι : ∀ a, Φ (chIota a) = e a := by
    intro a; simp [hΦdef, chPi1_iota, chPi2_iota]
  set U : Set (EuclideanSpace ℝ (Fin 4)) := chPi1 ⁻¹' U₀ ∩ Φ ⁻¹' W₀ with hUdef
  have hUo : IsOpen U :=
    hΦs.continuousOn.isOpen_inter_preimage (hU₀o.preimage chPi1.continuous) hW₀o
  -- the derivative along `L`
  set D : ℂ → EuclideanSpace ℝ (Fin 4) →L[ℝ] E :=
    fun a => (fderiv ℝ e a).comp chPi1 + (M a).comp chPi2 with hDdef
  have hD : ∀ p, chPi1 p ∈ U₀ → chPi2 p = 0 → fderiv ℝ Φ p = D (chPi1 p) := by
    intro p hp1 hp2
    have h1 : HasFDerivAt (fun p => e (chPi1 p)) ((fderiv ℝ e (chPi1 p)).comp chPi1) p :=
      ((he.differentiable (by simp)) (chPi1 p)).hasFDerivAt.comp p chPi1.hasFDerivAt
    have hMd : HasFDerivAt M (fderiv ℝ M (chPi1 p)) (chPi1 p) :=
      ((hM.contDiffAt (hU₀o.mem_nhds hp1)).differentiableAt (by simp)).hasFDerivAt
    have h2 := (hMd.comp p chPi1.hasFDerivAt).clm_apply chPi2.hasFDerivAt
    have h3 : HasFDerivAt Φ ((fderiv ℝ e (chPi1 p)).comp chPi1 +
        ((M (chPi1 p)).comp chPi2 + ((fderiv ℝ M (chPi1 p)).comp chPi1).flip (chPi2 p))) p :=
      h1.add h2
    rw [h3.fderiv]
    simp only [hDdef, Function.comp_apply, hp2, map_zero, add_zero]
  have hDbij : ∀ a ∈ K, Function.Bijective (D a) := by
    intro a ha
    have hea := hKW ha
    constructor
    · rw [injective_iff_map_eq_zero]
      intro q hq
      simp only [hDdef, hMdef, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
        at hq
      set x := fderiv ℝ e a (chPi1 q)
      set y := fderiv ℝ e a (chPi2 q)
      have hx : x = -(J (e a) y) := eq_neg_of_add_eq_zero_left hq
      have hx0 : x = 0 := by
        have hm1 : x ∈ LinearMap.range (fderiv ℝ e a : ℂ →ₗ[ℝ] E) := ⟨chPi1 q, rfl⟩
        have hm2 : x ∈ (LinearMap.range (fderiv ℝ e a : ℂ →ₗ[ℝ] E)).map
            (J (e a) : E →ₗ[ℝ] E) := by
          rw [hx]
          exact Submodule.neg_mem _ ⟨y, ⟨chPi2 q, rfl⟩, rfl⟩
        exact (Submodule.disjoint_def.1 (htr a ha).disjoint) x hm1 hm2
      have hy0 : y = 0 := by
        have hJy : J (e a) y = 0 := by rw [hx0] at hx; exact neg_eq_zero.1 hx.symm
        have := hJJ (e a) hea y
        rw [hJy, map_zero] at this
        exact neg_eq_zero.1 this.symm
      have h1 : chPi1 q = 0 := hdinj a ha (by rw [map_zero]; exact hx0)
      have h2 : chPi2 q = 0 := hdinj a ha (by rw [map_zero]; exact hy0)
      exact ch_eq_zero q h1 h2
    · intro z
      have hz : z ∈ LinearMap.range (fderiv ℝ e a : ℂ →ₗ[ℝ] E) ⊔
          (LinearMap.range (fderiv ℝ e a : ℂ →ₗ[ℝ] E)).map (J (e a) : E →ₗ[ℝ] E) := by
        rw [(htr a ha).sup_eq_top]; trivial
      obtain ⟨r, ⟨v, rfl⟩, s, ⟨t, ⟨w, rfl⟩, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hz
      refine ⟨chMk v w, ?_⟩
      simp [hDdef, hMdef, chPi1_mk, chPi2_mk]
  -- apply the compact inverse lemma
  have hKU : chIota '' K ⊆ U := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨?_, ?_⟩
    · show e (chPi1 (chIota a)) ∈ W₀
      rw [chPi1_iota]; exact hKW ha
    · show Φ (chIota a) ∈ W₀
      rw [hΦι]; exact hKW ha
  have hinj' : Set.InjOn Φ (chIota '' K) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [hΦι, hΦι] at h
    rw [hinj ha hb h]
  have hbij' : ∀ p ∈ chIota '' K, Function.Bijective (fderiv ℝ Φ p) := by
    rintro _ ⟨a, ha, rfl⟩
    rw [hD _ (by rw [chPi1_iota]; exact hKW ha) (chPi2_iota a), chPi1_iota]
    exact hDbij a ha
  obtain ⟨O, W, Ψ, hOo, hKO, hOU, hWo, hΦOW, hΨWO, hΨΦ, hΦΨ, hΨs, hbijO⟩ :=
    exists_contDiffOn_inverse_of_injOn_of_bijective_fderiv Φ U hUo
      (hΦs.mono Set.inter_subset_left) (chIota '' K) (hK.image chIota.continuous) hKU hinj'
      hbij'
  refine ⟨O, W, Φ, Ψ, LinearMap.ker (chPi2 : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℂ), chJ0, hOo, hWo,
    (hΦs.mono Set.inter_subset_left).mono hOU, hΨs, fun p hp => ⟨hΦOW hp, (hOU hp).2⟩, hΨWO,
    hΦΨ, hΨΦ, hbijO, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    rw [← hΦι a]
    exact hΦOW (hKO ⟨a, ha, rfl⟩)
  · intro z hz
    rw [← hΦι z, hΨΦ _ (hKO ⟨z, hz, rfl⟩)]
    exact chPi2_iota z
  · intro p hp hpL
    have hp2 : chPi2 p = 0 := hpL
    have hp1 : chPi1 p ∈ U₀ := (hOU hp).1
    have hΦp : Φ p = e (chPi1 p) := by simp [hΦdef, hp2]
    have hW : e (chPi1 p) ∈ W₀ := hΦp ▸ (hOU hp).2
    have hbij := hbijO p hp
    rw [hD p hp1 hp2] at hbij ⊢
    set Leq := (LinearEquiv.ofBijective (D (chPi1 p) : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E)
      hbij).toContinuousLinearEquiv with hLeq
    have hLD : (Leq : EuclideanSpace ℝ (Fin 4) →L[ℝ] E) = D (chPi1 p) := by
      ext y; rfl
    have hcomm : (J (Φ p)).comp (D (chPi1 p)) = (D (chPi1 p)).comp chJ0 := by
      ext q
      rw [hΦp]
      simp only [hDdef, hMdef, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
        map_add, chPi1_J0, chPi2_J0, map_neg, hJJ _ hW]
      abel
    rw [hcomm, ← hLD, ContinuousLinearMap.inverse_equiv]
    ext q
    simp
  · intro a ha b hb
    exact ch_inner_J0 a b ha hb

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (W₀ : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J W₀) (e : ℂ → E) (he : ContDiff ℝ ∞ e)
    (K : Set ℂ) (hK : IsCompact K) (hKW : Set.MapsTo e K W₀) (hinj : Set.InjOn e K)
    (hdinj : ∀ z ∈ K, Function.Injective (fderiv ℝ e z))
    (htr : ∀ z ∈ K, IsCompl (LinearMap.range (fderiv ℝ e z : ℂ →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ e z : ℂ →ₗ[ℝ] E)).map (J (e z) : E →ₗ[ℝ] E))) :
    ∃ (O : Set (EuclideanSpace ℝ (Fin 4))) (W : Set E) (Φ : EuclideanSpace ℝ (Fin 4) → E)
      (Ψ : E → EuclideanSpace ℝ (Fin 4)) (L : Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
      (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)),
      IsOpen O ∧ IsOpen W ∧ ContDiffOn ℝ ∞ Φ O ∧ ContDiffOn ℝ ∞ Ψ W ∧
      Set.MapsTo Φ O (W ∩ W₀) ∧ Set.MapsTo Ψ W O ∧ (∀ y ∈ W, Φ (Ψ y) = y) ∧
      (∀ p ∈ O, Ψ (Φ p) = p) ∧ (∀ p ∈ O, Function.Bijective (fderiv ℝ Φ p)) ∧
      e '' K ⊆ W ∧ (∀ z ∈ K, Ψ (e z) ∈ L) ∧
      (∀ p ∈ O, p ∈ L → (fderiv ℝ Φ p).inverse.comp ((J (Φ p)).comp (fderiv ℝ Φ p)) = J₀) ∧
      ∀ a ∈ L, ∀ b ∈ L, inner ℝ (J₀ a) b = 0 :=
  exists_adaptedChart_of_isCompl_range_fderiv_aux J W₀ hJ e he K hK hKW hinj hdinj htr
