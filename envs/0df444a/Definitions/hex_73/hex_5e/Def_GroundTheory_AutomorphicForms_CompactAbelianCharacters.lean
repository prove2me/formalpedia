-- Prove2me | Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
-- name    : GroundTheory_AutomorphicForms_CompactAbelianCharacters
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T07:09:30.156845+00:00
-- url     : https://prove2.me/theorems/735e6983-2ebe-4cea-98bb-bf3e50827d34
-- title:
--   Compact Abelian Characters
-- statement:
--   Definitions and structural lemmas for Compact Abelian Characters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactAbelianCharacters.lean

import Theorems.hex_43.hex_e9.Thm_P2M_UpperTheory_Reformulated_B_CharactersSeparatePoints_exists_char_ne_one__5b0e28c1c7f3
import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_e9.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCharNeOne
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MeasureTheory Filter Topology Module End
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace GroundTheory.Automorphic.CompactAbelianFourier
noncomputable section
set_option linter.unusedSectionVars false
variable {C : Type*} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
  [T2Space C]
section Metrizable
variable [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
  (μ : Measure C) [μ.IsHaarMeasure]
def transl (h : C) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x => h * x) (measurePreserving_mul_left μ h)).toContinuousLinearMap
variable (ψ : C(C, ℝ))
def kerFun (p : C × C) : ℂ := (ψ (p.1 / p.2) : ℂ)
theorem continuous_kerFun : Continuous (kerFun ψ) :=
  Complex.continuous_ofReal.comp (ψ.continuous.comp (continuous_fst.div' continuous_snd))
theorem norm_kerFun_le (p : C × C) : ‖kerFun ψ p‖ ≤ ‖ψ‖ := by
  simpa [kerFun] using ψ.norm_coe_le_norm (p.1 / p.2)
theorem memLp_kerFun : MemLp (kerFun ψ) 2 (μ.prod μ) :=
  MemLp.of_bound (continuous_kerFun ψ).aestronglyMeasurable ‖ψ‖
    (Eventually.of_forall (norm_kerFun_le ψ))
def convOp : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  L2Kernel.kernelOp ((memLp_kerFun μ ψ).toLp (kerFun ψ))
def rowCM : C(C, C(C, ℂ)) := ContinuousMap.curry ⟨kerFun ψ, continuous_kerFun ψ⟩
def row (x : C) : Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ (rowCM ψ x)
theorem continuous_row : Continuous (row μ ψ) :=
  (ContinuousMap.toLp 2 μ ℂ).continuous.comp (rowCM ψ).continuous
def convFun (f : Lp ℂ 2 μ) : C(C, ℂ) :=
  ⟨fun x => ⟪row μ ψ x, f⟫_ℂ, (continuous_row μ ψ).inner continuous_const⟩
def diffForm (g : C) : Lp ℂ 2 μ →L[ℂ] ℂ := innerSL ℂ (row μ ψ 1 - row μ ψ g)
def symTransl : Bool × C → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
  | (true, h) => transl μ h + transl μ h⁻¹
  | (false, h) => Complex.I • (transl μ h - transl μ h⁻¹)
end Metrizable
theorem exists_char_ne_one {g : C} (hg : g ≠ 1) : ∃ χ : C →ₜ* Circle, χ g ≠ 1 :=
  _root_.P2M_UpperTheory_Reformulated_B_CharactersSeparatePoints_exists_char_ne_one__5b0e28c1c7f3 hg
theorem exists_char_ne {x y : C} (hxy : x ≠ y) : ∃ χ : C →ₜ* Circle, χ x ≠ χ y := by
  obtain ⟨χ, hχ⟩ := exists_char_ne_one (g := x * y⁻¹) (fun h => hxy (mul_inv_eq_one.1 h))
  refine ⟨χ, fun h => hχ ?_⟩
  rw [map_mul, map_inv, h, mul_inv_cancel]
def charCM (χ : C →ₜ* Circle) : C(C, ℂ) := ⟨fun x => (χ x : ℂ), continuous_subtype_val.comp χ.continuous⟩
theorem charCM_apply (χ : C →ₜ* Circle) (x : C) : charCM χ x = (χ x : ℂ) := rfl
theorem charCM_mul (χ χ' : C →ₜ* Circle) : charCM (χ * χ') = charCM χ * charCM χ' := by
  ext x
  simp [charCM_apply]
theorem charCM_one : charCM (1 : C →ₜ* Circle) = 1 := by
  ext x
  simp [charCM_apply]
theorem star_charCM (χ : C →ₜ* Circle) : star (charCM χ) = charCM χ⁻¹ := by
  ext x
  change conj ((χ x : Circle) : ℂ) = (((χ x)⁻¹ : Circle) : ℂ)
  rw [Circle.coe_inv_eq_conj]
def charAlgebra : StarSubalgebra ℂ C(C, ℂ) :=
  { (Submodule.span ℂ (Set.range (charCM (C := C)))).toSubalgebra
      (Submodule.subset_span ⟨1, charCM_one⟩)
      (fun a b ha hb => by
        induction ha using Submodule.span_induction with
        | mem x hx =>
          induction hb using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨χ, rfl⟩ := hx
            obtain ⟨χ', rfl⟩ := hy
            exact Submodule.subset_span ⟨χ * χ', charCM_mul χ χ'⟩
          | zero => rw [mul_zero]; exact Submodule.zero_mem _
          | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
          | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
        | zero => rw [zero_mul]; exact Submodule.zero_mem _
        | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
        | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx) with
    star_mem' := fun {a} ha => by
      change a ∈ Submodule.span ℂ (Set.range (charCM (C := C))) at ha
      change star a ∈ Submodule.span ℂ (Set.range (charCM (C := C)))
      induction ha using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨χ, rfl⟩ := hx
        exact Submodule.subset_span ⟨χ⁻¹, (star_charCM χ).symm⟩
      | zero => rw [star_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx }
theorem charAlgebra_separatesPoints : (charAlgebra (C := C)).SeparatesPoints := by
  intro x y hxy
  obtain ⟨χ, hχ⟩ := exists_char_ne hxy
  exact ⟨charCM χ, ⟨charCM χ, Submodule.subset_span ⟨χ, rfl⟩, rfl⟩, fun h => hχ (Circle.coe_injective h)⟩
theorem span_charCM_dense :
    (Submodule.span ℂ (Set.range (charCM (C := C)))).topologicalClosure = ⊤ := by
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
    (charAlgebra_separatesPoints (C := C))
  rw [eq_top_iff]
  intro f _
  have hf : f ∈ (charAlgebra (C := C)).topologicalClosure := by rw [h]; trivial
  exact hf
theorem conj_mul_self_circle (z : Circle) : conj (z : ℂ) * z = 1 := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
section L2
variable [MeasurableSpace C] [BorelSpace C] (μ : Measure C) [μ.IsHaarMeasure]
def charL2 (χ : C →ₜ* Circle) : Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ (charCM χ)
theorem coeFn_charL2 (χ : C →ₜ* Circle) : charL2 μ χ =ᵐ[μ] fun x => (χ x : ℂ) :=
  ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := μ) (𝕜 := ℂ) (charCM χ)
theorem inner_charL2 (χ χ' : C →ₜ* Circle) :
    ⟪charL2 μ χ, charL2 μ χ'⟫_ℂ = ∫ x, conj (χ x : ℂ) * χ' x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_charL2 μ χ, coeFn_charL2 μ χ'] with x h1 h2
  rw [RCLike.inner_apply', h1, h2]
theorem integral_conj_mul_eq_zero {χ χ' : C →ₜ* Circle} (h : χ ≠ χ') :
    ∫ x, conj (χ x : ℂ) * χ' x ∂μ = 0 := by
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 h
  set c : ℂ := conj (χ a : ℂ) * χ' a
  have key : ∫ x, conj (χ x : ℂ) * χ' x ∂μ = c * ∫ x, conj (χ x : ℂ) * χ' x ∂μ := by
    calc ∫ x, conj (χ x : ℂ) * χ' x ∂μ = ∫ x, conj (χ (a * x) : ℂ) * χ' (a * x) ∂μ :=
          (integral_mul_left_eq_self (fun x => conj (χ x : ℂ) * χ' x) a).symm
      _ = ∫ x, c * (conj (χ x : ℂ) * χ' x) ∂μ := by
          congr 1
          funext x
          simp only [c, map_mul, Circle.coe_mul]
          ring
      _ = c * ∫ x, conj (χ x : ℂ) * χ' x ∂μ := integral_const_mul _ _
  have hc : c ≠ 1 := by
    intro h1
    apply ha
    refine Circle.coe_injective ?_
    calc (χ a : ℂ) = (χ a : ℂ) * c := by rw [h1, mul_one]
      _ = χ' a := by
        simp only [c]
        rw [← mul_assoc, mul_comm (χ a : ℂ), conj_mul_self_circle, one_mul]
  have h0 : (1 - c) * ∫ x, conj (χ x : ℂ) * χ' x ∂μ = 0 := by
    rw [sub_mul, one_mul, ← key, sub_self]
  exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 (Ne.symm hc))
variable [IsProbabilityMeasure μ]
theorem orthonormal_charL2 : Orthonormal ℂ (charL2 (C := C) μ) := by
  classical
  rw [orthonormal_iff_ite]
  intro χ χ'
  rw [inner_charL2]
  split_ifs with h
  · subst h
    simp [conj_mul_self_circle]
  · exact integral_conj_mul_eq_zero μ h
theorem span_charL2_dense :
    ⊤ ≤ (Submodule.span ℂ (Set.range (charL2 (C := C) μ))).topologicalClosure := by
  intro f _
  have hd := ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) ENNReal.ofNat_ne_top
  have hmaps : Set.MapsTo (ContinuousMap.toLp 2 μ ℂ : C(C, ℂ) →L[ℂ] Lp ℂ 2 μ)
      (Submodule.span ℂ (Set.range (charCM (C := C))))
      (Submodule.span ℂ (Set.range (charL2 (C := C) μ))) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨χ, rfl⟩ := hy
      exact Submodule.subset_span ⟨χ, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy
  have h1 : Set.range (ContinuousMap.toLp 2 μ ℂ : C(C, ℂ) →L[ℂ] Lp ℂ 2 μ) ⊆
      ((Submodule.span ℂ (Set.range (charL2 (C := C) μ))).topologicalClosure : Set (Lp ℂ 2 μ)) := by
    rintro _ ⟨g, rfl⟩
    have hg : g ∈ closure (Submodule.span ℂ (Set.range (charCM (C := C))) : Set C(C, ℂ)) := by
      rw [← Submodule.topologicalClosure_coe, span_charCM_dense]
      trivial
    rw [Submodule.topologicalClosure_coe]
    exact map_mem_closure (ContinuousMap.toLp 2 μ ℂ).continuous hg hmaps
  exact closure_minimal h1 (Submodule.isClosed_topologicalClosure _) (hd f)
def charBasis : HilbertBasis (C →ₜ* Circle) ℂ (Lp ℂ 2 μ) :=
  HilbertBasis.mk (orthonormal_charL2 μ) (span_charL2_dense μ)
end L2
end
end GroundTheory.Automorphic.CompactAbelianFourier


