-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Tf.trace_Vg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:38:07.948953+00:00
-- url     : https://prove2.me/submissions/663572e9-b623-49e4-8466-d0015bf47fdf

import Mathlib
import Definitions.hex_e6.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceNil
import Theorems.hex_fb.hex_6d.Thm_UpperTheory_V_Z_Sym_Tf_trace_nil
import Theorems.hex_fd.hex_3f.Thm_UpperTheory_V_Z_Sym_Tf_Vg_maps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Tf
variable {Λ M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
namespace UpperTheory.V.Z.Sym.Tf
theorem _root_.solution {u : Λ → End ℂ M} (hc : ∀ a b, Commute (u a) (u b)) (χ : Λ → ℂ) (Θ : End ℂ M) (σ : Λ → Λ)
    (hΘ : Set.MapsTo Θ (Vg u χ) (Vg u χ)) (h : ∀ a, ∀ v ∈ Vg u χ, Θ (u a v) = u (σ a) (Θ v)) (hχ : ∀ a, χ (σ a) = χ a) (a : Λ)
    (h' : Set.MapsTo (u a * Θ) (Vg u χ) (Vg u χ)) :
    LinearMap.trace ℂ (Vg u χ) ((u a * Θ).restrict h') = LinearMap.trace ℂ (Vg u χ) (Θ.restrict hΘ) * χ a := by
  have key : ∀ (f : End ℂ M) (hf : Set.MapsTo f (Vg u χ) (Vg u χ)) (x : Vg u χ),
      ((f.restrict hf x : Vg u χ) : M) = f x := fun _ _ _ => rfl
  have hNm : ∀ b, Set.MapsTo (u b - algebraMap ℂ (End ℂ M) (χ b)) (Vg u χ) (Vg u χ) := by
    intro b v hv
    have h1 := Vg_maps hc b χ hv
    simp only [SetLike.mem_coe] at h1 hv ⊢
    simp only [LinearMap.sub_apply, Module.algebraMap_end_apply]
    exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ hv)
  let N : Λ → End ℂ (Vg u χ) := fun b => (u b - algebraMap ℂ (End ℂ M) (χ b)).restrict (hNm b)
  let T : End ℂ (Vg u χ) := Θ.restrict hΘ
  have hNc : ∀ b c, Commute (N b) (N c) := by
    intro b c
    show N b * N c = N c * N b
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    have e := LinearMap.congr_fun (hc b c).eq (w : M)
    simp only [Module.End.mul_apply] at e
    simp only [N, Module.End.mul_apply, key, LinearMap.sub_apply,
      Module.algebraMap_end_apply, map_sub, map_smul, e]
    module
  have hNn : ∀ b, IsNilpotent (N b) := by
    intro b
    exact Module.End.isNilpotent_restrict_of_le (q := (u b).maxGenEigenspace (χ b)) (iInf_le _ b)
      ((u b).isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (χ b))
  have hTN : ∀ b, T * N b = N (σ b) * T := by
    intro b
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    have e := h b w w.2
    simp only [T, N, Module.End.mul_apply, key, LinearMap.sub_apply,
      Module.algebraMap_end_apply, map_sub, map_smul, e]
    rw [hχ]
  have hsplit : (u a * Θ).restrict h' = N a * T + χ a • T := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    simp only [N, T, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Submodule.coe_add, Submodule.coe_smul, key, LinearMap.sub_apply,
      Module.algebraMap_end_apply]
    abel
  rw [hsplit, map_add, map_smul, trace_nil N T σ hNc hNn hTN a, zero_add, smul_eq_mul, mul_comm]
end UpperTheory.V.Z.Sym.Tf
