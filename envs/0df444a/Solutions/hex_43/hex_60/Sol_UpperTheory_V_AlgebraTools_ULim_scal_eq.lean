-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.ULim.scal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:30:37.728187+00:00
-- url     : https://prove2.me/submissions/24a88758-e467-4d4c-85e7-3ad39f83f1ac

import Mathlib
import Definitions.hex_f3.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UltraDefs
import Definitions.hex_db.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ULimScal
import Theorems.hex_04.hex_89.Thm_GlobalTheory_powGr_map_mk
import Theorems.hex_15.hex_65.Thm_UpperTheory_V_AlgebraTools_ULim_map_mk
import Theorems.hex_0f.hex_13.Thm_UpperTheory_V_AlgebraTools_ULim_mk_eq_zero
import Theorems.hex_79.hex_a9.Thm_UpperTheory_V_AlgebraTools_ULim_mk_surjective
import Theorems.hex_e6.hex_e9.Thm_UpperTheory_V_AlgebraTools_UProd_mk_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter UpperTheory.V.AlgebraTools
open scoped TensorProduct
namespace UpperTheory.V.AlgebraTools.ULim
theorem _root_.solution :
    ∀ (R ι : Type) [CommRing R] (F : Filter ι) (I : ℕ → Ideal R) (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
      (∀ (r : ι → R) (s : R), (∀ j, ∀ᶠ N in F, ∀ x : M N, (r N - s) • x ∈ (I j • ⊤ : Submodule R (M N))) →
        ∀ x : ULim F I M, ULim.scal F I M r x = s • x) ∧
      (∀ s : R, (∀ j, ∀ᶠ N in F, ∀ x : M N, s • x ∈ (I j • ⊤ : Submodule R (M N))) → ∀ x : ULim F I M, s • x = 0) ∧
      (∀ (M' : ι → Type) [∀ i, AddCommGroup (M' i)] [∀ i, Module R (M' i)] (f : ∀ i, M i →ₗ[R] M' i) (g : ∀ i, M' i →ₗ[R] M i) (r : ι → R), (∀ i x, g i (f i x) = r i • x) →
        ∀ x : ULim F I M, ULim.map F (fun _ => le_rfl) g (ULim.map F (I' := I) (fun _ => le_rfl) f x) = ULim.scal F I M r x) := by
  intro R ι _ F I M _ _
  have hs : ∀ (r : ι → R) (p : ∀ i, M i), ULim.scal F I M r (ULim.mk F I M p) = ULim.mk F I M (fun i => r i • p i) := by
    intro r p
    simp only [ULim.scal, ULim.map_mk, LinearMap.smul_apply, LinearMap.id_apply]
  have hc : ∀ (s : R) (p : ∀ i, M i), s • ULim.mk F I M p = ULim.mk F I M (fun i => s • p i) := by
    intro s p
    rw [← map_smul]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro r s h x
    obtain ⟨p, rfl⟩ := ULim.mk_surjective F I M x
    rw [← sub_eq_zero, hs, hc, ← map_sub, ULim.mk_eq_zero]
    intro j
    filter_upwards [h j] with N hN
    simpa [sub_smul] using hN (p N)
  · intro s h x
    obtain ⟨p, rfl⟩ := ULim.mk_surjective F I M x
    rw [hc, ULim.mk_eq_zero]
    intro j
    filter_upwards [h j] with N hN
    exact hN (p N)
  · intro M' _ _ f g r hfg x
    obtain ⟨p, rfl⟩ := ULim.mk_surjective F I M x
    rw [ULim.map_mk, ULim.map_mk, hs]
    simp only [hfg]
end UpperTheory.V.AlgebraTools.ULim
