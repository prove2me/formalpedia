-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordKill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:33:10.88298+00:00
-- url     : https://prove2.me/submissions/f49dc7ac-be14-4dfb-ba1b-d06e7e74799d

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
import Theorems.hex_28.hex_3b.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordExists
import Theorems.hex_60.hex_69.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordSurj
import Theorems.hex_60.hex_99.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_towerProj_towerMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.towerProj_towerMap



set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
theorem _root_.solution :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N] {I : Ideal R}, OrdAdm M I → OrdAdm N I → ∀ {U : Module.End R M} {V : Module.End R N} (f : M →ₗ[R] N) (hf : ∀ x, f (U x) = V (f x)), Function.Surjective f → ∀ r : ℕ, (∀ x, f x = 0 → (U ^ r) x = 0) → Function.Bijective (ordMap (A' := R) f hf) := by
  intro R _ M _ _ N _ _ I hM hN U V f hf hs r hr
  refine ⟨?_, (UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordSurj hM hN f hf hs).1⟩
  obtain ⟨-, -, -, hb⟩ := UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordExists hM U
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h1 := hr x (congrArg Subtype.val hx)
  refine Subtype.ext ((hb.iterate r).injOn x.2 (zero_mem _) ?_)
  rw [← Module.End.coe_pow, h1]
  simp
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
