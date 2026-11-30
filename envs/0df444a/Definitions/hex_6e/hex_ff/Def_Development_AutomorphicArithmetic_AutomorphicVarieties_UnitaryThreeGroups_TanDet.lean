-- Prove2me | Definitions.hex_6e.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_TanDet
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_TanDet
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:19:05.612335+00:00
-- url     : https://prove2.me/theorems/6eff981f-e7ed-506e-a5ff-10c3adb5f297
-- title:
--   Tan Det
-- statement:
--   Definitions and structural lemmas for Tan Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/TanDet.lean

import Definitions.hex_95.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_Rigid0
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_42.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_nakayama
import Definitions.hex_b1.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_dvrFinite
import Theorems.hex_6a.hex_40.Thm_P2M_UpperTheory_V_abelian__nakayama_9eaafcd1b9e3
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.HV
section Alg
variable {O R κ Γ : Type} [CommRing O] [CommRing R] [Algebra O R] [CommRing κ] [Algebra O κ] [Group Γ]
def sndL (F : R →ₐ[O] DualNumber κ) : R →ₗ[O] κ :=
  ((TrivSqZeroExt.sndHom κ κ).restrictScalars O).comp F.toLinearMap
def lder {m : ℕ} (F : R →ₐ[O] DualNumber κ) (a : GL (Fin m) R) : Matrix (Fin m) (Fin m) κ :=
  (a : Matrix (Fin m) (Fin m) R).map (sndL F) * ((a⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R).map (dualFst F)
end Alg
section Fin
variable {l : ℕ} [Fact l.Prime] {c : Coef l} {R : Type} [CommRing R] [Algebra c.O R] [IsCO c.O R]
end Fin
section Main
variable {l : ℕ} [Fact l.Prime] {c : Coef l} {R : Type} [CommRing R] [Algebra c.O R]
end Main


