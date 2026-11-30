-- Prove2me | Definitions.hex_30.hex_34.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharZeroFreeModule
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharZeroFreeModule
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:08:45.58486+00:00
-- url     : https://prove2.me/theorems/3034fa35-ca91-598f-900d-fe0fc96478b7
-- title:
--   Char Zero Free Module
-- statement:
--   Definitions and structural lemmas for Char Zero Free Module, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CharZeroFreeModule.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
namespace PositivityTheory.Xgn.CharZeroFreeModule
open Polynomial
section chi
variable (k : Type) [Field k]
noncomputable def chi (M : Type) [AddCommGroup M] [Module k M] [Module k[X] M]
    [IsScalarTower k k[X] M] [FiniteDimensional k M] : k[X] :=
  (Algebra.lsmul k k M (X : k[X])).charpoly
variable {k}
variable {M N : Type} [AddCommGroup M] [Module k M] [Module k[X] M]
    [IsScalarTower k k[X] M] [FiniteDimensional k M]
    [AddCommGroup N] [Module k N] [Module k[X] N]
    [IsScalarTower k k[X] N] [FiniteDimensional k N]
instance subFin (T : Submodule k[X] M) : FiniteDimensional k T :=
  Module.Finite.of_injective (T.subtype.restrictScalars k) T.injective_subtype
end chi
end PositivityTheory.Xgn.CharZeroFreeModule


