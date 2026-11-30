-- Prove2me | solution 1 for PositivityTheory.Xgn.CharZeroFreeModule.exists_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:25:08.976902+00:00
-- url     : https://prove2.me/submissions/1ffa787a-9c0e-4f21-8ee3-2cae8471eb2e

import Mathlib
import Definitions.hex_30.hex_34.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharZeroFreeModule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.CharZeroFreeModule
open Polynomial
variable (k : Type) [Field k]
variable {k}
variable {M N : Type} [AddCommGroup M] [Module k M] [Module k[X] M]
    [IsScalarTower k k[X] M] [FiniteDimensional k M]
    [AddCommGroup N] [Module k N] [Module k[X] N]
    [IsScalarTower k k[X] N] [FiniteDimensional k N]
omit [Module k M] [IsScalarTower k k[X] M] [FiniteDimensional k M]
namespace PositivityTheory.Xgn.CharZeroFreeModule
theorem _root_.solution [IsSemisimpleModule k[X] M] (T : Submodule k[X] M) :
    ∃ T' : Submodule k[X] M, Nonempty (M ≃ₗ[k[X]] T × T') := by
  obtain ⟨T', h⟩ := exists_isCompl T
  exact ⟨T', ⟨(Submodule.prodEquivOfIsCompl _ _ h).symm⟩⟩
end PositivityTheory.Xgn.CharZeroFreeModule
