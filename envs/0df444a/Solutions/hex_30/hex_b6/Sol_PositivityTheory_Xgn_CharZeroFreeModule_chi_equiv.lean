-- Prove2me | solution 1 for PositivityTheory.Xgn.CharZeroFreeModule.chi_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:33:03.057401+00:00
-- url     : https://prove2.me/submissions/bb98a6d5-4b0e-4016-8690-afd478d338ef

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
namespace PositivityTheory.Xgn.CharZeroFreeModule
theorem _root_.solution (e : M ≃ₗ[k[X]] N) : chi k M = chi k N := by
  unfold chi
  rw [← LinearEquiv.charpoly_conj (e.restrictScalars k)]
  congr 1
  ext n
  simp [LinearEquiv.conj_apply]
end PositivityTheory.Xgn.CharZeroFreeModule
