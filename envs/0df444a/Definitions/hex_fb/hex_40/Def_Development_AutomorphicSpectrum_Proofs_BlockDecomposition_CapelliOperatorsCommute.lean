-- Prove2me | Definitions.hex_fb.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliOperatorsCommute
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliOperatorsCommute
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:23:44.59852+00:00
-- url     : https://prove2.me/theorems/fb401fde-4f2c-52b1-ba56-1eeeb4d9dad0
-- title:
--   Capelli Operators Commute
-- statement:
--   Definitions and structural lemmas for Capelli Operators Commute, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliOperatorsCommute.lean

import Mathlib
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetBlockLeviCongrModUpperBlockIdeal
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
noncomputable section
namespace GlobalTheory.CompanionTheory.CTFin.CapComm
open Formalism.REAL
end GlobalTheory.CompanionTheory.CTFin.CapComm
end


