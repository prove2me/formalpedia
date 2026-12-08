-- Prove2me | Definitions.hex_4d.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CofiniteOfCapelliMonic
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CofiniteOfCapelliMonic
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T17:18:14.672288+00:00
-- url     : https://prove2.me/theorems/4d11668b-5b5e-566b-ac92-2189721c1af6
-- title:
--   Cofinite Of Capelli Monic
-- statement:
--   Definitions and structural lemmas for Cofinite Of Capelli Monic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CofiniteOfCapelliMonic.lean

import Mathlib
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_a9.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AutomorphicFormsFiniteGLOfGenFin
import Definitions.hex_0d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCentreAnnihilatorCompatibleMaps
import Definitions.hex_6a.hex_15.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_QdetSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin Polynomial
namespace GlobalTheory.CompanionTheory.CTFin.MonicCofin
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
end GlobalTheory.CompanionTheory.CTFin.MonicCofin
end


