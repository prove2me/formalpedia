-- Prove2me | Definitions.hex_a1.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoupledStepLocalDatumInvariantCosetMove
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoupledStepLocalDatumInvariantCosetMove
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T14:25:27.518628+00:00
-- url     : https://prove2.me/theorems/a14f813b-a59a-5b6d-8b29-06f550fce5b8
-- title:
--   Coupled Step Local Datum Invariant Coset Move
-- statement:
--   Definitions and structural lemmas for Coupled Step Local Datum Invariant Coset Move, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CoupledStepLocalDatumInvariantCosetMove.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV Formalism.UG
noncomputable section
namespace GlobalTheory.PsiCosetInv
open GlobalTheory.TopInv
variable {E K : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {n : ℕ}
end GlobalTheory.PsiCosetInv
namespace GlobalTheory.PsiCosetInv
open GlobalTheory.TopInv
end GlobalTheory.PsiCosetInv


