-- Prove2me | Definitions.hex_85.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JUMeasurableEmbedding
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JUMeasurableEmbedding
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:48:27.387507+00:00
-- url     : https://prove2.me/theorems/8505709e-9526-56a5-a767-6f11646030c2
-- title:
--   JUMeasurable Embedding
-- statement:
--   Definitions and structural lemmas for JUMeasurable Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JUMeasurableEmbedding.lean

import Mathlib
import Definitions.hex_c2.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFrameWZeroExists
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ComplexConjugate
namespace Formalism.L2.SG.RealObj.InfCut.ProductExactness
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
section MeasUJ
variable {n : ℕ} (ε : Fin n → Bool)
def jU (g : Formalism.REAL.UJ ε) : Fin n → Fin n → ℂ := ((g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)
end MeasUJ
end Formalism.L2.SG.RealObj.InfCut.ProductExactness


