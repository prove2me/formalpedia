-- Prove2me | Definitions.hex_83.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeB
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeB
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T18:27:58.010881+00:00
-- url     : https://prove2.me/theorems/834e8c81-f9d7-58fe-adde-2d5efc772aac
-- title:
--   Low Type B
-- statement:
--   Definitions and structural lemmas for Low Type B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LowTypeB.lean

import Definitions.hex_bd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeA
import Definitions.hex_dd.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PTensorGK
import Definitions.hex_7c.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PTensorGl
import Definitions.hex_74.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PLieInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PositivityTheory.RgBcC.RealD PositivityTheory.Rg.Cz Formalism.REAL
namespace UpperTheory.V.Z.GSp4Splitting.Low
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
section Alt
variable {Q ι : Type} [Fintype Q] [DecidableEq Q] [DecidableEq ι] {N : ℕ}
end Alt
end UpperTheory.V.Z.GSp4Splitting.Low


