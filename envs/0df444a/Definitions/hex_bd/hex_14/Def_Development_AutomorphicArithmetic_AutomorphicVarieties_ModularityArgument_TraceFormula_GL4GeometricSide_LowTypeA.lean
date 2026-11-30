-- Prove2me | Definitions.hex_bd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeA
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeA
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:26:06.153376+00:00
-- url     : https://prove2.me/theorems/bd149d4f-4c66-4202-ae34-d6f45e33257e
-- title:
--   Low Type A
-- statement:
--   Definitions and structural lemmas for Low Type A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LowTypeA.lean

import Definitions.hex_f7.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ConeWeightsNotSecondType
import Definitions.hex_f3.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_LiftCommEAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PositivityTheory.RgBcC.RealD PositivityTheory.Rg.Cz
namespace UpperTheory.V.Z.GSp4Splitting.Low
variable {n : ℕ}
def ev (a : Fin n) : Fin n → ℝ := fun x => if x = a then 1 else 0
abbrev Cone (Q : Fin n → ℝ) : Prop := inCone (fun a : Fin n => (a : ℕ)) Q
end UpperTheory.V.Z.GSp4Splitting.Low


