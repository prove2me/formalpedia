-- Prove2me | Definitions.hex_c8.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PVarIntGraph
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PVarIntGraph
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T09:42:26.261195+00:00
-- url     : https://prove2.me/theorems/c81ed45c-b31d-5c7a-8bb5-03a82ab7f99d
-- title:
--   PVar Int Graph
-- statement:
--   Definitions and structural lemmas for PVar Int Graph, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PVarIntGraph.lean

import Mathlib
import Definitions.hex_ed.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StVarIntGraphInt
import Definitions.hex_8f.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarIntAdd
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial MeasureTheory Matrix Filter Topology
open GroundTheory.Heights₂.Heights (varInt SmoothNear chartInt chartDens chartAbsDens sheetSum IsSheetAt)
open GroundTheory.Heights₂.Heights.ComplexSets (zeroSet fibre IsFiniteProjection projHom pullback linPoly)
namespace VarIntGraph
variable {n e : ℕ}
def graphProj (A : Matrix (Fin e) (Fin n) ℂ) : Matrix (Fin e) (Fin (n + 1)) ℂ :=
  Matrix.of fun i => Fin.snoc (α := fun _ => ℂ) (A i) 0
end VarIntGraph
end GroundTheory.Heights₂.Heights.Targets


