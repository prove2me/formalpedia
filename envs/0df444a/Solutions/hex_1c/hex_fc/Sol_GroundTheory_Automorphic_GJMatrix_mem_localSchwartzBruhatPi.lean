-- Prove2me | solution 1 for GroundTheory.Automorphic.GJMatrix.mem_localSchwartzBruhatPi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:36:23.894633+00:00
-- url     : https://prove2.me/submissions/165483f9-e2e1-4a5a-bf8c-d08475ceb2e4

import Mathlib
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_bd.hex_4c.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixCoord
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.LocalField GroundTheory.Automorphic.GodementJacquet MeasureTheory Measure Filter Topology Matrix
noncomputable section
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable (F) {ι : Type*} [Fintype ι]
omit [Field F] [ValuativeRel F] [IsNonarchimedeanLocalField F] [Fintype ι]
namespace GroundTheory.Automorphic.GJMatrix
theorem _root_.solution {f : (ι → F) → ℂ} :
    f ∈ localSchwartzBruhatPi F ↔ IsLocallyConstant f ∧ HasCompactSupport f :=
  Iff.rfl
end GroundTheory.Automorphic.GJMatrix
