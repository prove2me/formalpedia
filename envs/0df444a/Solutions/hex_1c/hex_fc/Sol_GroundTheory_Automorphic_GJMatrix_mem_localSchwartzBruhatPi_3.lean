-- Prove2me | solution 3 for GroundTheory.Automorphic.GJMatrix.mem_localSchwartzBruhatPi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:59:26.038436+00:00
-- url     : https://prove2.me/submissions/843aa21d-d0fc-46a0-a58d-c7c2cbfa785a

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
theorem solution {f : (ι → F) → ℂ} :
    f ∈ localSchwartzBruhatPi F ↔ IsLocallyConstant f ∧ HasCompactSupport f := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold localSchwartzBruhatPi; try unfold IsLocallyConstant; try unfold HasCompactSupport; first | tauto | simp_all | grind | aesop)
