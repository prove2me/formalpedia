-- Prove2me | solution 2 for GlobalTheory.T.kernelOperator_maps_stabiliserEquivariant_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:30:58.686683+00:00
-- url     : https://prove2.me/submissions/d3f5dfc9-8811-4987-8ea7-b56d4e18913e

import Mathlib
import Definitions.hex_8a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelOperatorMapsStabiliserEquivariantForms
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_05.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FormsAre
import Definitions.hex_6d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelOperatorMapsStabiliserEquivariantFormsStatement
import Theorems.hex_fe.hex_5b.Thm_GlobalTheory_KerJ_FiCore_K_mem_Fi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Forms Formalism.L2.Col Formalism.L2.DIV Formalism.HermitianLatticesTheory GlobalTheory.KerJ NumberField IsDedekindDomain Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (u : D.what₂.Word) (C : ColumnChain D.R D.what₂.Tau (D.hcW u)) (A : ColumnsAtT D.R C) (Pm : PeriodMap D.R C) (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A Pm) (O : GL3Theta.LiftObj D C) (G : StabDat C), FormsAre M O G → (∀ i < D.R.m, UnfIs O i (nuT D u i)) → (∀ i < D.R.m, ∀ c c', Differentiable ℂ (O.Th i c c')) → (∀ i < D.R.m, ∀ c c', ∀ g ∈ G (i + 1) c', TermLaw O i c c' g) → ∀ i < D.R.m, ∀ φ ∈ M.Fi i, C.K i φ ∈ M.Fi (i + 1) := by
  first | exact @GlobalTheory.KerJ.FiCore.K_mem_Fi | exact GlobalTheory.KerJ.FiCore.K_mem_Fi | (intros; apply GlobalTheory.KerJ.FiCore.K_mem_Fi <;> assumption)
end _root_.GlobalTheory.T
