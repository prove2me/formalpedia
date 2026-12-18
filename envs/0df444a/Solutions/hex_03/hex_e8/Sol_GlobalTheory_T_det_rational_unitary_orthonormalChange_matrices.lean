-- Prove2me | solution 1 for GlobalTheory.T.det_rational_unitary_orthonormalChange_matrices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T23:54:59.639472+00:00
-- url     : https://prove2.me/submissions/7b6b1d9c-1c38-4fc2-98e7-3a44ea700296

import Mathlib
import Definitions.hex_ba.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetRationalUnitaryOrthonormalChangeMatrices
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_2d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetRationalUnitaryOrthonormalChangeMatricesStatement
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_17.hex_55.Thm_GlobalTheory_TwV_DelB_gMat_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelSeries Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwV.DelB TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => ∀ k (hk : k ≤ D.R.m), (gMat J k hk 1).det * D.host.conj (gMat J k hk 1).det = 1 ∧ ∀ γ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D k hk), (gMat J k hk γ).det = γ.1.det * (gMat J k hk 1).det ∧ γ.1.det * D.host.conj γ.1.det = 1) := by
  first | exact @GlobalTheory.TwV.DelB.gMat_det | exact GlobalTheory.TwV.DelB.gMat_det | (intros; apply GlobalTheory.TwV.DelB.gMat_det <;> assumption)
end _root_.GlobalTheory.T
