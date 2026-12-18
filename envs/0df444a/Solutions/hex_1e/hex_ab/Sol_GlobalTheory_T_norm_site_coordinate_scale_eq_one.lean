-- Prove2me | solution 1 for GlobalTheory.T.norm_site_coordinate_scale_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T23:22:50.056563+00:00
-- url     : https://prove2.me/submissions/f7a05b06-58a8-4ae2-bff4-8e862ccee123

import Mathlib
import Definitions.hex_fe.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormSiteCoordinateScaleEqOne
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_ec.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormSiteCoordinateScaleEqOneStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_65.hex_de.Thm_GlobalTheory_TwU_ScaleUnit_norm_ltC_eq_one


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
theorem _root_.solution : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => ‖ltC S.g S.hLT‖ = 1) := by
  first | exact @GlobalTheory.TwU.ScaleUnit.norm_ltC_eq_one | exact GlobalTheory.TwU.ScaleUnit.norm_ltC_eq_one | (intros; apply GlobalTheory.TwU.ScaleUnit.norm_ltC_eq_one <;> assumption)
end _root_.GlobalTheory.T
