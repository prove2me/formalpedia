-- Prove2me | solution 2 for GlobalTheory.ListDuality.listDuality_cpt_of_bessel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:22.390291+00:00
-- url     : https://prove2.me/submissions/7d7c08ae-2234-4ccc-b7c4-919d9db85ccd

import Mathlib
import Definitions.hex_00.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormZeroEqSlotPairingOfLe
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Definitions.hex_f6.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialModuleFormOfXiExists
import Definitions.hex_70.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PictureMemStableBounded
import Theorems.hex_9d.hex_2f.Thm_GlobalTheory_ListDuality_listDuality_cpt
import Theorems.hex_83.hex_6a.Thm_GlobalTheory_RadialModule_radialModuleForm_of_bessel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ListDuality
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.Q Formalism.QuantumDeterminants
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace GlobalTheory.ListDuality
theorem _root_.solution (h : GlobalTheory.HCXi.BesselXiIntegrable) : Formalism.FourierDecayAlt.KB.SizeStdCpt :=
  listDuality_cpt (GlobalTheory.RadialModule.radialModuleForm_of_bessel h)
end GlobalTheory.ListDuality
