-- Prove2me | solution 1 for GlobalTheory.ThKSoDecay.soDecay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T03:11:40.892838+00:00
-- url     : https://prove2.me/submissions/9e93aca7-f265-4443-b22a-cb69db900a0b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
import Definitions.hex_82.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSiegelDomainDecayStatement
import Definitions.hex_3b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelDomainReductionStatement
import Definitions.hex_dd.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SoDecayOfUnifStatement
import Definitions.hex_83.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitDecay
import Theorems.hex_31.hex_12.Thm_GlobalTheory_ThKSoDecay_soDecayUnif
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_68.hex_9f.Thm_GlobalTheory_T_soDecay_of_prints_of_soDecayUnif


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay
open GlobalTheory GlobalTheory.ThKSoDecay
namespace GlobalTheory.ThKSoDecay
theorem _root_.solution (hP : KP) : SoDecay := GlobalTheory.T.soDecay_of_prints_of_soDecayUnif hP.base (soDecayUnif hP)
end GlobalTheory.ThKSoDecay
