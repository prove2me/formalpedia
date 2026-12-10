-- Prove2me | solution 1 for GlobalTheory.Transport.Last.single_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T14:18:32.067168+00:00
-- url     : https://prove2.me/submissions/2c3e7415-b94f-4601-96a8-ef97e0580ac4

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CongAt
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_de.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantThird
import Definitions.hex_9d.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralPowerExpansion
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_94.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntMOfMulRight
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_80.hex_2b.Thm_Formalism_L2_Col_ChainCounts_intAt_one
import Theorems.hex_9e.hex_45.Thm_Formalism_L2_Col_ChainCounts_intAt_zero
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_59.hex_b2.Thm_GlobalTheory_QNormal_intAt_one
import Theorems.hex_a2.hex_ad.Thm_PI_TwNormLat_W_intAt_one
import Theorems.hex_9f.hex_63.Thm_PI_TwNormLat_W_intAt_zero
import Theorems.hex_43.hex_dd.Thm_PI_TwNormLat_W_mem_stdAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Transport GlobalTheory.Transport.Last
open Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
namespace GlobalTheory.Transport.Last
theorem _root_.solution {n : ℕ} (P : HeightOneSpectrum (𝓞 E)) (j : Fin n) : (Pi.single j 1 : Sp E n) ∈ stdAt E n P :=
  mem_stdAt.2 fun i => by
    rw [Pi.single_apply]
    split_ifs
    · exact intAt_one
    · exact intAt_zero
end GlobalTheory.Transport.Last
