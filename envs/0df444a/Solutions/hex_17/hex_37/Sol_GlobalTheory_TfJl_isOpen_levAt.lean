-- Prove2me | solution 1 for GlobalTheory.TfJl.isOpen_levAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:49:10.616477+00:00
-- url     : https://prove2.me/submissions/2d063789-ddfa-46a2-b8db-14f1468f3330

import Mathlib
import Definitions.hex_10.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TransferToDefiniteQuaternion
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HoloOcc
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
import Definitions.hex_2d.hex_fe.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IwahoriDoubleCosets
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_f8.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsHoloDelta
import Definitions.hex_e9.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HolCuspLevDeltaNeBot
import Theorems.hex_59.hex_68.Thm_GlobalTheory_TfJl_continuous_atW
import Theorems.hex_a4.hex_7e.Thm_GlobalTheory_TfJl_continuous_awayW
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_e1.hex_49.Thm_Formalism_L2_SG_Pf_RedBasicsPf_inter
import Theorems.hex_a1.hex_b6.Thm_GlobalTheory_Mem_Top_EvG_inter
import Theorems.hex_20.hex_be.Thm_GlobalTheory_Mem_Top_LgOn_inter
import Theorems.hex_26.hex_99.Thm_GlobalTheory_UnitarySwap_SelfDual_inter
import Theorems.hex_1a.hex_5c.Thm_P2M_GlobalTheory_Mem_Top_large__inter_5dff088e728b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep UpperTheory.V.Af UpperTheory.V UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix
open GlobalTheory GlobalTheory.TfJl
variable {F : Type} [Field F] [NumberField F] (w : Pl F)
namespace GlobalTheory.TfJl
theorem _root_.solution {U : Subgroup (GF F)} {K : Subgroup (GL (Fin 2) (w.adicCompletion F))} (hU : IsOpen (U : Set (GF F)))
    (hK : IsOpen (K : Set (GL (Fin 2) (w.adicCompletion F)))) : IsOpen (levAt w U K : Set (GF F)) :=
  (hU.preimage (continuous_awayW w)).inter (hK.preimage (continuous_atW w))
end GlobalTheory.TfJl
