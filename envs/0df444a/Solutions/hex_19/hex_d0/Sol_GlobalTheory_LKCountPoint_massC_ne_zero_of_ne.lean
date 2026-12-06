-- Prove2me | solution 1 for GlobalTheory.LKCountPoint.massC_ne_zero_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:40:35.292523+00:00
-- url     : https://prove2.me/submissions/1d59254d-9603-4ec3-8ffa-4845a4865033

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_b3.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolConjEqOneOfMassCNeZero
import Definitions.hex_d2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MassMulVolumeCommensurable
import Definitions.hex_39.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolEqIdxRatio
import Definitions.hex_f6.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDoubleCosetFoldIntermediateSubgroupStatement
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerMassNeZeroOfMemSupportStatement
import Definitions.hex_13.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOpenCompact
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b5.hex_ce.Thm_GlobalTheory_T_twistedCentralizerMass_ne_zero_of_mem_support
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKCount
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.LKCountPoint
variable {G : Type} [Group G]
namespace GlobalTheory.LKCountPoint
theorem _root_.solution (Γ' T K : Subgroup G) (F : G → ℂ) (hΓT : Γ' ≤ T)
    (hF : ∀ t ∈ T, ∀ x, ∀ k ∈ K, F (t * x * k) = F x)
    (hfin : ∀ x : G, ((Γ' ⊓ K.map (MulAut.conj x).toMonoidHom : Subgroup G) : Set G).Finite)
    (hsupp : {q : DoubleCoset.Quotient (Γ' : Set G) (K : Set G) | F (Quotient.out q) ≠ 0}.Finite)
    (y : G) (hy : F y ≠ 0) :
    massC Γ' T (T ⊓ K.map (MulAut.conj y).toMonoidHom) ≠ 0 :=
  GlobalTheory.T.twistedCentralizerMass_ne_zero_of_mem_support Γ' T K F hΓT hF hfin hsupp y hy
end GlobalTheory.LKCountPoint
