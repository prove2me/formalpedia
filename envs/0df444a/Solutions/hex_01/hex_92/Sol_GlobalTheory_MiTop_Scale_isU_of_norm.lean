-- Prove2me | solution 1 for GlobalTheory.MiTop.Scale.isU_of_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:34:09.378934+00:00
-- url     : https://prove2.me/submissions/91e1e714-074e-4954-8560-c6d079259643

import Mathlib
import Definitions.hex_27.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MemLineIff
import Definitions.hex_53.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IncAdjYZeroMulVec
import Definitions.hex_6e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeHyperbolicLineIdealsAtPlace
import Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNatMulSelfDualLatticeAtPlaceIntegral
import Definitions.hex_c2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeAtPlaceSmulIntegralMem
import Definitions.hex_fc.hex_55.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntOfKeeps
import Theorems.hex_43.hex_df.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_int_mul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b0.hex_69.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_int_conj
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ff.hex_23.Thm_Formalism_FourierDecayAlt_P_S3x8_int_mul
import Theorems.hex_4f.hex_93.Thm_Formalism_FourierDecayAlt_P_TwoBlockPoint_int_mul
import Theorems.hex_a6.hex_83.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_int_mul
import Theorems.hex_f8.hex_c1.Thm_Formalism_L2_JointsS_idem
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_27.hex_16.Thm_GlobalTheory_EmbChart_cA_idem
import Theorems.hex_e4.hex_47.Thm_GlobalTheory_FinPl_LatMem_mem_idAt_iff
import Theorems.hex_8f.hex_ba.Thm_GlobalTheory_GoodPos_int_conj
import Theorems.hex_ec.hex_91.Thm_GlobalTheory_GoodPos_int_mul
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_33.hex_6e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_RankOneLeviIdentities_int_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Matrix ValuativeRel IsLocalRing
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl GlobalTheory.FinPlLoc GlobalTheory.IwaPlace NumberField Filter
open GlobalTheory.GoodPos
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.Scale
variable {D : D7}
namespace GlobalTheory.MiTop.Scale
theorem _root_.solution {x : Pl D} {t : AE D} (ht : t * idem D (· = x) ∈ intAt D (· = x)) (hn : IsU x (t * cA D t)) : IsU x t := by
  intro a ha
  have e := (mem_idAt_iff _ a).1 ha
  refine ⟨fun h => ?_, fun h => (hn a ha).2 ?_⟩
  · have := int_mul ht h
    rwa [mul_assoc, e] at this
  · have := int_mul (int_conj.2 ht) h
    rw [RingHom.map_mul, cA_idem] at this
    convert this using 1
    linear_combination (-(t * cA D t)) * e
end GlobalTheory.MiTop.Scale
