-- Prove2me | solution 1 for GlobalTheory.MiTop.Scale.int_of_keeps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:50:10.623195+00:00
-- url     : https://prove2.me/submissions/03613bec-6352-4497-9a3f-98f4b17da254

import Mathlib
import Definitions.hex_27.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MemLineIff
import Definitions.hex_53.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IncAdjYZeroMulVec
import Definitions.hex_6e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeHyperbolicLineIdealsAtPlace
import Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNatMulSelfDualLatticeAtPlaceIntegral
import Definitions.hex_c2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeAtPlaceSmulIntegralMem
import Definitions.hex_fc.hex_55.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntOfKeeps
import Theorems.hex_57.hex_09.Thm_GlobalTheory_MiTop_Scale_nat_mul_int
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_f8.hex_c1.Thm_Formalism_L2_JointsS_idem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_8e.hex_57.Thm_Formalism_NG_IdemLiftAlt_mul_mem_left
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_62.hex_e1.Thm_GlobalTheory_FinPlLoc_idem_mem_intAt
import Theorems.hex_e4.hex_47.Thm_GlobalTheory_FinPl_LatMem_mem_idAt_iff
import Theorems.hex_10.hex_65.Thm_GlobalTheory_IwaIdeals_principal_at
import Theorems.hex_b4.hex_58.Thm_GlobalTheory_IwaPlace_LocSD_isSDAt_latV
import Theorems.hex_cd.hex_ff.Thm_GlobalTheory_IwaPlace_SDBound_exists_mul_mem_intAt
import Theorems.hex_b3.hex_3e.Thm_GlobalTheory_IwaPlace_SDStable_smul_mem
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
theorem _root_.solution {S : HSp D} {L : Lat S} (hL : IsSelfDualC S L) (hr : 0 < S.rank) {x : Pl D} {t : AE D}
    (h : ∀ y ∈ latV S L (· = x), t • y ∈ latV S L (· = x)) : t * idem D (· = x) ∈ intAt D (· = x) := by
  have hsd := LocSD.isSDAt_latV D S L x hL
  have he := idem_mem_intAt (D := D) (· = x)
  obtain ⟨N, hN, hup⟩ := GlobalTheory.IwaPlace.SDBound.exists_mul_mem_intAt D S x _ hsd
  obtain ⟨m, hm, hlow⟩ := hsd.2.1
  let I : AddSubgroup (AE D) := (latV S L (· = x)).map (Pi.evalAddMonoidHom (fun _ => AE D) ⟨0, hr⟩)
  obtain ⟨α, β, h1, -, h3, h4⟩ := GlobalTheory.IwaIdeals.principal_at he (mem_idAt_iff _) I (m * N) (Nat.mul_pos hm hN)
    (by rintro _ ⟨y, hy, rfl⟩; exact hsd.1 y hy _)
    (by rintro o ho _ ⟨y, hy, rfl⟩; exact ⟨o • y, GlobalTheory.IwaPlace.SDStable.smul_mem D S x _ hsd o ho y hy, rfl⟩)
    ⟨_, hlow (fun _ => (N : AE D) * idem D (· = x)) fun _ => nat_mul_int N he, by
      rw [Nat.cast_mul, mul_assoc]; rfl⟩
    (by rintro _ ⟨y, hy, rfl⟩; rw [Nat.cast_mul, mul_assoc]; exact nat_mul_int m (hup y hy _))
  obtain ⟨y, hy, e⟩ := (h4 α h1).2 (by rw [h3]; exact he)
  have := (h4 (t * α) (Ideal.mul_mem_left _ _ h1)).1 ⟨t • y, h y hy, by rw [← e]; rfl⟩
  rwa [mul_assoc, h3] at this
end GlobalTheory.MiTop.Scale
