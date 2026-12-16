-- Prove2me | solution 1 for GlobalTheory.QPl.PinComb.pinTup_combAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:28:17.369045+00:00
-- url     : https://prove2.me/submissions/82f8023b-05b7-4510-949a-d0e05df665fe

import Mathlib
import Definitions.hex_19.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ColNone
import Definitions.hex_fd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPlaceNormalisedCombinationsPreserveThetaFun
import Definitions.hex_67.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixSupportedSplitPlaceOfIsHalfConjSum
import Definitions.hex_f3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationDisjointPlacesCommuteVacua
import Definitions.hex_dc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryJointTwistValue
import Theorems.hex_4f.hex_f9.Thm_GlobalTheory_QPl_PinComb_combAt_aconv
import Theorems.hex_a8.hex_73.Thm_GlobalTheory_QPl_PinComb_combAt_smul
import Theorems.hex_bf.hex_c0.Thm_GlobalTheory_QPl_PinComb_combAt_zero
import Theorems.hex_2d.hex_79.Thm_GlobalTheory_QPl_PinComb_combAt_mono
import Theorems.hex_8c.hex_7f.Thm_GlobalTheory_QPl_PinComb_eL_combAt
import Theorems.hex_55.hex_0c.Thm_GlobalTheory_QPl_PinComb_eT_combAt
import Theorems.hex_a1.hex_05.Thm_GlobalTheory_QPl_PinComb_dL_combAt
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_f7.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorLiftingHypotheses_fld
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_5c.hex_cd.Thm_GlobalTheory_NormSum_Pair_eqv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.AdForm GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Fam GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SplitWeil
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] GlobalTheory.Fam.GeoAll.fld GlobalTheory.Fam.GeoAll.val GlobalTheory.Fam.GeoAll.top GlobalTheory.Fam.GeoAll.loc
set_option genSizeOfSpec false
set_option genInjectivity false
noncomputable section
open GlobalTheory GlobalTheory.QPl GlobalTheory.QPl.PinComb
variable {D : D7} {c : Comm D}
variable {v : VCom c} {χ : ℕ → (AE D)ˣ →* Circle}
namespace GlobalTheory.QPl.PinComb
theorem _root_.solution {t : Tup c} (F : QFam v t) (sc cT : ℕ → ℂ) (j : ℕ) :
    GlobalTheory.FinPl.CombAt (· ∈ (F.pinTup sc cT).Q) ((F.pinTup sc cT).eQ j) ∧
      (∀ h, GlobalTheory.FinPl.CombAt (· ∈ (F.pinTup sc cT).Q) ((F.pinTup sc cT).eQT j h)) ∧
      ∀ α γ, GlobalTheory.FinPl.CombAt (· ∈ (F.pinTup sc cT).Q) ((F.pinTup sc cT).dQ j α γ) := by
  have hQ : ∀ i, (F.Q i).q.v ∈ (F.pinTup sc cT).Q := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hmono : ∀ i {S T : HSp D} {e : WO S T →₀ ℂ}, GlobalTheory.FinPl.CombAt (· = (F.Q i).q.v) e →
      GlobalTheory.FinPl.CombAt (· ∈ (F.pinTup sc cT).Q) e :=
    fun i _ _ _ he => combAt_mono (fun p hp => hp ▸ hQ i) he
  have hs : ∀ i, (F.Q i).s + 1 + 1 = D.R.m := fun i => (F.Q i).hs
  refine ⟨?_, fun h => ?_, fun α γ => ?_⟩
  · show GlobalTheory.FinPl.CombAt _ (if j + 1 < D.R.m then aconv (List.ofFn fun i => (F.Q i).eL j) else 0)
    split_ifs with hj
    · refine combAt_aconv _ fun e he => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
      exact hmono i (eL_combAt _ j (by have := hs i; omega))
    · exact combAt_zero
  · show GlobalTheory.FinPl.CombAt _ (aconv (List.ofFn fun i => (F.Q i).eT j h))
    refine combAt_aconv _ fun e he => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
    exact hmono i (eT_combAt _ j h)
  · show GlobalTheory.FinPl.CombAt _ (if j < D.R.m then
      (∏ i, (F.Q i).wt j (F.eqv j α i)) • aconv (List.ofFn fun i => (F.Q i).dL j (F.eqv j α i) (F.eqv (j + 1) γ i)) else 0)
    split_ifs with hj
    · refine combAt_smul _ (combAt_aconv _ fun e he => ?_)
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
      exact hmono i (dL_combAt _ j (by have := hs i; omega) _ _)
    · exact combAt_zero
end GlobalTheory.QPl.PinComb
