-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcN.link_irreducible_all_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T01:00:27.600044+00:00
-- url     : https://prove2.me/submissions/9af619ad-1763-4821-ac9d-0ce116fcb743

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
import Theorems.hex_07.hex_43.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_numbers_dominant_large
import Theorems.hex_4a.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_weight_numbers_bound
import Theorems.hex_8e.hex_26.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_epsilon_bound_large_x
import Theorems.hex_e6.hex_e0.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_delp_of_allRows
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_bf.hex_2f.Thm_Formalism_MainNotions_FamCore_one_le_J
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcN
open Formalism Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.FamCol
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders
namespace Formalism.L2.GlobalTheoryTheory.ConcN
theorem _root_.solution : FamilyIrreducibleOfCountWeightSizes := by
  intro hSF hV7 eps Cs c he he1 hc Fm hIn
  obtain ⟨x0, hx0⟩ := hIn
  have hez : 0 < Fm.ez := div_pos he (lt_of_lt_of_le one_pos Fm.one_le_J)
  have hez1 : Fm.ez ≤ 1 := (div_le_self he.le Fm.one_le_J).trans he1
  have hev := ((numbers_dominant_large hV7 (3 * Cs + 3) Fm.ez hez).and (weight_numbers_bound Fm.ez Cs hez hez1)).and (epsilon_bound_large_x c hc)
  obtain ⟨x1, hx1⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max x0 x1, fun x hx i => ?_⟩
  obtain ⟨A, hT3, hC, hW, hS⟩ := hx0 x (le_trans (le_max_left _ _) hx) i
  obtain ⟨⟨hnum, hw⟩, heps⟩ := hx1 x (le_trans (le_max_right _ _) hx)
  have hN : NumbersAt x Fm.ez (epsC c (Fm.D x i).R.r (Fm.D x i).R.f) (3 * Cs + 3)
      (Wg (Fm.D x i).R.f (Fm.D x i).R.m (Fm.D x i).R.r ((Fm.D x i).host.g 0) (Fm.D x i).host.q (Fm.D x i).host.d)
      (Wg (Fm.D x i).R.f (Fm.D x i).R.m (Fm.D x i).R.r ((Fm.D x i).host.g 1) (Fm.D x i).host.q (Fm.D x i).host.d) :=
    ⟨(Real.exp_pos _).le, heps _ _ (hS 0).2.2.2.2.1 (hS 0).2.1, hw _ _ _ _ _ _ (hS 0), hw _ _ _ _ _ _ (hS 1)⟩
  exact delp_of_allRows hSF A _ x Fm.ez hT3 hC hW (hnum _ _ _ hN)
end Formalism.L2.GlobalTheoryTheory.ConcN
