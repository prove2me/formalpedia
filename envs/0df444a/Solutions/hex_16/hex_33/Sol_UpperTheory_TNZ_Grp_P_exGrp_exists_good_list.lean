-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.P_exGrp.exists_good_list
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T11:38:09.407037+00:00
-- url     : https://prove2.me/submissions/987d1bd2-f168-4643-9fc5-3e102a6951ff

import Definitions.hex_ec.hex_7b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CJDefs
import Definitions.hex_71.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PExGrp
import Theorems.hex_42.hex_1b.Thm_UpperTheory_TNZ_Grp_P_exGrp_exists_idempotent_mul_natPow_of_mul
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.P_exGrp
namespace UpperTheory.TNZ.Grp.P_exGrp
theorem _root_.solution {α : Type} (S : Finset α) (d : α → α → ℕ)
    (h0 : ∀ x ∈ S, d x x = 0) (hs : ∀ x ∈ S, ∀ y ∈ S, d x y = d y x)
    (hu : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, d x z ≤ max (d x y) (d y z)) :
    ∃ l : List α, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧
      ∀ (a a' b' b : ℕ) (h1 : a ≤ a') (h2 : a' < b') (h3 : b' ≤ b) (hb : b < l.length),
        d (l[a']'(by omega)) (l[b']'(by omega)) ≤ d (l[a]'(by omega)) (l[b]) :=
  exists_idempotent_mul_natPow_of_mul d S h0 hs hu
end UpperTheory.TNZ.Grp.P_exGrp
