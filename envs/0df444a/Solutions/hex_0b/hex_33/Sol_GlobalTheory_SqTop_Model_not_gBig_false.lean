-- Prove2me | solution 1 for GlobalTheory.SqTop.Model.not_gBig_false
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:04:50.274146+00:00
-- url     : https://prove2.me/submissions/3ce74cfb-0b4c-4e1b-900b-cad27b54ba8e

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_df.hex_ea.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SetAtOfSizeAt
import Definitions.hex_8b.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyGridDataIff
import Definitions.hex_c8.hex_a1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_AuxiliaryPrimeNeTypePrime
import Theorems.hex_52.hex_00.Thm_GlobalTheory_SqTop_Model_exists_grid
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.IndefR Formalism.IndefR.Links IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
open GlobalTheory GlobalTheory.SqTop GlobalTheory.SqTop.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.SqTop.Model
theorem _root_.solution (ε : ℝ) (H : ∀ x₀ : ℝ, ∃ (D : D7) (large₂ : SizeData₂ D), large₂.sc.eps = ε ∧ x₀ ≤ large₂.sc.x ∧ Rec large₂ ∧
    Nonempty (Formalism.L2.Host.CharFrame D) ∧ D.host.pde % LevelStarExponents.condE D = 1 ∧ D.host.pde' % LevelStarExponents.condE D = 1) :
    ¬ GBig fun _ _ _ _ _ => False := by
  rintro ⟨c, hc⟩
  obtain ⟨C0, x₀, h⟩ := hc ε c le_rfl
  obtain ⟨D, large₂, a, b, r, ⟨C⟩, h1, h2⟩ := H x₀
  obtain ⟨Lc, -, hL, ⟨G⟩⟩ := exists_grid r C h1 h2 ⟨1, c, large₂.sc.b⟩
  exact h C0 le_rfl D large₂ a b r Unit Lc () hL G
end GlobalTheory.SqTop.Model
