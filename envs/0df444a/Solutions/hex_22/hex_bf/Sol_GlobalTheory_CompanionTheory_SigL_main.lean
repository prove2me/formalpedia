-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SigL.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T12:18:23.549236+00:00
-- url     : https://prove2.me/submissions/48c5b557-f417-4439-87bd-b74823b8a6bc

import Mathlib
import Definitions.hex_de.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSetBox
import Definitions.hex_27.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorIdeleAbsDetUnitaryAdelicEqOne
import Definitions.hex_dc.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddHaarCharLeftRightMatrixMulAdeleTensor
import Definitions.hex_5b.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRight
import Theorems.hex_ea.hex_d9.Thm_GlobalTheory_CompanionTheory_SigL_sig_finite
import Theorems.hex_45.hex_0b.Thm_GlobalTheory_CompanionTheory_SigL_sig_supp
import Theorems.hex_3d.hex_a4.Thm_GlobalTheory_CompanionTheory_SigL_sig_integral
import Theorems.hex_cf.hex_32.Thm_GlobalTheory_CompanionTheory_SigL_sig_U
import Theorems.hex_b4.hex_07.Thm_GlobalTheory_CompanionTheory_SigL_sig_S
import Theorems.hex_69.hex_80.Thm_GlobalTheory_CompanionTheory_SigL_sig_G
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e3.hex_58.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_top_mx
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Em
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SigL
variable {D : D7} {a b c r t : ℕ}
namespace GlobalTheory.CompanionTheory.SigL
theorem _root_.solution : IdemEx → TopX → SigLaw := by
  intro hI hT D r t V b₀ S e hS he fib μt hfin hs hinv hμ
  obtain ⟨x1, x2, x3, x4, x5, x6, -, -, -⟩ := hT D V.rank r t e
  have hc : cA D e = e := (((hI D S).2 e hS)).2
  obtain ⟨q1, l1, s1, w1, b1⟩ := top_mx (D := D) V.rank r
  obtain ⟨q2, l2, s2, w2, b2⟩ := top_mx (D := D) V.rank t
  have f1 : SFinite fib := by
    have : IsLocallyFiniteMeasure fib := isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts
    infer_instance
  have f2 : SFinite μt := by
    infer_instance
  refine ⟨sig_finite S hS he _, sig_supp S he hc V b₀ fib μt hs, fun Ξ h1 h2 => sig_integral S he _ Ξ h1 h2,
    fun h hh Θ hΘ => sig_U S hS he V fib μt hμ h (hinv h) hh Θ hΘ,
    fun y hy Θ hΘ => sig_S S hS he fib μt hμ y hy Θ hΘ,
    fun g hg Θ hΘ => sig_G S hS he fib μt hμ g hg Θ hΘ⟩
end GlobalTheory.CompanionTheory.SigL
