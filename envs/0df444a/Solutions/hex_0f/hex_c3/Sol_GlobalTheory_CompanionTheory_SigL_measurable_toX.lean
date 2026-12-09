-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SigL.measurable_toX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T20:37:51.54782+00:00
-- url     : https://prove2.me/submissions/c8891624-e795-43a8-8e0e-42165b130ebc

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitIdelesOpen
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesCompactOfLocalBounds
import Definitions.hex_dc.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddHaarCharLeftRightMatrixMulAdeleTensor
import Definitions.hex_27.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorIdeleAbsDetUnitaryAdelicEqOne
import Definitions.hex_de.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSetBox
import Theorems.hex_34.hex_53.Thm_GlobalTheory_CompanionTheory_SigL_topRing
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_42.hex_5a.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_top_pair
import Theorems.hex_83.hex_9c.Thm_GlobalTheory_WeilTieCompare_topRing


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
theorem _root_.solution {e : AE D} (he : e * e = e) : Measurable (toX (a := a) (r := r) (t := t) he) := by
  haveI := topRing D
  obtain ⟨g1, g2⟩ := top_pair (D := D) a r t
  have o : OpensMeasurableSpace (Mx D a r × Mx D a t) := g1.opensMeasurable
  exact Measurable.subtype_mk
    ((continuous_fst.const_smul e).prodMk (continuous_snd.const_smul e)).measurable
end GlobalTheory.CompanionTheory.SigL
