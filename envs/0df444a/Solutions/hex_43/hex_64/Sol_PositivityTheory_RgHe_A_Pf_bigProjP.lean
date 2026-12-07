-- Prove2me | solution 1 for PositivityTheory.RgHe.A.Pf.bigProjP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:08:11.739409+00:00
-- url     : https://prove2.me/submissions/b1df6cd9-c94f-4701-ad60-3260fc9ec94c

import Definitions.hex_35.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_BigProjP
import Definitions.hex_06.hex_61.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_IntegralGermIndependentOfSystem
import Definitions.hex_64.hex_48.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_UnitaryMatrixCoefficientDecay
import Definitions.hex_c7.hex_9d.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_Imports
import Definitions.hex_a0.hex_da.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_ColSq
import Definitions.hex_f1.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_SchurFiniteDimensionality_IsFdOfSchurK
import Theorems.hex_ba.hex_68.Thm_PositivityTheory_RgHe_A_Pf_bigProjP_of
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_29.Thm_PositivityTheory_UnitaryDecomposition_X4_emb
import Theorems.hex_e0.hex_4e.Thm_PositivityTheory_UnitaryDecomposition_X4_g0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants Formalism.L2.Theta GlobalTheory.SmVec GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods GlobalTheory.CompanionTheory.PairingAnalysis
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.A PositivityTheory.RgHe.A.Pf
namespace PositivityTheory.RgHe.A.Pf
theorem _root_.solution : MomentP → Analysis → BigProjP := bigProjP_of PositivityTheory.UnitaryDecomposition.X4.g0 PositivityTheory.UnitaryDecomposition.X4.emb
end PositivityTheory.RgHe.A.Pf
