-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeInt.setLIntegral_Ici_rpow_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:33:47.148721+00:00
-- url     : https://prove2.me/submissions/2a2cea4e-678e-447c-9625-1ece0f2350af

import Mathlib
import Definitions.hex_d8.hex_d9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_RegularClassTraces_RegClassFin
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_d7.hex_9c.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelOfCore
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
import Definitions.hex_67.hex_6d.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IwahoriSubgroup
import Definitions.hex_52.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLocallyFiniteContinuous
import Definitions.hex_3c.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIsoFrameFirstCols
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_22.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeIntegralFiniteLargeExponent
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open Matrix
open scoped Pointwise
open GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.RegInt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeInt
namespace GlobalTheory.CompanionTheory.ConeInt
theorem _root_.solution {a b : ℝ} (ha : a < -1) (hb : 0 < b) :
    ∫⁻ x in Ici b, ENNReal.ofReal (x ^ a) < ⊤ := by
  have h : IntegrableOn (fun x : ℝ => x ^ a) (Ici b) :=
    (integrableOn_Ici_iff_integrableOn_Ioi enorm_ne_top).2 (integrableOn_Ioi_rpow_of_lt ha hb)
  exact h.lintegral_lt_top
end GlobalTheory.CompanionTheory.ConeInt
