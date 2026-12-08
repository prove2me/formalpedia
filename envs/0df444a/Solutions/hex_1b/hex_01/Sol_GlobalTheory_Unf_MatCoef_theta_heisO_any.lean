-- Prove2me | solution 1 for GlobalTheory.Unf.MatCoef.theta_heisO_any
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:53:08.901342+00:00
-- url     : https://prove2.me/submissions/2302cb52-aed3-467a-9304-2385e630321b

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_c9.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergTranslateThetaContinuousDifferentiableStatement
import Definitions.hex_cc.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasFDerivAtOfContinuousCoordinatePartialsStatement
import Definitions.hex_ea.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasDerivAtSobolevThetaFormHeisenbergAlongRealLinStatement
import Definitions.hex_a0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SobolevBoundedThetaFormMatrixCoeffSmooth
import Theorems.hex_24.hex_8d.Thm_GlobalTheory_Unf_MatCoef_decomp
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_FinTranslate_heisO_heisO
import Theorems.hex_d9.hex_b6.Thm_GlobalTheory_FinTranslate_isThetaFunO_heisO
import Theorems.hex_32.hex_73.Thm_GlobalTheory_FinTranslate_symplOH_fin_real
import Theorems.hex_00.hex_b3.Thm_GlobalTheory_OrientedHeis_heisO_heisO
import Theorems.hex_6f.hex_93.Thm_GlobalTheory_OrientedHeis_symplOH_fin_real
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_OrientedHeis_theta_heisO_real
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_RealLineAt_exists_inverse_chart
import Theorems.hex_36.hex_c2.Thm_GlobalTheory_SplitScalar_heisO_heisO
import Theorems.hex_18.hex_bf.Thm_GlobalTheory_WeilVacMove_heisO_heisO
import Theorems.hex_15.hex_61.Thm_GlobalTheory_WeilVacMove_symplOH_fin_real


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open scoped ComplexOrder ENNReal NNReal ContDiff Topology
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.MatCoef
open GlobalTheory.OrientedHeis GlobalTheory.FockCompare
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D} {S T : HSp D}
namespace GlobalTheory.Unf.MatCoef
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (u : WO S T) : IsThetaFunO ψ S T (heisO ψ S T u f) := by
  obtain ⟨σ, h⟩ := GlobalTheory.RealLineAt.exists_inverse_chart hθ
  obtain ⟨hr, hn⟩ := decomp h u
  have e : heisO ψ S T u f = heisO ψ S T (iotaW σ T S (piW θ T S u)) (heisO ψ S T (u - iotaW σ T S (piW θ T S u)) f) := by
    rw [heisO_heisO, (symplOH_fin_real hn hr).2, AddChar.map_zero_eq_one, one_smul, add_sub_cancel]
  rw [e]
  exact theta_heisO_real hθ hψ hr (GlobalTheory.FinTranslate.isThetaFunO_heisO hψ.1.1 hψ.1.2.1 hf hn)
end GlobalTheory.Unf.MatCoef
