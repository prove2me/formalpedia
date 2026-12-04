-- Prove2me | solution 1 for GlobalTheory.Eis.DblModel.basicIdentity_value_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:53:29.477959+00:00
-- url     : https://prove2.me/submissions/fb409022-1775-4809-afb0-44d3fb8a9ef6

import Mathlib
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_aa.hex_82.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_EisRegularAtOfEisPoleLE
import Definitions.hex_e2.hex_68.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IntegrableOfIsAniso
import Definitions.hex_e7.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsHaarZetaValueAt
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConstOneMemCuspFormsOfAnisotropic
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_79.hex_d9.Thm_GlobalTheory_AutomorphicL2Unitary_quotMeasure_smul
import Theorems.hex_e6.hex_2e.Thm_GlobalTheory_Doubling_gram_hdbl
import Theorems.hex_9e.hex_b9.Thm_GlobalTheory_Doubling_zetaH_eq
import Theorems.hex_4c.hex_d9.Thm_GlobalTheory_Eis_dblInt_smul_measure
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal ComplexConjugate Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Filter Topology Set Metric MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.Mem.Th (InfF CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.DblModel
variable {D : D7} {V : HSp D}
namespace GlobalTheory.Eis.DblModel
theorem _root_.solution {μ : (AE D)ˣ →* Circle} {m : Measure (GA D V)} [SigmaFinite m]
    {Φ : GA D (dblSp V) → ℂ} {f₁ f₂ : GA D V → ℂ} (h : BasicIdentity V μ m Φ f₁ f₂) (c : ℝ≥0) :
    dblInt V μ (c • m) (eis V Φ) f₁ f₂ = zetaH D.sp.cm.sig (gram_hdbl V) (c • m) Φ (petCoef V (c • m) f₁ f₂) := by
  have e : autMeasure V (c • m) = c • autMeasure V m := quotMeasure_smul (c : ENNReal)
  have e2 : ∀ g, petCoef V (c • m) f₁ f₂ g = (c : ℂ) * petCoef V m f₁ f₂ g := fun g => by
    change ∫ _, _ ∂autMeasure V (c • m) = _
    rw [e, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]; rfl
  rw [dblInt_smul_measure, h.2.2, zetaH_eq, zetaH_eq, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul,
    sq, mul_assoc, ← integral_const_mul]
  congr 2
  funext g
  rw [e2, map_mul, Complex.conj_ofReal]
  ring
end GlobalTheory.Eis.DblModel
