-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTRead.om_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:16:12.405152+00:00
-- url     : https://prove2.me/submissions/856b35ef-6f47-4e3a-9277-08a1f8b6433b

import Mathlib
import Definitions.hex_af.hex_9d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_LocalComparison_CoeTo1
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_c3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitDetEmbMat
import Definitions.hex_4f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankDdRFinsum
import Definitions.hex_2c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamFilGradedSymbolToTateTwist
import Definitions.hex_b7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcretePeriodDeRhamModuleFinrankLe
import Definitions.hex_b2.hex_7f.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_TiedAInvOfTheta
import Definitions.hex_6f.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeRhamRankLubinTateLine
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1f.hex_02.Thm_GlobalTheory_DeRhamSymbol_mem_iff
import Theorems.hex_67.hex_c4.Thm_GlobalTheory_DeRhamSymbol_om_mem
import Theorems.hex_3c.hex_12.Thm_SpanPowerIntegral_Bridge_RingBasics_SpanPowerIntegralLemmas_mem_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTRead
open Module TensorProduct GlobalTheory.CompanionTheory.DeRhamChar
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.LTRead
theorem _root_.solution (P : LocPrime l) (K : FinExt l) (a : ℤ) (c : Om l) {b : P.R.BdR}
    (hb : b ∈ (P.PD K).Fil a) : algebraMap (Om l) P.R.BdR c * b ∈ (P.PD K).Fil a := by
  have h := (P.PD K).Fil_mul 0 a _ _
    ((GlobalTheory.DeRhamSymbol.mem_iff K 0 _).2 (GlobalTheory.DeRhamSymbol.om_mem (P := P) c)) hb
  rwa [zero_add] at h
end GlobalTheory.CompanionTheory.LTRead
