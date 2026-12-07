-- Prove2me | solution 1 for GlobalTheory.SourceOperatorLemmas.compact_action_preserves_polynomial_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:38:52.641261+00:00
-- url     : https://prove2.me/submissions/eb84f352-377f-4eed-a5fd-2c1e57c07e55

import Mathlib
import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
import Definitions.hex_ea.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitaryStatement
import Definitions.hex_52.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealIntertwinerOfCompactGroupIntertwiner
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_d6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluingLawHoldsStatement
import Definitions.hex_c1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFockPolynomialIsoUnitaryPairStatement
import Definitions.hex_82.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsContractionIsometricDiscreteSeriesFockStatement
import Definitions.hex_3e.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalFockIntertwinerRealPlaceOfCoverContraStatement
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGlobalFockIntertwinerTensorRealPlacesStatement
import Definitions.hex_97.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesPureInnerProductsTensorProductStatement
import Definitions.hex_d0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotLocallyFiniteQuadraticMulAddDegreeNonraisingStatement
import Definitions.hex_b6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSourceGlActionEqQuadraticAddNonRaisingStatement
import Definitions.hex_b4.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockTargetGlActionEqQuadraticAddNonRaisingStatement
import Definitions.hex_8a.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivariantOfGeneratorOneParameterGroupStatement
import Definitions.hex_c1.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemMaximalCompactOfMapsFockVectorToFockStatement
import Definitions.hex_90.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubstitutionTotalDegreeLeStatement
import Definitions.hex_e0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactActionPreservesPolynomialDegree
import Theorems.hex_8b.hex_99.Thm_GlobalTheory_SourceOperatorLemmas_one_mem_K
import Theorems.hex_6e.hex_b5.Thm_GlobalTheory_SourceOperatorLemmas_elt_one
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_55.hex_3c.Thm_GlobalTheory_T_substitution_total_degree_le
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.SourceOperatorLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V W : HSp D} {S S' : D.what₂.Tau → SPar} {M : DSModel V S} {M' : DSModel W S'} {θ : InfFam D}
  {ψ : AddChar (AF D.host.F) ℂ} {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {f : WO V W → ℂ}
  {aS aT : D.what₂.Tau → ℚ} {It : PolF D W.rank V.rank →ₗ[ℂ] SmT M' →ₗ[ℂ] SmT M}
  {I : PolF D W.rank V.rank →ₗ[ℂ] (⨂[ℂ] τ, M'.H τ) →ₗ[ℂ] ⨂[ℂ] τ, M.H τ}
namespace GlobalTheory.SourceOperatorLemmas
theorem _root_.solution (hθ : IsInfFam θ) {τ : D.what₂.Tau} {a b : ℚ} (h : CompactFock ψ θ M M' ω f τ a b)
    (k : Matrix (Fin V.rank) (Fin V.rank) ℂ) (hk : k ∈ Formalism.REAL.Kset (M.ε τ)) (P : PolF D W.rank V.rank) :
    ∃ Q : PolF D W.rank V.rank, Q.totalDegree ≤ P.totalDegree ∧
      ω (atTau θ V τ ((M.fr τ)⁻¹ * k * M.fr τ), 1) (ptL ψ θ M M' f P) = ptL ψ θ M M' f Q := by
  obtain ⟨x, y, -, -, h⟩ := h
  have := h k hk 1 (one_mem_K _) P
  rw [elt_one hθ M'] at this
  refine ⟨_, ?_, this.trans (map_smul (ptL ψ θ M M' f) _ _).symm⟩
  exact (MvPolynomial.totalDegree_smul_le _ _).trans (GlobalTheory.T.substitution_total_degree_le D _ _ τ _ _ _ _ P)
end GlobalTheory.SourceOperatorLemmas
