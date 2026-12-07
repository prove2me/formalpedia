-- Prove2me | solution 1 for GlobalTheory.LocFrame.cenS_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:21:04.850865+00:00
-- url     : https://prove2.me/submissions/28a9a61e-07cf-4015-8182-e7a1c5354d27

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_56.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FourierJacobiAverage
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfMemSB
import Definitions.hex_b1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExDownExUpAndExUpExDown
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAdelicCharacterLocalComponentNeOne
import Definitions.hex_13.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemLevelFunOfIsAutFun
import Definitions.hex_e6.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsHermitianAuxiliaryVectorSystemBesselVectors
import Theorems.hex_af.hex_22.Thm_GlobalTheory_LocFrame_cA_ratV
import Theorems.hex_12.hex_3d.Thm_GlobalTheory_LocFrame_gA_mul_mt_inv
import Theorems.hex_d7.hex_e8.Thm_GlobalTheory_LocFrame_ell_dot
import Theorems.hex_49.hex_ad.Thm_GlobalTheory_LocFrame_hO_vecMulVec
import Theorems.hex_f7.hex_b0.Thm_GlobalTheory_LocFrame_cA_vecMul
import Theorems.hex_05.hex_de.Thm_P2M_GlobalTheory_LocFrame_incA_hQ__879669f7232b
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_54.hex_ee.Thm_GlobalTheory_AutFunCompare_adj_mul
import Theorems.hex_11.hex_9a.Thm_GlobalTheory_FockCompare_IsCart_adj_mul
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
import Theorems.hex_d3.hex_c4.Thm_GlobalTheory_MixModel_symplOH_eq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.adj_gA
attribute [local simp] GlobalTheory.MixModel.adj_mul
attribute [local simp] GlobalTheory.MixModel.gA_mul_giA



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SplitWeil
open GlobalTheory.AdelicU (splitProj compFin splitEquiv splitEquivIn splitHom isCMExt_host)
open GlobalTheory.EmbChart (tensAt atPlace idem)
open GlobalTheory.StepData (LatFrame reGL)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocFrame
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)}
open GlobalTheory.RootEx (N embX)
open Finset (range)
variable {V X : HSp D} {τ : D.host.E →ₐ[D.host.F] Fv D.host.F v} {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}
  {jX : Matrix (Fin V.rank) (Fin X.rank) D.host.E} {a : ℕ → Fin V.rank → D.host.E}
  {γ : LatFrame (Fv D.host.F v) n (Fin X.rank)} {β : LatFrame (Fv D.host.F v) (n ⊕ Fin c) (Fin V.rank)}
  {κ : ℕ → D.host.E} {t : ℕ → Fv D.host.F v}
variable (ψ : AddChar (AF D.host.F) ℂ) {V₀ A L : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ) (o : OrthDec V₀ A L)
  {ζ : Fin L.rank → D.host.E}
namespace GlobalTheory.LocFrame
theorem _root_.solution {σ : ℕ} (d : HypDec V V₀ (σ + 1)) (ζ : Fin L.rank → D.host.E) (g : GA D V) :
    cenS d L (zEll L (σ + 1) ζ) g = trHalf D (incA D (hQ L ζ ζ) * hA V g⁻¹ (colN d.e' σ) (colN d.e' σ)) := by
  have h0 : ell D (σ + 1) ᵥ* adj d.jY = ratV (star (colN d.e' σ)) := by
    funext y
    change _ ⬝ᵥ _ = _
    rw [ell_dot, colN, dif_pos σ.lt_succ_self]; rfl
  have h : d.extX L (zEll L (σ + 1) ζ) = vecMulVec (ratV ζ) (ratV (star (colN d.e' σ)) ᵥ* gA V) := by
    rw [d.extX_apply, zEll, vecMulVec_mul, d.pX_eq, ← vecMul_vecMul, h0]
  have h1 (u : Fin V.rank → D.host.E) : (ratV (star u) ᵥ* gA V) ⬝ᵥ giA V *ᵥ (cA D ∘ (ratV (star u) ᵥ* gA V ᵥ* mt V g)) =
      hA V g⁻¹ u u := by
    rw [vecMul_vecMul, cA_vecMul, cA_ratV, star_star, adj_mul, adj_gA, ← gA_mul_mt_inv, ← dotProduct_mulVec,
      mulVec_mulVec, gA_mul_giA, one_mulVec, hA]
  rw [cenS, h, vecMulVec_mul, symplOH_eq, hO_vecMulVec, h1, cA_ratV, incA_hQ']
end GlobalTheory.LocFrame
