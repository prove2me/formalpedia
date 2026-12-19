-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.coneLin_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T13:09:38.238736+00:00
-- url     : https://prove2.me/submissions/90056209-e693-4df3-86a4-9f9ff233c52c

import Mathlib
import Definitions.hex_49.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLin
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_74.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLocalPartCaseBStatement
import Definitions.hex_5c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTripleLocalPartCaseBThirdStatement
import Definitions.hex_b2.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTripleLocalPartCaseBFourthStatement
import Definitions.hex_e7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseBStatement
import Definitions.hex_42.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeInvarianceSecondOfHyp
import Theorems.hex_36.hex_f3.Thm_GlobalTheory_ThK_LemF_locOp_comp
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_3d.hex_4c.Thm_GlobalTheory_SmoothAtPlace_locOp_eq
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.LemF
theorem _root_.solution (hA : ActsEx) {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {B : Base F E} {M : Model σ X W}
    {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ} (hP : IsPair B M χX χW om r s r' s') {v : Pl F}
    (ev : ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] (Fin n₁ × Fin d₁ → Fv F v) → ℂ) (μ : Measure (idelesAt E (evFin F v)))
    (u : (AE F E)ˣ → Matrix (Fin n) (Fin d) (AE F E)) (ν : Chr F E) (z : ℕ)
    (l : ((Fin n₁ × Fin d₁ → Fv F v) → ℂ) →ₗ[ℂ] ℂ) {φ : (Fin n × Fin d → Fv F v) → ℂ}
    (hφ : φ ∈ SB (Fin n × Fin d → Fv F v)) :
    ∃ U ∈ 𝓝 (1 : UA σ X.J), ∀ g ∈ UAt σ X (evFin F v), ∀ x ∈ U, x ∈ UAt σ X (evFin F v) →
      coneLin B M om v ev μ u ν z l φ (g * x) = coneLin B M om v ev μ u ν z l φ g := by
  obtain ⟨U, hU, hfix⟩ := (hA F E σ B n d X W M χX χW om r s r' s' hP v).2.2 φ hφ
  have h1 : (1 : UA σ W.J) ∈ UAt σ W (evFin F v) := (UAtSub σ W (evFin F v)).one_mem
  have hc : Continuous fun g : UA σ X.J => ((g, (1 : UA σ W.J)) : UA σ X.J × UA σ W.J) :=
    continuous_id.prodMk continuous_const
  refine ⟨(fun g : UA σ X.J => ((g, (1 : UA σ W.J)) : UA σ X.J × UA σ W.J)) ⁻¹' U,
    hc.continuousAt.preimage_mem_nhds (show U ∈ 𝓝 ((1 : UA σ X.J), (1 : UA σ W.J)) from hU), fun g hg x hx hxv => ?_⟩
  have hfx : locOp v (om (x, 1)) φ = φ := locOp_eq hφ hφ (hfix (x, 1) hx hxv h1)
  unfold coneLin
  rw [← locOp_comp hA hP hxv hg hφ, hfx]
end GlobalTheory.ThK.LemF
