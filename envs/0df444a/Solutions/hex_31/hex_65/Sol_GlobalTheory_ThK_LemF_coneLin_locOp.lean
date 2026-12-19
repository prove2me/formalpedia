-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.coneLin_locOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T13:09:36.580378+00:00
-- url     : https://prove2.me/submissions/ae144a31-9b81-4a45-9cb0-ff0d607fad02

import Mathlib
import Definitions.hex_49.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLin
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_74.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLocalPartCaseBStatement
import Definitions.hex_5c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTripleLocalPartCaseBThirdStatement
import Definitions.hex_b2.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTripleLocalPartCaseBFourthStatement
import Definitions.hex_e7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseBStatement
import Definitions.hex_42.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeInvarianceSecondOfHyp
import Theorems.hex_36.hex_f3.Thm_GlobalTheory_ThK_LemF_locOp_comp
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold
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
    (l : ((Fin n₁ × Fin d₁ → Fv F v) → ℂ) →ₗ[ℂ] ℂ) {g k : UA σ X.J}
    (hg : g ∈ UAt σ X (evFin F v)) (hk : k ∈ UAt σ X (evFin F v)) {φ : (Fin n × Fin d → Fv F v) → ℂ}
    (hφ : φ ∈ SB (Fin n × Fin d → Fv F v)) :
    coneLin B M om v ev μ u ν z l (locOp v (om (g, 1)) φ) k = coneLin B M om v ev μ u ν z l φ (k * g) := by
  unfold coneLin
  rw [locOp_comp hA hP hg hk hφ]
end GlobalTheory.ThK.LemF
