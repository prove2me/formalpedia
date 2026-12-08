-- Prove2me | solution 1 for GlobalTheory.ThK.InfB.coneFun_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T03:59:17.793824+00:00
-- url     : https://prove2.me/submissions/505ab549-ebd3-407a-a371-9dcee174d45a

import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_92.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorContinuousStatement
import Definitions.hex_7b.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartTripleStatement
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalEigenUnfolding
import Theorems.hex_f6.hex_fd.Thm_GlobalTheory_ThK_InfB_continuous_integral_of_bound
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_0b.hex_24.Thm_GlobalTheory_T_config_B_local_part_triple
import Theorems.hex_fe.hex_03.Thm_GlobalTheory_T_local_weil_operator_continuous
import Theorems.hex_10.hex_3b.Thm_GlobalTheory_ThK_locOpInf_lin
import Theorems.hex_e4.hex_e8.Thm_GlobalTheory_ThK_locOpInf_rho


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open scoped Classical
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.InfB
namespace GlobalTheory.ThK.InfB
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' → ∀ ei' ev', IsLocPart G.M' G₁.M' e' ei' ev' →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ μ : Measure (idelesAt E (evI F)), μ.IsHaarMeasure → ∀ l : SInf F (Fin b × Fin (a + b)) →L[ℂ] ℂ,
      ∀ f, ContinuousOn (GlobalTheory.ThK.InfB.coneFun B G.M' om' ei' μ (shiftB σ H H') X.ν ((a - (b + 2)) / 2 + 1) l f)
        (UAt σ G.V' (evI F)) := by
  intro hP F E _ _ _ _ _ σ B a b G G₁ H H' hC e' he' ei' ev' hloc X om om' om₁ om₁' hT hT₁ μ hμ l f
  obtain ⟨s, C, h, hh, hm, hb⟩ := GlobalTheory.T.config_B_local_part_triple hP F E σ B a b G G₁ H H' hC e' he' ei' ev' hloc X om om' om₁ om₁' hT hT₁ μ hμ l
  have hψ := hT.base.std
  have hlin : ∀ (φ ψ : SInf F (Fin (b + 2) × Fin (a + (b + 2)))) (y : idelesAt E (evI F)),
      l (((X.ν y.1 : ℂ) * ((absE F E y.1 : ℝ) : ℂ) ^ ((a - (b + 2)) / 2 + 1)) •
          ei' (locOpInf (G.M'.co.rho B.ψ (partInf F (shiftB σ H H' y.1))) (φ - ψ))) =
        l (((X.ν y.1 : ℂ) * ((absE F E y.1 : ℝ) : ℂ) ^ ((a - (b + 2)) / 2 + 1)) •
          ei' (locOpInf (G.M'.co.rho B.ψ (partInf F (shiftB σ H H' y.1))) φ)) -
        l (((X.ν y.1 : ℂ) * ((absE F E y.1 : ℝ) : ℂ) ^ ((a - (b + 2)) / 2 + 1)) •
          ei' (locOpInf (G.M'.co.rho B.ψ (partInf F (shiftB σ H H' y.1))) ψ)) := by
    intro φ ψ y
    have hR : IsLinearMap ℂ (G.M'.co.rho B.ψ (partInf F (shiftB σ H H' y.1))) :=
      ⟨fun f g => funext fun x => mul_add _ _ _, fun c f => funext fun x => mul_left_comm _ _ _⟩
    have e1 : φ - ψ = (1 : ℂ) • φ + (-1 : ℂ) • ψ := by rw [one_smul, neg_one_smul, sub_eq_add_neg]
    rw [e1, locOpInf_lin hR (fun g => ⟨_, (locOpInf_rho G.M'.co hψ (shiftB σ H H' y.1) g).1⟩), one_smul, neg_one_smul,
      ← sub_eq_add_neg, map_sub, smul_sub, map_sub]
  have hΨ := continuous_integral_of_bound _ hlin s C h hh hm hb
  exact hΨ.comp_continuousOn (GlobalTheory.T.local_weil_operator_continuous hP F E σ B a (b + 2) G X om om' hT f)
end GlobalTheory.ThK.InfB
