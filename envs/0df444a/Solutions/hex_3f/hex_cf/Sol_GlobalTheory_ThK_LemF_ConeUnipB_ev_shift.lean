-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.ConeUnipB.ev_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T12:45:11.209017+00:00
-- url     : https://prove2.me/submissions/9a18a6a1-f6dc-4eed-b7f2-a62d6a621c73

import Mathlib
import Definitions.hex_49.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLin
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_ab.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorMulOfPublished
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilActionCompatibilityStatement
import Definitions.hex_37.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalInvarianceSecondOfPrintsStatement
import Definitions.hex_49.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartOperatorUnitaryCompatible
import Definitions.hex_af.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalCoordinateHomeomorph
import Definitions.hex_46.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensEqZero
import Definitions.hex_dd.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensVmvLeft
import Definitions.hex_ed.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTripleLocalPartCaseBThird
import Theorems.hex_02.hex_af.Thm_GlobalTheory_ThK_LemF_ConeUnipB_symp_iso_right
import Theorems.hex_b4.hex_22.Thm_GlobalTheory_ThK_LemF_ConeUnipB_partFin_vecMulVec
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_c6.hex_eb.Thm_GlobalTheory_BigCell_e1
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_28.hex_31.Thm_GlobalTheory_HeisSchA_rho_mem_schA
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_16.hex_4f.Thm_GlobalTheory_MixW_UnipHeis_rho_rho
import Theorems.hex_59.hex_ab.Thm_GlobalTheory_RealWeil_rho_rho
import Theorems.hex_3d.hex_4c.Thm_GlobalTheory_SmoothAtPlace_locOp_eq
import Theorems.hex_0b.hex_ea.Thm_GlobalTheory_ThK_LemF_LocPartLaw_locPart_law
import Theorems.hex_35.hex_27.Thm_GlobalTheory_ThK_locOp_mem
import Theorems.hex_c5.hex_e4.Thm_GlobalTheory_ThK_locOp_rho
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.ConeUnipB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.LemF.ConeUnipB
theorem _root_.solution {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} (B : Base F E)
    (hstd : IsStd B.ψ) (M : Model σ X W) (M₁ : Model σ X₁ W₁) (hM : M.IsGood B.ψ) (hM₁ : M₁.IsGood B.ψ)
    (e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁) {ei ev} (hloc : IsLocPart M M₁ e ei ev) (v : Pl F) (x : Fin d → E)
    (hx : form σ W.J x x = 0) (p q : Fin n → AE F E)
    (hq : ∀ Φ ∈ schA F (Fin n × Fin d), e (M.co.rho B.ψ (partFin v (Matrix.vecMulVec q (incV F x))) Φ) = e Φ)
    {ψ : (Fin n × Fin d → Fv F v) → ℂ} (hψ : ψ ∈ SB (Fin n × Fin d → Fv F v)) :
    ev v (locOp v (M.co.rho B.ψ (partFin v (Matrix.vecMulVec (p + q) (incV F x)))) ψ) =
      ev v (locOp v (M.co.rho B.ψ (partFin v (Matrix.vecMulVec p (incV F x)))) ψ) := by
  set φ := locOp v (M.co.rho B.ψ (partFin v (Matrix.vecMulVec p (incV F x)))) ψ with hφdef
  have hφ : φ ∈ SB (Fin n × Fin d → Fv F v) := locOp_mem _ _ _
  have a1 := (locOp_rho M.co hstd.1 v (Matrix.vecMulVec p (incV F x)) hψ).1
  have a2 := (locOp_rho M.co hstd.1 v (Matrix.vecMulVec q (incV F x)) hφ).1
  have hsum : partFin v (Matrix.vecMulVec (p + q) (incV F x)) =
      partFin v (Matrix.vecMulVec q (incV F x)) + partFin v (Matrix.vecMulVec p (incV F x)) := by
    rw [partFin, partFin, partFin, ← smul_add, add_comm p q, Matrix.add_vecMulVec]
  have h0 : symp (R := AF F) (cA σ) (-1) (incM F X.J) (incM F W.J) (partFin v (Matrix.vecMulVec q (incV F x)))
      (partFin v (Matrix.vecMulVec p (incV F x))) = 0 := by
    rw [partFin_vecMulVec, partFin_vecMulVec]
    exact symp_iso_right X.J W.J x hx _ _
  have e1 : locOp v (M.co.rho B.ψ (partFin v (Matrix.vecMulVec (p + q) (incV F x)))) ψ =
      locOp v (M.co.rho B.ψ (partFin v (Matrix.vecMulVec q (incV F x)))) φ := by
    refine locOp_eq hψ (locOp_mem _ _ _) fun r hr => ?_
    have hr' : Rest (evFin F v) φ r :=
      ⟨hr.1, by rw [← a1 r hr]; exact GlobalTheory.HeisSchA.rho_mem_schA M B.ψ hstd _ _ hr.2⟩
    rw [hsum, ← GlobalTheory.MixW.UnipHeis.rho_rho M.co B.ψ _ _ h0, a1 r hr, a2 r hr']
  have hev : ev v φ ∈ SB (Fin n₁ × Fin d₁ → Fv F v) := by
    rw [← (hloc.2.1 v).2]
    exact Submodule.mem_map_of_mem hφ
  have h := GlobalTheory.ThK.LemF.LocPartLaw.locPart_law B M M₁ hM hM₁ e ei ev hloc v
    (M.co.rho B.ψ (partFin v (Matrix.vecMulVec q (incV F x)))) id 1 (fun Φ hΦ => by rw [hq Φ hΦ, one_smul, id]) φ _ (ev v φ)
    hφ (locOp_mem _ _ _) hev a2 (fun r _ => rfl)
  rw [e1, h, one_smul]
end GlobalTheory.ThK.LemF.ConeUnipB
