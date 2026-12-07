-- Prove2me | solution 1 for PositivityTheory.ThKW.Trc.chiLat_mul_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:25:47.975483+00:00
-- url     : https://prove2.me/submissions/b0dd0a25-2989-44b3-baf0-56f68230a151

import Definitions.hex_c8.hex_6c.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutSer
import Definitions.hex_a4.hex_dc.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_HermitianFormRealCoordinateMatrixHermitianDetNeZ
import Definitions.hex_28.hex_ed.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_bd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldPoincareSeriesLatticeFourierStatement
import Definitions.hex_c8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumOpTransversal
import Definitions.hex_ac.hex_db.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutTraceA
import Theorems.hex_a6.hex_70.Thm_PositivityTheory_ThKW_Trc_symplOHF_act
import Theorems.hex_b3.hex_83.Thm_PositivityTheory_ThKW_Trc_beta_fin
import Theorems.hex_99.hex_91.Thm_PositivityTheory_ThKW_Trc_act_finRat
import Theorems.hex_e9.hex_e8.Thm_PositivityTheory_ThKW_Trc_phase_identity
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_da.hex_ce.Thm_Formalism_MainNotions_Lnk_latF
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_c8.hex_45.Thm_GlobalTheory_FinLatF_cAF_intAF
import Theorems.hex_b6.hex_89.Thm_GlobalTheory_RatAut_phase_identity
import Theorems.hex_30.hex_6f.Thm_GlobalTheory_RatTrace_act_finRat
import Theorems.hex_3a.hex_ec.Thm_GlobalTheory_RatTrace_beta_fin
import Theorems.hex_cd.hex_26.Thm_GlobalTheory_RatTrace_phase_identity
import Theorems.hex_31.hex_09.Thm_PositivityTheory_ThKW_finRatF_mem_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Trc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {B : Base F E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {θ : InfinitePlace F → (Ainf F ⊗[F] E →+* ℂ)} {ι : (InfinitePlace F → ℂ) →+ AEF F E}
  {Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)} {hc : HeisClosedF σ JS JT ξ₀ B.ψ} {w : 𝓞 E} {lam : ℕ →* ℂ}
  {Om : GAF σ JS × GAF σ JT →* Module.End ℂ (thetaSubF σ JS JT ξ₀ B.ψ)}
  {s : Matrix (IxF F nS nT) (IxF F nS nT) ℂ}
variable {g : GAF σ JS} {h : GAF σ JT} {a : Matrix (Fin nS) (Fin nS) E} {b : Matrix (Fin nT) (Fin nT) E}
namespace PositivityTheory.ThKW.Trc
theorem _root_.solution (C : Ctx σ B JS JT ξ₀ θ ι) (hG : GoodLat Λ) (hR : RatSD σ JS JT ξ₀ Λ)
    (hA : SelfDual (gamFF σ JS JT ξ₀ B.ψ) (latF F E nS nT Λ)) (ha : IsRatF σ JS g a) (hb : IsRatF σ JT h⁻¹ b)
    (hw : w + sgOF σ w = 1) (y : Matrix (Fin nT) (Fin nS) E) :
    chiLatF σ JS JT ξ₀ B.ψ Λ w (ratWF (b * y * a - y)) = gaussQF σ JS JT ξ₀ B.ψ Λ w a b y *
      Complex.exp (-(Real.pi * Complex.I) *
        (omV (HMF JS JT ξ₀ (tauB B)) (infRatF (tauB B) (b * y * a)) (infRatF (tauB B) y) : ℝ)) := by
  have hm : ∀ z, finIdem F E • ratWF (F := F) z ∈ latOF F E nS nT Λ ↔ z ∈ Λ := fun z =>
    finRatF_mem_iff C hG hR hA z
  unfold chiLatF gaussQF
  by_cases hy : b * y * a - y ∈ Λ
  · rw [if_pos ((hm _).2 hy), if_pos hy]
    show B.ψ (symplOHF σ JS JT ξ₀ (intAF F w • (finRatF F (b * y * a - y) : WOF F E nS nT))
      (finRatF F (b * y * a - y))) = _
    have e : (finRatF F (b * y * a - y) : WOF F E nS nT) + finRatF F y = finRatF F (b * y * a) := by
      rw [← XFF.coe_add, ← map_add, sub_add_cancel]
    have h1 := phase_identity C (W := intAF F w) (by rw [cAF_intAF, ← map_add, hw, map_one])
      (finRatF F (b * y * a - y) : WOF F E nS nT) (finRatF F y)
      (by rw [e, ← act_finRat ha hb, ← actOF_smul, symplOHF_act C])
    have h2 : gamQF σ JS JT ξ₀ B.ψ (sgOF σ w • (b * y * a - y)) y =
        B.ψ (symplOF σ JS JT ξ₀ (cAF σ (intAF F w) • (finRatF F (b * y * a - y) : WOF F E nS nT)) (finRatF F y)) := by
      rw [gamQF, gamFF, map_smul, cAF_intAF]
      rfl
    rw [h2, ← h1, e, AddChar.map_add_eq_mul, mul_assoc, beta_fin C, mul_one]
  · rw [if_neg (fun h => hy ((hm _).1 h)), if_neg hy, zero_mul]
end PositivityTheory.ThKW.Trc
