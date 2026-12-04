-- Prove2me | solution 1 for Formalism.L2.SG.Pf.rowFormC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:24:51.671541+00:00
-- url     : https://prove2.me/submissions/b064b1a6-2aaf-4caa-a19a-b983d04c64dd

import Mathlib
import Definitions.hex_f9.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataForm
import Definitions.hex_d0.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence
import Theorems.hex_78.hex_0d.Thm_Formalism_L2_SG_Pf_rowForm_alg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
  Formalism.L2.SG.MassDataConc Formalism.L2.SG.MassDataForm Formalism.L2.SG.Pf.RowForm MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf
theorem _root_.solution {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (Y : Formalism.L2.SG.Full.Full X)
    (u u' : D.what₂.Word) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E)
    (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ) (sd C Th : ℝ)
    (vR : Term D u u' (X.Fu u) (Y.what₂ u) → ℝ) (Q : Formalism.L2.SG.PairVal.PairSys D u u' (X.Fu u) (Y.what₂ u))
    (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (i0 i0' : ∀ _ : NumberField.InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
    (κ : Term D u u' (X.Fu u) (Y.what₂ u) → ℕ) (nc : ℝ)
    (hS : SigRowsC X hb Y u u' X0 ψ sd C Th vR Q M δ i0 i0' νq κ)
    (hV : RowVecC X Y u u' vR i0 i0' νq κ nc)
    (hN : NcTieC X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') sd C Th vR Q M δ i0 i0' νq nc)
    (hR : RhoTieC X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') sd C Th vR Q M δ i0 i0' νq)
    (hA : AlTieC X hb Y u u' X0 ψ sd C Th vR Q M δ i0 i0' νq)
    (hnc : 0 < nc) (hα : 0 < ∏' q, Formalism.L2.SG.DataInst.alpD u u' q) (hk : 0 < Formalism.L2.SG.MassDataConc.kapN D)
    (hm : 0 < Formalism.MainNotions.S.Cnt.massRows D (X.Fu u) (Y.what₂ u)) (hg : 0 < ngFac D) :
    RowFormC X hb Y u u' X0 ψ sd C Th vR Q M δ i0 i0' νq κ nc := by
  have hKpos : 0 < ngFac D / (Formalism.L2.SG.MassDataConc.kapN D * (nc * ∏' q, Formalism.L2.SG.DataInst.alpD u u' q) *
      Formalism.MainNotions.S.Cnt.massRows D (X.Fu u) (Y.what₂ u)) :=
    div_pos hg (mul_pos (mul_pos hk (mul_pos hnc hα)) hm)
  have hrow : ∀ ρ, rowNorm X Y u u' vR i0 i0' νq κ nc ρ =
      ngFac D / (Formalism.L2.SG.MassDataConc.kapN D * (nc * ∏' q, Formalism.L2.SG.DataInst.alpD u u' q) *
        Formalism.MainNotions.S.Cnt.massRows D (X.Fu u) (Y.what₂ u)) * ‖clsVec X Y u u' vR i0 i0' νq κ ρ‖ ^ 2 := by
    intro ρ
    unfold rowNorm
    rw [hV ρ, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hKpos.le]
  refine ⟨(hS.2.1.mul_left _).congr fun ρ => (hrow ρ).symm, ?_⟩
  rw [tsum_congr hrow, tsum_mul_left, ← hS.2.2]
  have hKV : (bCF X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') sd C Th vR Q M δ i0 i0' νq).KV =
      SigOf (Y.tO u u') / (bCF X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') sd C Th vR Q M δ i0 i0' νq).ρ0 := rfl
  rw [hKV, hR]
  unfold NcTieC at hN
  rw [hA] at hN
  exact rowForm_alg _ _ _ _ _ _ _ _ hN hnc hα hk hm hg
end Formalism.L2.SG.Pf
