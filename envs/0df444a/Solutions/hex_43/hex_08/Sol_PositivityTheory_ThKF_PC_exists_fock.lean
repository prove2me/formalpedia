-- Prove2me | solution 1 for PositivityTheory.ThKF.PC.exists_fock
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:43:04.628361+00:00
-- url     : https://prove2.me/submissions/59260a09-0f36-4cdb-bd5f-c2c64923e881

import Definitions.hex_f2.hex_7d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_PolCountDef
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
import Definitions.hex_f7.hex_7a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_PolCount
import Theorems.hex_22.hex_37.Thm_PositivityTheory_RL_frameEx
import Theorems.hex_43.hex_5f.Thm_PositivityTheory_ThKF_PC_incM_map
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.PC
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem solution (hF : FockEx) {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {B : Base F E} {M : Model σ X W} {χX χW : Chr F E}
    {om : Rep σ X W} {r s r' s' : ℕ} (hp : IsPair B M χX χW om r s r' s') :
    ∃ (A : InfinitePlace F → Matrix (Fin n) (Ix r s) ℂ) (C : InfinitePlace F → Matrix (Fin d) (Ix r' s') ℂ)
      (Φ : Tens F r s r' s' →ₗ[ℂ] SInf F (Fin n × Fin d)), Framed B.emb (incM F X.J) (incM F W.J) 1 Complex.I A C ∧
      (∀ w, X.θ w * A w = A w * Jm r s) ∧ (∀ w, W.θ w * C w = C w * Jm r' s') ∧ IsFockMap B.ψ B.emb M.co A C Φ := by
  choose A hA using fun w => PositivityTheory.RL.frameEx n r s _ _ (hp.herm.sig w) (hp.herm.cartan w)
  choose C hC using fun w => PositivityTheory.RL.frameEx d r' s' _ _ (hp.skew.sig w) (hp.skew.cartan w)
  have hfr : Framed B.emb (incM F X.J) (incM F W.J) 1 Complex.I A C :=
    ⟨one_mul _, fun w => by rw [one_smul, incM_map]; exact (hA w).1, fun w => by rw [incM_map]; exact (hC w).1⟩
  obtain ⟨Φ, hΦ⟩ := hF F E σ _ _ _ r s r' s' B.ψ B.emb _ _ M.co 1 Complex.I A C hp.base.cm hp.base.std hfr
  exact ⟨A, C, Φ, hfr, fun w => (hA w).2, fun w => (hC w).2, hΦ⟩
