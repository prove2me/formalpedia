-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.derivOK
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:27:09.896228+00:00
-- url     : https://prove2.me/submissions/585add0e-8fbf-4d04-a165-02e24db44306

import Definitions.hex_b9.hex_83.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowLine
import Definitions.hex_3d.hex_91.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSplit
import Definitions.hex_2c.hex_1a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ContinuousOfMem
import Theorems.hex_c0.hex_0c.Thm_PositivityTheory_ThKF0_Grow_schr_emb
import Theorems.hex_5e.hex_95.Thm_PositivityTheory_ThKF0_Grow_hasDerivAt_pure
import Theorems.hex_81.hex_af.Thm_PositivityTheory_ThKF0_Grow_schr_add
import Theorems.hex_af.hex_08.Thm_PositivityTheory_ThKF0_Grow_schr_smul
import Theorems.hex_0e.hex_d7.Thm_PositivityTheory_ThKF0_Grow_hasDerivAt_lineFn
import Theorems.hex_1e.hex_f6.Thm_PositivityTheory_ThKF0_Grow_dS_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal Classical SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory.ThKF0.Split
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
theorem solution : DerivOK := by
  intro F _ _ κ _ ψ hψ w Φ hΦ
  have hder : ∀ (f : SInf F κ) (g : (κ → Af F) → ℂ) (x : κ → AF F),
      HasDerivAt (fun t : ℝ => schr ψ (emb (t • w)) (pureA F f g) x) (pureA F (dS w f) g x) 0 := by
    intro f g x
    simp only [schr_emb hψ]
    refine ((hasDerivAt_lineFn f w.1 (linForm w.2) (qc w) (fun i => evI F (x i)) 0).mul_const _).congr_deriv ?_
    change _ = dS w f (fun i => evI F (x i)) * _
    rw [dS_apply, lineD]
    simp
    left; ring
  have hexd : ∀ Φ : (κ → AF F) → ℂ, Φ ∈ schA F κ →
      ∃ Φ' ∈ schA F κ, ∀ x, HasDerivAt (fun t : ℝ => schr ψ (emb (t • w)) Φ x) (Φ' x) 0 := by
    intro Φ hΦ
    induction hΦ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, g, hg, rfl⟩ := hx
      exact ⟨_, Submodule.subset_span ⟨dS w f, g, hg, rfl⟩, hder f g⟩
    | zero => exact ⟨0, zero_mem _, fun x => by simpa [schr] using hasDerivAt_const (0 : ℝ) (0 : ℂ)⟩
    | add a b _ _ h h' =>
      obtain ⟨a', ha, h⟩ := h
      obtain ⟨b', hb, h'⟩ := h'
      exact ⟨a' + b', add_mem ha hb, fun x => by simp only [schr_add]; exact (h x).fun_add (h' x)⟩
    | smul c a _ h =>
      obtain ⟨a', ha, h⟩ := h
      exact ⟨c • a', Submodule.smul_mem _ c ha, fun x => by simp only [schr_smul]; exact (h x).const_mul c⟩
  obtain ⟨Φ', hmem, hder'⟩ := hexd Φ hΦ
  have hdR : dR ψ w Φ = Φ' := funext fun x => (hder' x).deriv
  refine ⟨?_, ?_, fun m hm u hu x => ?_⟩
  · rw [hdR]; exact hmem
  · intro x; rw [hdR]; exact hder' x
  · unfold dR
    congr 1
    funext t
    have e : ((m : AF F) • u) ⬝ᵥ (emb (t • w)).2 = 0 := Finset.sum_eq_zero fun i _ => Prod.ext (by
      change ((m : AF F).1 * (u i).1) * _ = 0
      rw [(hu i).1, mul_zero, zero_mul]) (by
      change _ * (0 : Af F) = 0
      rw [mul_zero])
    simp only [schr]
    rw [add_dotProduct, e, add_zero, add_right_comm, hm u hu]
