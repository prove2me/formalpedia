-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.DivLC.lead_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:39:51.013802+00:00
-- url     : https://prove2.me/submissions/895926f2-a9d7-4409-982f-d98e62ac1791

import Definitions.hex_8c.hex_6e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLC
import Definitions.hex_9c.hex_79.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLD
import Definitions.hex_5a.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLE
import Theorems.hex_2e.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivLC_coordL
import Theorems.hex_26.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivLC_leadM_anal
import Theorems.hex_5d.hex_1f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_DivLC_cpt_zero__5071344b4ecc
import Theorems.hex_25.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivLA_local_step
import Theorems.hex_63.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivLC_anal_loc
import Theorems.hex_f7.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivLC_leadM_succ
import Theorems.hex_1d.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivLC_s_xs_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.DivLC
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
  Asymptotics ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.DivLC
theorem _root_.solution {r : ℕ} (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) {δ : ℕ}
    (t : Fin δ → Frame X.Ψ r → ℂ) (ht : ∀ k, X.IsSec Xa.Fp (t k)) (hval : IsValBasisM X Fl.xs t)
    (f : Frame X.Ψ r → ℂ) (hf : X.IsSec (Xa.Fp + Xa.T • Xa.L) f) :
    ∀ d, d ≤ Xa.T → ∃ cc : (Fin (nd X) → ℕ) → Fin δ → ℂ, ∀ j,
      (fun z => f (cpt X (Fl.xs j) z) - leadM X Fl.s Fl.w0 t Xa.T d cc (cpt X (Fl.xs j) z)) =O[𝓝 0]
        fun z => ‖z‖ ^ d := by
  classical
  choose b hb using hval.1
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨0, fun j => ?_⟩
    have hc : (fun z => f (cpt X (Fl.xs j) z)) =O[𝓝 0] fun _ => (1 : ℝ) :=
      (anal_loc X hf.1 (Fl.xs_mem j)).continuousAt.tendsto.isBigO_one ℝ
    refine hc.congr (fun z => ?_) (fun z => by simp)
    simp [leadM, ReciprocityTheory.ChartRestriction.G.AR.multiLt]
  | succ d ih =>
    intro hd
    obtain ⟨cc, hcc⟩ := ih (by omega)
    have hloc : ∀ j, ∃ a : (Fin (nd X) → ℕ) → ℂ, ∀ c : (Fin (nd X) → ℕ) → Fin δ → ℂ,
        (∀ α ∈ Finset.Nat.antidiagonalTuple (nd X) d,
          ∑ k, c α k * t k (cpt X (Fl.xs j) 0) * Fl.w0 (cpt X (Fl.xs j) 0) ^ Xa.T = a α) →
        (fun z => (f (cpt X (Fl.xs j) z) - leadM X Fl.s Fl.w0 t Xa.T d cc (cpt X (Fl.xs j) z)) -
          ∑ α ∈ Finset.Nat.antidiagonalTuple (nd X) d, ∑ k, c α k *
            (∏ i, Fl.s i (cpt X (Fl.xs j) z) ^ α i) * Fl.w0 (cpt X (Fl.xs j) z) ^ (Xa.T - d) *
              t k (cpt X (Fl.xs j) z)) =O[𝓝 0] fun z => ‖z‖ ^ (d + 1) := by
      intro j
      have hx := Fl.xs_mem j
      have hW := anal_loc X Fl.weightForm_vanishes.1.1.1.1 hx
      have hW0 : Fl.w0 (cpt X (Fl.xs j) 0) ≠ 0 := by rw [cpt_zero']; exact Fl.w0_ne j
      have hS := fun i => anal_loc X (Fl.s_van i).1.1.1.1 hx
      have hS0 : ∀ i, Fl.s i (cpt X (Fl.xs j) 0) = 0 := fun i => by
        rw [cpt_zero']; exact s_xs_zero X Fl j i
      obtain ⟨L, hL, -⟩ := coordL _ _ hW hW0 hS hS0 (Fl.coord j)
      exact DivLA.local_step (by omega) _ _ (fun k z => t k (cpt X (Fl.xs j) z)) L hW hW0 hS hS0
        (fun k => anal_loc X (ht k).1 hx) hL _
        ((anal_loc X hf.1 hx).sub (leadM_anal X Fl t (fun k => (ht k).1) _ _ _ hx)) (hcc j)
    choose a ha using hloc
    let cnew : (Fin (nd X) → ℕ) → Fin δ → ℂ :=
      fun α => b (fun j' => a j' α / Fl.w0 (Fl.xs j') ^ Xa.T)
    let cc' : (Fin (nd X) → ℕ) → Fin δ → ℂ :=
      fun α => if α ∈ Finset.Nat.antidiagonalTuple (nd X) d then cnew α else cc α
    refine ⟨cc', fun j => ?_⟩
    have hcond : ∀ α ∈ Finset.Nat.antidiagonalTuple (nd X) d,
        ∑ k, cnew α k * t k (cpt X (Fl.xs j) 0) * Fl.w0 (cpt X (Fl.xs j) 0) ^ Xa.T = a j α := by
      intro α _
      rw [cpt_zero', ← Finset.sum_mul]
      show (∑ k, b (fun j' => a j' α / Fl.w0 (Fl.xs j') ^ Xa.T) k * t k (Fl.xs j)) *
        Fl.w0 (Fl.xs j) ^ Xa.T = a j α
      rw [hb]
      exact div_mul_cancel₀ _ (pow_ne_zero _ (Fl.w0_ne j))
    refine (ha j cnew hcond).congr_left fun z => ?_
    rw [leadM_succ X Fl.s Fl.w0 t Xa.T d cc cc' cnew (fun α hα => if_pos hα) (fun α hα => if_neg hα)]
    simp only [monoM]
    ring
end ReciprocityTheory.ChartRestriction.G.AR.Up.DivLC
