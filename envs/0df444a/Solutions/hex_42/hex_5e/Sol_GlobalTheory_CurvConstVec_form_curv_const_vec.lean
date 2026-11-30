-- Prove2me | solution 1 for GlobalTheory.CurvConstVec.form_curv_const_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:44:03.323299+00:00
-- url     : https://prove2.me/submissions/f964431e-21ff-46f1-afba-d181bae04013

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_df.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCurvatureHermitianFormula
import Theorems.hex_23.hex_da.Thm_GlobalTheory_HermFrame_conj_form
import Theorems.hex_7b.hex_9b.Thm_GlobalTheory_HermFrame_del_form
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_4c.hex_62.Thm_GlobalTheory_dbar_congr
import Theorems.hex_e7.hex_13.Thm_GlobalTheory_dbar_mul
import Theorems.hex_48.hex_8c.Thm_GlobalTheory_dbar_sum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
open ComplexConjugate
open GlobalTheory GlobalTheory.CurvConstVec
namespace GlobalTheory.CurvConstVec
theorem _root_.solution {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    {K : (ι → ℂ) → Matrix n n ℂ} {z : ι → ℂ} (hK : MContDiffAt 2 K z)
    (hh : ∀ᶠ x in 𝓝 z, (K x).IsHermitian) (hu : IsUnit (K z).det) (ξ : ι → ℂ) (v : n → ℂ) :
    form (K z) (curv K z ξ ξ *ᵥ v) v = form (K z) (conn K z ξ *ᵥ v) (conn K z ξ *ᵥ v) -
      GlobalTheory.ddbar (fun x => form (K x) v v) z ξ ξ := by
  have hc1 : MContDiffAt 1 (fun x => conn K x ξ) z :=
    hK.conn hu (j := 1) (by rw [one_add_one_eq_two]) ξ
  have hcov : ∀ x, covDel K (fun _ => v) x ξ = conn K x ξ *ᵥ v := fun x => by
    ext a; simp [covDel]
  have hdel : ∀ x, MContDiffAt 1 K x → IsUnit (K x).det →
      GlobalTheory.del (fun y => form (K y) v v) x ξ = form (K x) (conn K x ξ *ᵥ v) v := by
    intro x h1 h2
    rw [del_form (s := fun _ => v) (t := fun _ => v) h1 h2 (fun _ => contDiffAt_const)
      (fun _ => contDiffAt_const) ξ, hcov]
    simp only [GlobalTheory.dbar_const, ContinuousLinearMap.zero_apply]
    rw [show (fun _ : n => (0 : ℂ)) = 0 from rfl]
    simp [form]
  have hev : (fun x => GlobalTheory.del (fun y => form (K y) v v) x ξ) =ᶠ[𝓝 z]
      fun x => conj (form (K x) v (conn K x ξ *ᵥ v)) := by
    filter_upwards [hK.eventually_two, hK.eventually_isUnit hu, hh] with x h1 h2 h3
    rw [hdel x (h1.of_le one_le_two) h2, conj_form h3]
  have hφ : ContDiffAt ℝ 2 (fun x => form (K x) v v) z := by
    simp only [form_eq_sum]
    exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
      (contDiffAt_const.mul (hK a b)).mul contDiffAt_const
  have ht : ∀ a, ContDiffAt ℝ 1 (fun x => (conn K x ξ *ᵥ v) a) z := fun a => by
    simp only [mulVec, dotProduct]
    exact ContDiffAt.sum fun b _ => (hc1 a b).mul contDiffAt_const
  have hmv : (fun a => GlobalTheory.dbar (fun x => (conn K x ξ *ᵥ v) a) z ξ) =
      mdbar (fun x => conn K x ξ) z ξ *ᵥ v := by
    ext a
    simp only [mulVec, dotProduct]
    rw [GlobalTheory.dbar_sum (t := Finset.univ) (A := fun b x => conn K x ξ a b * v b)
      fun b _ => (hc1.diff a b).mul_const (v b), ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [GlobalTheory.dbar_mul (b := fun _ => v b) (hc1.diff a b) (differentiableAt_const (v b))]
    simp
  have hg := del_form (s := fun _ => v) (hK.of_le one_le_two) hu (fun _ => contDiffAt_const) ht ξ
  rw [hcov, hmv] at hg
  have hF : mdbar (fun x => conn K x ξ) z ξ = -curv K z ξ ξ := by rw [curv, neg_neg]
  rw [GlobalTheory.ddbar_eq_dbar_del hφ, GlobalTheory.dbar_congr hev, GlobalTheory.dbar_conj, hg, hF, map_add,
    conj_form hh.self_of_nhds, conj_form hh.self_of_nhds]
  simp only [form, neg_mulVec, neg_dotProduct]
  ring
end GlobalTheory.CurvConstVec
