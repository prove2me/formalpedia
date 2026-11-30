-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.LeviSmoothness.alg.avg_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:48:07.965127+00:00
-- url     : https://prove2.me/submissions/70bc25a1-b487-402c-a5cd-888d2f845d27

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_41.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_ColumnAlgebra_PiColElAdd
import Theorems.hex_b0.hex_b5.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_conj_mul_psi
import Theorems.hex_48.hex_9e.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_B_colEl
import Theorems.hex_69.hex_82.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_avg_eig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.LeviSmoothness.alg
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing PositivityTheory.RgUd.Form.LeviSmoothness
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (ψ : AddChar k Circle) {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GL (Fin N) k) V)
variable {ψ h π}
variable {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
namespace PositivityTheory.RgUd.Form.LeviSmoothness.alg
theorem _root_.solution (hB : Lv ψ h π s B) (ξ η : Fin (m + 1) → k) {A : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A)
    (hne : ∃ x ∈ A, ψ (ξ ⬝ᵥ x) ≠ ψ (η ⬝ᵥ x)) (v w : V) : B (avg ψ h π ξ A v) (avg ψ h π η A w) = 0 := by
  obtain ⟨x, hx, hne⟩ := hne
  set a := avg ψ h π ξ A v
  set b := avg ψ h π η A w
  have e := B_colEl hB x a b
  rw [avg_eig hB ξ hA v hx, avg_eig hB η hA w hx, LinearMap.map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ,
    smul_eq_mul, smul_eq_mul, ← mul_assoc] at e
  by_contra hX
  apply hne
  have hc : ((ψ (ξ ⬝ᵥ x) : Circle) : ℂ) * starRingEnd ℂ ((ψ (η ⬝ᵥ x) : Circle) : ℂ) = 1 := by
    have h1 : (((ψ (ξ ⬝ᵥ x) : Circle) : ℂ) * starRingEnd ℂ ((ψ (η ⬝ᵥ x) : Circle) : ℂ) - 1) * B a b = 0 := by
      rw [sub_mul, one_mul, e, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hX)
  have h2 : ((ψ (ξ ⬝ᵥ x) : Circle) : ℂ) = ((ψ (η ⬝ᵥ x) : Circle) : ℂ) := by
    calc ((ψ (ξ ⬝ᵥ x) : Circle) : ℂ)
        = ((ψ (ξ ⬝ᵥ x) : Circle) : ℂ) * (starRingEnd ℂ ((ψ (η ⬝ᵥ x) : Circle) : ℂ) * ((ψ (η ⬝ᵥ x) : Circle) : ℂ)) := by
          rw [conj_mul_psi, mul_one]
      _ = ((ψ (η ⬝ᵥ x) : Circle) : ℂ) := by rw [← mul_assoc, hc, one_mul]
  first | exact Circle.ext h2 | exact Subtype.ext h2
end PositivityTheory.RgUd.Form.LeviSmoothness.alg
