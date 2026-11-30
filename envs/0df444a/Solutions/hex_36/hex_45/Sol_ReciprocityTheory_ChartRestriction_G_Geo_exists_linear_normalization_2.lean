-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.Geo.exists_linear_normalization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:33:01.557258+00:00
-- url     : https://prove2.me/submissions/2173df22-cea8-4e91-aafb-012cd2900e01

import Definitions.hex_7b.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodD
import Definitions.hex_0b.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodE
import Theorems.hex_a6.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_intOver_trans
import Theorems.hex_ee.hex_b3.Thm_ReciprocityTheory_ChartRestriction_G_Geo_exists_isIntegralElem_linear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial
noncomputable section
variable {k : Type*} [Field k]
namespace ReciprocityTheory.ChartRestriction.G.Geo
theorem _root_.solution [Infinite k] {R : Type*} [CommRing R] [Algebra k R]
    {τ : Type*} [Fintype τ] (v : τ → R) (m : ℕ)
    (hdep : ∀ (r : ℕ) (L : Fin r → τ → k), m < r → ¬ AlgebraicIndependent k (forms v L)) :
    ∃ r ≤ m, ∃ L : Fin r → τ → k, ∀ t, IntOver k (forms v L) (v t) := by
  classical
  let Good : ℕ → Prop := fun r => ∃ L : Fin r → τ → k, ∀ t, IntOver k (forms v L) (v t)
  have hstart : Good (Fintype.card τ) := by
    let e := Fintype.equivFin τ
    refine ⟨fun j s => if s = e.symm j then 1 else 0, fun t => ?_⟩
    have hf : forms v (fun j s => if s = e.symm j then (1 : k) else 0) = fun j => v (e.symm j) := by
      funext j
      simp [forms, ite_smul]
    rw [hf]
    have : v t = (aeval (fun j => v (e.symm j)) : MvPolynomial (Fin _) k →ₐ[k] R) (X (e t)) := by
      simp
    rw [this]
    exact RingHom.isIntegralElem_map _
  have hstep : ∀ r, m < r + 1 → Good (r + 1) → Good r := by
    rintro r hr ⟨L, hL⟩
    have hnot := hdep (r + 1) L hr
    rw [algebraicIndependent_iff] at hnot
    push Not at hnot
    obtain ⟨F, hF, hF0⟩ := hnot
    obtain ⟨lam, h0⟩ := exists_isIntegralElem_linear (forms v L) F hF0 hF
    refine ⟨fun i s => L i.succ s - lam i * L 0 s, fun t => ?_⟩
    have hf : forms v (fun i s => L i.succ s - lam i * L 0 s) =
        fun i => forms v L i.succ - lam i • forms v L 0 := by
      funext i
      simp [forms, sub_smul, mul_smul, Finset.sum_sub_distrib, Finset.smul_sum]
    rw [hf]
    exact intOver_trans (forms v L) lam h0 (hL t)
  have hdesc : ∀ d, Good (m + d) → Good m := by
    intro d
    induction d with
    | zero => exact id
    | succ d ih => exact fun h => ih (hstep (m + d) (by omega) h)
  by_cases hN : Fintype.card τ ≤ m
  · exact ⟨_, hN, hstart⟩
  · refine ⟨m, le_rfl, hdesc (Fintype.card τ - m) ?_⟩
    rw [show m + (Fintype.card τ - m) = Fintype.card τ by omega]
    exact hstart
end ReciprocityTheory.ChartRestriction.G.Geo
