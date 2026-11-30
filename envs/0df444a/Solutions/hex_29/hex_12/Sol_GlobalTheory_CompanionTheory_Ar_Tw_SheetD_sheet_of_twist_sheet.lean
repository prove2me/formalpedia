-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Tw.SheetD.sheet_of_twist_sheet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:53:39.616369+00:00
-- url     : https://prove2.me/submissions/4d3579db-b72c-4775-bada-26474f6d9654

import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_00.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistHeightIntegralDecomposition
import Theorems.hex_e2.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Tw_SheetD_segre_split
import Theorems.hex_0a.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Tw_SheetD_embL_apply
import Theorems.hex_d1.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Tw_SheetD_embL_injective
import Theorems.hex_37.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Tw_SheetD_oldPart_mem
import Theorems.hex_a5.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_Tw_SheetD_quad_eq_zero
import Theorems.hex_13.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Tw_SheetD_second_ne_zero
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul
import Theorems.hex_46.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_segre_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw GlobalTheory.CompanionTheory.Ar.Tw.SheetD
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar.Tw
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
open Classical
namespace GlobalTheory.CompanionTheory.Ar.Tw.SheetD
theorem _root_.solution {p e : ℕ} (hp : p ≠ 0) {Q : Ideal (MRing ι)} (hQ : IsMultiHomogIdeal Q)
    (k0 : K) {Ψ : (((o : Option K) → Tb ι o) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)} {v : Fin 2 → ℂ}
    (hv : v 0 ^ 2 + (p : ℂ) * v 1 ^ 2 = 0) (hv1 : v 1 = 1) {y : Fin e → ℂ}
    {w : ((k : K) → ι k) → ℂ} {γ' : (Fin e → ℂ) → (Σ o, Tb ι o) → ℂ}
    (h : IsSheet (twist p Q) Ψ y (embL v w) γ') :
    ∃ γ, IsSheet Q (pj v Ψ) y w γ := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hd0, hm0, hΨ0⟩ := h2.self_of_nhds
  have hρ : v 0 ^ 2 = -(p : ℂ) := by
    rw [hv1] at hv
    linear_combination hv
  have hρ0 : v 0 ≠ 0 := by
    intro h0
    rw [h0] at hρ
    have : (p : ℂ) = 0 := by simpa using hρ
    exact hp (by exact_mod_cast this)
  have hb0 := second_ne_zero hp hm0

  have hne : embL v w ≠ 0 := by
    intro h0
    rw [h1, h0, map_zero] at hΨ0
    have := congrFun hΨ0 0
    simp at this
  have hw : w ≠ 0 := by
    intro h0
    exact hne (by rw [h0, map_zero])
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have hi' : w i ≠ 0 := hi
  have hseg : ∀ j : Fin 2, segre (basePart₂ (γ' y)) i * γ' y ⟨none, j⟩ = w i * v j := by
    intro j
    have := congrFun h1 (joinIdx i j)
    rw [segre_split, embL_apply] at this
    exact this
  have hm : segre (basePart₂ (γ' y)) i ≠ 0 := by
    intro h0
    have := hseg 1
    rw [h0, zero_mul, hv1, mul_one] at this
    exact hi' this.symm
  have hay : γ' y ⟨none, (0 : Fin 2)⟩ = v 0 * γ' y ⟨none, (1 : Fin 2)⟩ := by
    apply mul_left_cancel₀ hm
    have e0 := hseg 0
    have e1 := hseg 1
    rw [hv1, mul_one] at e1
    rw [e0]
    linear_combination (-(v 0)) * e1

  have hcont : ContinuousAt (fun y' => γ' y' ⟨none, (0 : Fin 2)⟩ + v 0 * γ' y' ⟨none, (1 : Fin 2)⟩) y :=
    ((differentiableAt_pi.mp hd0 _).continuousAt).add
      (continuousAt_const.mul (differentiableAt_pi.mp hd0 _).continuousAt)
  have hne2 : γ' y ⟨none, (0 : Fin 2)⟩ + v 0 * γ' y ⟨none, (1 : Fin 2)⟩ ≠ 0 := by
    rw [hay]
    have : v 0 * γ' y ⟨none, (1 : Fin 2)⟩ + v 0 * γ' y ⟨none, (1 : Fin 2)⟩ =
        2 * (v 0 * γ' y ⟨none, (1 : Fin 2)⟩) := by ring
    rw [this]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hρ0 hb0)
  have hline : ∀ᶠ y' in 𝓝 y, γ' y' ⟨none, (0 : Fin 2)⟩ = v 0 * γ' y' ⟨none, (1 : Fin 2)⟩ := by
    filter_upwards [h2, hcont.eventually_ne hne2] with y' ⟨_, hm', _⟩ hn
    have hq := quad_eq_zero hm'
    have hz : (γ' y' ⟨none, (0 : Fin 2)⟩ - v 0 * γ' y' ⟨none, (1 : Fin 2)⟩) *
        (γ' y' ⟨none, (0 : Fin 2)⟩ + v 0 * γ' y' ⟨none, (1 : Fin 2)⟩) = 0 := by
      linear_combination hq - γ' y' ⟨none, (1 : Fin 2)⟩ ^ 2 * hρ
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn)

  let c : K → (Fin e → ℂ) → ℂ := fun k y' => if k = k0 then γ' y' ⟨none, (1 : Fin 2)⟩ else 1
  let γ : (Fin e → ℂ) → (Σ k, ι k) → ℂ := fun y' q => c q.1 y' * basePart₂ (γ' y') q
  have hprod : ∀ y', ∏ k, c k y' = γ' y' ⟨none, (1 : Fin 2)⟩ := by
    intro y'
    simp [c, Finset.prod_ite_eq']
  have hkey : ∀ y', γ' y' ⟨none, (0 : Fin 2)⟩ = v 0 * γ' y' ⟨none, (1 : Fin 2)⟩ →
      embL v (segre (γ y')) = segre (γ' y') := by
    intro y' hl
    funext J
    have hj : γ' y' ⟨none, J none⟩ = γ' y' ⟨none, (1 : Fin 2)⟩ * v (J none) := by
      have hJ : ∀ j : Fin 2, γ' y' ⟨none, j⟩ = γ' y' ⟨none, (1 : Fin 2)⟩ * v j := by
        intro j
        have : j = 0 ∨ j = 1 := by
          have : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
          exact this j
        rcases this with rfl | rfl
        · rw [hl]; ring
        · rw [hv1, mul_one]
      exact hJ _
    have hsm : segre (γ y') = (∏ k, c k y') • segre (basePart₂ (γ' y')) :=
      segre_smul (fun k => c k y') (basePart₂ (γ' y'))
    have hs : segre (γ y') (fun k => J (some k)) =
        γ' y' ⟨none, (1 : Fin 2)⟩ * segre (basePart₂ (γ' y')) (fun k => J (some k)) := by
      rw [hsm, hprod]
      rfl
    rw [embL_apply, segre_split, hj, hs]
    ring
  refine ⟨γ, embL_injective hv1 ?_, ?_⟩
  · rw [hkey y hay, h1]
  · filter_upwards [h2, hline] with y' ⟨hd, hm', hΨ'⟩ hl
    refine ⟨?_, ?_, ?_⟩
    · refine differentiableAt_pi.mpr fun q => ?_
      have hc : DifferentiableAt ℂ (c q.1) y' := by
        by_cases hk : q.1 = k0
        · simp only [c, hk, if_true]
          exact differentiableAt_pi.mp hd _
        · simp only [c, hk, if_false]
          exact differentiableAt_const _
      exact hc.mul (differentiableAt_pi.mp hd _)
    · refine mcPts_smul hQ (fun k => c k y') (fun k => ?_) (oldPart_mem hm')
      by_cases hk : k = k0
      · simpa [c, hk] using second_ne_zero hp hm'
      · simp [c, hk]
    · show Ψ (embL v (segre (γ y'))) = _
      rw [hkey y' hl]
      exact hΨ'
end GlobalTheory.CompanionTheory.Ar.Tw.SheetD
