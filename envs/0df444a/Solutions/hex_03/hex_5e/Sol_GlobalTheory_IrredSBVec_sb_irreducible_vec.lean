-- Prove2me | solution 1 for GlobalTheory.IrredSBVec.sb_irreducible_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T23:17:18.58069+00:00
-- url     : https://prove2.me/submissions/2b5142e2-4911-4844-b109-c14572ab36c5

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_a6.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNeZeroOfEventually
import Definitions.hex_58.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatVectorIrreducibleTranslationsChara
import Theorems.hex_90.hex_12.Thm_GlobalTheory_IrredSBVec_coe_toCircle
import Theorems.hex_2d.hex_cc.Thm_GlobalTheory_IrredSBVec_continuous_toCircle
import Theorems.hex_f3.hex_1e.Thm_GlobalTheory_IrredSB_sb_irreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.IrredSBVec
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IrredSBVec
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    {κ : Type} [Fintype κ] (ψ0 : AddChar k ℂ), Continuous ψ0 →
    (∀ x : k, (∀ y ∈ 𝒪[k], ψ0 (x * y) = 1) ↔ x ∈ 𝒪[k]) →
    ∀ W : Submodule ℂ ((κ → k) → ℂ), W ≤ GlobalTheory.WeilM.SB (κ → k) →
    (∀ φ ∈ W, ∀ v : κ → k, (fun x => φ (x + v)) ∈ W) →
    (∀ φ ∈ W, ∀ y : κ → k, (fun x => ψ0 (x ⬝ᵥ y) * φ x) ∈ W) →
    ∀ φ₀ ∈ W, φ₀ ≠ 0 → W = GlobalTheory.WeilM.SB (κ → k) := by
  intro k _ _ _ _ _ κ _ ψ0 hψ hcond W hW hT hM φ₀ h0 hne
  classical
  have h1 : ∀ y ∈ 𝒪[k], ψ0 y = 1 := fun y hy => by
    simpa using (hcond 1).2 (one_mem _) y hy
  set ψ := toCircle ψ0 h1 with hψdef
  have hψc : Continuous ψ := continuous_toCircle ψ0 h1 hψ
  have hψ1 : ψ ≠ 1 := by
    obtain ⟨w, hw0, hw1⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation k)
    have hno : w⁻¹ ∉ 𝒪[k] := by
      intro h
      have h' : valuation k w⁻¹ ≤ 1 := h
      rw [map_inv₀] at h'
      have hv0 : valuation k w ≠ 0 := (Valuation.ne_zero_iff _).2 hw0
      have := (one_lt_inv₀ (zero_lt_iff.2 hv0)).2 hw1
      exact absurd h' (not_le.2 this)
    have := mt (hcond w⁻¹).1 hno
    push_neg at this
    obtain ⟨y, -, hy⟩ := this
    intro he
    apply hy
    have := congrArg (fun χ : AddChar k Circle => ((χ (w⁻¹ * y) : Circle) : ℂ)) he
    simpa [hψdef, coe_toCircle] using this

  let toM : (κ → k) → Matrix κ Unit k := fun x i _ => x i
  let frM : Matrix κ Unit k → (κ → k) := fun t i => t i ()
  have hto : Continuous toM := by fun_prop
  have hfr : Continuous frM := by fun_prop
  have hft : ∀ t, toM (frM t) = t := fun t => by funext i j; rfl
  let e : Matrix κ Unit k ≃ₜ (κ → k) :=
    { toFun := frM, invFun := toM, left_inv := hft, right_inv := fun x => rfl,
      continuous_toFun := hfr, continuous_invFun := hto }
  have SBto : ∀ φ : (κ → k) → ℂ, φ ∈ GlobalTheory.WeilM.SB (κ → k) → (fun t => φ (frM t)) ∈ GlobalTheory.SplitWeil.SB (Matrix κ Unit k) :=
    fun φ hφ => ⟨hφ.1.comp_continuous hfr, hφ.2.comp_homeomorph e⟩
  let W' : Submodule ℂ (Matrix κ Unit k → ℂ) := W.comap (LinearMap.funLeft ℂ ℂ toM)
  have mem' : ∀ Φ, Φ ∈ W' ↔ (fun x => Φ (toM x)) ∈ W := fun Φ => Iff.rfl
  have hW' : W' ≤ GlobalTheory.SplitWeil.SB (Matrix κ Unit k) := by
    intro Φ hΦ
    have := SBto _ (hW ((mem' Φ).1 hΦ))
    simpa only [hft] using this
  have key := GlobalTheory.IrredSB.sb_irreducible k κ Unit ψ hψc hψ1 W' hW'
    (fun Φ hΦ x _ => by
      rw [mem']
      have := hT _ ((mem' Φ).1 hΦ) (frM x)
      have hv : ∀ v, toM (v + frM x) = toM v + x := fun v => by
        funext i j
        cases j
        rfl
      show (fun v => Φ (toM v + x)) ∈ W
      simpa only [hv] using this)
    (fun Φ hΦ b _ => by
      rw [mem']
      have := hM _ ((mem' Φ).1 hΦ) (fun i => b i ())
      have hs : ∀ v, (∑ r, ∑ q, b r q * toM v r q) = v ⬝ᵥ (fun i => b i ()) := fun v => by
        rw [dotProduct]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Fintype.sum_unique]
        exact mul_comm _ _
      show (fun v => ((ψ (∑ r, ∑ q, b r q * toM v r q) : Circle) : ℂ) * Φ (toM v)) ∈ W
      simp only [hs]
      exact this)
    (fun t => φ₀ (frM t)) ((mem' _).2 h0) (by
      intro h
      apply hne
      funext x
      exact congrFun h (toM x))
  refine le_antisymm hW fun φ hφ => ?_
  · have : (fun t => φ (frM t)) ∈ W' := key ▸ SBto φ hφ
    exact (mem' _).1 this
end GlobalTheory.IrredSBVec
