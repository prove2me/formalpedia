-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LineDefect.norm_mul_h_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:49:17.282802+00:00
-- url     : https://prove2.me/submissions/2952d9b7-1ffd-4b14-9c13-3c6855ad0f5f

import Mathlib
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_72.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionNormIsomorphicLines
import Theorems.hex_7e.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_LineDefect_map_aeval_int
import Theorems.hex_ff.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_LineDefect_prod_cross
import Theorems.hex_4c.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_LineDefect_aeval_ne_zero_of_form
import Theorems.hex_8e.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_LineDefect_core
import Theorems.hex_9d.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_specializes
import Theorems.hex_36.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_ValHom_exists_valAt_hom
import Theorems.hex_1c.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_aeval_blockScale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LineDefect
open MvPolynomial AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
  GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
namespace GlobalTheory.CompanionTheory.Ar.LineDefect
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (y : (Σ k, ι k) → Ω) (A B : HermLine ι) (e₀ ρ t : Ω) (f g u v : MRing ι) (z : Spec (CommRingCat.of ℂ) ⟶ X) (w : (Σ k, ι k) → ℂ) (ν : ℝ), IsCptGen ξ → CoordsAt ξ y z w → e₀ ≠ 0 → IsLineIso (mCoordIdeal y) A.a B.a f g → aeval y f = ρ * aeval y g → SecNorm ξ y A e₀ z w t ν → SecNorm ξ y B (ρ * e₀) z w t ν → 0 < ν → u * f - v * g ∈ mCoordIdeal y → evC w u ≠ 0 → ‖evC w v‖ * B.h w = ‖evC w u‖ * A.h w := by
  intro X Ω _ ξ K _ ι _ y A B e₀ ρ t f g u v z w ν hξ hw he hiso hρ hA hB hν huv _
  obtain ⟨⟨α, γ, hf, hg, hd⟩, hfP, hgP, -⟩ := hiso
  obtain ⟨c, hc⟩ := hA.exists_chart
  have hz := hA.specializes
  obtain ⟨φ, hφ, -⟩ := ValHom.exists_valAt_hom X Ω ξ ℂ z hz hξ
  obtain ⟨a₁, ha₁, e₁⟩ := hA.2.2 c hc
  obtain ⟨a₂, ha₂, e₂⟩ := hB.2.2 c hc
  have hy : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => (hw.2 k (c k) (IsUnit.mk0 _ (hc k))).1
  choose q hq hq' using fun p : Σ k, ι k => (hw.2 p.1 (c p.1) (IsUnit.mk0 _ (hc p.1))).2 p.2
  choose m hm using fun p => (hφ _ _).1 (hq p)
  obtain ⟨m₁, hm₁⟩ := (hφ _ _).1 ha₁
  obtain ⟨m₂, hm₂⟩ := (hφ _ _).1 ha₂
  set r : (Σ k, ι k) → regAt ξ ⟨centre z, hz⟩ := fun p => ⟨_, m p⟩ with hrdef
  have hr : ∀ p, (r p : Ω) * y ⟨p.1, c p.1⟩ = y p := fun p => div_mul_cancel₀ _ (hy p.1)
  have hwr : ∀ p, w ⟨p.1, c p.1⟩ * φ (r p) = w p := fun p => by
    rw [hm p, mul_comm]
    exact (hq' p).symm
  have hyf : aeval y f ≠ 0 := aeval_ne_zero_of_form hf hfP
  have hyg : aeval y g ≠ 0 := aeval_ne_zero_of_form hg hgP
  have hρ0 : ρ ≠ 0 := fun h => hyf (by rw [hρ, h, zero_mul])
  have hscale : ∀ {s : MRing ι} {d : K → ℕ}, IsMultiHomog s d →
      aeval y s = (∏ k, y ⟨k, c k⟩ ^ d k) * (aeval r s : regAt ξ ⟨centre z, hz⟩) := by
    intro s d hs
    have h1 := aeval_blockScale hs (fun k => y ⟨k, c k⟩) fun p => (r p : Ω)
    have e : (fun p : Σ k, ι k => y ⟨p.1, c p.1⟩ * (r p : Ω)) = y :=
      funext fun p => (mul_comm _ _).trans (hr p)
    rw [e] at h1
    rw [h1]
    congr 1
    exact (map_aeval_int (regAt ξ ⟨centre z, hz⟩).subtype r s).symm
  have hF := hscale hf
  have hG := hscale hg
  have hQα : (∏ k, y ⟨k, c k⟩ ^ α k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hy k)
  have hQγ : (∏ k, y ⟨k, c k⟩ ^ γ k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hy k)
  have hPA : (∏ k, y ⟨k, c k⟩ ^ A.a k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hy k)
  have hPB : (∏ k, y ⟨k, c k⟩ ^ B.a k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hy k)
  have hP := prod_cross (fun k => y ⟨k, c k⟩) hy hd
  have hGne : aeval r g ≠ 0 := fun h => hyg (by rw [hG, h]; simp)
  have hs : (⟨_, m₂⟩ : regAt ξ ⟨centre z, hz⟩) * aeval r f = ⟨_, m₁⟩ * aeval r g := by
    apply Subtype.ext
    rw [Subring.coe_mul, Subring.coe_mul]
    change t / ((∏ k, y ⟨k, c k⟩ ^ B.a k) * (ρ * e₀)) * _ = t / ((∏ k, y ⟨k, c k⟩ ^ A.a k) * e₀) * _
    have hFG := hρ
    rw [hF, hG] at hFG
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hPB (mul_ne_zero hρ0 he))
      (mul_ne_zero hPA he)]
    have key : ((aeval r f : regAt ξ ⟨centre z, hz⟩) : Ω) * (∏ k, y ⟨k, c k⟩ ^ A.a k) =
        ((aeval r g : regAt ξ ⟨centre z, hz⟩) : Ω) * (∏ k, y ⟨k, c k⟩ ^ B.a k) * ρ :=
      mul_right_cancel₀ hQγ (by
        linear_combination ((aeval r f : regAt ξ ⟨centre z, hz⟩) : Ω) * hP + (∏ k, y ⟨k, c k⟩ ^ B.a k) * hFG)
    linear_combination (t * e₀) * key
  have hcore := core (φ := φ) hy hr hwr hf hg hGne huv hs
  rw [hm₁, hm₂] at hcore
  have hn := congrArg norm hcore
  simp only [norm_mul, norm_prod, norm_pow] at hn
  have hNγ : (∏ k, ‖w ⟨k, c k⟩‖ ^ γ k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (norm_ne_zero_iff.2 (hc k))
  have hN := prod_cross (fun k => ‖w ⟨k, c k⟩‖) (fun k => norm_ne_zero_iff.2 (hc k)) hd
  refine mul_right_cancel₀ hNγ (mul_left_cancel₀ hν.ne' ?_)
  linear_combination (‖evC w v‖ * ∏ k, ‖w ⟨k, c k⟩‖ ^ γ k) * e₂ - (‖evC w u‖ * ∏ k, ‖w ⟨k, c k⟩‖ ^ γ k) * e₁ -
    (∏ k, ‖w ⟨k, c k⟩‖ ^ B.a k) * hn - (‖evC w u‖ * ‖a₁‖) * hN
end GlobalTheory.CompanionTheory.Ar.LineDefect
