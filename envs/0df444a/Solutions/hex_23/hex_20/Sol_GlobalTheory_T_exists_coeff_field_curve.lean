-- Prove2me | solution 1 for GlobalTheory.T.exists_coeff_field_curve
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:32:08.421134+00:00
-- url     : https://prove2.me/submissions/46833ed0-170e-4faf-abcd-4cf83d285c22

import Mathlib
import Definitions.hex_19.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffFieldCurve
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_14.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffFieldCurveStatement
import Theorems.hex_0b.hex_4b.Thm_GlobalTheory_CompRat_Weber_fixesCurve_of_weber
import Theorems.hex_79.hex_3e.Thm_GlobalTheory_FieldSize_weberSet_finite_algebraic_permuted
import Theorems.hex_30.hex_f4.Thm_GlobalTheory_FinalJoin_CurveField_exists_periodPair
import Theorems.hex_b9.hex_23.Thm_GlobalTheory_T_fixesCurve_mul_coprime
import Theorems.hex_d0.hex_7a.Thm_GlobalTheory_WeberField_invariant_isAlgebraic
import Theorems.hex_8b.hex_b1.Thm_GlobalTheory_WeberFixed_weber_fixed
import Theorems.hex_57.hex_50.Thm_GlobalTheory_WeberFixed_zeta_fixed
import Theorems.hex_7f.hex_c8.Thm_P2M_GlobalTheory_CompRat_Weber_g__ne_zero_5a5c069a1462
import Theorems.hex_f4.hex_38.Thm_P2M_GlobalTheory_CompRat_Weber_g__ne_zero_7cabba4c4f0e
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
namespace GlobalTheory.DeepCoeff
open GlobalTheory.WeierstrassCurve GlobalTheory.UnifCoord GlobalTheory.PeriodicWeierstrass PeriodPair GlobalTheory.CompRat.Weber GlobalTheory.FieldSize GlobalTheory.WeberFixed
theorem exists_coeff_unramified : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (l l₂ : Level H) (c : Coeff l) (n p : ℕ), p.Prime → ¬ p ∣ n → Nat.Coprime l.M n → l₂.M = l.M * n → l₂.A = 1 → l.GoodAt p → CurveOver H c.F l.M → ∃ c' : Coeff l₂, c.F ≤ c'.F ∧ CurveOver H c'.F l₂.M ∧ ∀ τ : ℂ ≃+* ℂ, (∀ x ∈ c.F, τ x = x) → (∀ x ∈ c'.F, τ x ∈ c'.F) ∧ ∀ A : ValuationSubring ℂ, (p : ℂ) ∈ A.nonunits → (∀ x : ℂ, IsAlgebraic ℚ x → x ∈ A → τ x - x ∈ A.nonunits) → ∀ x ∈ c'.F, τ x = x := by
  intro E _ _ _ H l l₂ c n p hp hpn hco hM hA hgood hcurve
  obtain ⟨L, hL⟩ := GlobalTheory.FinalJoin.CurveField.exists_periodPair H
  have h3 := l₂.three_le
  have hN : 0 < l₂.M := by omega
  have hN0 : (l₂.M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  obtain ⟨hfin, halg, hperm⟩ := weberSet_finite_algebraic_permuted L l₂.M hN (g₂_ne_zero H L hL) (g₃_ne_zero H L hL)
  have hζ : IsPrimitiveRoot (zeta l₂.M) l₂.M := Complex.isPrimitiveRoot_exp _ hN.ne'
  let S : Set ℂ := insert (zeta l₂.M) (weberSet L l₂.M)
  have := (hfin.insert (zeta l₂.M)).to_subtype
  have hS : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) := by
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro x (rfl | hx)
    · exact (hζ.isIntegral hN).tower_top
    · exact (halg (GlobalTheory.WeberField.invariant_isAlgebraic H L hL) x hx).isIntegral
  have := c.fin
  let F := c.F ⊔ IntermediateField.adjoin ℚ S
  have hl : c.F ≤ F := le_sup_left
  have hr : ∀ x ∈ S, x ∈ F := fun x hx => le_sup_right (a := c.F) (IntermediateField.subset_adjoin ℚ S hx)
  have hrt : H.rt0 ∈ c.F := c.le (IntermediateField.subset_adjoin _ _ (by simp))
  have hle : ∀ K : IntermediateField ℚ ℂ, c.F ≤ K → S ⊆ K → F ≤ K := fun K h₁ h₂ =>
    sup_le h₁ (IntermediateField.adjoin_le_iff.2 h₂)
  refine ⟨⟨F, inferInstance, fun τ a => hl (c.conj τ a), ?_, ?_⟩, hl, fun τ hτ => ?_, fun τ hτ => ⟨?_, ?_⟩⟩
  · rw [Level.M', hA, Nat.lcm_one_right]
    exact hr _ (.inl rfl)
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro x (rfl | rfl)
    · exact hl hrt
    · rw [hA, show zeta 1 = 1 by simp [zeta]]
      exact one_mem F
  · exact fixesCurve_of_weber E H L _ hN hL τ (hτ _ (hl hrt)) (hτ _ (hr _ (.inr (.inl rfl))))
      fun s hs => hτ _ (hr _ (.inr (.inr ⟨_, (hL _).2 ⟨s, rfl⟩, hs, rfl⟩)))
  · have hj := weber_fixed H L hL (hcurve τ hτ) _ (.inl rfl)
    refine hle (preimageField τ F) (fun x hx => ?_) ?_
    · show τ x ∈ F
      rw [hτ x hx]
      exact hl hx
    rintro x (rfl | rfl | ⟨z, hz, hz', rfl⟩)
    · show τ (zeta l₂.M) ∈ F
      have : NeZero l₂.M := ⟨hN.ne'⟩
      obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one (ξ := τ (zeta l₂.M)) (by rw [← map_pow, hζ.pow_eq_one, map_one])
      rw [← hk]
      exact pow_mem (hr _ (.inl rfl)) _
    · show τ _ ∈ F
      rw [hj]
      exact hr _ (.inr (.inl rfl))
    · show τ _ ∈ F
      obtain ⟨t, h₁, h₂, h₃⟩ := hperm τ hj (z / l₂.M) (by rwa [mul_div_cancel₀ _ hN0]) hz'
      rw [h₃]
      have e : l₂.M * t / l₂.M = t := mul_div_cancel_left₀ _ hN0
      exact hr _ (.inr (.inr ⟨_, h₁, by rwa [e], by rw [e]⟩))
  · intro A hpA hin
    have hfix : FixesCurve H τ l₂.M := hM ▸ GlobalTheory.T.fixesCurve_mul_coprime E H l.M n p A τ hp hpA hpn hco hgood (hcurve τ hτ) hin
    let K : IntermediateField ℚ ℂ :=
      ((τ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => by
        show τ (algebraMap ℚ ℂ q) = algebraMap ℚ ℂ q
        simp
    refine hle K hτ ?_
    rintro x (rfl | hx)
    · exact zeta_fixed H (by omega) hfix
    · exact weber_fixed H L hL hfix x hx
end GlobalTheory.DeepCoeff
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompRat
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (l l₂ : Level H) (c : Coeff l) (n p : ℕ), p.Prime → ¬ p ∣ n → Nat.Coprime l.M n → l₂.M = l.M * n → l₂.A = 1 → l.GoodAt p → CurveOver H c.F l.M → ∃ c' : Coeff l₂, c.F ≤ c'.F ∧ CurveOver H c'.F l₂.M ∧ ∀ τ : ℂ ≃+* ℂ, (∀ x ∈ c.F, τ x = x) → (∀ x ∈ c'.F, τ x ∈ c'.F) ∧ ∀ A : ValuationSubring ℂ, (p : ℂ) ∈ A.nonunits → (∀ x : ℂ, IsAlgebraic ℚ x → x ∈ A → τ x - x ∈ A.nonunits) → ∀ x ∈ c'.F, τ x = x := by
  first | exact @GlobalTheory.DeepCoeff.exists_coeff_unramified | exact GlobalTheory.DeepCoeff.exists_coeff_unramified | (intros; apply GlobalTheory.DeepCoeff.exists_coeff_unramified <;> assumption)
