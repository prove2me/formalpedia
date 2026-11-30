-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CptInputs.orders_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:03:30.167598+00:00
-- url     : https://prove2.me/submissions/55586c9b-8cc6-4ffd-98df-6b1853288520

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_9c.hex_3d.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CompactConjugacyDomainLocal
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Flat.CptInputs
namespace GlobalTheory.CompanionTheory.Ar.Flat.CptInputs
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) {F' : Type} [Field F']
    [NumberField F'] (ψ : F' →+* Ω) {a : F'} (ha : a ≠ 0) {e : Ω} (he : e ≠ 0) :
    ∃ r : HeightOneSpectrum (𝓞 F') →₀ ℚ, (∀ v, r v = (-WithZero.log (v.valuation F' a) : ℤ)) ∧
      ∀ (v : HeightOneSpectrum (𝓞 F')) (π : F'), v.valuation F' π = WithZero.exp (-1 : ℤ) →
        ∃ (m : ℕ) (k : ℤ), 0 < m ∧ (k : ℚ) = m * r v ∧ ∀ p : Cpt ξ,
          (∀ b : F', v.valuation F' b ≤ 1 → ψ b ∈ regAt ξ p) →
          OrderAt (fun p => Submodule.span (regAt ξ p) {e} : Lat ξ Ω) (ψ a * e) (ψ π) m k p := by
  have hfin : (Function.support fun v : HeightOneSpectrum (𝓞 F') =>
      ((-WithZero.log (v.valuation F' a) : ℤ) : ℚ)).Finite := by
    refine ((HeightOneSpectrum.Support.finite (𝓞 F') a).union
      (HeightOneSpectrum.Support.finite (𝓞 F') a⁻¹)).subset fun v hv => ?_
    by_contra hn
    simp only [HeightOneSpectrum.Support, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, map_inv₀] at hn
    have h0 : 0 < v.valuation F' a := zero_lt_iff.2 (by simpa using ha)
    have : v.valuation F' a = 1 := le_antisymm hn.1 ((inv_le_one₀ h0).1 hn.2)
    exact hv (by simp [this])
  refine ⟨Finsupp.ofSupportFinite _ hfin, fun _ => rfl, fun v π hπ =>
    ⟨1, -WithZero.log (v.valuation F' a), one_pos, by rw [Nat.cast_one, one_mul]; rfl, fun p hp => ?_⟩⟩
  have hπ0 : π ≠ 0 := by rintro rfl; simp at hπ; exact WithZero.exp_ne_zero hπ.symm
  have hu : v.valuation F' (a / π ^ (-WithZero.log (v.valuation F' a))) = 1 := by
    rw [map_div₀, map_zpow₀, hπ, ← WithZero.exp_zsmul]
    simp only [smul_eq_mul, mul_neg, mul_one, neg_neg]
    rw [WithZero.exp_log (by simpa using ha), div_self (by simpa using ha)]
  refine ⟨e, ψ a, he, rfl, rfl, ?_⟩
  rw [pow_one, ← map_zpow₀, ← map_div₀]
  exact ⟨(map_ne_zero ψ).2 (div_ne_zero ha (zpow_ne_zero _ hπ0)), hp _ hu.le,
    by rw [← map_inv₀]; exact hp _ (by rw [map_inv₀, hu, inv_one])⟩
end GlobalTheory.CompanionTheory.Ar.Flat.CptInputs
