-- Prove2me | solution 1 for GlobalTheory.CuspCentre.mem_zGam_principal_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:48:53.637553+00:00
-- url     : https://prove2.me/submissions/824edeb8-e62f-4816-af74-bcb35923c616

import Mathlib
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZMatEInjective
import Definitions.hex_c6.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIntExtension
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_eb.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NormConst
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_14.hex_fb.Def_Formalism_LocalToGlobal_ProjectiveLattices_RdOrbIntOfLatZ
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_53.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__ExistsNormTensor_9eff20d6b37353d0
import Definitions.hex_39.hex_bd.Def_Development_AbelianVarietyTheory_Statements_HyperbolicHypotheses_HypothesesInhabitedHyperbolic
import Definitions.hex_d3.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemPrincipalCongruenceInterCuspCentreIff
import Theorems.hex_b4.hex_b3.Thm_GlobalTheory_CuspCentre_zMatE_congr_of_entries
import Theorems.hex_ec.hex_cc.Thm_GlobalTheory_CuspCentre_zMatE_unitary
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_a4.hex_b1.Thm_GlobalTheory_SatDual_pairing_pseudoBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Frames GlobalTheory.FrameUnif
open scoped Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.CuspCentre
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r ρ : ℕ}
namespace GlobalTheory.CuspCentre
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (r ρ : ℕ) (X : Data E r) (N : ℕ) (D : Datum H) (φ : D.La →ₗ[𝓞 E] (Fin r → E)) (cu : FJ.CuspFD X ρ) (cc' : Fin ρ → FractionalIdeal (𝓞 E)⁰ E), LinearMap.range φ = X.Λ → (Function.Injective φ ∧ Submodule.span E (Set.range φ) = ⊤ ∧ (∀ a b, cc (X.Gm a b) = X.Gm b a) ∧ X.Gm.det ≠ 0 ∧ ∀ x y, ((D.EF x y : ℤ) : ℚ) = Algebra.trace ℚ E (-X.ξ0 * herm X.Gm (φ x) (φ y))) → (∀ γ : GL (Fin r) E, γ ∈ X.Γ ↔ IsUStab X.Gm X.Λ γ ∧ ∀ v ∈ X.Λ, ∃ w ∈ X.Λ, (γ : Matrix (Fin r) (Fin r) E) *ᵥ v = v + N • w) → (∀ a : Fin ρ → E, (∑ b, a b • cu.e b) ∈ X.Λ ↔ ∀ b, a b ∈ cc' b) → ∀ β, β ∈ FJ.zGam X cu ↔ FJ.IsSkew β ∧ ∀ a b (y : E), (∀ a' ∈ cc' b, ∃ n : ℤ, Algebra.trace ℚ E (y * cc a') = n) → ∃ z ∈ cc' a, β a b / X.ξ0 * y = (N : E) * z := by
  intro E _ _ _ H r ρ X N D φ cu c hΛ hφ hΓ hc β
  have hsd := GlobalTheory.SatDual.pairing_pseudoBasis E H D r (-X.ξ0) X.Gm φ ρ cu.e c
    (by rw [cc_neg', X.ξ0_im]) hφ cu.ind (by rw [hΛ]; exact hc)
  have hd : ∀ v ∈ X.Λ, ∀ b, ∀ a' ∈ c b, ∃ n : ℤ,
      Algebra.trace ℚ E (-X.ξ0 * herm X.Gm v (cu.e b) * cc a') = n := by
    intro v hv
    rw [← hΛ] at hv
    obtain ⟨x, rfl⟩ := hv
    exact (hsd fun b => -X.ξ0 * herm X.Gm (φ x) (cu.e b)).1 ⟨x, fun _ => rfl⟩
  have h0 := X.ξ0_ne
  constructor
  · rintro ⟨hs, γ, hγ, e⟩
    refine ⟨hs, fun a b y hy => ?_⟩
    obtain ⟨x, hx⟩ := (hsd (Pi.single b y)).2 (by
      intro b' a' ha'
      by_cases hb : b' = b
      · subst hb
        simpa using hy a' ha'
      · exact ⟨0, by simp [Pi.single_eq_of_ne hb]⟩)
    obtain ⟨w, hw, hw'⟩ := ((hΓ γ).1 hγ).2 (φ x) (hΛ ▸ ⟨x, rfl⟩)
    rw [e, zMatE_mulVec, add_right_inj] at hw'
    have h1 : ∀ a, ∑ b', β a b' * herm X.Gm (φ x) (cu.e b') = -(β a b / X.ξ0 * y) := by
      intro a
      rw [Finset.sum_eq_single b]
      · have h2 := hx b
        rw [Pi.single_eq_same] at h2
        rw [← h2]
        field_simp
      · intro b' _ hb'
        have h2 := hx b'
        rw [Pi.single_eq_of_ne hb', mul_eq_zero, neg_eq_zero] at h2
        rw [h2.resolve_left h0, mul_zero]
      · simp
    simp only [h1] at hw'
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      rw [zero_smul] at hw'
      have h3 := Fintype.linearIndependent_iff.1 cu.ind _ hw' a
      exact ⟨0, FractionalIdeal.zero_mem _, by rw [mul_zero]; exact neg_eq_zero.1 h3⟩
    · have hN' : (N : E) ≠ 0 := by exact_mod_cast hN.ne'
      have h3 : ∑ a, ((N : E)⁻¹ * (β a b / X.ξ0 * y)) • cu.e a = -w := by
        have h4 : w = (N : E)⁻¹ • (N • w) := by
          rw [← Nat.cast_smul_eq_nsmul E, smul_smul, inv_mul_cancel₀ hN', one_smul]
        rw [h4, ← hw', Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_smul, ← neg_smul, mul_neg, neg_neg]
      refine ⟨_, (hc _).1 (h3 ▸ X.Λ.neg_mem hw) a, ?_⟩
      rw [mul_inv_cancel_left₀ hN']
  · rintro ⟨hs, hβ⟩
    have h1 := zMatE_congr_of_entries X N cu c hd hc β hβ
    have h2 := zMatE_congr_of_entries X N cu c hd hc (-β) (by
      intro a b y hy
      obtain ⟨z, hz, hz'⟩ := hβ a b y hy
      refine ⟨-z, (c a : Submodule (𝓞 E) E).neg_mem hz, ?_⟩
      rw [Matrix.neg_apply, neg_div, neg_mul, hz', mul_neg])
    have hm : FJ.zMatE X cu.e β * FJ.zMatE X cu.e (-β) = 1 := by
      rw [← zMatE_add, add_neg_cancel, zMatE_zero]
    have hm' : FJ.zMatE X cu.e (-β) * FJ.zMatE X cu.e β = 1 := by
      rw [← zMatE_add, neg_add_cancel, zMatE_zero]
    refine ⟨hs, ⟨_, _, hm, hm'⟩, (hΓ _).2 ⟨⟨zMatE_unitary X cu β hs, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩, h1⟩, rfl⟩
    · obtain ⟨w, hw, hw'⟩ := h1 x hx
      change FJ.zMatE X cu.e β *ᵥ x ∈ X.Λ
      rw [hw']
      exact X.Λ.add_mem hx (nsmul_mem hw N)
    · obtain ⟨w, hw, hw'⟩ := h2 _ hx
      change FJ.zMatE X cu.e β *ᵥ x ∈ X.Λ at hx
      change FJ.zMatE X cu.e (-β) *ᵥ (FJ.zMatE X cu.e β *ᵥ x) = FJ.zMatE X cu.e β *ᵥ x + _ at hw'
      rw [Matrix.mulVec_mulVec, hm', Matrix.one_mulVec] at hw'
      rw [hw']
      exact X.Λ.add_mem hx (nsmul_mem hw N)
end GlobalTheory.CuspCentre
