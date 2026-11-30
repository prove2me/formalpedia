-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.not_unitAt_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:36:04.918147+00:00
-- url     : https://prove2.me/submissions/526331a9-3bbb-4dd3-a10d-7e91c1b6b1dd

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_a1.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_regAt_isLocalRing_isFractionRing_stalk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
variable {ξ}
namespace GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
theorem _root_.solution (hξ : IsCptGen ξ) {p : Cpt ξ} {a b : Ω} (ha : a ∈ regAt ξ p) (hb : b ∈ regAt ξ p)
    (hna : ¬ unitAt ξ p a) (hnb : ¬ unitAt ξ p b) : ¬ unitAt ξ p (a + b) := by
  haveI : IsLocalRing (regAt ξ p) := (regAt_isLocalRing_isFractionRing_stalk X Ω ξ hξ p).1
  have key : ∀ {c : Ω} (hc : c ∈ regAt ξ p), IsUnit (⟨c, hc⟩ : regAt ξ p) ↔ unitAt ξ p c := by
    intro c hc
    constructor
    · rintro ⟨u, hu⟩
      have hu1 : ((u : regAt ξ p) : Ω) = c := congrArg Subtype.val hu
      have h1 : ((u : regAt ξ p) : Ω) * (((u⁻¹ : (regAt ξ p)ˣ) : regAt ξ p) : Ω) = 1 := by
        rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
      have hc0 : c ≠ 0 := by
        intro h0
        rw [hu1, h0, zero_mul] at h1
        exact zero_ne_one h1
      refine ⟨hc0, hc, ?_⟩
      have : c⁻¹ = (((u⁻¹ : (regAt ξ p)ˣ) : regAt ξ p) : Ω) := by
        rw [hu1] at h1
        exact (eq_inv_of_mul_eq_one_right h1).symm
      rw [this]
      exact Subtype.property _
    · rintro ⟨h0, -, hi⟩
      exact IsUnit.of_mul_eq_one ⟨c⁻¹, hi⟩ (Subtype.ext (by simp [h0]))
  intro hab
  have hsum : IsUnit ((⟨a, ha⟩ : regAt ξ p) + ⟨b, hb⟩) := (key ((regAt ξ p).add_mem ha hb)).2 hab
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with h | h
  · exact hna ((key ha).1 h)
  · exact hnb ((key hb).1 h)
end GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
