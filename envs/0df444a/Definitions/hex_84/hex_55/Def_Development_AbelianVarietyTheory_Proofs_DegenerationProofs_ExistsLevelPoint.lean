-- Prove2me | Definitions.hex_84.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLevelPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLevelPoint
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T07:50:06.217073+00:00
-- url     : https://prove2.me/theorems/84551c50-8e8b-565f-8381-8896d457368b
-- title:
--   Exists Level Point
-- statement:
--   Definitions and structural lemmas for Exists Level Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLevelPoint.lean

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_c4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteValues
import Definitions.hex_cb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestFieldFiniteOverPadicStatement
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAddExtension
import Theorems.hex_06.hex_f8.Thm_GlobalTheory_ZH_mem_OO_iff
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
noncomputable section
namespace GlobalTheory.ZH.IntegralSum
open GlobalTheory.FormalValue Filter Topology ReciprocityTheory.ChartRestriction.G.DVR
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable {ρ : S.Real} {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} (u : ρ.UTest p y₀)
theorem exists_lev_norm : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ e, ∀ x ∈ u.lev e, ‖(x : PadicAlgCl p)‖ ≤ r ^ (e + 1) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible u.V
  refine ⟨‖(u.j π : PadicAlgCl p)‖, norm_nonneg _, ?_, fun e x hx => ?_⟩
  · by_contra h
    have h0 : algebraMap u.V (FractionRing u.V) π ≠ 0 := fun h₀ =>
      hπ.ne_zero (IsFractionRing.injective u.V (FractionRing u.V) (h₀.trans (map_zero _).symm))
    obtain ⟨z, hz⟩ := (u.norm_le (algebraMap u.V _ π)⁻¹).1 (by
      rw [map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ (not_lt.1 h))
    refine hπ.not_isUnit (IsUnit.of_mul_eq_one z (IsFractionRing.injective u.V (FractionRing u.V) ?_))
    rw [map_mul, hz, map_one, mul_inv_cancel₀ h0]
  · rw [ThetaSys.Real.UTest.lev, hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton'] at hx
    obtain ⟨a, rfl⟩ := hx
    rw [map_pow]
    show ‖(a : PadicAlgCl p) * (u.j π : PadicAlgCl p) ^ (e + 1)‖ ≤ _
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) ((mem_OO_iff _).1 a.2)
theorem lev_ne_top (e : ℕ) : u.lev e ≠ ⊤ := fun h => by
  obtain ⟨r, h0, h1, h2⟩ := exists_lev_norm u
  have := h2 e 1 (h ▸ trivial)
  have h3 : r ^ (e + 1) < 1 := pow_lt_one₀ h0 h1 (Nat.succ_ne_zero e)
  simp only [OneMemClass.coe_one, norm_one] at this
  linarith
instance nontrivial_lev (e : ℕ) : Nontrivial (OO p ⧸ u.lev e) := Ideal.Quotient.nontrivial_iff.2 (lev_ne_top u e)
instance isLocalRing_lev (e : ℕ) : IsLocalRing (OO p ⧸ u.lev e) :=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
instance isLocalHom_lev (e : ℕ) : IsLocalHom (Ideal.Quotient.mk (u.lev e)) :=
  IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
theorem lev_succ_le (e : ℕ) : u.lev (e + 1) ≤ u.lev e :=
  Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_succ _))
section
variable (c : Sp (OO p) ⟶ u.G.left) (b₀ : Sp (OO p) ⟶ u.D.toPre.P.A.left)
  (ce : ∀ e, Sp (OO p ⧸ u.lev e) ⟶ (thickObj u.V (IsLocalRing.maximalIdeal u.V) e u.G).left)
  (hce : ∀ e, ce e ≫ fGl (IsLocalRing.maximalIdeal u.V) u.G e = spMap (Ideal.Quotient.mk (u.lev e)) ≫ c)
  (hbe : ∀ e, ce e ≫ pGl u.U.toUnifPre e = spMap (Ideal.Quotient.mk (u.lev e)) ≫ b₀)
  {jL : u.U.LG.L.ι} {jM : u.D.toPre.P.L.ι} (hL : ⊤ ≤ c ⁻¹ᵁ u.U.LG.L.U jL) (hM : ⊤ ≤ b₀ ⁻¹ᵁ u.D.toPre.P.L.U jM)
include hce hbe hL hM
end
end GlobalTheory.ZH.IntegralSum
end


