-- Prove2me | Definitions.hex_60.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRangeOfCls
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRangeOfCls
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:06:07.148817+00:00
-- url     : https://prove2.me/theorems/606f6ee6-4ac7-56fd-a065-d43e5631ece1
-- title:
--   Mem Range Of Cls
-- statement:
--   Definitions and structural lemmas for Mem Range Of Cls, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemRangeOfCls.lean

import Mathlib
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
import Theorems.hex_a2.hex_01.Thm_GlobalTheory_BetaAdd_exists_coord
import Theorems.hex_5f.hex_b4.Thm_GlobalTheory_PsiCoordLocal_ne_zero_of_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.LocM.Bdy
section Algebra
variable (R : Type) [CommRing R] [IsDomain R]
abbrev intUnits : Subgroup (FractionRing R)ˣ := (Units.map (algebraMap R (FractionRing R)).toMonoidHom).range
abbrev Cls : Type := (FractionRing R)ˣ ⧸ intUnits R
variable {R}
def toK (r : R) (h : r ≠ 0) : (FractionRing R)ˣ :=
  Units.mk0 (algebraMap R _ r) ((map_ne_zero_iff _ (IsFractionRing.injective R _)).2 h)
theorem cls_pow_eq_one [IsIntegrallyClosed R] {n : ℕ} (hn : n ≠ 0) (c : Cls R) (h : c ^ n = 1) : c = 1 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  have h' : x ^ n ∈ intUnits R := (QuotientGroup.eq_one_iff _).1 ((QuotientGroup.mk_pow _ _ _).trans h)
  obtain ⟨u, hu⟩ := h'
  have key : ∀ (y : (FractionRing R)ˣ) (v : Rˣ), Units.map (algebraMap R (FractionRing R)).toMonoidHom v = y ^ n →
      ∃ a : R, algebraMap R _ a = (y : FractionRing R) := fun y v hv => by
    refine IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.of_pow (Nat.pos_of_ne_zero hn) ?_)
    have := congrArg Units.val hv
    rw [Units.val_pow_eq_pow_val] at this
    rw [← this]
    exact isIntegral_algebraMap
  obtain ⟨a, ha⟩ := key x u hu
  obtain ⟨b, hb⟩ := key x⁻¹ u⁻¹ (by rw [map_inv, hu, inv_pow])
  have hab : a * b = 1 := IsFractionRing.injective R (FractionRing R) (by rw [map_mul, ha, hb, map_one, Units.mul_inv])
  exact (QuotientGroup.eq_one_iff _).2 ⟨⟨a, b, hab, by rw [mul_comm, hab]⟩, Units.ext ha⟩
instance [IsIntegrallyClosed R] : IsMulTorsionFree (Cls R) where
  pow_left_injective n hn a b h := by
    have : (a * b⁻¹) ^ n = 1 := by rw [mul_pow, inv_pow, show a ^ n = b ^ n from h, mul_inv_cancel]
    exact mul_inv_eq_one.1 (cls_pow_eq_one hn _ this)
end Algebra
section Coord
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
variable (Dg : DegData R (maximalIdeal R))
def coord (χ : Dg.toPre.X) : R := (GlobalTheory.BetaAdd.exists_coord Dg χ).choose
theorem coord_spec (χ : Dg.toPre.X) : PsiCoord Dg.toPre χ (coord Dg χ) := (GlobalTheory.BetaAdd.exists_coord Dg χ).choose_spec
theorem coord_ne (χ : Dg.toPre.X) : coord Dg χ ≠ 0 := GlobalTheory.PsiCoordLocal.ne_zero_of_coord (coord_spec Dg χ)
def psiCls (χ : Dg.toPre.X) : Cls R := (toK (coord Dg χ) (coord_ne Dg χ) : (FractionRing R)ˣ)
def tauCls (a b : Dg.toPre.X) : Cls R := psiCls Dg (a + b) * (psiCls Dg a)⁻¹ * (psiCls Dg b)⁻¹
structure IsReading (O : Type) [Ring O] [StarRing O] [Module O Dg.toPre.X]
    (t : Dg.toPre.X → Dg.toPre.X → (FractionRing R)ˣ) : Prop where
  add_left : ∀ a a' b, t (a + a') b = t a b * t a' b
  symm : ∀ a b, t a b = t b a
  bal : ∀ (x : O) a b, t (x • a) b = t a (star x • b)
  coord : ∀ a b ra rb rab, PsiCoord Dg.toPre a ra → PsiCoord Dg.toPre b rb → PsiCoord Dg.toPre (a + b) rab →
    ∃ u : Rˣ, (t a b : FractionRing R) * algebraMap R _ (ra * rb * u) = algebraMap R _ rab
variable {Dg}
end Coord
end GlobalTheory.LocM.Bdy


