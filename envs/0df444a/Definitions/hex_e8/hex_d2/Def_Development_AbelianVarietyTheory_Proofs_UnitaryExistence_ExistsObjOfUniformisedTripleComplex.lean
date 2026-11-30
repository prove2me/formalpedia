-- Prove2me | Definitions.hex_e8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsObjOfUniformisedTripleComplex
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsObjOfUniformisedTripleComplex
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T08:44:58.552175+00:00
-- url     : https://prove2.me/theorems/e8d2f8d0-fff9-434f-955f-da4b706b8ac9
-- title:
--   Exists Obj Of Uniformised Triple Complex
-- statement:
--   Definitions and structural lemmas for Exists Obj Of Uniformised Triple Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsObjOfUniformisedTripleComplex.lean

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_40.hex_aa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_InversionStatement
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_4a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LieMultIffFinrank
import Definitions.hex_e0.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfProper
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix nonZeroDivisors
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G.Key ReciprocityTheory.ChartRestriction.G.Key.Chi
namespace GlobalTheory.UnifObj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
def negZeta (n : ℕ) : ℂˣ := Units.mk0 (Complex.exp (-(2 * Real.pi * Complex.I) / n)) (Complex.exp_ne_zero _)
def tateExtend {D : Datum H} {k K : Type} [Field k] [Field K] (φ : k →+* K) {Q Q' : Type} [Group Q] [Group Q']
    {act : 𝓞 E → Q → Q} {act' : 𝓞 E → Q' → Q'} {w : ℕ → Q → Q → kˣ → Prop} {w' : ℕ → Q' → Q' → Kˣ → Prop}
    (I : TateIso D k Q act w) (j : Q →* Q') (hj : Function.Injective j)
    (htor : ∀ n : ℕ, 0 < n → ∀ y, y ^ n = 1 → ∃ x, j x = y) (hact : ∀ a x, j (act a x) = act' a (j x))
    (hw : ∀ n x y c, w n x y c → w' n (j x) (j y) (Units.map φ.toMonoidHom c)) : TateIso D K Q' act' w' where
  ζ n := Units.map φ.toMonoidHom (I.ζ n)
  ζ_prim n hn := (I.ζ_prim n hn).map_of_injective (Units.map_injective φ.injective)
  ζ_pow n m hn hm := by rw [← map_pow, I.ζ_pow n m hn hm]
  ev n a := j (I.ev n a)
  add n a b := by rw [I.add, map_mul]
  lin n c a := by rw [I.lin, hact]
  ker n hn a := by rw [← I.ker n hn, map_eq_one_iff j hj]
  onto n hn y := by
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := htor n hn y hy
      rw [← map_pow, map_eq_one_iff j hj] at hy
      obtain ⟨a, rfl⟩ := (I.onto n hn x).1 hy
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      rw [← map_pow, (I.onto n hn _).2 ⟨a, rfl⟩, map_one]
  tower n m hn hm a := by rw [← map_pow, I.tower n m hn hm]
  isom n hn a b := by
    rw [← map_zpow]
    exact hw _ _ _ _ (I.isom n hn a b)
end GlobalTheory.UnifObj


