-- Prove2me | Definitions.hex_ab.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdjointBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdjointBaseChange
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T07:08:13.06771+00:00
-- url     : https://prove2.me/theorems/abc113ca-17cc-5ee0-a5f0-602d97b3c15d
-- title:
--   Adjoint Base Change
-- statement:
--   Definitions and structural lemmas for Adjoint Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/AdjointBaseChange.lean

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ed.hex_22.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LbIsoLinComb
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_bb.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFibreAct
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
namespace GlobalTheory.PELPeriod
def tateIsoMap {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {k : Type} [Field k]
    {Q Q' : Type} [Group Q] [Group Q'] {act : 𝓞 E → Q → Q} {act' : 𝓞 E → Q' → Q'} {e : ℕ → Q → Q → kˣ → Prop}
    {e' : ℕ → Q' → Q' → kˣ → Prop} (I : TateIso D k Q act e) (ψ : Q ≃* Q')
    (ha : ∀ c y, ψ (act c y) = act' c (ψ y)) (he : ∀ n y y' c, e n y y' c → e' n (ψ y) (ψ y') c) :
    TateIso D k Q' act' e' where
  ζ := I.ζ
  ζ_prim := I.ζ_prim
  ζ_pow := I.ζ_pow
  ev n x := ψ (I.ev n x)
  add n x y := by rw [I.add, map_mul]
  lin n c x := by rw [I.lin, ha]
  ker n hn x := by rw [← I.ker n hn, map_eq_one_iff ψ ψ.injective]
  onto n hn x := by
    obtain ⟨x, rfl⟩ := ψ.surjective x
    rw [← map_pow, map_eq_one_iff ψ ψ.injective, I.onto n hn]
    simp only [ψ.injective.eq_iff]
  tower n m hn hm x := by rw [← map_pow, I.tower n m hn hm]
  isom n hn x y := he _ _ _ _ (I.isom n hn x y)
end GlobalTheory.PELPeriod


