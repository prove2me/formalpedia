-- Prove2me | solution 1 for GlobalTheory.LevelTied.four_le_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:18:19.897165+00:00
-- url     : https://prove2.me/submissions/dcd4e2b5-49a7-4e40-8ba6-187e912a4848

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_59.hex_50.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalvesFreeAndAdjoint
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeneralLinearGroupCharEqOneOfDetEqOne
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsClassicalLevelDataCoverSelfDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.LevelTied
open GlobalTheory.SW.Lev GlobalTheory.HalfPairing
variable {R Q : Type} [CommRing R] [AddCommGroup Q] [Module R Q] {I : Ideal R} {r : ℕ}
namespace GlobalTheory.LevelTied
theorem _root_.solution {S : Type} [CommRing S] [Finite S] (N : ℕ) (h2 : Odd N) (h3 : ¬ 3 ∣ N) (hN : (N : S) = 0)
    (𝔪 : Ideal S) (h : 𝔪.IsMaximal) : 4 ≤ Nat.card (S ⧸ 𝔪) := by
  haveI : Nontrivial (S ⧸ 𝔪) := Ideal.Quotient.nontrivial_iff.2 h.ne_top
  haveI : Finite (S ⧸ 𝔪) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  haveI : Fintype (S ⧸ 𝔪) := Fintype.ofFinite _
  have h1 : 1 < Nat.card (S ⧸ 𝔪) := Finite.one_lt_card
  have h0 : ((Nat.card (S ⧸ 𝔪) : ℕ) : S ⧸ 𝔪) = 0 := by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_card_eq_zero _
  have hN' : (N : S ⧸ 𝔪) = 0 := by rw [← map_natCast (Ideal.Quotient.mk 𝔪), hN, map_zero]
  by_contra hlt
  have hc : Nat.Coprime (Nat.card (S ⧸ 𝔪)) N := by
    have : Nat.card (S ⧸ 𝔪) = 2 ∨ Nat.card (S ⧸ 𝔪) = 3 := by omega
    rcases this with h | h <;> rw [h]
    · exact Nat.coprime_two_left.2 h2
    · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3
  have := hc.cast (R := S ⧸ 𝔪)
  rw [h0, hN'] at this
  exact not_isCoprime_zero_zero this
end GlobalTheory.LevelTied
