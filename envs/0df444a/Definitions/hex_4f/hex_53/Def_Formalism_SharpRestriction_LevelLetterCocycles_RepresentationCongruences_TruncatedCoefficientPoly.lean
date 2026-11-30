-- Prove2me | Definitions.hex_4f.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TruncatedCoefficientPoly
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TruncatedCoefficientPoly
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T21:10:44.641305+00:00
-- url     : https://prove2.me/theorems/4f531ec8-ea49-4d37-abe7-45b2acf7a04b
-- title:
--   Truncated Coefficient Poly
-- statement:
--   Definitions and structural lemmas for Truncated Coefficient Poly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/TruncatedCoefficientPoly.lean

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Polynomial
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL]
def winU (bi S η : ℕ) : Finset ℤ := Finset.Icc (bi : ℤ) (bi + S) ∪ Finset.Icc (-(η : ℤ)) η
def TruncationIndexSet (bi S η a : ℕ) : Finset ℤ :=
  ((winU bi S η) ×ˢ (Finset.Icc (1 : ℤ) a)).image fun p => p.1 + p.2
def TruncatedCoefficientPoly (cc : ℤ → O) (bi S η a : ℕ) : O[X] := ∏ m ∈ TruncationIndexSet bi S η a, (X - C (cc m))
def EG (l a S η bi : ℕ) : ℕ :=
  ⌊((3 * a + S + 2 * η : ℝ) - 2) / ((l : ℝ) - 1) + Real.logb l ((bi : ℝ) + η - 1)⌋₊
end Formalism.MainNotions.N.FrobeniusPowerSeries


