-- Prove2me | Definitions.hex_7e.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExpansionLowCoeffsIntegral
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExpansionLowCoeffsIntegral
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T10:14:15.868409+00:00
-- url     : https://prove2.me/theorems/7e81dc5b-000b-5311-a806-7bb1cf442ac6
-- title:
--   Expansion Low Coeffs Integral
-- statement:
--   Definitions and structural lemmas for Expansion Low Coeffs Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ExpansionLowCoeffsIntegral.lean

import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand
import Definitions.hex_76.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DescentValuation
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_d0.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ConstantCoeffQZeroEqP
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.DescentValuation PowerSeries
section Ring
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
def yR (π' : LetA O n) (c : ZMod n) (r : O) (ζ : LL) : PowerSeries LL :=
  W.lev c ζ π' - C (algebraMap O LL r)
def evA (c : ZMod n) (ζ : LL) (a : ↥W.AΔ) : PowerSeries LL := W.lev c ζ (a : LetA O n)
variable [IsDomain O] (hinj : Function.Injective (algebraMap O LL))
  [IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O] {s' : ℕ} {π' : LetA O n}
  {E : ZMod n → Polynomial O} (hp9 : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 2 s' π' E) (hs : 2 * s' = PD.p - 1)
  (hs1 : 1 ≤ s') (c : ZMod n)
end Ring
end Formalism.MainNotions.N.Ln34.LevelExpansions
end


