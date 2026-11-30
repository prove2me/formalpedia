-- Prove2me | Definitions.hex_c1.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LevConstOfEv
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LevConstOfEv
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:37:00.726849+00:00
-- url     : https://prove2.me/theorems/c18474b7-ecf4-5b0a-9ae5-402702fb706b
-- title:
--   Lev Const Of Ev
-- statement:
--   Definitions and structural lemmas for Lev Const Of Ev, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LevConstOfEv.lean

import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.Ln34.UniversalLiftFrames
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 PowerSeries
section PS
variable {LL : Type*} [Field LL]
end PS
section Ev
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (c : ZMod n) (ζ : LL) (Eπ : LetA O n) (h' : ℕ)
def Vs : PowerSeries LL := mk fun k => coeff (k + 1) (W.lev c ζ Eπ)
def Ui : PowerSeries LL := (Vs W c ζ Eπ)⁻¹ ^ h'
def ev (a : LetA O n) (i : ℤ) : LL :=
  if 0 ≤ i + h' then coeff (i + h').toNat (W.lev c ζ a * Ui W c ζ Eπ h') else 0
variable {W c ζ Eπ h'}
end Ev
end Formalism.MainNotions.N.Ln34.UniversalLiftFrames


