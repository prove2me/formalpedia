-- Prove2me | Definitions.hex_70.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsSmulPowEqSumOfInFNc
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_ExistsSmulPowEqSumOfInFNc
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:09:12.653037+00:00
-- url     : https://prove2.me/theorems/70e9aa56-e921-5901-a934-b5f6edc22ea5
-- title:
--   Exists Smul Pow Eq Sum Of In FNc
-- statement:
--   Definitions and structural lemmas for Exists Smul Pow Eq Sum Of In FNc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsSmulPowEqSumOfInFNc.lean

import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvOZeroHigh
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
open Classical
namespace Formalism.MainNotions.UnusedSlot80.LevC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
open Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.PhiPowers
variable [IsDomain O] [NeZero n]
structure Ctx : Prop where
  hbij : Function.Bijective (algebraMap K₀ K)
  hs : W.s = 1
  hp2 : PD.p ≠ 2
  h5p : 5 ≤ PD.p
  hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W
  h5 : ∀ (T : LocLat G Qp LL O) (M h : ZMod n → ℕ), IsCrys PD T.ρ →
    Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W T M h → Formalism.MainNotions.DeltaInvariantLattices.p5 W T M h
  h3 : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → Formalism.MainNotions.DeltaInvariantLattices.p3 W T
  hmod : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀
  hΔ : IsUnit ((W.DelF.card : ℕ) : O)
  hsat : SATcore W
  hsatP : SATPcore W
  hTr : Formalism.MainNotions.LiftingTheory.coreTr W
  hH : Formalism.MainNotions.LiftingTheory.coreH W
  hinj : Function.Injective (algebraMap O LL)
  hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x
  hV : Formalism.MainNotions.WachCoordinates.Br.ValRing (LL := LL) O v
  hp0 : ((PD.p : ℕ) : O) ≠ 0
variable {W}
end Formalism.MainNotions.UnusedSlot80.LevC


