-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_fd__Di_4164dfea1e6b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:43:24.963734+00:00
-- url     : https://prove2.me/submissions/381f1e59-be2b-4d2e-906d-dec1477845c8

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_ce.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemCrit
import Definitions.hex_59.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ConstantCoeffQZeroEqP
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Theorems.hex_55.hex_cc.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_tauOf_over
import Theorems.hex_30.hex_4a.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevR__Di_le_3bd13d056623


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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module Formalism.MainNotions.N.Pv.LocalLengthBound.Ser Formalism.MainNotions.N.Pv.LocalLengthBound.MC
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (hA : Formalism.MainNotions.LiftingTheory.CaseA W) (hD : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL)
    (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (c : ZMod n) :
    FiniteDimensional LL ↥(Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c) := by
  have := ((hD hA.1 T.V T.ρ hT).2 (tauOf W hA.1 c)).1
  exact Submodule.finiteDimensional_of_le
    (Formalism.MainNotions.UnusedSlot80.LevR.ιDi_le W T c (tauOf W hA.1 c) (tauOf_over W hA.1 c) hA.1.2)
end Formalism.MainNotions.N.Pv.LocalLengthBound
