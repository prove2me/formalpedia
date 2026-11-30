-- Prove2me | solution 1 for Formalism.MainNotions.tableLineDegreeTwo.prop_two_a_of_herr_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T10:04:44.877898+00:00
-- url     : https://prove2.me/submissions/8b7ef6c1-be82-44fa-9c01-153b354be675

import Mathlib
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_d0.hex_e7.Def_Formalism_WeaklyAdmissibleFiltrations_StatementTor
import Definitions.hex_80.hex_a1.Def_Formalism_FrobeniusContraction_HighestWeightResidueAvoids
import Definitions.hex_30.hex_5a.Def_Formalism_FrobeniusContraction_StatementTop
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module TensorProduct Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.tableLineDegreeTwo
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    {O : Type} [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.tableLineDegreeTwo
theorem _root_.solution (W : LocWach PD LL O v n) (h : HerrLat W)
    (T : LocLat G Qp LL O) : Formalism.MainNotions.DeltaInvariantLattices.p2aK W T := by
  intro _ _
  obtain ⟨hs, hk⟩ := h.1 T
  refine ⟨hs, fun w => (hk w).trans ⟨?_, ?_⟩⟩
  · rintro ⟨m, hm, e⟩
    exact ⟨m, hm, e⟩
  · rintro ⟨m, hm, e⟩
    exact ⟨m, hm, e⟩
end Formalism.MainNotions.tableLineDegreeTwo
