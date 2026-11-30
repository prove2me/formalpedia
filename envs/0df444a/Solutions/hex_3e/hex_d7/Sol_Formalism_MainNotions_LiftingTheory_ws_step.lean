-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.ws_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:33:44.796036+00:00
-- url     : https://prove2.me/submissions/7df0380a-c9d3-4352-9a76-bf7874de3ec7

import Mathlib
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ef.hex_80.Def_Formalism_LagrangeIdealLifts_Statement
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (b q x x' y w : ℝ) (j : ℕ) (hq : 2 ≤ q) (h1 : x ≤ w + x' / q) (hw : w ≤ b)
    (h2 : x' ≤ b * q / (q - 1) + y / q ^ j) : x ≤ b * q / (q - 1) + y / q ^ (j + 1) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have h3 : x' / q ≤ (b * q / (q - 1) + y / q ^ j) / q := div_le_div_of_nonneg_right h2 hq0.le
  have h4 : (b * q / (q - 1) + y / q ^ j) / q = b / (q - 1) + y / q ^ (j + 1) := by
    field_simp
    ring
  have h5 : b + b / (q - 1) = b * q / (q - 1) := by
    field_simp
    ring
  linarith
end Formalism.MainNotions.LiftingTheory
