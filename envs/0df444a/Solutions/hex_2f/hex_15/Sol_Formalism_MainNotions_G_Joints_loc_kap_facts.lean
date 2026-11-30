-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.loc_kap_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:36:55.304772+00:00
-- url     : https://prove2.me/submissions/78691ee3-a943-40d7-a8ce-8df5ebd5a2e9

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
open Formalism.MainNotions.G MvPolynomial
open Formalism.MainNotions.G Formalism.BasicNotions
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (C0 CYb Cde Ck CD Cb Cm : ℝ) (X : Formalism.MainNotions.ColumnSystems.Loc) (hCm : 0 ≤ Cm) (hD : Formalism.MainNotions.ColumnSystems.D1num X)
    (hX : Formalism.MainNotions.ColumnSystems.WindowHypotheses C0 CYb Cde Ck CD Cb X) :
    0 ≤ X.N ∧ 0 < X.k ∧ 0 < X.Q ∧ 0 < X.b' ∧ 0 < X.Y ∧ 1 ≤ (X.N1 : ℝ) ∧ 0 ≤ X.m0 Cm := by
  obtain ⟨hY, -, -, -, -, hN1, -, -, hb, -⟩ := hX
  have hp : (0 : ℝ) < X.p := by exact_mod_cast hD.1.pos
  have hk : 0 < X.k := by unfold Formalism.MainNotions.ColumnSystems.Loc.k; positivity
  have hQ : 0 < X.Q := by unfold Formalism.MainNotions.ColumnSystems.Loc.Q; positivity
  have hN1' : (1 : ℝ) ≤ (X.N1 : ℝ) := by exact_mod_cast hN1
  refine ⟨by unfold Formalism.MainNotions.ColumnSystems.Loc.N; positivity, hk, hQ, hb, by linarith, hN1', ?_⟩
  unfold Formalism.MainNotions.ColumnSystems.Loc.m0 m0G4 m1G4
  have : (0 : ℝ) ≤ (X.c : ℝ) := Nat.cast_nonneg _
  have h1 : 0 ≤ Cm * X.k * (X.N1 : ℝ) * X.Q * (X.c : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCm hk.le) (by linarith)) hQ.le) this
  linarith
end Formalism.MainNotions.G.Joints
