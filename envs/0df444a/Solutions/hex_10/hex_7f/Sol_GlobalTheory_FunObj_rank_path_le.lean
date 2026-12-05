-- Prove2me | solution 1 for GlobalTheory.FunObj.rank_path_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:13:04.709988+00:00
-- url     : https://prove2.me/submissions/d409021a-04b8-4fdb-82be-caf45ec5ae20

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_92.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFlatIntegrand
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Definitions.hex_0c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingTermCoefEqResidueCardZpowStatement
import Definitions.hex_00.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginDatumValueHalfIntegerPowPlaceAAStatement
import Definitions.hex_04.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatIntegrableAaVacOfConductor
import Theorems.hex_fb.hex_d2.Thm_GlobalTheory_FunObj_mem_oppositePath

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7}
theorem solution (w : Pl D.host.E) {b : Edge} (hb : b ∈ oppositePath (bareGrid w).m) :
    (bareGrid w).rank b.src ≤ bigN D ∧ (bareGrid w).rank b.tgt ≤ bigN D := by
  have hr : D.R.r + 1 = D.R.k + D.R.m := by unfold Ranks.r; have := D.R.two_le_m; omega
  have key : ∀ i j, i ≤ D.R.m → j ≤ D.R.m → (bareGrid w).rank (i, j) ≤ bigN D := fun i j hi hj => by
    simp only [Grid.rank, bareGrid, bigN]
    have h1 := Nat.mul_le_mul_right D.R.t hj
    have h2 := Nat.mul_le_mul_right (sLen D) hi
    nlinarith
  rcases mem_oppositePath.1 hb with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
  · exact ⟨key _ _ hi.le le_rfl, key _ _ hi le_rfl⟩
  · exact ⟨key _ _ le_rfl hj, key _ _ le_rfl hj.le⟩
