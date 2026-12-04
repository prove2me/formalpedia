-- Prove2me | Definitions.hex_3c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewLatticeMoverWithDeterminant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewLatticeMoverWithDeterminant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T13:43:44.846479+00:00
-- url     : https://prove2.me/theorems/3cf84add-a812-5fec-8890-c596f6bd533c
-- title:
--   Exists Skew Lattice Mover With Determinant
-- statement:
--   Definitions and structural lemmas for Exists Skew Lattice Mover With Determinant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSkewLatticeMoverWithDeterminant.lean

import Mathlib
import Definitions.hex_2a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalComponentUnitaryMatrix
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_c0.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalAboveOfDvdNormHost
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_aa.hex_3c.Thm_GlobalTheory_LocalComponent_glue_mul
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
import Theorems.hex_72.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_glueU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open scoped nonZeroDivisors
open GlobalTheory.NormSum
noncomputable section
namespace GlobalTheory.SkewCentral
end GlobalTheory.SkewCentral
namespace GlobalTheory.SkewCentral
def glue (D : D7) (e : AE D) (a : D.host.E) : AE D := e * inc D a + (1 - e)
theorem glue_mul (D : D7) {e : AE D} (he : e * e = e) (a b : D.host.E) :
    glue D e a * glue D e b = glue D e (a * b) := by
  unfold glue; rw [map_mul]
  linear_combination (inc D a * inc D b - inc D a - inc D b + 1) * he
theorem glue_one (D : D7) (e : AE D) : glue D e 1 = 1 := by
  unfold glue; rw [map_one]; ring
def glueU (D : D7) {e : AE D} (he : e * e = e) (a : D.host.E) (ha : a ≠ 0) : (AE D)ˣ :=
  ⟨glue D e a, glue D e a⁻¹, by rw [glue_mul D he, mul_inv_cancel₀ ha, glue_one],
    by rw [glue_mul D he, inv_mul_cancel₀ ha, glue_one]⟩
end GlobalTheory.SkewCentral
namespace GlobalTheory.SkewCentral
end GlobalTheory.SkewCentral
namespace GlobalTheory.SkewCentral
end GlobalTheory.SkewCentral


