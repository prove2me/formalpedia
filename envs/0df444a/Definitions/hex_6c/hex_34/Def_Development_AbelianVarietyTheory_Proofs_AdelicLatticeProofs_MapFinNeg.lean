-- Prove2me | Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:49:37.848628+00:00
-- url     : https://prove2.me/theorems/6c34713d-8ea3-5ee8-9655-21c33e7f48c2
-- title:
--   Map Fin Neg
-- statement:
--   Definitions and structural lemmas for Map Fin Neg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MapFinNeg.lean

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_46.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousBicharacterWeilSetupStatement
import Definitions.hex_50.hex_85.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRealPlaceSymplecticFormPositiveComplexStruStatement
import Definitions.hex_e3.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuousStatement
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenNsmulCompletedHomLatticeFiniteAdelicStatement
import Definitions.hex_03.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteRationalPointsCompletedLatticeStatement
import Definitions.hex_1a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSemicharacterCompletedSelfDualLatticeStatement
import Definitions.hex_95.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormaliseMeanSquareOfCocompactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.VacuumO
open GlobalTheory.FockCompare
variable {D : D7}
theorem map_fin_add {m n : ℕ} {x y : Mx D m n} (hx : x.map (finPart D) = 0) (hy : y.map (finPart D) = 0) :
    (x + y).map (finPart D) = 0 := by
  funext i j
  have e1 : finPart D (x i j) = 0 := congrFun (congrFun hx i) j
  have e2 : finPart D (y i j) = 0 := congrFun (congrFun hy i) j
  show finPart D (x i j + y i j) = 0
  rw [RingHom.map_add, e1, e2, add_zero]
theorem map_fin_neg {m n : ℕ} {x : Mx D m n} (hx : x.map (finPart D) = 0) : (-x).map (finPart D) = 0 := by
  funext i j
  have e1 : finPart D (x i j) = 0 := congrFun (congrFun hx i) j
  show finPart D (-x i j) = 0
  rw [RingHom.map_neg, e1, neg_zero]
def thick {m n : ℕ} (Λ : AddSubgroup (Mx D m n)) (N : ℕ) : AddSubgroup (Mx D m n) where
  carrier := {x | ∃ l ∈ Λ, (x - N • l).map (finPart D) = 0}
  zero_mem' := ⟨0, Λ.zero_mem, by
    funext i j
    show finPart D (((0 : Mx D m n) - N • (0 : Mx D m n)) i j) = 0
    rw [nsmul_zero, sub_zero]
    exact RingHom.map_zero _⟩
  add_mem' := by
    rintro x y ⟨l, hl, hx⟩ ⟨l', hl', hy⟩
    refine ⟨l + l', Λ.add_mem hl hl', ?_⟩
    have e : x + y - N • (l + l') = (x - N • l) + (y - N • l') := by rw [nsmul_add]; abel
    rw [e]
    exact map_fin_add hx hy
  neg_mem' := by
    rintro x ⟨l, hl, hx⟩
    refine ⟨-l, Λ.neg_mem hl, ?_⟩
    have e : -x - N • (-l) = -(x - N • l) := by rw [neg_nsmul]; abel
    rw [e]
    exact map_fin_neg hx
end GlobalTheory.VacuumO
end


