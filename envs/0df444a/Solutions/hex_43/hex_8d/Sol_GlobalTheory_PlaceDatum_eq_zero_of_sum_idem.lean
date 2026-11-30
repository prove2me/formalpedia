-- Prove2me | solution 1 for GlobalTheory.PlaceDatum.eq_zero_of_sum_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:31:37.068742+00:00
-- url     : https://prove2.me/submissions/2983a0c4-f008-478b-811f-2239af76bc33

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_e3.hex_54.Def_Formalism_LocalToGlobal_IndefiniteReal_IndefiniteWeightData
import Definitions.hex_3d.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeTupleStatement
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaAtEqSumHeisOfFourierSum
import Definitions.hex_c6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ScaledMatrixMemRationalLattice
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Theorems.hex_97.hex_79.Thm_GlobalTheory_PlaceDatum_isUnit_add_sum_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceDatum
open GlobalTheory.PlaceModel
namespace GlobalTheory.PlaceDatum
theorem _root_.solution {R ι : Type} [CommRing R] (hR : ∀ n : ℕ, 0 < n → IsUnit (n : R)) (p : ι → R) (s : Finset ι)
    (h : ∀ i ∈ s, p i * p i = p i) (h0 : ∑ i ∈ s, p i = 0) {i : ι} (hi : i ∈ s) : p i = 0 := by
  classical
  have hu := isUnit_add_sum_idem hR p (s.erase i) (fun j hj => h j (Finset.mem_of_mem_erase hj)) 1 one_pos
  rw [← Finset.add_sum_erase s p hi] at h0
  refine (hu.mul_left_eq_zero).1 ?_
  push_cast
  linear_combination p i * h0 - h i hi
end GlobalTheory.PlaceDatum
