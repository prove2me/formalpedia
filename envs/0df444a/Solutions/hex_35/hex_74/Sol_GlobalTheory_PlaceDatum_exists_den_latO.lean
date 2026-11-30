-- Prove2me | solution 1 for GlobalTheory.PlaceDatum.exists_den_latO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:02:30.015073+00:00
-- url     : https://prove2.me/submissions/1134e60e-603f-4a00-8dbc-22b4ba22df1d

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
import Theorems.hex_cc.hex_37.Thm_GlobalTheory_PlaceDatum_tmul_mem_int
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_PlaceDatum_natCast_mul_tmul
import Theorems.hex_86.hex_7a.Thm_GlobalTheory_PlaceDatum_exists_den_latRat
import Theorems.hex_2e.hex_8f.Thm_GlobalTheory_LatVac_latO_induction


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
variable {D : D7}
variable {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace GlobalTheory.PlaceDatum
theorem _root_.solution (hS : ΛS.FG) (hT : ΛT.FG) : ∃ M : ℕ, 0 < M ∧
    ∀ u ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True),
      ∀ i j, (M : EAf D) * toEAf D (u i j) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := by
  obtain ⟨M, hM, h⟩ := exists_den_latRat hS hT
  refine ⟨M, hM, fun u hu i j => ?_⟩
  refine GlobalTheory.LatVac.latO_induction
    (p := fun u => (M : EAf D) * toEAf D (u i j) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) ?_ ?_ ?_ ?_ hu
  · intro α hα X hX
    change (M : EAf D) * (X i j ⊗ₜ[D.host.F] α) ∈ _
    rw [natCast_mul_tmul]
    exact tmul_mem_int (h X hX i j) hα
  · rw [Matrix.zero_apply, RingHom.map_zero, mul_zero]; exact zero_mem _
  · intro x y hx hy; rw [Matrix.add_apply, RingHom.map_add, mul_add]; exact add_mem hx hy
  · intro x hx; rw [Matrix.neg_apply, RingHom.map_neg, mul_neg]; exact neg_mem hx
end GlobalTheory.PlaceDatum
