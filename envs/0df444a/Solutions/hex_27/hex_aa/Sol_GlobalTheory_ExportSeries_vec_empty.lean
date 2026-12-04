-- Prove2me | solution 1 for GlobalTheory.ExportSeries.vec_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:22:02.226566+00:00
-- url     : https://prove2.me/submissions/2f3d7df4-1176-4aca-9ae1-b68edd8bd6f6

import Mathlib
import Definitions.hex_96.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPlaceModelPlaceMap
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPureTensorO
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsEtaTildeUnramified
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_b5.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSelfDualAdelicFrameLevelOne
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharOfTrace
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Theorems.hex_0a.hex_55.Thm_GlobalTheory_ExportSeries_Frame_isPlaceModel_placeMap
import Theorems.hex_3d.hex_13.Thm_GlobalTheory_ExportSeries_placesOK_empty
import Theorems.hex_79.hex_39.Thm_GlobalTheory_PlaceDatum_frMapO_add
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_40.hex_b5.Thm_GlobalTheory_PlaceVec_frMapAdj_add
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (PolF)
open Formalism.L2.NTheta (IsIdemAt)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.ExportSeries
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.ExportSeries
theorem _root_.solution {F : Frame S T} (hF : F.Good) : F.vec (TypeDat.empty D T.rank) ∅ (fun _ => 1) = F.f₀ := by
  classical
  have h := (Frame.isPlaceModel_placeMap (G := TypeDat.empty D T.rank) hF placesOK_empty).vac
  rw [one_smul] at h
  rw [← h, Frame.vec]
  congr 1
  funext x
  have h0 : halfIdem (TypeDat.empty D T.rank).Pg (∅ : Finset (Pl D.host.E)) = 0 := by
    change cA D (idem ∅) + idem ∅ = 0
    rw [idem_empty, RingHom.map_zero, add_zero]
  have h1 : ∀ y : Reds D S.rank T.rank, omegaG (TypeDat.empty D T.rank).levT (TypeDat.empty D T.rank).muC y = 1 := fun y => by
    haveI : IsEmpty ↥(TypeDat.empty D T.rank).levT.Pg := ⟨fun PP => absurd PP.2 (Finset.notMem_empty _)⟩
    unfold omegaG
    rw [dif_pos ⟨fun _ h => absurd h (Finset.notMem_empty _), fun PP => isEmptyElim PP, fun PP => isEmptyElim PP,
      fun PP => isEmptyElim PP, Subgroup.mem_bot.2 (Subsingleton.elim _ _)⟩, Finset.univ_eq_empty, Finset.prod_empty,
      Finset.prod_empty, mul_one, mul_one]
    rfl
  rw [Frame.datumFn, halfInd, h0]
  by_cases hx : IsHalf (0 : AE D) x
  · obtain rfl : x = 0 := Matrix.ext fun i j => by rw [← hx i j, zero_mul]; rfl
    have i1 : IsIntM (frMapAdj S T F.βS F.βT 0) := by
      have := GlobalTheory.PlaceVec.frMapAdj_add S T F.βS F.βT 0 0
      rw [add_zero, left_eq_add] at this
      rw [this]
      exact fun _ _ => zero_mem _
    have i2 : IsIntM (frMapO S T F.βS F.βT 0) := by
      intro i j
      have := GlobalTheory.PlaceDatum.frMapO_add F.βS F.βT 0 0 1 i j
      rw [one_smul, add_zero, Nat.cast_one, one_mul, left_eq_add] at this
      rw [this]
      exact zero_mem _
    rw [if_pos ⟨hx, i1⟩, if_pos ⟨hx, i2⟩, if_pos ⟨zero_mem _, hx⟩, h1, one_mul]
  · rw [if_neg fun h => hx h.1, zero_mul, if_neg fun h => hx h.2]
end GlobalTheory.ExportSeries
