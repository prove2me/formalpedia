-- Prove2me | solution 1 for GlobalTheory.HalfWaves.isSBHalf_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:25:37.682566+00:00
-- url     : https://prove2.me/submissions/8cd20100-7322-4beb-b61d-3918b1faae13

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_4c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzBruhatHalfSpanModulatedTranslates
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_8f.hex_72.Thm_GlobalTheory_PlaceModel_halfInd_eq_ind
import Theorems.hex_2d.hex_a3.Thm_GlobalTheory_PlaceModel_ind_add
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HalfWaves
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.HalfWaves
theorem _root_.solution {a : AE D} {Λ : AddSubgroup (WO S T)} {x : WO S T} (hx : IsHalf a x) {k : ℕ} (hk : 0 < k)
    (hkx : k • x ∈ Λ) : IsSBHalf a Λ fun t => halfInd a Λ (t + x) := by
  have hx' := (isHalf_iff S T).1 hx
  refine ⟨fun t ht => ?_, k, hk, fun u hu hh t => ?_, fun t ht => ?_⟩
  · have h : t + x ∈ Λ ∧ IsHalf a (t + x) := by
      by_contra h
      exact ht (if_neg h)
    refine (isHalf_iff S T).2 ?_
    exact (add_mem_cancel_right hx').1 ((isHalf_iff S T).1 h.2)
  · have hm : k • u ∈ Λ ⊓ half S T a :=
      nsmul_mem (AddSubgroup.mem_inf.2 ⟨hu, (isHalf_iff S T).1 hh⟩) k
    rw [halfInd_eq_ind]
    change ind _ (t + k • u + x) = ind _ (t + x)
    rw [add_right_comm]
    exact ind_add _ _ hm
  · have h : t + x ∈ Λ ∧ IsHalf a (t + x) := by
      by_contra h
      exact ht (if_neg h)
    have e : k • t = k • (t + x) - k • x := by rw [nsmul_add, add_sub_cancel_right]
    rw [e]
    exact sub_mem (nsmul_mem h.1 k) hkx
end GlobalTheory.HalfWaves
