-- Prove2me | solution 1 for GlobalTheory.InertGram.hA_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:12:35.757745+00:00
-- url     : https://prove2.me/submissions/ea58ae7f-b162-42d0-8b14-3d20d5354d16

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_1c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XmApply
import Definitions.hex_07.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeInertPlaceSelfDual
import Definitions.hex_92.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnimodularGramInverseInertPlace
import Theorems.hex_0e.hex_7a.Thm_GlobalTheory_InertGram_at_mul
import Theorems.hex_da.hex_f3.Thm_GlobalTheory_InertGram_hA_add_left
import Theorems.hex_82.hex_e3.Thm_GlobalTheory_InertGram_hA_add_right
import Theorems.hex_9f.hex_c6.Thm_GlobalTheory_InertGram_hA_gen
import Theorems.hex_b2.hex_6b.Thm_GlobalTheory_InertGram_hA_neg_left
import Theorems.hex_f6.hex_79.Thm_GlobalTheory_InertGram_hA_neg_right
import Theorems.hex_6f.hex_4c.Thm_GlobalTheory_InertGram_hA_zero_left
import Theorems.hex_af.hex_81.Thm_GlobalTheory_InertGram_hA_zero_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertGram
open GlobalTheory.InertLocFrame
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {L : Type} [Field L]
theorem solution (σ : E →ₐ[F] E) (B : Base F E) {n r s : ℕ} (X : Spc F E n) (hX : X.IsHerm σ B r s) (v : Pl F)
    {U V : Fin n → AE F E} (hU : U ∈ GlobalTheory.InertSph.latAt X v) (hV : V ∈ GlobalTheory.InertSph.latAt X v) :
    hA σ X.J U V ∈ intAt (E := E) v := by
  induction hU using AddSubgroup.closure_induction with
  | mem U hU' =>
    induction hV using AddSubgroup.closure_induction with
    | mem V hV' =>
      obtain ⟨a, ha, hav, y, hy, rfl⟩ := hU'
      obtain ⟨b, hb, hbv, y', hy', rfl⟩ := hV'
      rw [hA_gen]
      have hi : IsIntegral ℤ (form σ X.J y y') := (hX.dual y).1 hy y' hy'
      refine AddSubgroup.subset_closure ⟨a * b, at_mul ha, ?_, ⟨_, hi⟩, rfl⟩
      rw [map_mul]; exact mul_mem hav hbv
    | zero => rw [hA_zero_right]; exact zero_mem _
    | add V V' _ _ h1 h2 => rw [hA_add_right]; exact add_mem h1 h2
    | neg V _ h => rw [hA_neg_right]; exact neg_mem h
  | zero => rw [hA_zero_left]; exact zero_mem _
  | add U U' _ _ h1 h2 => rw [hA_add_left]; exact add_mem h1 h2
  | neg U _ h => rw [hA_neg_left]; exact neg_mem h
