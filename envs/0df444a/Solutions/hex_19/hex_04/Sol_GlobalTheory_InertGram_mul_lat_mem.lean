-- Prove2me | solution 1 for GlobalTheory.InertGram.mul_lat_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:44:12.536783+00:00
-- url     : https://prove2.me/submissions/359f9b48-175b-457f-9996-5506144ef28d

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_1c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XmApply
import Definitions.hex_07.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeInertPlaceSelfDual
import Definitions.hex_92.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnimodularGramInverseInertPlace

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
theorem solution {d : ℕ} (W : Spc F E d) (v : Pl F) {c : AE F E} (hc : c ∈ intAt (E := E) v) {y : Fin d → E}
    (hy : y ∈ W.L) : (fun k => c * inclR (F := F) (AF F) (y k)) ∈ GlobalTheory.InertSph.latAt W v := by
  induction hc using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, ha, hav, o, rfl⟩ := hz
    refine AddSubgroup.subset_closure ⟨a, ha, hav, o • y, W.L.smul_mem o hy, ?_⟩
    ext k
    simp only [Pi.smul_apply, smul_mul_assoc, ← map_mul]
    congr 2
  | zero => convert (GlobalTheory.InertSph.latAt W v).zero_mem using 1; ext k; simp
  | add x z _ _ hx hz => convert add_mem hx hz using 1; ext k; simp [add_mul]
  | neg x _ hx => convert neg_mem hx using 1; ext k; simp [neg_mul]
