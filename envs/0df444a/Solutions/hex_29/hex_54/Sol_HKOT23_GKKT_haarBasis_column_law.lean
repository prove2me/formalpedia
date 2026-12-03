-- Prove2me | solution 1 for HKOT23.GKKT.haarBasis_column_law
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:05:59.269719+00:00
-- url     : https://prove2.me/submissions/4ed4b288-7a31-45b2-942a-3df3200875fb

import Definitions.hex_d1.hex_e7.Def_HKOT23Verified_HKOT23HaarColumns
import Definitions.hex_55.hex_2c.Def_HKOT23Verified_HKOT23HaarRightInvariant
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_cb.hex_ab.Thm_HKOT23_GKKT_haarBasis_map_mul_right
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
attribute [local instance] HKOT23.GKKT.haarColumnsSourceMeasurable
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis pureHaar)



theorem permMatrix_unitary {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    σ.permMatrix ℂ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_permMatrix,← Matrix.permMatrix_mul]
  simp



end HKOT23.GKKT

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis pureHaar)
attribute [local instance] HKOT23.GKKT.haarColumnsSourceMeasurable

theorem solution {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (j : Fin d) :
    H.law.map (fun U => fun i => U.val i j)=pureHaar H := by
  classical
  let i0 : Fin d := ⟨0,hd⟩
  let σ : Equiv.Perm (Fin d) := Equiv.swap i0 j
  let P : IncoherentPurity.Adaptive.Unitary d := ⟨σ.permMatrix ℂ,HKOT23.GKKT.permMatrix_unitary σ⟩
  let C0 := fun U : IncoherentPurity.Adaptive.Unitary d => fun i => U.val i i0
  let Cj := fun U : IncoherentPurity.Adaptive.Unitary d => fun i => U.val i j
  have hC0 : Continuous C0 := continuous_pi (fun i =>
    (continuous_apply i0).comp ((continuous_apply i).comp continuous_subtype_val))
  have hR : Measurable (fun U : IncoherentPurity.Adaptive.Unitary d => U*P) := by fun_prop
  have he : (C0 ∘ (fun U => U*P))=Cj := by
    funext U i
    change ((U.val)*σ.permMatrix ℂ) i i0=U.val i j
    have h := congrFun (Matrix.vecMul_permMatrix σ (v := fun k => U.val i k)) i0
    simpa [σ,Function.comp_def,Matrix.vecMul,Matrix.mul_apply,dotProduct] using h
  calc
    _ = H.law.map (C0 ∘ (fun U => U*P)) := by rw [he]
    _ = (H.law.map (fun U => U*P)).map C0 := (Measure.map_map hC0.measurable hR).symm
    _ = H.law.map C0 := by rw [HKOT23.GKKT.haarBasis_map_mul_right H P]
    _ = pureHaar H := by rw [pureHaar,dif_pos hd]
