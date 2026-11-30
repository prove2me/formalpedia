-- Prove2me | solution 1 for GlobalTheory.TraceClasses.norm_div_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:36:54.314381+00:00
-- url     : https://prove2.me/submissions/1685d060-384c-4368-ac10-4433530eecbb

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_ff.hex_c2.Thm_GlobalTheory_TraceClasses_isometric_iff
import Theorems.hex_ee.hex_c6.Thm_GlobalTheory_TraceClasses_det_gram
import Theorems.hex_5a.hex_57.Thm_GlobalTheory_TraceClasses_det_gramRat_one_ne_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_4c.Thm_GlobalTheory_Published_algebraMap_norm_tensor
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_a1.hex_fd.Thm_GlobalTheory_QuadSymbol_mem_normGroup_iff
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.QuadSymbol GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField GlobalTheory.HermLocal
open scoped TensorProduct Matrix ComplexConjugate
open GlobalTheory GlobalTheory.TraceClasses
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (P : SelfRecip E r)
namespace GlobalTheory.TraceClasses
theorem _root_.solution {B : Module.Basis (Fin r) E (Fld P)} {b : Module.Basis (Fin r) (maximalRealSubfield E) (plus P)}
    (hB : ∀ i, B i = b i) (k : Type) [Field k] [Algebra (maximalRealSubfield E) k] {G : Matrix (Fin r) (Fin r) E}
    {δ : (maximalRealSubfield E)ˣ} (hδ : ((δ : (maximalRealSubfield E)) : E) * (gramRat P B 1).det = G.det)
    {x : (k ⊗[(maximalRealSubfield E)] plus P)ˣ} (h : Isometric P k G x) :
    Units.map (Algebra.norm k : _ →* _) x / QuadSymbol.toUnits (maximalRealSubfield E) k δ ∈ normGroup (maximalRealSubfield E) E k := by
  obtain ⟨Q, -, h⟩ := (isometric_iff P B k G x).1 h
  let ι : E →+* k ⊗[(maximalRealSubfield E)] E := Algebra.TensorProduct.includeRight.toRingHom
  have h1 : (gram P B k x).det = Q.det * ι G.det * ccBase E k Q.det := by
    rw [RingHom.map_det, AlgHom.map_det, ← Matrix.det_transpose Q, ← Matrix.det_mul, ← Matrix.det_mul]
    exact congrArg Matrix.det h
  have h2 : ι ((δ : (maximalRealSubfield E)) : E) = algebraMap k _ (algebraMap (maximalRealSubfield E) k δ) := by
    rw [← IsScalarTower.algebraMap_apply]
    exact (Algebra.TensorProduct.algebraMap_apply' (δ : (maximalRealSubfield E))).symm
  rw [det_gram P k hB, ← hδ, map_mul, h2] at h1
  refine mem_normGroup_iff.2 ⟨Q.det, ?_⟩
  rw [Units.val_div_eq_div_val, eq_div_iff (Units.ne_zero _)]
  refine (algebraMap k (k ⊗[(maximalRealSubfield E)] E)).injective ?_
  rw [map_mul, GlobalTheory.Published.algebraMap_norm_tensor]
  refine (((det_gramRat_one_ne_zero P hB).isUnit.map ι).mul_left_inj).1 (Eq.trans ?_ h1.symm)
  change Q.det * ccBase E k Q.det * algebraMap k _ (algebraMap (maximalRealSubfield E) k δ) * _ = _
  ring
end GlobalTheory.TraceClasses
