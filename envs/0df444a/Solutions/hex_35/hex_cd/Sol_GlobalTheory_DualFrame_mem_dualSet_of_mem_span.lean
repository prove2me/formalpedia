-- Prove2me | solution 1 for GlobalTheory.DualFrame.mem_dualSet_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:38:57.741288+00:00
-- url     : https://prove2.me/submissions/5f754225-d3ee-443e-8d09-d8e1387b2bb3

import Mathlib
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_e6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingSemiLoc
import Definitions.hex_aa.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MulVecMemLocLatIffOfFrame
import Definitions.hex_2c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemDualSetOfMemSpan
import Theorems.hex_23.hex_cd.Thm_GlobalTheory_DualFrame_hform_eq_dot
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection
open scoped TensorProduct
open GlobalTheory GlobalTheory.DualFrame
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
namespace GlobalTheory.DualFrame
namespace _root_.GlobalTheory.DualFrame
theorem _root_.solution {E n : Type} [Field E] [NumberField E] [Fintype n] (σ : E →+* E)
    (J : Matrix n n E) (L : Submodule (𝓞 E) (n → E)) {y : n → E}
    (hy : y ∈ Submodule.span (𝓞 E) (_root_.Formalism.BasicNotions.dualSet σ J L)) : y ∈ _root_.Formalism.BasicNotions.dualSet σ J L := by
  induction hy using Submodule.span_induction with
  | mem z hz => exact hz
  | zero =>
    intro x _
    rw [_root_.GlobalTheory.DualFrame.hform_eq_dot, mulVec_zero, dotProduct_zero]
    exact zero_mem _
  | add a b _ _ ha hb =>
    intro x hx
    rw [_root_.GlobalTheory.DualFrame.hform_eq_dot, mulVec_add, dotProduct_add,
      ← _root_.GlobalTheory.DualFrame.hform_eq_dot, ← _root_.GlobalTheory.DualFrame.hform_eq_dot]
    exact add_mem (ha x hx) (hb x hx)
  | smul a z _ hz =>
    intro x hx
    have hsm : a • z = algebraMap (𝓞 E) E a • z := (algebraMap_smul E a z).symm
    rw [hsm, _root_.GlobalTheory.DualFrame.hform_eq_dot, mulVec_smul, dotProduct_smul,
      ← _root_.GlobalTheory.DualFrame.hform_eq_dot, smul_eq_mul]
    exact mul_mem ⟨a, rfl⟩ (hz x hx)
end _root_.GlobalTheory.DualFrame
end GlobalTheory.DualFrame
