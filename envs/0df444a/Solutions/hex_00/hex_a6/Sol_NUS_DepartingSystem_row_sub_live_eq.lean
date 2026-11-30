-- Prove2me | solution 1 for NUS.DepartingSystem.row_sub_live_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:17:42.055639+00:00
-- url     : https://prove2.me/submissions/fecee3aa-f8d4-4f51-9332-07cb477285ae

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_63.hex_ae.Thm_NUS_departingLive_sub_same_type
import Theorems.hex_f2.hex_60.Thm_NUS_CompressionState_projectedRow_live
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.DepartingSystem
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}
namespace NUS.DepartingSystem
theorem _root_.solution (st : CompressionState S P C V)
    (D : DepartingSystem P st.blocks) (e e' : OrderedDistinct V)
    (hanchor : e.1.1 = e'.1.1) (htype : D.liveType e = D.liveType e') :
    (fun v => st.basis.repr
      (Submodule.Quotient.mk (D.row e - D.row e')) (Sum.inr v)) =
      Pi.single e.1.2 1 - Pi.single e'.1.2 1 := by
  have he := st.projectedRow_live e.2 (D.mem_rectangle e)
  have he' := st.projectedRow_live e'.2 (D.mem_rectangle e')
  rw [Submodule.Quotient.mk_sub, map_sub]
  ext v
  simp only [Finsupp.sub_apply]
  change st.projectedRow (D.t e) (Sum.inr v) -
      st.projectedRow (D.t e') (Sum.inr v) = _
  rw [congrFun he v, congrFun he' v]
  change liveLabels st.blocks (P.μ (D.t e)) =
    liveLabels st.blocks (P.μ (D.t e')) at htype
  rw [hanchor, htype]
  exact congrFun (departingLive_sub_same_type e'.1.1 e.1.2 e'.1.2
    (D.liveType e')) v
end NUS.DepartingSystem
