-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.cellFun_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:04:44.510653+00:00
-- url     : https://prove2.me/submissions/cd014017-20d3-4516-973d-32b5d89efc9b

import Mathlib
import Definitions.hex_05.hex_b1.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenDefs
import Definitions.hex_3e.hex_e7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenMat
import Definitions.hex_ae.hex_50.Def_Development_DiscreteGroups_GlobalIrreducibility_ValuationUnitriLt
import Definitions.hex_1b.hex_f7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenVec
import Theorems.hex_06.hex_ff.Thm_DiscreteGroups_sglob_DzType_blk_eOne
import Theorems.hex_92.hex_70.Thm_DiscreteGroups_sglob_DzType_eOne_mk
import Theorems.hex_be.hex_67.Thm_DiscreteGroups_sglob_DzType_dl_mul
import Theorems.hex_5e.hex_b7.Thm_DiscreteGroups_sglob_DzType_dl_eq_one
import Theorems.hex_91.hex_cb.Thm_DiscreteGroups_sglob_DzType_wRev_conj_apply
import Theorems.hex_7c.hex_51.Thm_DiscreteGroups_sglob_DzType_wRev_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] DiscreteGroups.sglob.DzType.blk_eOne
attribute [local simp] DiscreteGroups.sglob.DzType.eOne_mk

set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
variable (S : Subgroup (GL (Fin m) k))
variable {S}
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution (hS4 : ∀ y ∈ S, ∀ a, valuation k (((y : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) a a) = 1)
    (p : parab k (eOne m)) {y : GL (Fin m) k} (hy : y ∈ S) :
    cellFun S ((p : GL (Fin m) k) * wRev k m * y) = dl p := by
  have h : InCell S ((p : GL (Fin m) k) * wRev k m * y) := ⟨p, y, hy, rfl⟩
  rw [cellFun, dif_pos h]
  obtain ⟨y', hy', e⟩ := h.choose_spec
  set p' := h.choose
  let q : parab k (eOne m) := p'⁻¹ * p
  have hq : ((q : GL (Fin m) k)) = wRev k m * (y' * y⁻¹) * (wRev k m)⁻¹ := by
    have e2 : (p : GL (Fin m) k) = p' * (wRev k m * (y' * y⁻¹) * (wRev k m)⁻¹) :=
      calc (p : GL (Fin m) k) = p * wRev k m * y * y⁻¹ * (wRev k m)⁻¹ := by group
        _ = p' * wRev k m * y' * y⁻¹ * (wRev k m)⁻¹ := by rw [e]
        _ = p' * (wRev k m * (y' * y⁻¹) * (wRev k m)⁻¹) := by group
    simp only [q, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [e2]
    group
  have hs : y' * y⁻¹ ∈ S := S.mul_mem hy' (S.inv_mem hy)
  have h1 : dl q = 1 := dl_eq_one fun a => by
    rw [hq, wRev_inv, wRev_conj_apply]
    exact hS4 _ hs _
  have : p = p' * q := by simp [q]
  rw [this, dl_mul, h1, mul_one]
end DiscreteGroups.sglob.DzType
