-- Prove2me | Definitions.hex_5d.hex_2a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyRes2
-- name    : Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyRes2
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T05:26:52.977681+00:00
-- url     : https://prove2.me/theorems/5d2ac261-d80c-5810-a744-6eccb8b4fa1f
-- title:
--   Row Tie PKey Res2
-- statement:
--   Definitions and structural lemmas for Row Tie PKey Res2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyRes2.lean

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_95.hex_5c.Thm_Formalism_BaseCaseIdentities_OrdGE_mono
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_ca.hex_49.Thm_Formalism_BaseCaseIdentities_OrdGE_neg
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_8c.hex_c7.Thm_Formalism_G_LogCR_Agree_mono
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_ee.hex_f8.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Ord_mono
import Theorems.hex_95.hex_2c.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_add
import Theorems.hex_18.hex_45.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Tends_neg
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_8d.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mono
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_ba.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_neg
import Theorems.hex_45.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_one
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
namespace Formalism.L2.FormalSeriesBounds
namespace RowTiePKeyRes
open RowTiePKey
section Res
variable {C : Type} [Field C] (V : VF C)
theorem valuation_nonneg_iff (a : C) : V.Ge 0 a ↔ 0 ≤ V.v a := by
  first
  | exact Iff.rfl
  | (simp only [VF.Ge]; done)
  | (unfold VF.Ge; done)
  | (simp [VF.Ge])
def Rv : Subring C where
  carrier := {x | V.Ge 0 x}
  mul_mem' := fun ha hb => (VF.Ge.mul ha hb).mono (by norm_num)
  one_mem' := VF.Ge.one
  add_mem' := fun ha hb => VF.Ge.add ha hb
  zero_mem' := VF.Ge.zero 0
  neg_mem' := fun ha => VF.Ge.neg ha
def mm : Ideal (Rv V) where
  carrier := {x | V.MM (x : C)}
  add_mem' := fun {a b} ha hb => by
    show V.MM ((a : C) + b)
    exact lt_of_lt_of_le (lt_min ha hb) (V.v.map_add _ _)
  zero_mem' := by
    show V.MM ((0 : Rv V) : C)
    simp [VF.MM]
  smul_mem' := fun c x hx => by
    show V.MM ((c : C) * x)
    have hx' : (0 : WithTop ℝ) < V.v x := hx
    have hc : (0 : WithTop ℝ) ≤ V.v c := (valuation_nonneg_iff V c).1 c.2
    show (0 : WithTop ℝ) < V.v ((c : C) * x)
    rw [AddValuation.map_mul]
    calc (0 : WithTop ℝ) < V.v x := hx'
      _ = 0 + V.v x := (zero_add _).symm
      _ ≤ V.v c + V.v x := add_le_add hc le_rfl
theorem mm_max : (mm V).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    have h1' : (0 : WithTop ℝ) < V.v ((1 : Rv V) : C) := h1
    simp at h1'
  · intro J x _ hx hxJ
    have hx' : ¬ (0 : WithTop ℝ) < V.v (x : C) := hx
    have hx0 : (x : C) ≠ 0 := by
      intro h0
      apply hx'
      rw [h0]
      simp
    have hvx : V.v (x : C) = 0 := le_antisymm (not_lt.1 hx') ((valuation_nonneg_iff V x).1 x.2)
    have hy : V.Ge 0 ((x : C)⁻¹) := (valuation_nonneg_iff V _).2 (by
      first
      | (rw [AddValuation.map_inv, hvx, neg_zero]; done)
      | (rw [AddValuation.map_inv, hvx, neg_zero]; exact le_rfl)
      | simp [AddValuation.map_inv, hvx])
    have h1 : (1 : Rv V) = ⟨(x : C)⁻¹, hy⟩ * x := Subtype.ext (by simp [hx0])
    rw [h1]
    exact J.mul_mem_left _ hxJ
instance : (mm V).IsMaximal := mm_max V
abbrev Kr := Rv V ⧸ mm V
noncomputable instance : Field (Kr V) := Ideal.Quotient.field (mm V)
variable {V}
def red {O : Type} [CommRing O] (f : O →+* C) (hf : ∀ x, V.Ge 0 (f x)) : O →+* Kr V :=
  (Ideal.Quotient.mk (mm V)).comp (f.codRestrict (Rv V) hf)
end Res
section Fin
variable {k : Type} [Field k]
def Hs {O : Type} [CommRing O] (f : O →+* k) (q : ℕ) (hq2 : 2 ≤ q) (hq : ∀ y, f y ^ q = f y) : Subgroup kˣ where
  carrier := {u | ∃ y, f y = (u : k)}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro u v ⟨y1, h1⟩ ⟨y2, h2⟩
    exact ⟨y1 * y2, by rw [map_mul, h1, h2, Units.val_mul]⟩
  inv_mem' := by
    rintro u ⟨y, h⟩
    refine ⟨y ^ (q - 2), ?_⟩
    have hu : (u : k) ^ q = u := by rw [← h]; exact hq y
    rw [map_pow, h]
    have hu1 : (u : k) ^ (q - 2) * u = 1 := by
      have h5 : (u : k) ^ (q - 2) * u * u = 1 * u := by
        rw [← pow_succ, ← pow_succ, show q - 2 + 1 + 1 = q by omega, hu, one_mul]
      exact mul_right_cancel₀ u.ne_zero h5
    exact Units.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hu1)
end Fin
end RowTiePKeyRes
end Formalism.L2.FormalSeriesBounds


