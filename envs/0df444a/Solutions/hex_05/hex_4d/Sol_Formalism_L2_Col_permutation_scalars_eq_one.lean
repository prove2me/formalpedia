-- Prove2me | solution 1 for Formalism.L2.Col.permutation_scalars_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:06:29.159065+00:00
-- url     : https://prove2.me/submissions/9e9e5ba3-2c98-469c-b231-18a0d3959a65

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Theorems.hex_d0.hex_e0.Thm_Formalism_L2_Col_nz_ge_of_fix
import Theorems.hex_d9.hex_85.Thm_Formalism_L2_Col_nz_fix_inv
import Theorems.hex_01.hex_b9.Thm_Formalism_L2_Col_nz_mono_mul_nzN
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_d4.hex_2c.Thm_Formalism_L2_Col_mem_btG
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {n : ℕ}
variable (κ : Type) [CommRing κ]
variable {κ}
namespace Formalism.L2.Col
theorem _root_.solution {r : ℕ} {bl : List ℕ} (i0 : Fin n) (hi : i0.val < r) (s : Equiv.Perm (Fin n)) (u : Fin n → κ)
    (hfix : ∀ b : Fin n, b.val < r → s b = b) (hu0 : u i0 = 1) (M : Matrix (Fin n) (Fin n) κ)
    (hM : ∀ a b, M a b = if a = s b then u b else 0) (h : GL (Fin n) κ) (hh : h ∈ blockUT n κ r bl)
    (e : (nzA κ i0 hi).1 * h.1 = M * (nzA κ i0 hi).1) (b : Fin n) (hb : r ≤ b.val) : u b = 1 := by
  have e' : ∀ a c, h.1 a c + (if r ≤ a.val then h.1 i0 c else 0) =
      M a c + if r ≤ (s⁻¹ a).val ∧ c = i0 then u (s⁻¹ a) else 0 := by
    intro a c
    have := congrFun (congrFun e a) c
    change ((1 + nzN κ n r i0) * h.1) a c = (M * (1 + nzN κ n r i0)) a c at this
    rw [add_mul, mul_add, one_mul, mul_one, Matrix.add_apply, Matrix.add_apply, nzN_mul,
      nz_mono_mul_nzN κ i0 s u M hM] at this
    exact this
  have h1 := e' i0 i0
  rw [if_neg (Nat.not_le.mpr hi), nz_fix_inv s hfix i0 hi, if_neg (fun hh => absurd hh.1 (Nat.not_le.mpr hi)), hM,
    if_pos (hfix i0 hi).symm, hu0, add_zero, add_zero] at h1
  have h2 := e' (s b) i0
  have hsb : r ≤ (s b).val := (nz_ge_of_fix s hfix b).mpr hb
  have h3 : h.1 (s b) i0 = 0 := by
    apply mem_btG.mp hh
    rw [coarse_of_lt hi, coarse_of_le hsb]
    omega
  have h4 : s⁻¹ (s b) = b := by simp
  have h5 : s b ≠ s i0 := fun hc => by
    have := s.injective hc
    rw [this] at hb
    omega
  rw [if_pos hsb, h3, h1, h4, if_pos ⟨hb, rfl⟩, hM, if_neg h5, zero_add, zero_add] at h2
  exact h2.symm
end Formalism.L2.Col
