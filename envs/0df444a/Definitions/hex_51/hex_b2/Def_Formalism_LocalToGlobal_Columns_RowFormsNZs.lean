-- Prove2me | Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
-- name    : Formalism_LocalToGlobal_Columns_RowFormsNZs
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:51:16.87245+00:00
-- url     : https://prove2.me/theorems/51b26b6e-3964-519e-b196-35d50e5c3335
-- title:
--   Row Forms NZs
-- statement:
--   Definitions and structural lemmas for Row Forms NZs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZs.lean

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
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
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Pt
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} [NeZero n]
  {SG : Finset (HeightOneSpectrum (𝓞 E))}
def nzPt (a : GLG E n SG) : DecoSet E n ∅ SG := ((1 : UF E n), a) • DecoSet.base E n ∅ SG
end Pt
section Comb
variable {n : ℕ}
variable (κ : Type) [CommRing κ]
def nzN (n r : ℕ) (i0 : Fin n) : Matrix (Fin n) (Fin n) κ := Matrix.of fun a b => if r ≤ a.val ∧ b = i0 then 1 else 0
theorem nzN_apply {r : ℕ} (i0 a b : Fin n) : nzN κ n r i0 a b = if r ≤ a.val ∧ b = i0 then 1 else 0 := rfl
theorem nzN_mul {r : ℕ} (i0 : Fin n) (M : Matrix (Fin n) (Fin n) κ) (a c : Fin n) :
    (nzN κ n r i0 * M) a c = if r ≤ a.val then M i0 c else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i0]
  · rw [nzN_apply]
    by_cases h : r ≤ a.val
    · rw [if_pos ⟨h, rfl⟩, if_pos h, one_mul]
    · rw [if_neg (fun hh => h hh.1), if_neg h, zero_mul]
  · intro b _ hb
    rw [nzN_apply, if_neg (fun hh => hb hh.2), zero_mul]
  · simp
theorem nzN_sq {r : ℕ} (i0 : Fin n) (hi : i0.val < r) : nzN κ n r i0 * nzN κ n r i0 = 0 := by
  ext a c
  have h0 : nzN κ n r i0 i0 c = 0 := by
    rw [nzN_apply]
    exact if_neg (fun h => absurd h.1 (Nat.not_le.mpr hi))
  rw [nzN_mul, h0]
  simp
def nzA {r : ℕ} (i0 : Fin n) (hi : i0.val < r) : GL (Fin n) κ where
  val := 1 + nzN κ n r i0
  inv := 1 - nzN κ n r i0
  val_inv := by
    have : (1 + nzN κ n r i0) * (1 - nzN κ n r i0) = 1 - nzN κ n r i0 * nzN κ n r i0 := by noncomm_ring
    rw [this, nzN_sq κ i0 hi, sub_zero]
  inv_val := by
    have : (1 - nzN κ n r i0) * (1 + nzN κ n r i0) = 1 - nzN κ n r i0 * nzN κ n r i0 := by noncomm_ring
    rw [this, nzN_sq κ i0 hi, sub_zero]
variable {κ}
end Comb
section Stab
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Stab
section Main
variable {X : Fields} {n : ℕ} [NeZero n] {SG : Finset (HeightOneSpectrum (𝓞 X.E))}
open Classical in

def nzFr (pos : Equiv.Perm (Fin n)) {r : ℕ} (i0 : Fin n) (hi : i0.val < r) (w1 : SG) : GLG X.E n SG := fun w =>
  if w = w1 then (nzA _ i0 hi)⁻¹ * permGL _ pos⁻¹ else permGL _ pos⁻¹
end Main
end Formalism.L2.Col


