-- Prove2me | solution 1 for Formalism.L2.Col.nz_stab_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:48:39.606957+00:00
-- url     : https://prove2.me/submissions/5a8b31b1-2e31-494b-86d4-285aeee3a991

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Theorems.hex_6f.hex_15.Thm_Formalism_L2_Col_nz_stab
import Theorems.hex_0d.hex_4e.Thm_Formalism_L2_Col_nz_unitary
import Theorems.hex_6a.hex_d1.Thm_Formalism_L2_Col_nz_ufGL_apply
import Theorems.hex_8d.hex_bf.Thm_Formalism_L2_Col_mul_pM_apply
import Theorems.hex_e1.hex_83.Thm_Formalism_L2_Col_pM_mul_apply
import Theorems.hex_71.hex_36.Thm_Formalism_L2_Col_nz_uni
import Theorems.hex_05.hex_4d.Thm_Formalism_L2_Col_permutation_scalars_eq_one
import Theorems.hex_80.hex_46.Thm_Formalism_L2_Col_nz_comm
import Theorems.hex_49.hex_4e.Thm_Formalism_L2_Col_nz_monomial
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_eb.hex_f4.Thm_Formalism_L2_Col_nz_root_one
import Theorems.hex_6a.hex_8c.Thm_Formalism_L2_Col_nz_unit_notMem
import Theorems.hex_81.hex_fd.Thm_Formalism_L2_Col_permGL_val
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
variable {X : Fields} {n : ℕ} [NeZero n] {SG : Finset (HeightOneSpectrum (𝓞 X.E))}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (pos : Equiv.Perm (Fin n)) {r : ℕ} (bl : List ℕ) (i0 : Fin n) (hi : i0.val < r)
    (w1 w2 : SG) (hne : w2 ≠ w1) {g1 g2 : ℕ} (hg1 : g1.Prime) (hg2 : g2.Prime)
    (hgw1 : (g1 : 𝓞 X.E) ∈ w1.1.asIdeal) (hgw2 : (g2 : 𝓞 X.E) ∈ w2.1.asIdeal) (hb1 : 2 * X.f + 1 < g1)
    (hb2 : 2 * X.f + 1 < g2) (γ : UF X.E n) (h : GLG X.E n SG) (h2 : h w2 ∈ uniUT n _ r bl)
    (h1 : h w1 ∈ blockUT n _ r bl) (e : (γ, h) • nzPt (nzFr pos i0 hi w1) = nzPt (nzFr pos i0 hi w1)) :
    ∃ s : Equiv.Perm (Fin n), (∀ b : Fin n, b.val < r → s b = b) ∧
      (∀ b : Fin n, coarse r bl (s b).val = coarse r bl b.val) ∧
      ufGL X.E n γ = permGL X.E (pos * s * pos⁻¹) ∧ ∀ w, h w = permGL _ s := by
  obtain ⟨G, hG, hh⟩ := nz_stab _ γ h e
  obtain ⟨s0, hs1, hs2⟩ := nz_monomial hX.conjE G (nz_unitary γ G hG)
  set s : Equiv.Perm (Fin n) := pos⁻¹ * s0 * pos with hs
  have hsa : ∀ a b : Fin n, a = s b ↔ pos a = s0 (pos b) := by
    intro a b
    rw [hs, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.eq_inv_iff_eq]
  set z : Fin n → 𝓞 X.E := fun b => G (s0 (pos b)) (pos b) with hz
  have hzu : ∀ b, star ((z b : 𝓞 X.E) : X.E) * ((z b : 𝓞 X.E) : X.E) = 1 := fun b => hs1 (pos b)
  have hGz : ∀ a b, G (pos a) (pos b) = if a = s b then z b else 0 := by
    intro a b
    by_cases hab : a = s b
    · rw [if_pos hab, hz]
      show G (pos a) (pos b) = G (s0 (pos b)) (pos b)
      rw [(hsa a b).mp hab]
    · rw [if_neg hab]
      exact hs2 _ _ fun hc => hab ((hsa a b).mpr hc)

  let Gh : ∀ w : SG, GL (Fin n) (𝓞 X.E ⧸ w.1.asIdeal) := fun w =>
    permGL _ pos⁻¹ * ((nzFr pos i0 hi w1 w)⁻¹ * h w * nzFr pos i0 hi w1 w) * (permGL _ pos⁻¹)⁻¹
  have hGh : ∀ (w : SG) (a b : Fin n), (Gh w).1 a b = if a = s b then Ideal.Quotient.mk w.1.asIdeal (z b) else 0 := by
    intro w a b
    have e1 : ((nzFr pos i0 hi w1 w)⁻¹ * h w * nzFr pos i0 hi w1 w).1 = G.map (Ideal.Quotient.mk w.1.asIdeal) := by
      rw [mul_assoc, Units.val_mul, Units.val_mul, hh w, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    have e2 : (Gh w).1 = pM _ pos⁻¹ * G.map (Ideal.Quotient.mk w.1.asIdeal) * pM _ pos := by
      show (permGL _ pos⁻¹ * ((nzFr pos i0 hi w1 w)⁻¹ * h w * nzFr pos i0 hi w1 w) * (permGL _ pos⁻¹)⁻¹).1 = _
      rw [Units.val_mul, Units.val_mul, e1, ← map_inv, inv_inv]
      rfl
    rw [e2, mul_pM_apply, pM_mul_apply, inv_inv, Matrix.map_apply, hGz]
    split_ifs <;> simp
  have hGh2 : Gh w2 = h w2 := by
    show permGL _ pos⁻¹ * ((nzFr pos i0 hi w1 w2)⁻¹ * h w2 * nzFr pos i0 hi w1 w2) * (permGL _ pos⁻¹)⁻¹ = h w2
    have : nzFr (X := X) pos i0 hi w1 w2 = permGL _ pos⁻¹ := if_neg hne
    rw [this]
    group
  have hne0 : ∀ (w : SG) (b : Fin n), Ideal.Quotient.mk w.1.asIdeal (z b) ≠ 0 := fun w b hc =>
    nz_unit_notMem (hzu b) w.1 (Ideal.Quotient.eq_zero_iff_mem.mp hc)
  obtain ⟨hfix, hu1, hco⟩ := nz_uni s (fun b => Ideal.Quotient.mk w2.1.asIdeal (z b)) (hne0 w2) (Gh w2) (hGh w2)
    (by rw [hGh2]; exact h2)
  have hone : ∀ (w : SG) (b : Fin n), Ideal.Quotient.mk w.1.asIdeal (z b) = 1 → z b - 1 ∈ w.1.asIdeal := by
    intro w b hb
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hb, map_one, sub_self]
  have hz1 : ∀ b : Fin n, b.val < r → z b = 1 := fun b hb =>
    nz_root_one hX w2.1 hg2 hgw2 hb2 (hzu b) (hone w2 b (hu1 b hb))
  have hA : (nzA _ i0 hi) * h w1 = Gh w1 * nzA _ i0 hi := by
    show _ = permGL _ pos⁻¹ * ((nzFr pos i0 hi w1 w1)⁻¹ * h w1 * nzFr pos i0 hi w1 w1) * (permGL _ pos⁻¹)⁻¹ * _
    have : nzFr (X := X) pos i0 hi w1 w1 = (nzA _ i0 hi)⁻¹ * permGL _ pos⁻¹ := if_pos rfl
    rw [this]
    group
  have hz2 : ∀ b : Fin n, r ≤ b.val → z b = 1 := fun b hb =>
    nz_root_one hX w1.1 hg1 hgw1 hb1 (hzu b) (hone w1 b
      (permutation_scalars_eq_one (bl := bl) i0 hi s (fun b => Ideal.Quotient.mk w1.1.asIdeal (z b)) hfix (by rw [hz1 i0 hi, map_one]) (Gh w1).1
        (hGh w1) (h w1) h1 (congrArg Units.val hA) b hb))
  have hzall : ∀ b, z b = 1 := fun b => by
    by_cases hb : b.val < r
    · exact hz1 b hb
    · exact hz2 b (Nat.not_lt.mp hb)
  have hGp : ∀ w : SG, Gh w = permGL _ s := by
    intro w
    apply Units.ext
    ext a b
    rw [hGh, hzall, map_one]
    rfl
  refine ⟨s, hfix, hco, ?_, fun w => ?_⟩
  · apply Units.ext
    ext i j
    rw [nz_ufGL_apply, ← hG, permGL_val, pM_apply]
    have h3 := hGz (pos⁻¹ i) (pos⁻¹ j)
    rw [show pos (pos⁻¹ i) = i by simp, show pos (pos⁻¹ j) = j by simp, hzall] at h3
    rw [h3]
    have h4 : pos⁻¹ i = s (pos⁻¹ j) ↔ i = (pos * s * pos⁻¹) j := by
      show pos⁻¹ i = s (pos⁻¹ j) ↔ i = pos (s (pos⁻¹ j))
      exact Equiv.Perm.inv_eq_iff_eq
    by_cases h5 : pos⁻¹ i = s (pos⁻¹ j)
    · rw [if_pos h5, if_pos (h4.mp h5), map_one]
    · rw [if_neg h5, if_neg (fun hc => h5 (h4.mpr hc)), map_zero]
  · by_cases hw : w = w1
    · subst hw
      rw [hGp, nz_comm i0 hi s hfix] at hA
      exact mul_left_cancel hA
    · rw [← hGp w]
      show h w = permGL _ pos⁻¹ * ((nzFr pos i0 hi w1 w)⁻¹ * h w * nzFr pos i0 hi w1 w) * (permGL _ pos⁻¹)⁻¹
      have : nzFr (X := X) pos i0 hi w1 w = permGL _ pos⁻¹ := if_neg hw
      rw [this]
      group
end Formalism.L2.Col
