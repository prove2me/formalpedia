-- Prove2me | solution 1 for GlobalTheory.LangWitt.lang_witt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:07:43.819872+00:00
-- url     : https://prove2.me/submissions/9f1ed013-8c21-4759-bd8b-fd0d9194f664

import Mathlib
import Definitions.hex_be.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ColMeas
import Definitions.hex_83.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LangXRoot
import Definitions.hex_6c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFrobEqMulField
import Theorems.hex_58.hex_6a.Thm_GlobalTheory_LangWitt_exists_frob_eq_mul_field
import Theorems.hex_b7.hex_50.Thm_GlobalTheory_LangWitt_constantCoeff_frobenius
import Theorems.hex_98.hex_b3.Thm_GlobalTheory_LangWitt_constantCoeff_p
import Theorems.hex_1a.hex_4c.Thm_GlobalTheory_LangWitt_p_dvd_iff
import Theorems.hex_81.hex_f6.Thm_P2M_GlobalTheory_LangWitt_map_sub__7afcff6934a0
import Theorems.hex_af.hex_17.Thm_P2M_GlobalTheory_LangWitt_map_add__18fff40fbe13
import Theorems.hex_8b.hex_ed.Thm_GlobalTheory_LangWitt_exists_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
open GlobalTheory GlobalTheory.LangWitt
open Matrix
namespace GlobalTheory.LangWitt
theorem _root_.solution : ∀ (p : ℕ) [hp : Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (d : ℕ) (N : GL (Fin d) (WittVector p k)), ∃ V : GL (Fin d) (WittVector p k),
    (V : Matrix (Fin d) (Fin d) (WittVector p k)).map WittVector.frobenius =
      (N : Matrix (Fin d) (Fin d) (WittVector p k)) * V := by
  intro p hp k _ _ _ d N
  classical
  set c : WittVector p k →+* k := WittVector.constantCoeff with hc
  set φ : WittVector p k →+* WittVector p k := WittVector.frobenius with hφ
  set Nm : Matrix (Fin d) (Fin d) (WittVector p k) := (N : Matrix (Fin d) (Fin d) (WittVector p k))
  have hN : IsUnit Nm.det := Matrix.isUnits_det_units N
  have hNc : IsUnit (Nm.map c).det := by
    show IsUnit (c.mapMatrix Nm).det
    rw [← RingHom.map_det]; exact hN.map c
  obtain ⟨V0, hV0, hV0f⟩ := exists_frob_eq_mul_field (p := p) (Nm.map c) hNc
  have hcp : c (p : WittVector p k) = 0 := constantCoeff_p
  have hcsmul : ∀ (n : ℕ) (A : Matrix (Fin d) (Fin d) (WittVector p k)),
      (((p : WittVector p k) ^ (n + 1)) • A).map c = 0 := by
    intro n A
    refine Matrix.ext fun i j => ?_
    simp [Matrix.map_apply, Matrix.smul_apply, hcp]
  let P : ℕ → Matrix (Fin d) (Fin d) (WittVector p k) → Prop := fun n V =>
    V.map c = V0 ∧ ∃ E, V.map φ - Nm * V = ((p : WittVector p k) ^ (n + 1)) • E
  have step : ∀ n V, ∃ Y, P n V → P (n + 1) (V + (p : WittVector p k) ^ (n + 1) • Y) := by
    intro n V
    by_cases h : P n V
    · obtain ⟨hcV, E, hE⟩ := h
      obtain ⟨Y, E', h'⟩ := exists_step Nm V E hN (hcV ▸ hV0) n hE
      refine ⟨Y, fun _ => ⟨?_, E', h'⟩⟩
      rw [map_add', hcsmul, add_zero, hcV]
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Y hY using step
  let sq : ℕ → Matrix (Fin d) (Fin d) (WittVector p k) := fun n =>
    Nat.rec (V0.map (WittVector.teichmuller p)) (fun n V => V + (p : WittVector p k) ^ (n + 1) • Y n V) n
  have hsucc : ∀ n, sq (n + 1) = sq n + (p : WittVector p k) ^ (n + 1) • Y n (sq n) := fun n => rfl
  have hsq0 : P 0 (sq 0) := by
    have h0 : (sq 0).map c = V0 := by
      refine Matrix.ext fun i j => ?_
      simp [sq, c, WittVector.teichmuller_coeff_zero]
    refine ⟨h0, ?_⟩
    have hd : ∀ i j, (p : WittVector p k) ∣ ((sq 0).map φ - Nm * sq 0) i j := by
      intro i j
      rw [p_dvd_iff]
      have h1 : ((sq 0).map φ - Nm * sq 0).map c = 0 := by
        rw [map_sub', Matrix.map_mul]
        have : ((sq 0).map φ).map c = ((sq 0).map c).map (frobenius k p) := by
          refine Matrix.ext fun i j => ?_; exact constantCoeff_frobenius _
        rw [this, h0, hV0f, sub_self]
      exact congrFun (congrFun h1 i) j
    choose E hE using hd
    exact ⟨Matrix.of E, Matrix.ext fun i j => by simp [hE]⟩
  have hsq : ∀ n, P n (sq n) := by
    intro n
    induction n with
    | zero => exact hsq0
    | succ n ih => rw [hsucc]; exact hY n (sq n) ih
  have hcong : ∀ m n, m ≤ n → ∀ i j, (p : WittVector p k) ^ m ∣ (sq n - sq m) i j := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => intro i j; simp
    | succ n hmn ih =>
      intro i j
      have e : (sq (n + 1) - sq m) i j = (sq n - sq m) i j + (p : WittVector p k) ^ (n + 1) * Y n (sq n) i j := by
        rw [hsucc]; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [e]
      exact dvd_add (ih i j) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
  have hcompl := WittVector.isAdicCompleteIdealSpanP (p := p) (k := k)
  have hlim : ∀ i j, ∃ L : WittVector p k, ∀ n, (p : WittVector p k) ^ n ∣ L - sq n i j := by
    intro i j
    obtain ⟨L, hL⟩ := hcompl.toIsPrecomplete.prec (f := fun n => sq n i j) (by
      intro m n hmn
      simp only [Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, SModEq.sub_mem,
        Ideal.mem_span_singleton]
      have := hcong m n hmn i j
      rw [Matrix.sub_apply] at this
      rw [← dvd_neg, neg_sub]; exact this)
    refine ⟨L, fun n => ?_⟩
    have := hL n
    simp only [Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, SModEq.sub_mem,
      Ideal.mem_span_singleton] at this
    rw [← dvd_neg, neg_sub]; exact this
  choose L hL using hlim
  set Lm : Matrix (Fin d) (Fin d) (WittVector p k) := Matrix.of L
  have hD : ∀ n, ∃ D, Lm = sq n + ((p : WittVector p k) ^ n) • D := by
    intro n
    choose D hD using fun i j => hL i j n
    exact ⟨Matrix.of D, Matrix.ext fun i j => by
      simp only [Lm, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← hD i j]; ring⟩
  have heq : Lm.map φ = Nm * Lm := by
    refine Matrix.ext fun i j => ?_
    rw [← sub_eq_zero]
    apply hcompl.toIsHausdorff.haus
    intro n
    simp only [Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, SModEq.sub_mem,
      Ideal.mem_span_singleton, sub_zero]
    obtain ⟨D, hDn⟩ := hD n
    obtain ⟨-, E, hE⟩ := hsq n
    have e : Lm.map φ - Nm * Lm = (sq n).map φ - Nm * sq n + ((p : WittVector p k) ^ n) • (D.map φ - Nm * D) := by
      rw [hDn]
      refine Matrix.ext fun i j => ?_
      simp [Matrix.mul_add, Matrix.mul_smul, map_pow, map_natCast, φ]
      ring
    have e2 := congrFun (congrFun e i) j
    rw [hE] at e2
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e2
    rw [e2]
    exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) (dvd_mul_right _ _)
  have hcL : Lm.map c = V0 := by
    obtain ⟨D, hDn⟩ := hD 1
    rw [hDn, map_add', hcsmul 0 D, add_zero]
    exact (hsq 1).1
  have hdet : IsUnit Lm.det := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    have : c Lm.det = V0.det := by
      rw [← hcL]; exact RingHom.map_det c Lm
    exact fun h0 => hV0.ne_zero (this ▸ h0)
  refine ⟨((Matrix.isUnit_iff_isUnit_det Lm).2 hdet).unit, ?_⟩
  rw [IsUnit.unit_spec]
  exact heq
end GlobalTheory.LangWitt
