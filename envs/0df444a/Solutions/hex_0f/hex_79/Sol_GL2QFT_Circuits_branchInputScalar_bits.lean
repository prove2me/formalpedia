-- Prove2me | solution 1 for GL2QFT.Circuits.branchInputScalar_bits
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T07:35:21.543935+00:00
-- url     : https://prove2.me/submissions/3ff99f97-28dd-45be-8df5-b8f401a5950e

import Definitions.hex_82.hex_06.Def_GL2QFT_Circuits_BranchInputOperands
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.BranchInputOperands QAlgorithms
noncomputable section
open GL2QFT.Supplement.TotalA GL2QFT.Supplement.AGammaGates

namespace BranchLiterals
lemma tagCode_inl_bit (D : FieldData) (x : D.Fq) (k : ℕ) (hk : k < (D.r + 1) * D.labW) :
    D.tagCode (.inl x) ⟨k, hk⟩ =
      (if k < D.labW then false else (D.digit x (k / D.labW - 1)).testBit (k % D.labW)) := by
  have hq : 2 ≤ D.q := D.one_lt_q
  have hL : 0 < D.labW := by
    have : 4 ≤ D.q ^ 2 := by rw [sq]; exact Nat.mul_le_mul hq hq
    exact Nat.clog_pos (by decide) (by omega)
  dsimp only [FieldData.tagCode, packNat]
  by_cases h1 : k < D.labW
  · have hdiv0 : k / D.labW = 0 := Nat.div_eq_of_lt h1
    simp [h1, hdiv0]
  · have hdiv_pos : 1 ≤ k / D.labW := Nat.div_pos (not_lt.mp h1) hL
    have hdiv_ne : k / D.labW ≠ 0 := by omega
    simp [h1, hdiv_pos, hdiv_ne]

def polyEvalFq (D : FieldData) (v : ℕ → ℕ) : D.Fq :=
  ∑ j ∈ Finset.range D.r, ((v j : ℕ) : D.Fq) * (AdjoinRoot.root D.f) ^ j

lemma polyEvalFq_congr (D : FieldData) {u v : ℕ → ℕ} (h : ∀ j < D.r, u j = v j) :
    polyEvalFq D u = polyEvalFq D v := by
  unfold polyEvalFq
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Finset.mem_range.mp hj)]

lemma polyEvalFq_digits (D : FieldData) (x : D.Fq) :
    polyEvalFq D (fun j => D.digit x j) = x := by
  let P := AdjoinRoot.modByMonicHom D.f_monic x
  have hmk : AdjoinRoot.mk D.f P = x := by
    induction x using AdjoinRoot.induction_on with
    | ih q =>
      have hdiv := congrArg (AdjoinRoot.mk D.f) (Polynomial.modByMonic_add_div q D.f)
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at hdiv
      simpa [P, AdjoinRoot.modByMonicHom_mk D.f_monic q] using hdiv
  have hP_deg : P = ∑ j ∈ Finset.range D.r, Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
    by_cases h0 : P = 0
    · simp [h0]
    · have hdeg_lt : P.degree < D.f.degree := by
        induction x using AdjoinRoot.induction_on with
        | ih q =>
          dsimp only [P]
          rw [AdjoinRoot.modByMonicHom_mk D.f_monic q]
          exact Polynomial.degree_modByMonic_lt q D.f_monic
      have hlt : P.natDegree < D.r := by
        rw [← D.f_deg]
        exact Polynomial.natDegree_lt_natDegree h0 hdeg_lt
      simpa [Polynomial.C_mul_X_pow_eq_monomial] using Polynomial.as_sum_range' P D.r hlt
  have hev := congrArg (AdjoinRoot.mk D.f) hP_deg
  rw [hmk, map_sum] at hev
  have hdigit : ∀ j, ((D.digit x j : ℕ) : D.Fq) = AdjoinRoot.of D.f (P.coeff j) := fun j => by
    dsimp only [FieldData.digit, P]
    rw [← map_natCast (AdjoinRoot.of D.f), ZMod.natCast_zmod_val]
  unfold polyEvalFq
  conv_rhs => rw [hev]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, hdigit]

lemma digitW_pos (D : FieldData) : 1 ≤ D.digitW :=
  Nat.clog_pos (by decide) D.hp.two_le

lemma digitW_le_labW (D : FieldData) : D.digitW ≤ D.labW := by
  unfold FieldData.digitW FieldData.labW
  have hpq : D.p ≤ D.q ^ 2 := by
    have hq2 : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
    have hp_q : D.p ≤ D.q := by
      change D.p ≤ D.p ^ D.r
      exact Nat.le_self_pow D.hr.ne' D.p
    exact le_trans hp_q hq2
  exact Nat.clog_mono_right 2 hpq

lemma digit_lt_p (D : FieldData) (x : D.Fq) (j : ℕ) : D.digit x j < D.p :=
  ZMod.val_lt _

lemma digit_testBit_of_ge (D : FieldData) (x : D.Fq) (j i : ℕ) (hi : D.digitW ≤ i) :
    (D.digit x j).testBit i = false := by
  have hlt : D.digit x j < 2 ^ D.digitW :=
    lt_of_lt_of_le (digit_lt_p D x j) (Nat.le_pow_clog (by decide : 1 < 2) D.p)
  have hlt_i : D.digit x j < 2 ^ i :=
    lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hi)
  exact Nat.testBit_eq_false_of_lt hlt_i

lemma tagCode_inl_injective (D : FieldData) : Function.Injective (fun a : D.Fq => D.tagCode (.inl a)) := by
  intro a₁ a₂ h
  have hd : ∀ j < D.r, D.digit a₁ j = D.digit a₂ j := fun j hj => by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < D.digitW
    · have hk : (j + 1) * D.labW + i < (D.r + 1) * D.labW := by
        have h1 : i < D.labW := lt_of_lt_of_le hi (digitW_le_labW D)
        calc (j + 1) * D.labW + i < (j + 1) * D.labW + D.labW := by omega
          _ = (j + 2) * D.labW := by ring
          _ ≤ (D.r + 1) * D.labW := Nat.mul_le_mul_right _ (by omega)
      have hbit := congrArg (fun f : Qubits ((D.r + 1) * D.labW) => f ⟨(j + 1) * D.labW + i, hk⟩) h
      dsimp only at hbit
      rw [tagCode_inl_bit D a₁ _ hk, tagCode_inl_bit D a₂ _ hk] at hbit
      have hlab0 : 0 < D.labW := Nat.le_trans (digitW_pos D) (digitW_le_labW D)
      have hge : ¬ ((j + 1) * D.labW + i < D.labW) := by
        have : D.labW ≤ (j + 1) * D.labW := Nat.le_mul_of_pos_left _ (by omega); omega
      have hdiv : ((j + 1) * D.labW + i) / D.labW - 1 = j := by
        rw [add_comm ((j + 1) * D.labW) i, Nat.add_mul_div_right _ _ hlab0, Nat.div_eq_of_lt (lt_of_lt_of_le hi (digitW_le_labW D))]; omega
      have hmod : ((j + 1) * D.labW + i) % D.labW = i := by
        rw [add_comm ((j + 1) * D.labW) i, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_of_lt_of_le hi (digitW_le_labW D))]
      simpa [hge, hdiv, hmod] using hbit
    · rw [digit_testBit_of_ge D a₁ j i (not_lt.mp hi), digit_testBit_of_ge D a₂ j i (not_lt.mp hi)]
  rw [← polyEvalFq_digits D a₁, ← polyEvalFq_digits D a₂]
  exact polyEvalFq_congr D hd


private lemma charP_fq (D : FieldData) : CharP D.Fq D.p := by
  have : Fact D.p.Prime := ⟨D.hp⟩
  exact (Algebra.charP_iff (ZMod D.p) D.Fq D.p).mp (ZMod.charP D.p)

private def lit (D : FieldData) (n : ℕ) := packNat (D.r+1) D.labW fun j => if j.val=1 then n else 0
private lemma literal_cast (D : FieldData) {n : ℕ} (hn : n < D.p) :
    D.tagCode (.inl (n : D.Fq)) = lit D n := by
  have hm : (AdjoinRoot.modByMonicHom D.f_monic (n : D.Fq)) = Polynomial.C (n : ZMod D.p) := by
    change AdjoinRoot.modByMonicHom D.f_monic ((AdjoinRoot.mk D.f) (Polynomial.C (n : ZMod D.p))) = _
    rw [AdjoinRoot.modByMonicHom_mk, (Polynomial.modByMonic_eq_self_iff D.f_monic).mpr]
    apply Polynomial.degree_lt_degree
    simp [D.f_deg,D.hr]
  unfold FieldData.tagCode lit
  apply congrArg (packNat (D.r+1) D.labW)
  funext j
  by_cases h0 : j.val=0
  · simp [h0]
  · by_cases h1 : j.val=1
    · simp [h0,h1,FieldData.digit,hm,ZMod.val_natCast,Nat.mod_eq_of_lt hn]
    · have hj : j.val-1≠0 := by omega
      simp [h0,h1,FieldData.digit,hm,Polynomial.coeff_C,hj]

private lemma inv_constants (D : FieldData) (hp : D.p ≠ 2) :
    let u := (D.p+1)/2
    let v := if D.p%4=3 then (D.p+1)/4 else (3*D.p+1)/4
    u < D.p ∧ v < D.p ∧ ((u : ℕ) : D.Fq) = (2 : D.Fq)⁻¹ ∧ ((v : ℕ) : D.Fq) = (4 : D.Fq)⁻¹ := by
  letI : CharP D.Fq D.p := charP_fq D
  have hchar : ringChar D.Fq = D.p := ringChar.eq D.Fq D.p
  have h0 : (D.p : D.Fq) = 0 := CharP.cast_eq_zero _ _
  have h2 : (2 : D.Fq) ≠ 0 := Ring.two_ne_zero (hchar.trans_ne hp)
  have h4 : (4 : D.Fq) ≠ 0 := by rw [show (4 : D.Fq) = 2*2 by norm_num]; exact mul_ne_zero h2 h2
  have odd := D.hp.eq_two_or_odd.resolve_left hp
  have hodd : D.p%2=1 := odd
  have hp2 := D.hp.two_le
  dsimp only
  refine ⟨by omega,by split <;> omega,?_,?_⟩
  · rw [← one_div]
    apply (eq_div_iff h2).mpr
    have h : ((D.p+1)/2)*2=D.p+1 := by omega
    simpa [Nat.cast_add,Nat.cast_mul,h0] using congrArg (fun n : ℕ => (n : D.Fq)) h
  · rw [← one_div]
    apply (eq_div_iff h4).mpr
    split
    next h =>
      have e : ((D.p+1)/4)*4=D.p+1 := by omega
      simpa [Nat.cast_add,Nat.cast_mul,h0] using congrArg (fun n : ℕ => (n : D.Fq)) e
    next h =>
      have e : ((3*D.p+1)/4)*4=3*D.p+1 := by omega
      simpa [Nat.cast_add,Nat.cast_mul,h0] using congrArg (fun n : ℕ => (n : D.Fq)) e

end BranchLiterals
open BranchLiterals
theorem solution (D : FieldData) (t : D.Fq) :
    let literal := fun n : ℕ => packNat (D.r+1) D.labW fun j => if j.val=1 then n else 0
    let quarter := if D.p % 4 = 3 then (D.p+1)/4 else (3*D.p+1)/4
    D.tagCode (.inl (scalar D t)) =
      if D.p ≠ 2 ∧ D.tagCode (.inl t) = literal quarter then literal ((D.p+1)/2) else literal 1 := by
  classical
  let u := (D.p+1)/2
  let v := if D.p%4=3 then (D.p+1)/4 else (3*D.p+1)/4
  change D.tagCode (.inl (scalar D t)) =
    if D.p ≠ 2 ∧ D.tagCode (.inl t) = lit D v then lit D u else lit D 1
  letI : CharP D.Fq D.p := charP_fq D
  have hc : ringChar D.Fq = D.p := ringChar.eq D.Fq D.p
  have hone : D.tagCode (.inl (1 : D.Fq)) = lit D 1 := by simpa using literal_cast D D.hp.one_lt
  by_cases hp : D.p=2
  · simp [scalar,hc,hp,hone]
  · obtain ⟨hu,hv,he,hf⟩ := inv_constants D hp
    have hu' : D.tagCode (.inl (2 : D.Fq)⁻¹) = lit D u := by rw [← he]; exact literal_cast D hu
    have hv' : D.tagCode (.inl (4 : D.Fq)⁻¹) = lit D v := by rw [← hf]; exact literal_cast D hv
    have h2 : (2 : D.Fq) ≠ 0 := Ring.two_ne_zero (hc.trans_ne hp)
    have h4 : (4 : D.Fq)⁻¹ ≠ 0 := inv_ne_zero (by rw [show (4 : D.Fq) = 2*2 by norm_num]; exact mul_ne_zero h2 h2)
    by_cases h : t=(4 : D.Fq)⁻¹
    · subst t
      simp [scalar,hc,hp,h4,hv',hu']
    · have hn : D.tagCode (.inl t) ≠ lit D v := fun e => h (tagCode_inl_injective D (e.trans hv'.symm))
      simp [scalar,h,hp,hn,hone]
end
