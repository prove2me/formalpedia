-- Prove2me | Definitions.hex_fe.hex_d6.Def_CommutativeRankNC_Approximation_L3_ParseB
-- name    : CommutativeRankNC_Approximation_L3_ParseB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:04:02.156074+00:00
-- url     : https://prove2.me/theorems/fed6c032-b127-590a-a9c1-39e6debffe63
-- title:
--   Input parsing circuits (part 2): values
-- statement:
--   Value lemmas of the parsing arrays: for $x=\mathrm{enc}(B)$ the outputs give the one-hot encodings of $n$ and $m$ and, for every slot $(i,u,v)$, the sign, magnitude bits and denominator bits of the entry $B_i(u,v)$ (or of $0$ outside the real range).
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_d1.hex_bc.Def_CommutativeRankNC_Approximation_L3_ParseA
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace PA
theorem lin_lt_head {d a b : ℕ} {ds as bs : List ℕ} (has : List.Forall₂ (· < ·) as ds)
    (hab : a < b) : lin (d :: ds) (a :: as) < lin (d :: ds) (b :: bs) := by
  simp only [lin, List.headD_cons, List.tail_cons]
  have h1 := lin_lt_prod has
  have h2 : (a + 1) * ds.prod ≤ b * ds.prod := Nat.mul_le_mul_right _ hab
  nlinarith
section vals
variable {P : Prog} {base : ℕ} {wE : E} (hP : Placed P base wE) (x : List Bool)
include hP
theorem vPOW (j : ℕ) (hj : j ≤ hgt x.length) (p q : ℕ) (hp : p < x.length + 1)
    (hq : q < x.length + 1) :
    val P x (base + 9) [j, p, q, hgt x.length, 0] = true ↔
      Pw (x.length + 1) (Rnext x) j p q := by
  have hd := h9 hP
  have hK : x.length + 1 ≤ 2 ^ hgt x.length := (lt_two_pow_hgt _).le
  induction j generalizing p q with
  | zero =>
    have := tree_root P x (base + 9) _ _ _ _ hd [0, p, q]
      (by simp [N1, E.eval, hE_eval, hp, hq]) (x.length + 1) (fun r => by simp [N1, E.eval]) hK
      (fun r => val P x (base + 8) [p + 1, r] && val P x (base + 8) [r, q]) (by
        intro r hr
        simp only [List.cons_append, List.nil_append, bodyVal_ite, E.eval, List.getD_cons_zero,
          zero_lt_one, if_true]
        rw [bodyVal_and, refVal_arr (h8 hP) (by rw [dimsN_FE]; simp [E.eval]; omega)
          (Or.inl (by omega)), refVal_arr (h8 hP) (by rw [dimsN_FE]; simp [E.eval]; omega)
          (Or.inl (by omega))]
        simp [E.eval])
    rw [show [0, p, q, hgt x.length, 0] = [0, p, q] ++ [hgt x.length, 0] from rfl, this]
    simp only [if_true, decide_eq_true_eq, Bool.and_eq_true, Pw, Rnext]
    constructor
    · rintro ⟨r, hr, h1, h2⟩
      exact ⟨r, hr, (vFE hP x _ _ (by omega) hr).1 h1, (vFE hP x _ _ (by omega) hq).1 h2⟩
    · rintro ⟨r, hr, h1, h2⟩
      exact ⟨r, hr, (vFE hP x _ _ (by omega) hr).2 h1, (vFE hP x _ _ (by omega) hq).2 h2⟩
  | succ j ih =>
    have := tree_root P x (base + 9) _ _ _ _ hd [j + 1, p, q]
      (by simp [N1, E.eval, hE_eval, hp, hq]; omega) (x.length + 1)
      (fun r => by simp [N1, E.eval]) hK
      (fun r => val P x (base + 9) [j, p, r, hgt x.length, 0] &&
        val P x (base + 9) [j, r, q, hgt x.length, 0]) (by
        intro r hr
        simp only [List.cons_append, List.nil_append, bodyVal_ite, E.eval, List.getD_cons_zero,
          Nat.not_lt_zero, if_false, Nat.lt_one_iff, Nat.add_one_ne_zero]
        rw [bodyVal_and, refVal_arr hd (by rw [dimsN_POW]; simp [E.eval, hE_eval, rootE]; omega)
          (Or.inr ⟨rfl, by
            rw [dimsN_POW, treeD_dimsN]
            simp only [List.map_cons, List.map_nil, E.eval, N1, hE_eval, List.cons_append,
              List.nil_append, List.getD_cons_zero, List.getD_cons_succ, rootE]
            exact lin_lt_head (by simp; omega) (by omega)⟩),
          refVal_arr hd (by rw [dimsN_POW]; simp [E.eval, hE_eval, rootE]; omega)
          (Or.inr ⟨rfl, by
            rw [dimsN_POW, treeD_dimsN]
            simp only [List.map_cons, List.map_nil, E.eval, N1, hE_eval, List.cons_append,
              List.nil_append, List.getD_cons_zero, List.getD_cons_succ, rootE]
            exact lin_lt_head (by simp; omega) (by omega)⟩)]
        simp [E.eval, hE_eval, rootE])
    rw [show [j + 1, p, q, hgt x.length, 0] = [j + 1, p, q] ++ [hgt x.length, 0] from rfl, this]
    simp only [if_true, decide_eq_true_eq, Bool.and_eq_true, Pw]
    constructor
    · rintro ⟨r, hr, h1, h2⟩
      exact ⟨r, hr, (ih (by omega) _ _ hp hr).1 h1, (ih (by omega) _ _ hr hq).1 h2⟩
    · rintro ⟨r, hr, h1, h2⟩
      exact ⟨r, hr, (ih (by omega) _ _ hp hr).2 h1, (ih (by omega) _ _ hr hq).2 h2⟩
theorem vACC (j : ℕ) (hj : j ≤ hgt x.length) (e q : ℕ) (he : e < x.length + 1)
    (hq : q < x.length + 1) :
    val P x (base + 10) [j, e, q, hgt x.length, 0] = true ↔
      Ac (x.length + 1) (Rnext x) (fun q => val P x (base + 7) [q, hgt x.length, 0] = true)
        j e q := by
  have hd := h10 hP
  have hK : x.length + 1 ≤ 2 ^ hgt x.length := (lt_two_pow_hgt _).le
  induction j generalizing q with
  | zero =>
    have := tree_root P x (base + 10) _ _ _ _ hd [0, e, q]
      (by simp [N1, E.eval, hE_eval, he, hq]) (x.length + 1) (fun r => by simp [N1, E.eval]) hK
      (fun r => decide (r < 1) && val P x (base + 7) [q, hgt x.length, 0]) (by
        intro r hr
        simp only [List.cons_append, List.nil_append, bodyVal_ite, E.eval, List.getD_cons_zero,
          List.getD_cons_succ, zero_lt_one, if_true]
        split_ifs with h
        · rw [bodyVal_and, refVal_arr (h7 hP) (by rw [dimsN_S0]; simp [E.eval, hE_eval, rootE]; omega)
            (Or.inl (by omega)), refVal_TRUE hP x _ _ _ (by omega)]
          simp [E.eval, hE_eval, rootE, h]
        · simp [h, bodyVal_const])
    rw [show [0, e, q, hgt x.length, 0] = [0, e, q] ++ [hgt x.length, 0] from rfl, this]
    simp only [if_true, decide_eq_true_eq, Bool.and_eq_true, Ac]
    constructor
    · rintro ⟨r, _, _, h2⟩; exact h2
    · intro h; exact ⟨0, by omega, by simp, h⟩
  | succ j ih =>
    have hbit := (Nat.testBit_eq_decide_div_mod_eq (i := j) (x := e))
    have h2lt : e / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases hb : e / 2 ^ j % 2 < 1
    · 
      have := tree_root P x (base + 10) _ _ _ _ hd [j + 1, e, q]
        (by simp [N1, E.eval, hE_eval, he, hq]; omega) (x.length + 1)
        (fun r => by simp [N1, E.eval]) hK
        (fun r => decide (r = q) && val P x (base + 10) [j, e, q, hgt x.length, 0]) (by
          intro r hr
          simp only [List.cons_append, List.nil_append, bodyVal_ite, E.eval, List.getD_cons_zero,
            List.getD_cons_succ, Nat.not_lt_zero, if_false, Nat.lt_one_iff, Nat.add_one_ne_zero,
            Nat.add_sub_cancel, hb, if_true]
          split_ifs with c1 c2
          · simp [bodyVal_const]; omega
          · simp [bodyVal_const]; omega
          · rw [bodyVal_and, refVal_arr hd (by rw [dimsN_ACC]; simp [E.eval, hE_eval, rootE]; omega)
              (Or.inr ⟨rfl, by
                rw [dimsN_ACC, treeD_dimsN]
                simp only [List.map_cons, List.map_nil, E.eval, N1, hE_eval, List.cons_append,
                  List.nil_append, List.getD_cons_zero, List.getD_cons_succ, rootE]
                exact lin_lt_head (by simp; omega) (by omega)⟩),
              refVal_TRUE hP x _ _ _ (by omega)]
            have : r = q := by omega
            simp [E.eval, hE_eval, rootE, this])
      rw [show [j + 1, e, q, hgt x.length, 0] = [j + 1, e, q] ++ [hgt x.length, 0] from rfl, this]
      have htb : e.testBit j = false := by rw [hbit]; simp; omega
      simp only [if_true, decide_eq_true_eq, Bool.and_eq_true, Ac, htb, Bool.false_eq_true,
        if_false]
      have ihq := ih (by omega) q hq
      constructor
      · rintro ⟨r, _, _, h2⟩; exact ihq.1 h2
      · intro h; exact ⟨q, hq, by simp, ihq.2 h⟩
    · 
      have := tree_root P x (base + 10) _ _ _ _ hd [j + 1, e, q]
        (by simp [N1, E.eval, hE_eval, he, hq]; omega) (x.length + 1)
        (fun r => by simp [N1, E.eval]) hK
        (fun r => val P x (base + 10) [j, e, r, hgt x.length, 0] &&
          val P x (base + 9) [j, r, q, hgt x.length, 0]) (by
          intro r hr
          simp only [List.cons_append, List.nil_append, bodyVal_ite, E.eval, List.getD_cons_zero,
            List.getD_cons_succ, Nat.not_lt_zero, if_false, Nat.lt_one_iff, Nat.add_one_ne_zero,
            Nat.add_sub_cancel, hb]
          rw [bodyVal_and, refVal_arr hd (by rw [dimsN_ACC]; simp [E.eval, hE_eval, rootE]; omega)
              (Or.inr ⟨rfl, by
                rw [dimsN_ACC, treeD_dimsN]
                simp only [List.map_cons, List.map_nil, E.eval, N1, hE_eval, List.cons_append,
                  List.nil_append, List.getD_cons_zero, List.getD_cons_succ, rootE]
                exact lin_lt_head (by simp; omega) (by omega)⟩),
            refVal_arr (h9 hP) (by rw [dimsN_POW]; simp [E.eval, hE_eval, rootE]; omega)
              (Or.inl (by omega))]
          simp [E.eval, hE_eval, rootE])
      rw [show [j + 1, e, q, hgt x.length, 0] = [j + 1, e, q] ++ [hgt x.length, 0] from rfl, this]
      have htb : e.testBit j = true := by rw [hbit]; simp; omega
      simp only [if_true, decide_eq_true_eq, Bool.and_eq_true, Ac, htb]
      constructor
      · rintro ⟨r, hr, h1, h2⟩
        exact ⟨r, hr, (ih (by omega) r hr).1 h1, (vPOW hP x j (by omega) r q hr hq).1 h2⟩
      · rintro ⟨r, hr, h1, h2⟩
        exact ⟨r, hr, (ih (by omega) r hr).2 h1, (vPOW hP x j (by omega) r q hr hq).2 h2⟩
end vals
end PA
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace PA
open QAlgorithms.LocalHamiltonian
theorem Ac_congr (Nb : ℕ) (R : ℕ → ℕ → Prop) (S0 S0' : ℕ → Prop) (h : ∀ q < Nb, S0 q ↔ S0' q) :
    ∀ j e q, q < Nb → (Ac Nb R S0 j e q ↔ Ac Nb R S0' j e q) := by
  intro j
  induction j with
  | zero => intro e q hq; exact h q hq
  | succ j ih =>
    intro e q hq
    simp only [Ac]
    split_ifs
    · constructor
      · rintro ⟨r, hr, h1, h2⟩; exact ⟨r, hr, (ih e r hr).1 h1, h2⟩
      · rintro ⟨r, hr, h1, h2⟩; exact ⟨r, hr, (ih e r hr).2 h1, h2⟩
    · exact ih e q hq
theorem testBit_of_occ {x : List Bool} {p a b : ℕ} (h : Occ x p (encBin a)) (hb : x.length ≤ b) :
    a.testBit b = false := by
  have h1 := h.1
  rw [encBin_eq, G2_length] at h1
  rw [← bits_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
section enc
variable {P : Prog} {base : ℕ} {wE : E} (hP : Placed P base wE) {n m : ℕ} (B : Fin m → QMatrix n)
include hP
theorem vnOne_enc (j : ℕ) (hj : j < (encodeInput B).length + 1) :
    val P (encodeInput B) (base + 5) [j] = true ↔ j = n := by
  rw [vnOne hP _ j hj, ← hdr_n B j]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨c, a, b⟩
  · rintro ⟨c, a, b⟩; exact ⟨⟨a, b⟩, c⟩
theorem vONE_m (j : ℕ) (hj : j < (encodeInput B).length + 1) :
    val P (encodeInput B) (base + 4) [n + 1, j] = true ↔ j = m := by
  have hN := ents_le B
  rw [vONE hP _ _ j (by omega) hj, ← hdr_m B j]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨c, a, b⟩
  · rintro ⟨c, a, b⟩; exact ⟨⟨a, b⟩, c⟩
theorem vmOne_enc (j : ℕ) (hj : j < (encodeInput B).length + 1) :
    val P (encodeInput B) (base + 6) [j, hgt (encodeInput B).length, 0] = true ↔ j = m := by
  have hd := h6 hP
  have hN := ents_le B
  have hK : (encodeInput B).length + 1 ≤ 2 ^ hgt (encodeInput B).length := (lt_two_pow_hgt _).le
  have := tree_root P (encodeInput B) (base + 6) _ _ _ _ hd [j] (by simp [N1, E.eval, hj]) ((encodeInput B).length + 1)
    (fun r => by simp [N1, E.eval]) hK
    (fun z => val P (encodeInput B) (base + 5) [z] && val P (encodeInput B) (base + 4) [z + 1, j]) (by
      intro r hr
      rw [bodyVal_and, refVal_arr (h5 hP) (by rw [dimsN_nOne]; simp [E.eval, hr])
        (Or.inl (by omega)), refVal_arr (h4 hP) (by rw [dimsN_ONE]; simp [E.eval]; omega)
        (Or.inl (by omega))]
      simp [E.eval])
  rw [show [j, hgt (encodeInput B).length, 0] = [j] ++ [hgt (encodeInput B).length, 0] from rfl, this]
  simp only [if_true, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨z, hz, h1, h2⟩
    rw [vnOne_enc hP B z hz] at h1
    subst h1
    exact (vONE_m hP B j hj).1 h2
  · rintro rfl
    exact ⟨n, by omega, (vnOne_enc hP B n (by omega)).2 rfl, (vONE_m hP B _ hj).2 rfl⟩
theorem vS0_enc (q : ℕ) (hq : q < (encodeInput B).length + 1) :
    val P (encodeInput B) (base + 7) [q, hgt (encodeInput B).length, 0] = true ↔
      q = Spos B 0 := by
  have hd := h7 hP
  have hN := ents_le B
  have hK : (encodeInput B).length + 1 ≤ 2 ^ hgt (encodeInput B).length := (lt_two_pow_hgt _).le
  have := tree_root P (encodeInput B) (base + 7) _ _ _ _ hd [q] (by simp [N1, E.eval, hq]) ((encodeInput B).length + 1)
    (fun r => by simp [N1, E.eval]) hK
    (fun z => if q < z + 2 then false else (val P (encodeInput B) (base + 5) [z] &&
      val P (encodeInput B) (base + 6) [q - z - 2, hgt (encodeInput B).length, 0])) (by
      intro r hr
      simp only [List.cons_append, List.nil_append, bodyVal_ite, E.eval, List.getD_cons_zero,
        List.getD_cons_succ]
      by_cases h : q < r + 2
      · rw [if_pos h, if_pos h]; rfl
      · rw [if_neg h, if_neg h, bodyVal_and, refVal_arr (h5 hP) (by rw [dimsN_nOne]; simp [E.eval, hr])
          (Or.inl (by omega)), refVal_arr (h6 hP) (by rw [dimsN_mOne]; simp [E.eval, rootE, hE_eval]; omega)
          (Or.inl (by omega))]
        simp [E.eval, rootE, hE_eval])
  rw [show [q, hgt (encodeInput B).length, 0] = [q] ++ [hgt (encodeInput B).length, 0] from rfl, this, Spos_zero]
  simp only [if_true, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨z, hz, hF⟩
    split_ifs at hF with hzq
    simp only [Bool.and_eq_true] at hF
    obtain ⟨h1, h2⟩ := hF
    rw [vnOne_enc hP B z hz] at h1
    subst h1
    rw [vmOne_enc hP B _ (by omega)] at h2
    omega
  · intro hq'
    refine ⟨n, by omega, ?_⟩
    rw [if_neg (by omega), Bool.and_eq_true, vnOne_enc hP B n (by omega),
      vmOne_enc hP B _ (by omega)]
    omega
theorem vStart (e q : ℕ) (he : e < (encodeInput B).length + 1)
    (hq : q < (encodeInput B).length + 1) :
    val P (encodeInput B) (base + 10)
        [hgt (encodeInput B).length, e, q, hgt (encodeInput B).length, 0] = true ↔
      e ≤ (ents B).length ∧ q = Spos B e := by
  rw [vACC hP _ _ le_rfl e q he hq]
  rw [Ac_congr _ _ _ (fun q => q = Spos B 0) (fun q hq => vS0_enc hP B q hq) _ e q hq]
  rw [Ac_chain ((encodeInput B).length + 1) (Rnext (encodeInput B)) (Spos B) (ents B).length
    (fun e _ => by have := Spos_le B e; omega) (fun e he q => Rnext_ent B e he q)
    (fun q => Rnext_end B q) _ (fun q => Iff.rfl)]
  have : e % 2 ^ hgt (encodeInput B).length = e :=
    Nat.mod_eq_of_lt (by have := lt_two_pow_hgt (encodeInput B).length; omega)
  rw [this]
omit hP in
theorem start_end : Spos B (ents B).length = (encodeInput B).length := Spos_ents B
theorem vSG (e : ℕ) (he : e < (encodeInput B).length + 1) :
    val P (encodeInput B) (base + 11) [e, hgt (encodeInput B).length, 0] = true ↔
      ∃ h : e < (ents B).length, (ents B)[e].num < 0 := by
  have hd := h11 hP
  have hK : (encodeInput B).length + 1 ≤ 2 ^ hgt (encodeInput B).length := (lt_two_pow_hgt _).le
  have := tree_root P (encodeInput B) (base + 11) _ _ _ _ hd [e] (by simp [N1, E.eval, he]) ((encodeInput B).length + 1)
    (fun r => by simp [N1, E.eval]) hK
    (fun q => val P (encodeInput B) (base + 10) [hgt (encodeInput B).length, e, q, hgt (encodeInput B).length, 0] && (encodeInput B).getD q false) (by
      intro r hr
      rw [bodyVal_and, refVal_arr (h10 hP) (by rw [dimsN_ACC]; simp [E.eval, rootE, hE_eval]; omega)
        (Or.inl (by omega)), refVal_inp_getD]
      simp [E.eval, rootE, hE_eval])
  rw [show [e, hgt (encodeInput B).length, 0] = [e] ++ [hgt (encodeInput B).length, 0] from rfl, this]
  simp only [if_true, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨q, hq, h1, h2⟩
    rw [vStart hP B e q he hq] at h1
    obtain ⟨h1, rfl⟩ := h1
    rcases lt_or_eq_of_le h1 with h1 | h1
    · refine ⟨h1, ?_⟩
      rw [(occ_parts B e h1).1] at h2; simpa using h2
    · subst h1
      rw [start_end, List.getD_eq_getElem?_getD, List.getElem?_eq_none le_rfl] at h2
      simp at h2
  · rintro ⟨h1, h2⟩
    refine ⟨Spos B e, by have := Spos_le B e; omega, (vStart hP B e _ he (by
      have := Spos_le B e; omega)).2 ⟨h1.le, rfl⟩, ?_⟩
    rw [(occ_parts B e h1).1]; simpa using h2
theorem vMAG (e β : ℕ) (he : e < (encodeInput B).length + 1) (hβ : β < (encodeInput B).length) :
    val P (encodeInput B) (base + 13) [e, β, hgt (encodeInput B).length, 0] = true ↔
      ∃ h : e < (ents B).length, (ents B)[e].num.natAbs.testBit β = true := by
  have hd := h13 hP
  have hK : (encodeInput B).length + 1 ≤ 2 ^ hgt (encodeInput B).length := (lt_two_pow_hgt _).le
  have := tree_root P (encodeInput B) (base + 13) _ _ _ _ hd [e, β] (by simp [N1, E.eval, he, hβ])
    ((encodeInput B).length + 1) (fun r => by simp [N1, E.eval]) hK
    (fun q => val P (encodeInput B) (base + 10) [hgt (encodeInput B).length, e, q, hgt (encodeInput B).length, 0] &&
      val P (encodeInput B) (base + 12) [q + 1, β]) (by
      intro r hr
      rw [bodyVal_and, refVal_arr (h10 hP) (by rw [dimsN_ACC]; simp [E.eval, rootE, hE_eval]; omega)
        (Or.inl (by omega)), refVal_arr (h12 hP) (by rw [dimsN_FB]; simp [E.eval]; omega)
        (Or.inl (by omega))]
      simp [E.eval, rootE, hE_eval])
  rw [show [e, β, hgt (encodeInput B).length, 0] = [e, β] ++ [hgt (encodeInput B).length, 0] from rfl, this]
  simp only [if_true, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨q, hq, h1, h2⟩
    rw [vStart hP B e q he hq] at h1
    obtain ⟨h1, rfl⟩ := h1
    rw [vFB hP (encodeInput B) _ _ (by omega) hβ] at h2
    rcases lt_or_eq_of_le h1 with h1 | h1
    · exact ⟨h1, (FB_field (occ_parts B e h1).2.1 β).1 h2⟩
    · subst h1
      have := h2.2
      rw [start_end, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at this
      simp at this
  · rintro ⟨h1, h2⟩
    have hs := Spos_le B e
    refine ⟨Spos B e, by omega, (vStart hP B e _ he (by omega)).2 ⟨h1.le, rfl⟩, ?_⟩
    rw [vFB hP (encodeInput B) _ _ (by omega) hβ]
    exact (FB_field (occ_parts B e h1).2.1 β).2 h2
theorem vD1 (e q1 : ℕ) (he : e < (encodeInput B).length + 1)
    (hq1 : q1 < (encodeInput B).length + 1) :
    val P (encodeInput B) (base + 14) [e, q1, hgt (encodeInput B).length, 0] = true ↔
      ∃ h : e < (ents B).length, q1 = Spos B e + 1 + (encBin (ents B)[e].num.natAbs).length := by
  have hd := h14 hP
  have hK : (encodeInput B).length + 1 ≤ 2 ^ hgt (encodeInput B).length := (lt_two_pow_hgt _).le
  have := tree_root P (encodeInput B) (base + 14) _ _ _ _ hd [e, q1] (by simp [N1, E.eval, he, hq1])
    ((encodeInput B).length + 1) (fun r => by simp [N1, E.eval]) hK
    (fun q => val P (encodeInput B) (base + 10) [hgt (encodeInput B).length, e, q, hgt (encodeInput B).length, 0] &&
      val P (encodeInput B) (base + 8) [q + 1, q1]) (by
      intro r hr
      rw [bodyVal_and, refVal_arr (h10 hP) (by rw [dimsN_ACC]; simp [E.eval, rootE, hE_eval]; omega)
        (Or.inl (by omega)), refVal_arr (h8 hP) (by rw [dimsN_FE]; simp [E.eval]; omega)
        (Or.inl (by omega))]
      simp [E.eval, rootE, hE_eval])
  rw [show [e, q1, hgt (encodeInput B).length, 0] = [e, q1] ++ [hgt (encodeInput B).length, 0] from rfl, this]
  simp only [if_true, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨q, hq, h1, h2⟩
    rw [vStart hP B e q he hq] at h1
    obtain ⟨h1, rfl⟩ := h1
    rw [vFE hP (encodeInput B) _ _ (by omega) hq1] at h2
    rcases lt_or_eq_of_le h1 with h1 | h1
    · exact ⟨h1, (FEv_field (occ_parts B e h1).2.1 q1).1 h2⟩
    · subst h1
      have := h2.1
      rw [start_end] at this
      omega
  · rintro ⟨h1, h2⟩
    have hs := Spos_le B e
    refine ⟨Spos B e, by omega, (vStart hP B e _ he (by omega)).2 ⟨h1.le, rfl⟩, ?_⟩
    rw [vFE hP (encodeInput B) _ _ (by omega) hq1]
    exact (FEv_field (occ_parts B e h1).2.1 q1).2 h2
theorem vDEN (e β : ℕ) (he : e < (encodeInput B).length + 1) (hβ : β < (encodeInput B).length) :
    val P (encodeInput B) (base + 15) [e, β, hgt (encodeInput B).length, 0] = true ↔
      ∃ h : e < (ents B).length, (ents B)[e].den.testBit β = true := by
  have hd := h15 hP
  have hK : (encodeInput B).length + 1 ≤ 2 ^ hgt (encodeInput B).length := (lt_two_pow_hgt _).le
  have := tree_root P (encodeInput B) (base + 15) _ _ _ _ hd [e, β] (by simp [N1, E.eval, he, hβ])
    ((encodeInput B).length + 1) (fun r => by simp [N1, E.eval]) hK
    (fun q1 => val P (encodeInput B) (base + 14) [e, q1, hgt (encodeInput B).length, 0] && val P (encodeInput B) (base + 12) [q1, β]) (by
      intro r hr
      rw [bodyVal_and, refVal_arr (h14 hP) (by rw [dimsN_D1]; simp [E.eval, rootE, hE_eval]; omega)
        (Or.inl (by omega)), refVal_arr (h12 hP) (by rw [dimsN_FB]; simp [E.eval]; omega)
        (Or.inl (by omega))]
      simp [E.eval, rootE, hE_eval])
  rw [show [e, β, hgt (encodeInput B).length, 0] = [e, β] ++ [hgt (encodeInput B).length, 0] from rfl, this]
  simp only [if_true, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨q1, hq1, h1, h2⟩
    rw [vD1 hP B e q1 he hq1] at h1
    obtain ⟨h1, rfl⟩ := h1
    rw [vFB hP (encodeInput B) _ _ (by omega) hβ] at h2
    exact ⟨h1, (FB_field (occ_parts B e h1).2.2 β).1 h2⟩
  · rintro ⟨h1, h2⟩
    have hocc := (occ_parts B e h1).2.2
    have hl := hocc.1
    refine ⟨Spos B e + 1 + (encBin (ents B)[e].num.natAbs).length, by omega,
      (vD1 hP B e _ he (by omega)).2 ⟨h1, rfl⟩, ?_⟩
    rw [vFB hP (encodeInput B) _ _ (by omega) hβ]
    exact (FB_field hocc β).2 h2
theorem vRI (i : ℕ) (hi : i < (encodeInput B).length) :
    val P (encodeInput B) (base + 16) [i, hgt (encodeInput B).length, 0] = true ↔ i < m := by
  have hd := h16 hP
  have hN := ents_le B
  have hK : (encodeInput B).length + 1 ≤ 2 ^ hgt (encodeInput B).length := (lt_two_pow_hgt _).le
  have := tree_root P (encodeInput B) (base + 16) _ _ _ _ hd [i] (by simp [E.eval, hi]) ((encodeInput B).length + 1)
    (fun r => by simp [N1, E.eval]) hK
    (fun r => decide (i < r) && val P (encodeInput B) (base + 6) [r, hgt (encodeInput B).length, 0]) (by
      intro r hr
      simp only [List.cons_append, List.nil_append, bodyVal_ite, E.eval, List.getD_cons_zero,
        List.getD_cons_succ]
      split_ifs with h
      · rw [bodyVal_and, refVal_arr (h6 hP) (by rw [dimsN_mOne]; simp [E.eval, rootE, hE_eval]; omega)
          (Or.inl (by omega)), refVal_TRUE hP (encodeInput B) _ _ _ (by omega)]
        simp [E.eval, rootE, hE_eval, h]
      · simp [bodyVal_const, h])
  rw [show [i, hgt (encodeInput B).length, 0] = [i] ++ [hgt (encodeInput B).length, 0] from rfl, this]
  simp only [if_true, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    rw [vmOne_enc hP B r hr] at h2; omega
  · intro h
    exact ⟨m, by omega, h, (vmOne_enc hP B m (by omega)).2 rfl⟩
theorem vRUV (u v : ℕ) (hu : u < (encodeInput B).length) (hv : v < (encodeInput B).length) :
    val P (encodeInput B) (base + 17) [u, v, hgt (encodeInput B).length, 0] = true ↔
      u < n ∧ v < n := by
  have hd := h17 hP
  have hN := ents_le B
  have hK : (encodeInput B).length + 1 ≤ 2 ^ hgt (encodeInput B).length := (lt_two_pow_hgt _).le
  have := tree_root P (encodeInput B) (base + 17) _ _ _ _ hd [u, v] (by simp [E.eval, hu, hv]) ((encodeInput B).length + 1)
    (fun r => by simp [N1, E.eval]) hK
    (fun r => decide (u < r) && decide (v < r) && val P (encodeInput B) (base + 5) [r]) (by
      intro r hr
      simp only [List.cons_append, List.nil_append, bodyVal_ite, E.eval, List.getD_cons_zero,
        List.getD_cons_succ]
      split_ifs with h h'
      · rw [bodyVal_and, refVal_arr (h5 hP) (by rw [dimsN_nOne]; simp [E.eval]; omega)
          (Or.inl (by omega)), refVal_TRUE hP (encodeInput B) _ _ _ (by omega)]
        simp [E.eval, h, h']
      · simp [bodyVal_const, h, h']
      · simp [bodyVal_const, h])
  rw [show [u, v, hgt (encodeInput B).length, 0] = [u, v] ++ [hgt (encodeInput B).length, 0] from rfl, this]
  simp only [if_true, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨r, hr, ⟨h1, h2⟩, h3⟩
    rw [vnOne_enc hP B r hr] at h3; subst h3; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨n, by omega, ⟨h1, h2⟩, (vnOne_enc hP B n (by omega)).2 rfl⟩
end enc
end PA
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace PA
open QAlgorithms.LocalHamiltonian
section slot
variable {n m : ℕ} (B : Fin m → QMatrix n)
theorem eslot_lt (i u v : ℕ) (hi : i < m) (hu : u < n) (hv : v < n) :
    i * (n * n) + (u * n + v) < (ents B).length := by
  rw [ents_length]
  have h1 : u * n + v < n * n := by nlinarith
  have h2 : (i + 1) * (n * n) ≤ m * (n * n) := Nat.mul_le_mul_right _ hi
  nlinarith
theorem ents_slot (i u v : ℕ) (hi : i < m) (hu : u < n) (hv : v < n) :
    (ents B)[i * (n * n) + (u * n + v)]'(eslot_lt B i u v hi hu hv) = entQ B i u v := by
  have := ents_get B i u v hi hu hv
  rw [List.getElem?_eq_getElem (eslot_lt B i u v hi hu hv)] at this
  exact Option.some.inj this
theorem entQ_not_real (i u v : ℕ) (h : ¬ (i < m ∧ u < n ∧ v < n)) : entQ B i u v = 0 := by
  simp [entQ, h]
end slot
section enc
variable {P : Prog} {base : ℕ} {wE : E} (hP : Placed P base wE) {n m : ℕ} (B : Fin m → QMatrix n)
include hP
theorem vSS (i u v : ℕ) (hi : i < m) (hu : u < n) (hv : v < n) :
    val P (encodeInput B) (base + 20) [i, u, v, hgt (encodeInput B).length, 0] = true ↔
      (entQ B i u v).num < 0 := by
  have hd := h20 hP
  have hN := ents_le B
  have hK : (encodeInput B).length + 1 ≤ 2 ^ hgt (encodeInput B).length := (lt_two_pow_hgt _).le
  have hel := eslot_lt B i u v hi hu hv
  have := tree_root P (encodeInput B) (base + 20) _ _ _ _ hd [i, u, v]
    (by simp [E.eval]; omega) ((encodeInput B).length + 1)
    (fun r => by simp [N1, E.eval]) hK
    (fun r => val P (encodeInput B) (base + 5) [r] &&
      (decide (i * (r * r) + (u * r + v) < (encodeInput B).length + 1) &&
        val P (encodeInput B) (base + 11) [i * (r * r) + (u * r + v), hgt (encodeInput B).length, 0]))
    (by
      intro r hr
      rw [bodyVal_and, refVal_arr (h5 hP) (by rw [dimsN_nOne]; simp [E.eval]; omega)
        (Or.inl (by omega))]
      by_cases hlt : i * (r * r) + (u * r + v) < (encodeInput B).length + 1
      · rw [refVal_arr (h11 hP) (by rw [dimsN_SG]; simp [E.eval, rootE, eIdx, hE_eval]; omega)
          (Or.inl (by omega))]
        simp [E.eval, rootE, eIdx, hE_eval, hlt]
      · rw [refVal_arr_none (h11 hP) (by rw [dimsN_SG]; simp [E.eval, rootE, eIdx, hE_eval]; omega)]
        simp [E.eval, hlt])
  rw [show [i, u, v, hgt (encodeInput B).length, 0] = [i, u, v] ++
    [hgt (encodeInput B).length, 0] from rfl, this]
  simp only [if_true, decide_eq_true_eq, Bool.and_eq_true]
  rw [← ents_slot B i u v hi hu hv]
  constructor
  · rintro ⟨r, hr, h1, h2, h3⟩
    rw [vnOne_enc hP B r hr] at h1
    subst h1
    rw [vSG hP B _ h2] at h3
    obtain ⟨_, h3⟩ := h3
    exact h3
  · intro h
    exact ⟨n, by omega, (vnOne_enc hP B n (by omega)).2 rfl, by omega,
      (vSG hP B _ (by omega)).2 ⟨hel, h⟩⟩
theorem vMS (i u v b : ℕ) (hi : i < m) (hu : u < n) (hv : v < n)
    (hb : b < (encodeInput B).length) :
    val P (encodeInput B) (base + 21) [i, u, v, b, hgt (encodeInput B).length, 0] = true ↔
      (entQ B i u v).num.natAbs.testBit b = true := by
  have hd := h21 hP
  have hN := ents_le B
  have hK : (encodeInput B).length + 1 ≤ 2 ^ hgt (encodeInput B).length := (lt_two_pow_hgt _).le
  have hel := eslot_lt B i u v hi hu hv
  have := tree_root P (encodeInput B) (base + 21) _ _ _ _ hd [i, u, v, b]
    (by simp [E.eval]; omega) ((encodeInput B).length + 1)
    (fun r => by simp [N1, E.eval]) hK
    (fun r => val P (encodeInput B) (base + 5) [r] &&
      (decide (i * (r * r) + (u * r + v) < (encodeInput B).length + 1) &&
        val P (encodeInput B) (base + 13)
          [i * (r * r) + (u * r + v), b, hgt (encodeInput B).length, 0]))
    (by
      intro r hr
      rw [bodyVal_and, refVal_arr (h5 hP) (by rw [dimsN_nOne]; simp [E.eval]; omega)
        (Or.inl (by omega))]
      by_cases hlt : i * (r * r) + (u * r + v) < (encodeInput B).length + 1
      · rw [refVal_arr (h13 hP) (by rw [dimsN_MAG]; simp [E.eval, rootE, eIdx, hE_eval]; omega)
          (Or.inl (by omega))]
        simp [E.eval, rootE, eIdx, hE_eval, hlt]
      · rw [refVal_arr_none (h13 hP) (by rw [dimsN_MAG]; simp [E.eval, rootE, eIdx, hE_eval]; omega)]
        simp [E.eval, hlt])
  rw [show [i, u, v, b, hgt (encodeInput B).length, 0] = [i, u, v, b] ++
    [hgt (encodeInput B).length, 0] from rfl, this]
  simp only [if_true, decide_eq_true_eq, Bool.and_eq_true]
  rw [← ents_slot B i u v hi hu hv]
  constructor
  · rintro ⟨r, hr, h1, h2, h3⟩
    rw [vnOne_enc hP B r hr] at h1
    subst h1
    rw [vMAG hP B _ _ h2 hb] at h3
    obtain ⟨_, h3⟩ := h3
    exact h3
  · intro h
    exact ⟨n, by omega, (vnOne_enc hP B n (by omega)).2 rfl, by omega,
      (vMAG hP B _ _ (by omega) hb).2 ⟨hel, h⟩⟩
theorem vDS (i u v b : ℕ) (hi : i < m) (hu : u < n) (hv : v < n)
    (hb : b < (encodeInput B).length) :
    val P (encodeInput B) (base + 22) [i, u, v, b, hgt (encodeInput B).length, 0] = true ↔
      (entQ B i u v).den.testBit b = true := by
  have hd := h22 hP
  have hN := ents_le B
  have hK : (encodeInput B).length + 1 ≤ 2 ^ hgt (encodeInput B).length := (lt_two_pow_hgt _).le
  have hel := eslot_lt B i u v hi hu hv
  have := tree_root P (encodeInput B) (base + 22) _ _ _ _ hd [i, u, v, b]
    (by simp [E.eval]; omega) ((encodeInput B).length + 1)
    (fun r => by simp [N1, E.eval]) hK
    (fun r => val P (encodeInput B) (base + 5) [r] &&
      (decide (i * (r * r) + (u * r + v) < (encodeInput B).length + 1) &&
        val P (encodeInput B) (base + 15)
          [i * (r * r) + (u * r + v), b, hgt (encodeInput B).length, 0]))
    (by
      intro r hr
      rw [bodyVal_and, refVal_arr (h5 hP) (by rw [dimsN_nOne]; simp [E.eval]; omega)
        (Or.inl (by omega))]
      by_cases hlt : i * (r * r) + (u * r + v) < (encodeInput B).length + 1
      · rw [refVal_arr (h15 hP) (by rw [dimsN_DEN]; simp [E.eval, rootE, eIdx, hE_eval]; omega)
          (Or.inl (by omega))]
        simp [E.eval, rootE, eIdx, hE_eval, hlt]
      · rw [refVal_arr_none (h15 hP) (by rw [dimsN_DEN]; simp [E.eval, rootE, eIdx, hE_eval]; omega)]
        simp [E.eval, hlt])
  rw [show [i, u, v, b, hgt (encodeInput B).length, 0] = [i, u, v, b] ++
    [hgt (encodeInput B).length, 0] from rfl, this]
  simp only [if_true, decide_eq_true_eq, Bool.and_eq_true]
  rw [← ents_slot B i u v hi hu hv]
  constructor
  · rintro ⟨r, hr, h1, h2, h3⟩
    rw [vnOne_enc hP B r hr] at h1
    subst h1
    rw [vDEN hP B _ _ h2 hb] at h3
    obtain ⟨_, h3⟩ := h3
    exact h3
  · intro h
    exact ⟨n, by omega, (vnOne_enc hP B n (by omega)).2 rfl, by omega,
      (vDEN hP B _ _ (by omega) hb).2 ⟨hel, h⟩⟩
theorem vREAL (i u v : ℕ) (hi : i < (encodeInput B).length) (hu : u < (encodeInput B).length)
    (hv : v < (encodeInput B).length) :
    val P (encodeInput B) (base + 18) [i, u, v] = true ↔ i < m ∧ u < n ∧ v < n := by
  have hd := h18 hP
  rw [val_unfold P _ _ _ (lt_len_of hd)
    (by rw [indices_mem_iff, declAt_of hd, dimsN_REAL]; simp [hi, hu, hv]), declAt_of hd]
  simp only [dREAL, rootE, List.cons_append, List.nil_append]
  rw [bodyVal_and, refVal_arr (h16 hP) (by rw [dimsN_RI]; simp [E.eval, hE_eval, hi])
    (Or.inl (by omega)), refVal_arr (h17 hP) (by rw [dimsN_RUV]; simp [E.eval, hE_eval, hu, hv])
    (Or.inl (by omega))]
  simp only [List.map_cons, List.map_nil, E.eval, List.getD_cons_zero, List.getD_cons_succ, hE_eval]
  rw [Bool.and_eq_true, vRI hP B i hi, vRUV hP B u v hu hv]
theorem vNR (i u v : ℕ) (hi : i < (encodeInput B).length) (hu : u < (encodeInput B).length)
    (hv : v < (encodeInput B).length) :
    val P (encodeInput B) (base + 19) [i, u, v] = !val P (encodeInput B) (base + 18) [i, u, v] := by
  have hd := h19 hP
  rw [val_unfold P _ _ _ (lt_len_of hd)
    (by rw [indices_mem_iff, declAt_of hd, dimsN_NR]; simp [hi, hu, hv]), declAt_of hd]
  simp only [dNR]
  rw [bodyVal_not _ _ _ _ _ _ (by
      rw [resolve_arr (h18 hP) (by rw [dimsN_REAL]; simp [E.eval, hi, hu, hv]) (Or.inl (by omega))]
      simp),
    refVal_arr (h18 hP) (by rw [dimsN_REAL]; simp [E.eval, hi, hu, hv]) (Or.inl (by omega))]
  simp [E.eval]
theorem val_sgn (i u v : ℕ) (hi : i < (encodeInput B).length) (hu : u < (encodeInput B).length)
    (hv : v < (encodeInput B).length) :
    val P (encodeInput B) (sgnA base) [i, u, v] = true ↔ (entQ B i u v).num < 0 := by
  have hd := h23 hP
  unfold sgnA
  rw [val_unfold P _ _ _ (lt_len_of hd)
    (by rw [indices_mem_iff, declAt_of hd, dimsN_sgn]; simp [hi, hu, hv]), declAt_of hd]
  simp only [dsgn, rootE, List.cons_append, List.nil_append]
  rw [bodyVal_and, refVal_arr (h18 hP) (by rw [dimsN_REAL]; simp [E.eval, hi, hu, hv])
    (Or.inl (by omega)), refVal_arr (h20 hP) (by rw [dimsN_SS]; simp [E.eval, hE_eval, hi, hu, hv])
    (Or.inl (by omega))]
  simp only [List.map_cons, List.map_nil, E.eval, List.getD_cons_zero, List.getD_cons_succ, hE_eval]
  rw [Bool.and_eq_true, vREAL hP B i u v hi hu hv]
  by_cases hr : i < m ∧ u < n ∧ v < n
  · rw [vSS hP B i u v hr.1 hr.2.1 hr.2.2]; simp [hr]
  · rw [entQ_not_real B i u v hr]; simp [hr]
theorem val_mag (i u v b : ℕ) (hi : i < (encodeInput B).length) (hu : u < (encodeInput B).length)
    (hv : v < (encodeInput B).length) (hb : b < wE.eval (encodeInput B).length []) :
    val P (encodeInput B) (magA base) [i, u, v, b] = true ↔
      (entQ B i u v).num.natAbs.testBit b = true := by
  have hd := h24 hP
  unfold magA
  rw [val_unfold P _ _ _ (lt_len_of hd)
    (by rw [indices_mem_iff, declAt_of hd, dimsN_mag]; simp [hi, hu, hv, hb]), declAt_of hd]
  simp only [dmag, rootE, List.cons_append, List.nil_append]
  rw [bodyVal_and, refVal_arr (h18 hP) (by rw [dimsN_REAL]; simp [E.eval, hi, hu, hv])
    (Or.inl (by omega))]
  simp only [List.map_cons, List.map_nil, E.eval, List.getD_cons_zero, List.getD_cons_succ]
  rw [Bool.and_eq_true, vREAL hP B i u v hi hu hv]
  by_cases hr : i < m ∧ u < n ∧ v < n
  · by_cases hbN : b < (encodeInput B).length
    · rw [refVal_arr (h21 hP) (by rw [dimsN_MS]; simp [E.eval, hE_eval, hi, hu, hv, hbN])
        (Or.inl (by omega))]
      simp only [List.map_cons, List.map_nil, E.eval, List.getD_cons_zero, List.getD_cons_succ,
        hE_eval]
      rw [vMS hP B i u v b hr.1 hr.2.1 hr.2.2 hbN]; simp [hr]
    · rw [refVal_arr_none (h21 hP) (by rw [dimsN_MS]; simp [E.eval, hE_eval, hbN])]
      have hel := eslot_lt B i u v hr.1 hr.2.1 hr.2.2
      have := testBit_of_occ (occ_parts B _ hel).2.1 (by omega : (encodeInput B).length ≤ b)
      rw [ents_slot B i u v hr.1 hr.2.1 hr.2.2] at this
      rw [this]; simp
  · rw [entQ_not_real B i u v hr]; simp [hr]
theorem val_den (i u v b : ℕ) (hi : i < (encodeInput B).length) (hu : u < (encodeInput B).length)
    (hv : v < (encodeInput B).length) (hb : b < wE.eval (encodeInput B).length []) :
    val P (encodeInput B) (denA base) [i, u, v, b] = true ↔
      (entQ B i u v).den.testBit b = true := by
  have hd := h25 hP
  unfold denA
  rw [val_unfold P _ _ _ (lt_len_of hd)
    (by rw [indices_mem_iff, declAt_of hd, dimsN_den]; simp [hi, hu, hv, hb]), declAt_of hd]
  simp only [dden, rootE, List.cons_append, List.nil_append, bodyVal_ite, E.eval,
    List.getD_cons_zero, List.getD_cons_succ]
  have hN : 0 < (encodeInput B).length := by omega
  split_ifs with hb0
  · have hb0' : b = 0 := by omega
    subst hb0'
    rw [bodyVal_or _ _ _ _ _ _ _
        (by rw [resolve_arr (h22 hP) (by rw [dimsN_DS]; simp [E.eval, hE_eval, hi, hu, hv, hN])
          (Or.inl (by omega))]; simp)
        (by rw [resolve_arr (h19 hP) (by rw [dimsN_NR]; simp [E.eval, hi, hu, hv])
          (Or.inl (by omega))]; simp),
      refVal_arr (h22 hP) (by rw [dimsN_DS]; simp [E.eval, hE_eval, hi, hu, hv, hN])
        (Or.inl (by omega)),
      refVal_arr (h19 hP) (by rw [dimsN_NR]; simp [E.eval, hi, hu, hv]) (Or.inl (by omega))]
    simp only [List.map_cons, List.map_nil, E.eval, List.getD_cons_zero, List.getD_cons_succ,
      hE_eval]
    rw [vNR hP B i u v hi hu hv]
    by_cases hr : i < m ∧ u < n ∧ v < n
    · rw [(vREAL hP B i u v hi hu hv).2 hr, Bool.not_true, Bool.or_false,
        vDS hP B i u v 0 hr.1 hr.2.1 hr.2.2 hN]
    · have : val P (encodeInput B) (base + 18) [i, u, v] = false := by
        rw [← Bool.not_eq_true, vREAL hP B i u v hi hu hv]; exact hr
      rw [this, entQ_not_real B i u v hr]; simp
  · rw [bodyVal_and, refVal_arr (h18 hP) (by rw [dimsN_REAL]; simp [E.eval, hi, hu, hv])
      (Or.inl (by omega))]
    simp only [List.map_cons, List.map_nil, E.eval, List.getD_cons_zero, List.getD_cons_succ]
    rw [Bool.and_eq_true, vREAL hP B i u v hi hu hv]
    by_cases hr : i < m ∧ u < n ∧ v < n
    · by_cases hbN : b < (encodeInput B).length
      · rw [refVal_arr (h22 hP) (by rw [dimsN_DS]; simp [E.eval, hE_eval, hi, hu, hv, hbN])
          (Or.inl (by omega))]
        simp only [List.map_cons, List.map_nil, E.eval, List.getD_cons_zero, List.getD_cons_succ,
          hE_eval]
        rw [vDS hP B i u v b hr.1 hr.2.1 hr.2.2 hbN]; simp [hr]
      · rw [refVal_arr_none (h22 hP) (by rw [dimsN_DS]; simp [E.eval, hE_eval, hbN])]
        have hel := eslot_lt B i u v hr.1 hr.2.1 hr.2.2
        have := testBit_of_occ (occ_parts B _ hel).2.2 (by omega : (encodeInput B).length ≤ b)
        rw [ents_slot B i u v hr.1 hr.2.1 hr.2.2] at this
        rw [this]; simp
    · rw [entQ_not_real B i u v hr]
      simp only [hr, false_and, Bool.false_eq_true, false_iff, Rat.den_zero]
      rw [Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow (by omega))]; simp
theorem val_nOne (j : ℕ) (hj : j < (encodeInput B).length + 1) :
    val P (encodeInput B) (nOneA base) [j] = true ↔ j = n := vnOne_enc hP B j hj
theorem val_mOne (j : ℕ) (hj : j < (encodeInput B).length + 1) :
    val P (encodeInput B) (mOneA base) [j] = true ↔ j = m := by
  have hd := h26 hP
  unfold mOneA
  rw [val_unfold P _ _ _ (lt_len_of hd)
    (by rw [indices_mem_iff, declAt_of hd, dimsN_mOneO]; simp [hj]), declAt_of hd]
  simp only [dmOneO, rootE, List.cons_append, List.nil_append]
  rw [bodyVal_and, refVal_arr (h6 hP) (by rw [dimsN_mOne]; simp [E.eval, hE_eval, hj])
    (Or.inl (by omega)), refVal_TRUE hP _ _ _ _ (by omega)]
  simp only [List.map_cons, List.map_nil, E.eval, List.getD_cons_zero, hE_eval, Bool.and_true]
  exact vmOne_enc hP B j hj
end enc
end PA
end UC
end CommutativeRankNC.Approximation
end


