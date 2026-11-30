-- Prove2me | Definitions.hex_e4.hex_4f.Def_HSK784P_U2
-- name    : HSK784P_U2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:05:01.571137+00:00
-- url     : https://prove2.me/theorems/e44fba9f-bebb-5e64-af21-e6b051689008
-- title:
--   d-Hitting Set element kernel: proof library unit U2
-- statement:
--   Library unit `HSK784P_U2` of the machine-checked proof of Theorem 1.1 of Sheng–Xiao, *A Near-Linear Element-Kernel for d-Hitting Set*: the pure kernelization function (core-rule kernel, greedy packing, two-level hashing, the CNF $\Phi_F$ and the variable-pair reduction), its correctness and size analysis (Lemmas 2.2, 2.4, 3.2, 4.2–4.5), its polynomial-time computability, and its implementation on the log-cost RAM with fair coins (structured-command compiler, bootstrap/preprocessing, multitape Turing machine simulator, output decoder). The unit consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   Sheng–Xiao, A Near-Linear Element-Kernel for d-Hitting Set (STOC 2027 #784, mission resources), Theorem 1.1 and Sections 2-4

import Definitions.hex_10.hex_5b.Def_HSK784P_U1

section
open HSElemKernel Turing.MultiTapeTM
namespace HSK.RAM.Prep
open TimeSpaceMA HSK.RAM
theorem flat_len (n d : ℕ) : ∀ L : List (List (Fin n)), (∀ l ∈ L, l.length ≤ d) →
    L.length ≤ (L.flatMap (fun l => l.length :: l.map Fin.val)).length ∧
      (L.flatMap (fun l => l.length :: l.map Fin.val)).length ≤ L.length * (d + 1)
  | [], _ => by simp
  | l :: L, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_map]
    have := flat_len n d L (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))
    have := h l List.mem_cons_self
    constructor
    · omega
    · rw [Nat.succ_mul]; omega
theorem inst_facts (d : ℕ) (I : HSInstance) (c : List ℕ) (hI : IsDHS d I) (hc : IsInstCode I c) :
    c.length ≤ Xof d c ∧ c.getD 1 0 + 3 ≤ c.length := by
  obtain ⟨L, hnd, _, hS, rfl⟩ := hc
  have hlen : ∀ l ∈ L, l.length ≤ d := by
    intro l hl
    have hmem : l.toFinset ∈ I.S := by
      rw [← hS, List.mem_toFinset, List.mem_map]; exact ⟨l, hl, rfl⟩
    rw [← List.toFinset_card_of_nodup (hnd l hl)]
    exact hI _ hmem
  obtain ⟨h1, h2⟩ := flat_len I.n d L hlen
  have hl : ([I.n, L.length, I.k] ++ L.flatMap (fun l => l.length :: l.map Fin.val)).length =
      3 + (L.flatMap (fun l => l.length :: l.map Fin.val)).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    try omega
  have hm : ([I.n, L.length, I.k] ++ L.flatMap (fun l => l.length :: l.map Fin.val)).getD 1 0 =
      L.length := rfl
  unfold Xof
  rw [hm]
  refine ⟨?_, by omega⟩
  split_ifs with h0
  · rw [h0, Nat.zero_mul] at h2; omega
  · have : 1 ≤ L.length := Nat.pos_of_ne_zero h0
    nlinarith
theorem len_le_bitLen : ∀ c : List ℕ, c.length ≤ bitLen c
  | [] => by simp [bitLen]
  | x :: c => by
    have := len_le_bitLen c
    simp only [bitLen, List.map_cons, List.sum_cons, List.length_cons] at *
    omega
theorem size_le_bitLen : ∀ (c : List ℕ) (i : ℕ), (c.getD i 0).size ≤ bitLen c
  | [], i => by simp [bitLen]
  | x :: c, 0 => by simp only [bitLen, List.map_cons, List.sum_cons, List.getD_cons_zero]; omega
  | x :: c, i + 1 => by
    have := size_le_bitLen c i
    simp only [bitLen, List.map_cons, List.sum_cons, List.getD_cons_succ] at *
    omega
theorem lt_bitLen (c : List ℕ) (i : ℕ) : c.getD i 0 < 2 ^ bitLen c :=
  Nat.size_le.mp (size_le_bitLen c i)
theorem Lraw_len (c : List ℕ) (X : ℕ) : (Lraw c X).length = X - 1 := by simp [Lraw]
theorem Lraw_getD (c : List ℕ) (X j : ℕ) (hj : j < X - 1) : (Lraw c X).getD j 0 = c.getD (j + 1) 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [Lraw_len]; exact hj)]
  simp [Lraw]
theorem Lraw_mem (c : List ℕ) (X v : ℕ) (hv : v ∈ Lraw c X) : ∃ j, v = c.getD (j + 1) 0 := by
  simp only [Lraw, List.mem_map, List.mem_range] at hv
  obtain ⟨j, _, rfl⟩ := hv
  exact ⟨j, rfl⟩
theorem bits_flat_len (b : ℕ) : ∀ L : List ℕ, (∀ v ∈ L, v.size ≤ b) →
    (L.flatMap (fun v => frame (Nat.bits v))).length ≤ L.length * (2 * b + 1)
  | [], _ => by simp
  | v :: L, h => by
    have := bits_flat_len b L (fun v' hv' => h v' (List.mem_cons_of_mem _ hv'))
    have := h v List.mem_cons_self
    simp only [List.flatMap_cons, List.length_append, length_frame, Nat.size_eq_bits_len,
      List.length_cons]
    nlinarith
def B0of (d : ℕ) (c : List ℕ) : ℕ := if c.getD 1 0 = 0 then 40 else (d + 40) * c.getD 1 0
def IBof (d Rtot : ℕ) (c : List ℕ) : ℕ := 2 * B0of d c + Rtot
def Mof (d Rtot : ℕ) (c : List ℕ) : ℕ :=
  IBof d Rtot c + 2 * Rof d c + 1 + Xof d c * (2 * bitLen c + 1) + 64
def Vof (d Rtot : ℕ) (c : List ℕ) : ℕ := 2 ^ (bitLen c + 2) + Mof d Rtot c
def Nof (d : ℕ) (c : List ℕ) : ℕ :=
  (d + 42) + (6 * B0of d c + 20) + (d + 25 + 4 * Nat.size (c.getD 2 0 + 2) + 8 * Yof c) +
    (8 * Rof d c + 7) + ((Xof d c - 1) * (16 * bitLen c + 14) + 4) + 3
theorem total_cost (U a b' c' d' e' f' k2 k3 k4 k5 : ℕ) (h2 : k2 ≤ b' * U) (h3 : k3 ≤ c' * U)
    (h4 : k4 ≤ d' * U) (h5 : k5 ≤ e' * U) :
    a * U + (k2 + (k3 + (k4 + (k5 + (f' * U + 0))))) ≤ (a + b' + c' + d' + e' + f') * U := by
  nlinarith
theorem prep_main (d Rtot : ℕ) (hR : 64 ≤ Rtot) (I : HSInstance) (c : List ℕ) (hI : IsDHS d I)
    (hc : IsInstCode I c) (τ : ℕ → Bool) (J : ℕ) :
    ∃ t k, Exec τ J (prepC d Rtot) ⟨memOf c, 0⟩ t k ∧
      k ≤ Nof d c * uc (Vof d Rtot c) J ∧
      t.mem 3 ≤ Mof d Rtot c ∧
      Rtot ≤ t.mem 1 ∧ t.mem 0 = 0 ∧
      t.mem 2 = (encIn (coinsOf τ (Rof d c), Lraw c (Xof d c))).length ∧
      t.mem 1 + (encIn (coinsOf τ (Rof d c), Lraw c (Xof d c))).length < t.mem 3 ∧
      (∀ j < (encIn (coinsOf τ (Rof d c), Lraw c (Xof d c))).length,
        t.mem (t.mem 1 + j) = ((encIn (coinsOf τ (Rof d c), Lraw c (Xof d c)))[j]!).toNat) ∧
      (∀ a, t.mem 3 ≤ a → t.mem a = 0) := by
  obtain ⟨hcX, hm3⟩ := inst_facts d I c hI hc
  have hcb := len_le_bitLen c
  have hX3 : 3 ≤ Xof d c := by
    unfold Xof; split_ifs with h
    · omega
    · have : 1 ≤ c.getD 1 0 := Nat.pos_of_ne_zero h
      nlinarith
  have hXB : Xof d c ≤ B0of d c := by
    unfold Xof B0of; split_ifs with h
    · omega
    · exact Nat.mul_le_mul_right _ (by omega)
  have h40 : 40 ≤ B0of d c := by
    unfold B0of; split_ifs with h
    · omega
    · have : 1 ≤ c.getD 1 0 := Nat.pos_of_ne_zero h
      nlinarith
  have hB0m : (d + 4) * c.getD 1 0 ≤ B0of d c := by
    unfold B0of; split_ifs with h
    · rw [h]; omega
    · exact Nat.mul_le_mul_right _ (by omega)
  have hVeq : Vof d Rtot c = 2 ^ (bitLen c + 2) + Mof d Rtot c := rfl
  have hIBB : IBof d Rtot c = 2 * B0of d c + Rtot := rfl
  have h2b : 4 * 2 ^ bitLen c = 2 ^ (bitLen c + 2) := by rw [pow_add]; ring
  have hXL : (Xof d c - 1) * (2 * bitLen c + 1) ≤ Xof d c * (2 * bitLen c + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hMeq : Mof d Rtot c =
      IBof d Rtot c + 2 * Rof d c + 1 + Xof d c * (2 * bitLen c + 1) + 64 := rfl
  set b := bitLen c with hb
  set B0 := B0of d c with hB0
  set X := Xof d c with hX
  set R := Rof d c with hRdef
  set IB := IBof d Rtot c with hIB
  set M := Mof d Rtot c with hM
  set V := Vof d Rtot c with hV
  set L := Lraw c X with hL
  set coins := coinsOf τ R with hcoins
  set u := encIn (coins, L) with hu
  have hu' : u = frame coins ++ L.flatMap (fun v => frame (Nat.bits v)) := encIn_eq coins L
  have hLlen : L.length = X - 1 := Lraw_len c X
  have hLb : ∀ v ∈ L, v.size ≤ b ∧ v < 2 ^ b := by
    intro v hv
    obtain ⟨j, rfl⟩ := Lraw_mem c X v hv
    exact ⟨size_le_bitLen c _, lt_bitLen c _⟩
  have hflat := bits_flat_len b L (fun v hv => (hLb v hv).1)
  have hcoinlen : coins.length = R := by simp [hcoins, coinsOf]
  have hulen : u.length = 2 * R + 1 + (L.flatMap (fun v => frame (Nat.bits v))).length := by
    rw [hu', List.length_append, length_frame, hcoinlen]
  rw [hLlen] at hflat
  have huM : IB + u.length + 64 ≤ M := by omega
  have hBnd0 : Bnd V ⟨memOf c, 0⟩ := fun a => by
    have : c.getD a 0 < 2 ^ b := lt_bitLen c a
    show c.getD a 0 ≤ V
    omega
  have e1 := boot_ok τ J V d B0 c rfl (by omega) hBnd0
  have b1 : Bnd V ⟨Function.update (memOf c) 0 B0, 0⟩ := upd_bnd hBnd0 0 B0 (by omega)
  obtain ⟨s2, k2, e2, hk2, ⟨c2cur, b2, s20, s21, s22, _, _, _, sarr, _, szer⟩⟩ :=
    copy_ok τ J V B0 c h40 (by omega) (by omega) b1
  have hk : c.getD 2 0 < 2 ^ b := lt_bitLen c 2
  obtain ⟨s3, k3, e3, hk3, s3cur, b3, s38, s318, s3f⟩ := comp_ok τ J V d B0 c s2 b2 s20 s21 s22 h40
    (by simpa using sarr 0 (by omega)) (by simpa using sarr 1 (by omega)) (by omega)
  have s3x : ∀ x, 18 < x → s3.mem x = s2.mem x := fun x hx => s3f x (by omega)
  have s3y : ∀ x, x < 7 → s3.mem x = s2.mem x := fun x hx => s3f x (by omega)
  obtain ⟨s4, k4, e4, hk4, s4cur, b4, s419, s421, s4f, s4reg⟩ := coin_ok τ J V Rtot IB R s3 b3
    (by rw [s3cur, c2cur]) (by rw [s3y 0 (by omega), s20]) (by rw [s3y 1 (by omega), s21]) s318
    (by rw [s3y 2 (by omega), s22]; rfl) (by omega)
    (fun a ha => by rw [s3x a (by omega)]; exact szer a (by omega)) (by omega)
  have s4x : ∀ x, x < IB → (x < 17 ∨ 22 < x) → s4.mem x = s3.mem x := fun x h1 h2 =>
    s4f x h1 (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨s5, k5, e5, hk5, s5cur, b5, s519, s5f, s5reg⟩ := list_ok τ J V IB B0 b coins L s4 b4
    (by rw [s4x 0 (by omega) (by omega), s3y 0 (by omega), s20])
    (by rw [s4x 1 (by omega) (by omega), s3y 1 (by omega), s21])
    (by rw [s4x 2 (by omega) (by omega), s3y 2 (by omega), s22])
    (by rw [s4x 8 (by omega) (by omega), s38, hLlen]; omega)
    (by rw [s419, length_frame, hcoinlen]; ring)
    h40 (by omega) (by omega)
    (fun j hj => by
      rw [s4x (B0 + j) (by omega) (by omega), s3x (B0 + j) (by omega),
        sarr j (by omega), Lraw_getD c X j (by omega)])
    (fun a ha => by rw [s4reg a ha, hC_full])
    (fun v hv => (hLb v hv).1) (by omega)
    (fun v hv => by have := (hLb v hv).2; rw [← hu']; omega)
  have s5x : ∀ x, x < IB → x < 19 ∨ (19 < x ∧ x < 23) → s5.mem x = s4.mem x := fun x h1 h2 =>
    s5f x h1 (by omega)
  have s50 : s5.mem 0 = 0 := by
    rw [s5x 0 (by omega) (by omega), s4x 0 (by omega) (by omega), s3y 0 (by omega), s20]
  have s51 : s5.mem 1 = 1 := by
    rw [s5x 1 (by omega) (by omega), s4x 1 (by omega) (by omega), s3y 1 (by omega), s21]
  have s521 : s5.mem 21 = IB := by rw [s5x 21 (by omega) (by omega), s421]
  rw [← hu'] at s519 s5reg
  obtain ⟨e6, b6⟩ := exec_blk τ J V finL s5 b5 (by
    simp (disch := omega) only [finL, okL_cons, okL_nil, okI, e_add, e_monus,
      Function.update_of_ne, upd_same', s519, s51, s521, s50]
    and_intros <;> first | omega | trivial)
  have t3 : (runL τ s5 finL).mem 3 = IB + u.length + 1 := by
    simp (disch := omega) only [finL, runL_cons, runL_nil, e_add, e_monus,
      Function.update_of_ne, upd_same', s519, s51, s521, s50]
  have t2 : (runL τ s5 finL).mem 2 = u.length := by
    simp (disch := omega) only [finL, runL_cons, runL_nil, e_add, e_monus,
      Function.update_of_ne, upd_same', s519, s51, s521, s50]
    omega
  have t1 : (runL τ s5 finL).mem 1 = IB := by
    simp (disch := omega) only [finL, runL_cons, runL_nil, e_add, e_monus,
      Function.update_of_ne, upd_same', s519, s51, s521, s50, Nat.add_zero]
  have t0 : (runL τ s5 finL).mem 0 = 0 := by
    simp (disch := omega) only [finL, runL_cons, runL_nil, e_add, e_monus,
      Function.update_of_ne, upd_same', s50]
  have tbig : ∀ a, IB ≤ a → (runL τ s5 finL).mem a = (u.map Bool.toNat).getD (a - IB) 0 := by
    intro a ha
    simp (disch := omega) only [finL, runL_cons, runL_nil, e_add, e_monus, Function.update_of_ne]
    exact s5reg a ha
  refine ⟨runL τ s5 finL, _, Exec.mono (seqs_cons' e1 (seqs_cons' e2 (seqs_cons' e3
    (seqs_cons' e4 (seqs_cons' e5 (seqs_cons' e6 (seqs_nil' _))))))) (total_cost _ _ _ _ _ _ _ _ _ _
    _ hk2 hk3 hk4 hk5), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.mul_le_mul_right
    simp only [Nof, ← hB0, ← hX, ← hRdef, ← hb, finL, List.length_cons, List.length_nil, hLlen]
    omega
  · rw [t3]; omega
  · rw [t1]; omega
  · exact t0
  · exact t2
  · rw [t1, t3]; omega
  · intro j hj
    rw [t1, tbig _ (by omega), Nat.add_sub_cancel_left, map_toNat_getD, getElem!_eq_getD']
  · intro a ha
    rw [t3] at ha
    rw [tbig a (by omega), List.getD_eq_default _ _ (by simp; omega)]
end HSK.RAM.Prep

end

section
open HSElemKernel Turing.MultiTapeTM
namespace HSK.RAM.Prep
open TimeSpaceMA HSK.RAM
theorem size_add_two (k : ℕ) : (k + 2).size ≤ k.size + 2 := by
  apply Nat.size_le.mpr
  have h1 := Nat.lt_size_self k
  have h2 : 2 ^ (k.size + 2) = 4 * 2 ^ k.size := by rw [pow_add]; ring
  have h3 : 1 ≤ 2 ^ k.size := Nat.one_le_two_pow
  omega
theorem pow_bound (x M : ℕ) : 2 ^ x + M < 2 ^ (x + 1 + M) := by
  have e1 := Nat.lt_two_pow_self (n := M)
  have e2 : 2 ^ M ≤ 2 ^ (x + M) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e3 : 2 ^ x ≤ 2 ^ (x + M) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e4 : 2 ^ (x + 1 + M) = 2 * 2 ^ (x + M) := by
    rw [show x + 1 + M = (x + M) + 1 by omega, pow_succ]; ring
  omega
theorem poly_bounds (d Rtot : ℕ) (I : HSInstance) (c : List ℕ) (hI : IsDHS d I)
    (hc : IsInstCode I c) :
    Mof d Rtot c ≤ (100 * (d + 40) + Rtot) * (bitLen c + 2) ^ 3 ∧
      Nof d c ≤ 300 * (d + 40) * (bitLen c + 2) ^ 3 ∧
      (Vof d Rtot c).size ≤ (100 * (d + 40) + Rtot + 2) * (bitLen c + 2) ^ 3 := by
  obtain ⟨hcX, hm3⟩ := inst_facts d I c hI hc
  have hcb := len_le_bitLen c
  have hks := size_le_bitLen c 2
  have hVlt : Vof d Rtot c < 2 ^ (bitLen c + 2 + 1 + Mof d Rtot c) := pow_bound _ _
  have hVs := Nat.size_le.mpr hVlt
  set b := bitLen c with hb
  set Q := b + 2 with hQ
  have hm : c.getD 1 0 ≤ Q := by omega
  have q2 : Q ≤ Q ^ 2 := by nlinarith
  have q3 : Q ^ 2 ≤ Q ^ 3 := by rw [pow_succ]; nlinarith
  have q1 : 1 ≤ Q ^ 3 := Nat.one_le_pow _ _ (by omega)
  set T := (d + 40) * Q ^ 3 with hT
  set T1 := (d + 40) * Q with hT1
  set T2 := (d + 40) * Q ^ 2 with hT2
  set S := Rtot * Q ^ 3 with hS
  have hB0 : B0of d c ≤ T1 := by
    unfold B0of; split_ifs
    · nlinarith
    · exact Nat.mul_le_mul_left _ hm
  have hX : Xof d c ≤ T1 := by
    unfold Xof; split_ifs
    · nlinarith
    · exact Nat.mul_le_mul (by omega) hm
  have hn : (c.getD 2 0 + 2).size ≤ Q := by
    have := size_add_two (c.getD 2 0); omega
  have hY : Yof c ≤ 4 * Q := by unfold Yof; omega
  have hR : Rof d c ≤ 16 * T := by
    calc Rof d c ≤ T1 * (4 * Q) * (4 * Q) := Nat.mul_le_mul (Nat.mul_le_mul hX hY) hY
      _ = 16 * T := by rw [hT1, hT]; ring
  have hXb : Xof d c * (2 * b + 1) ≤ 2 * T2 := by
    calc Xof d c * (2 * b + 1) ≤ T1 * (2 * Q) := Nat.mul_le_mul hX (by omega)
      _ = 2 * T2 := by rw [hT1, hT2]; ring
  have hXb' : (Xof d c - 1) * (16 * b + 14) ≤ 16 * T2 := by
    calc (Xof d c - 1) * (16 * b + 14) ≤ T1 * (16 * Q) := Nat.mul_le_mul (by omega) (by omega)
      _ = 16 * T2 := by rw [hT1, hT2]; ring
  have a1 : T1 ≤ T := Nat.mul_le_mul_left _ (le_trans q2 q3)
  have a2 : T2 ≤ T := Nat.mul_le_mul_left _ q3
  have a3 : Rtot ≤ S := Nat.le_mul_of_pos_right _ (by omega)
  have a4 : Q ^ 3 ≤ T := Nat.le_mul_of_pos_left _ (by omega)
  have a5 : (d + 40) ≤ T := Nat.le_mul_of_pos_right _ (by omega)
  have a6 : Q ≤ Q ^ 3 := le_trans q2 q3
  have hM : Mof d Rtot c ≤ 100 * T + S := by
    unfold Mof IBof
    rw [← hb]
    omega
  have e1 : (100 * (d + 40) + Rtot) * Q ^ 3 = 100 * T + S := by rw [hT, hS]; ring
  have e2 : (100 * (d + 40) + Rtot + 2) * Q ^ 3 = 100 * T + S + 2 * Q ^ 3 := by rw [hT, hS]; ring
  have e3 : 300 * (d + 40) * Q ^ 3 = 300 * T := by rw [hT]; ring
  refine ⟨by rw [e1]; exact hM, ?_, ?_⟩
  · rw [e3]; unfold Nof; rw [← hb]; omega
  · rw [e2]; omega
end HSK.RAM.Prep
namespace HSK.RAM
open TimeSpaceMA
def prepCmd (d Rtot : ℕ) : Cmd := Prep.prepC d Rtot
theorem prepCmd_wf (d Rtot : ℕ) : (prepCmd d Rtot).WF := Prep.prepC_wf d Rtot
theorem prep_correct (d Rtot : ℕ) (hR : 64 ≤ Rtot) : ∃ K E : ℕ,
    ∀ (I : HSInstance) (c : List ℕ), IsDHS d I → IsInstCode I c → ∀ (τ : ℕ → Bool) (J : ℕ),
      ∃ t k, Exec τ J (prepCmd d Rtot) ⟨memOf c, 0⟩ t k ∧
        k ≤ K * (bitLen c + 2) ^ E * (J + 1) ∧
        t.mem 3 ≤ K * (bitLen c + 2) ^ E ∧
        Rtot ≤ t.mem 1 ∧ t.mem 0 = 0 ∧
        t.mem 2 = (encIn (coinsOf τ (Rof d c), Lraw c (Xof d c))).length ∧
        t.mem 1 + (encIn (coinsOf τ (Rof d c), Lraw c (Xof d c))).length < t.mem 3 ∧
        (∀ j < (encIn (coinsOf τ (Rof d c), Lraw c (Xof d c))).length,
          t.mem (t.mem 1 + j) = ((encIn (coinsOf τ (Rof d c), Lraw c (Xof d c)))[j]!).toNat) ∧
        (∀ a, t.mem 3 ≤ a → t.mem a = 0) := by
  set C1 := 100 * (d + 40) + Rtot with hC1
  set C2 := 300 * (d + 40) with hC2
  refine ⟨7 * C2 * (C1 + 2), 6, ?_⟩
  intro I c hI hc τ J
  obtain ⟨t, k, e, hk, h3, h1, h0, h2, h13, hu, hz⟩ :=
    Prep.prep_main d Rtot hR I c hI hc τ J
  obtain ⟨hM, hN, hV⟩ := Prep.poly_bounds d Rtot I c hI hc
  rw [← hC1] at hM hV
  rw [← hC2] at hN
  set Q := bitLen c + 2 with hQ
  have hQ1 : 1 ≤ Q ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hQ6 : Q ^ 6 = Q ^ 3 * Q ^ 3 := by ring
  set W := (C1 + 2) * Q ^ 3 with hW
  have hW1 : 1 ≤ W := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hWJ : J ≤ W * J := Nat.le_mul_of_pos_left _ (by omega)
  have hU : Prep.uc (Prep.Vof d Rtot c) J ≤ 7 * (C1 + 2) * Q ^ 3 * (J + 1) := by
    unfold Prep.uc
    rw [show 7 * (C1 + 2) * Q ^ 3 * (J + 1) = 7 * (W * J) + 7 * W by rw [hW]; ring]
    omega
  have hC2' : 1 ≤ 7 * C2 * Q ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨t, k, e, ?_, ?_, h1, h0, h2, h13, hu, hz⟩
  · calc k ≤ Prep.Nof d c * Prep.uc (Prep.Vof d Rtot c) J := hk
      _ ≤ (C2 * Q ^ 3) * (7 * (C1 + 2) * Q ^ 3 * (J + 1)) := Nat.mul_le_mul hN hU
      _ = 7 * C2 * (C1 + 2) * Q ^ 6 * (J + 1) := by rw [hQ6]; ring
  · calc t.mem 3 ≤ Prep.Mof d Rtot c := h3
      _ ≤ C1 * Q ^ 3 := hM
      _ ≤ W := by rw [hW]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ W * (7 * C2 * Q ^ 3) := Nat.le_mul_of_pos_right _ (by omega)
      _ = 7 * C2 * (C1 + 2) * Q ^ 6 := by rw [hW, hQ6]; ring
end HSK.RAM

end


