-- Prove2me | Definitions.hex_9f.hex_b2.Def_HSK784P_U4
-- name    : HSK784P_U4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:12:22.527139+00:00
-- url     : https://prove2.me/theorems/9fb2497d-de4a-51ad-91e9-d7ea990b531f
-- title:
--   d-Hitting Set element kernel: proof library unit U4
-- statement:
--   Library unit `HSK784P_U4` of the machine-checked proof of Theorem 1.1 of Sheng–Xiao, *A Near-Linear Element-Kernel for d-Hitting Set*: the pure kernelization function (core-rule kernel, greedy packing, two-level hashing, the CNF $\Phi_F$ and the variable-pair reduction), its correctness and size analysis (Lemmas 2.2, 2.4, 3.2, 4.2–4.5), its polynomial-time computability, and its implementation on the log-cost RAM with fair coins (structured-command compiler, bootstrap/preprocessing, multitape Turing machine simulator, output decoder). The unit consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   Sheng–Xiao, A Near-Linear Element-Kernel for d-Hitting Set (STOC 2027 #784, mission resources), Theorem 1.1 and Sections 2-4

import Definitions.hex_a9.hex_4d.Def_HSK784P_U3

section
namespace HSK.RAM
open TimeSpaceMA
def postCmd (kk : ℕ) : Cmd :=
  Cmd.seqs [phase1a kk, loop1 kk, ops (setupOps kk), zinit, loop2,
    ops [.store 12 11, .add 17 11 5, .const 18 64], loop3, tailCmd]
theorem ops_wf (is : List Instr) (h : ∀ i ∈ is, Straight i) : (ops is).WF := by
  induction is with
  | nil => trivial
  | cons i is ih =>
    exact ⟨h i (by simp), ih (fun j hj => h j (by simp [hj]))⟩
theorem seqs_wf (cs : List Cmd) (h : ∀ c ∈ cs, c.WF) : (Cmd.seqs cs).WF := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    exact ⟨h c (by simp), ih (fun j hj => h j (by simp [hj]))⟩
theorem mkZ_wf (kk c : ℕ) : (mkZ kk c).WF :=
  ⟨ops_wf _ (by simp [Straight]), ops_wf _ (by
    intro i hi; rw [List.mem_replicate] at hi; rw [hi.2]; trivial)⟩
theorem tblk_wf (j : ℕ) : (tblk j).WF := ops_wf _ (by simp [Straight])
theorem postCmd_wf (kk : ℕ) : (postCmd kk).WF := by
  unfold postCmd
  refine seqs_wf _ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · unfold phase1a
    refine seqs_wf _ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals first | exact mkZ_wf _ _ | trivial | exact ops_wf _ (by simp [Straight])
  · exact ops_wf _ (by simp [Straight])
  · exact ops_wf _ (by simp [setupOps, Straight])
  · refine seqs_wf _ ?_
    intro c hc; rw [List.mem_replicate] at hc; rw [hc.2]
    exact ops_wf _ (by simp [Straight])
  · refine ⟨trivial, ⟨⟨ops_wf _ (by simp [Straight]), trivial⟩, ?_⟩, ops_wf _ (by simp [Straight]),
      trivial⟩
    exact ⟨⟨trivial, trivial⟩, ops_wf _ (by simp [Straight]), trivial⟩
  · exact ops_wf _ (by simp [Straight])
  · exact ops_wf _ (by simp [Straight])
  · unfold tailCmd
    refine ⟨ops_wf _ (by simp [Straight]), seqs_wf _ ?_, tblk_wf 1, trivial, trivial⟩
    intro c hc; rw [List.mem_map] at hc; obtain ⟨j, -, rfl⟩ := hc; exact tblk_wf j
set_option maxHeartbeats 1000000 in
theorem runs_post (kk : ℕ) (τ : ℕ → Bool) (J : ℕ) (l : List ℕ) (o : List Bool) (s : St)
    (TB OUT Z E : ℕ) (ho : drun o = ⟨false, 0, 1, l⟩) (hOUT : o.length = OUT)
    (hZ : Z = 70 + TB + kk + (kk + 1) * OUT) (h0 : s.mem 0 = 0) (h3 : s.mem 3 = TB)
    (h4 : s.mem 4 = OUT) (hin : ∀ j < OUT, s.mem (TB + (kk + 1) * j + kk) = (o[j]!).toNat)
    (h4no : ∀ j < OUT, TB + kk + (kk + 1) * j ≠ 4) (hlb : l.length ≤ OUT)
    (hbE : 4 * Z + 200 < 2 ^ E) (hE2 : 2 * 2 ^ OUT ≤ 2 ^ E) (hl : ∀ i, l.getD i 0 < 2 ^ E) :
    Runs τ J (postCmd kk) s (fun t => HSElemKernel.outputList t.mem = l)
      ((3 * kk + 20) * bc E J + ((OUT * (19 * bc E J + 2 * bc E J) + bc E J) +
        (19 * bc E J + (63 * (2 * bc E J) + ((OUT * (12 * bc E J + 2 * bc E J) + bc E J) +
          (([Instr.store 12 11, .add 17 11 5, .const 18 64]).length * bc E J +
            (((l.length + 1 - 64) * (4 * bc E J + 2 * bc E J) + bc E J) +
              (200 * bc E J + 0)))))))) := by
  have hO : OUT ≤ (kk + 1) * OUT := Nat.le_mul_of_pos_left _ (by omega)
  have hlt : ∀ j, j < OUT → (kk + 1) * j < (kk + 1) * OUT :=
    fun j hj => Nat.mul_lt_mul_of_pos_left hj (by omega)
  unfold postCmd
  refine runs_seqs' (runs_phase1a (E := E) kk s TB OUT Z hZ h0 h3 h4 (by omega)) (fun m1 hm1 => ?_)
  obtain ⟨a0, a3, a4, aZ2, aZ4, acur, arest⟩ := hm1
  refine runs_seqs' (runs_loop1 (E := E) kk s o TB OUT Z hZ h0 h3 hin h4no (by omega) m1
    ⟨by rw [a0]; simp, a3, a4, aZ2, aZ4, acur, fun i' h => absurd h (Nat.not_lt_zero _), arest⟩)
    (fun m2 hm2 => ?_)
  obtain ⟨b0, b3, b4, bZ2, bZ4, bcur, bbits, brest⟩ := hm2
  refine runs_seqs' (runs_setup (E := E) kk m2 TB OUT Z hZ b4 bZ2 bZ4 (by omega))
    (fun m3 hm3 => ?_)
  obtain ⟨d0, d4, d5, d6, d7, d8, d9, d10, d11, d12, d14, d15, d16, dcur, drest⟩ := hm3
  refine runs_seqs' (runs_zinit (E := E) 63 m3 (Z + Z + 1) d14 d0 d5 (by omega) (by omega))
    (fun m4 hm4 => ?_)
  obtain ⟨e14, e0, e5, ecur, ez, erest⟩ := hm4
  have hI2 : Inv2 Z TB kk OUT o s.cur 0 m4 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show Core Z TB kk OUT o ⟨false, 0, 1, []⟩ m4
      refine ⟨e0, ?_, e5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [erest 4 (by omega) (by omega), d4]
      · rw [erest 6 (by omega) (by omega), d6]
      · rw [erest 12 (by omega) (by omega), d12]
      · rw [erest 16 (by omega) (by omega), d16]
      · rw [erest 15 (by omega) (by omega), d15]; rfl
      · rw [erest 9 (by omega) (by omega), d9]
      · rw [erest 10 (by omega) (by omega), d10]
      · rw [erest 11 (by omega) (by omega), d11]; rfl
      · intro i hi; exact absurd hi (Nat.not_lt_zero _)
      · intro i hi hi'; exact ez _ (by omega) (by simp at hi; omega)
      · intro j hj
        have := hlt j hj
        rw [erest _ (by omega) (by omega), drest _ (by omega)]
        exact bbits j hj
    · rw [erest 7 (by omega) (by omega), d7]; simp; omega
    · rw [erest 8 (by omega) (by omega), d8]
    · simp only [ecur, dcur, bcur, acur]
  refine runs_seqs' (runs_loop2 (E := E) Z TB kk OUT o s.cur m4 hZ hOUT (by omega) hE2 hI2)
    (fun m5 hm5 => ?_)
  obtain ⟨hc5, -, -, fcur⟩ := hm5
  rw [List.take_of_length_le (by omega), ho] at hc5
  obtain ⟨f0, f4, f5, f6, f12, f16, f15, f9, f10, f11, fS, fZ, fB⟩ := hc5
  simp only at f11 fS fZ
  refine runs_seqs' (Q := CInv Z l s.cur 0) ?_ (fun m6 hm6 => ?_)
  · refine runs_ops_cons' (E := E) (runs_store 12 11 (Z + Z) l.length ?_ f12 f11 (by omega)
      (by omega) (by omega) (by omega))
    refine runs_ops_cons' (E := E) (runs_addw 17 11 5 l.length 1 (l.length + 1) ?_
      (by simp (disch := omega) only [Function.update_of_ne, f11])
      (by simp (disch := omega) only [Function.update_of_ne, f5]) rfl (by omega) (by omega)
      (by omega) (by omega))
    refine runs_ops_cons' (E := E) (runs_const 18 64 ?_ (by omega) (by omega))
    refine runs_ops_nil' ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fcur⟩
    · simp (disch := omega) only [Function.update_of_ne, f0]
    · simp (disch := omega) only [Function.update_of_ne, f5]
    · simp (disch := omega) only [Function.update_of_ne, f12]
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
    · simp (disch := omega) only [Function.update_self]
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
    · intro i hi
      simp (disch := omega) only [Function.update_of_ne]; exact fS i hi
    · intro i hi hi'
      simp (disch := omega) only [Function.update_of_ne]; exact fZ i hi hi'
    · intro c hc hc'; omega
  refine runs_seqs' (runs_loop3 (E := E) Z l s.cur m6 (by omega) (by omega) (by omega) hl hm6)
    (fun m7 hm7 => ?_)
  obtain ⟨g0, g5, g12, g17, g18, gW, gS, gZ, gC, gcur⟩ := hm7
  refine runs_seqs' (runs_tail (E := E) (Z + Z) m7 g0 g12 (by omega) (by omega) ?_)
    (fun m8 hm8 => runs_seqs_nil ?_)
  · intro j hj
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; rw [Nat.add_zero, gW]; omega
    · rcases Nat.lt_or_ge l.length j with h' | h'
      · rw [gZ j h' hj]; omega
      · have := gS (j - 1) (by omega)
        rw [show j - 1 + 1 = j by omega] at this
        rw [this]; exact hl _
  obtain ⟨k0, kj, kc⟩ := hm8
  unfold HSElemKernel.outputList
  rw [k0, gW]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rcases Nat.lt_or_ge (i + 1) 64 with h | h
  · rw [kj (i + 1) (by omega) (by omega), gS i h2, List.getD_eq_getElem]
  · rw [kc (i + 1) h, gC (i + 1) h (by omega), List.getD_eq_getElem]; rfl
theorem post_correct (kk : ℕ) : ∃ K : ℕ, ∀ (τ : ℕ → Bool) (J : ℕ) (l : List ℕ) (s : St),
    s.mem 0 = 0 → s.mem 4 = (HSK.encOut l).length →
    (∀ j < (HSK.encOut l).length,
      s.mem (s.mem 3 + (kk + 1) * j + kk) = ((HSK.encOut l)[j]!).toNat) →
    ∃ t k, Exec τ J (postCmd kk) s t k ∧
      k ≤ K * ((HSK.encOut l).length + 1) ^ 2 * (Nat.size (s.mem 3) + J + 1) ∧
      HSElemKernel.outputList t.mem = l := by
  refine ⟨12 * (3 * kk + 400) * (kk + 10), ?_⟩
  intro τ J l s h0 h4 hin
  obtain ⟨o, ho⟩ : ∃ o, o = HSK.encOut l := ⟨_, rfl⟩
  obtain ⟨OUT, hOUT⟩ : ∃ n, n = o.length := ⟨_, rfl⟩
  obtain ⟨TB, hTB⟩ : ∃ n, n = s.mem 3 := ⟨_, rfl⟩
  rw [← ho, ← hOUT] at h4 ⊢
  rw [← ho, ← hOUT, ← hTB] at hin
  rw [← hTB]
  have hdrun : drun o = ⟨false, 0, 1, l⟩ := by rw [ho]; exact drun_encOut l
  have hDB := DB_drun o
  rw [hdrun, ← hOUT] at hDB
  have hlb : l.length ≤ OUT := hDB.2.2.2
  have hlv : ∀ n ∈ l, n < 2 ^ OUT := by
    intro n hn; rw [hOUT, ho]; exact le_encOut_length l n hn
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 70 + TB + kk + (kk + 1) * OUT := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E, E = Nat.size TB + OUT + kk + 9 := ⟨_, rfl⟩
  have hP := Nat.lt_size_self TB
  have hQ : OUT < 2 ^ OUT := Nat.lt_two_pow_self
  have hR : kk < 2 ^ kk := Nat.lt_two_pow_self
  have hE : 2 ^ E = 2 ^ Nat.size TB * 2 ^ OUT * 2 ^ kk * 512 := by
    rw [hEd, pow_add, pow_add, pow_add]; norm_num
  obtain ⟨P, hPd⟩ : ∃ P, P = 2 ^ Nat.size TB := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = 2 ^ OUT := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R, R = 2 ^ kk := ⟨_, rfl⟩
  rw [← hPd, ← hQd, ← hRd] at hE
  rw [← hPd] at hP
  rw [← hQd] at hQ
  rw [← hRd] at hR
  have hP1 : 1 ≤ P := by rw [hPd]; exact Nat.one_le_two_pow
  have hQ1 : 1 ≤ Q := by rw [hQd]; exact Nat.one_le_two_pow
  have hPQ : Q ≤ P * Q := Nat.le_mul_of_pos_left _ (by omega)
  have hPQR1 : P * Q ≤ P * Q * R := Nat.le_mul_of_pos_right _ (by omega)
  have hPP : P ≤ P * Q := Nat.le_mul_of_pos_right _ (by omega)
  have hRQ : R ≤ P * Q * R := by
    calc R = 1 * R := (one_mul R).symm
      _ ≤ P * Q * R := Nat.mul_le_mul_right _ (by nlinarith)
  have hkO : (kk + 1) * OUT ≤ P * Q * R := by
    calc (kk + 1) * OUT ≤ R * Q := Nat.mul_le_mul (by omega) (by omega)
      _ = 1 * Q * R := by ring
      _ ≤ P * Q * R := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hP1)
  have hbE : 4 * Z + 200 < 2 ^ E := by rw [hE]; omega
  have hE2 : 2 * 2 ^ OUT ≤ 2 ^ E := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hl : ∀ i, l.getD i 0 < 2 ^ E := by
    intro i
    rcases Nat.lt_or_ge i l.length with h | h
    · rw [List.getD_eq_getElem _ _ h]
      have := hlv _ (List.getElem_mem h)
      rw [← hQd] at this; rw [hE]; omega
    · rw [List.getD_eq_default _ _ h]; omega
  have h4no : ∀ j < OUT, TB + kk + (kk + 1) * j ≠ 4 := by
    intro j hj heq
    have h1 := hin j hj
    rw [show TB + (kk + 1) * j + kk = 4 by omega, h4] at h1
    have hb1 := Bool.toNat_le (o[j]!)
    have hO1 : OUT = 1 := by omega
    have hj0 : j = 0 := by omega
    subst hj0
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (show o.length = 1 by omega)
    subst ha
    have h1' : ([a][0]!).toNat = 1 := by omega
    have : a = true := by
      cases a
      · simp at h1'
      · rfl
    subst this
    exact encOut_ne_true l ho.symm
  obtain ⟨t, k, hex, hk, hout⟩ := runs_post kk τ J l o s TB OUT Z E hdrun hOUT.symm hZ h0
    hTB.symm h4 hin h4no hlb hbE hE2 hl
  refine ⟨t, k, hex, le_trans hk ?_, hout⟩
  have hn3 : l.length + 1 - 64 ≤ OUT := by omega
  have hbc : bc E J ≤ 12 * (kk + 10) * ((Nat.size TB + J + 1) * (OUT + 1)) := by
    have hA : Nat.size TB + J + 1 ≤ (Nat.size TB + J + 1) * (OUT + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hB : OUT + 1 ≤ (Nat.size TB + J + 1) * (OUT + 1) := Nat.le_mul_of_pos_left _ (by omega)
    obtain ⟨X, hX⟩ : ∃ X, X = (Nat.size TB + J + 1) * (OUT + 1) := ⟨_, rfl⟩
    rw [← hX] at hA hB ⊢
    have hkX : kk ≤ kk * X := Nat.le_mul_of_pos_right _ (by omega)
    have e : 12 * (kk + 10) * X = 12 * (kk * X) + 120 * X := by ring
    rw [e]; unfold bc; rw [hEd]; omega
  have hsum : (3 * kk + 20) * bc E J + ((OUT * (19 * bc E J + 2 * bc E J) + bc E J) +
        (19 * bc E J + (63 * (2 * bc E J) + ((OUT * (12 * bc E J + 2 * bc E J) + bc E J) +
          (([Instr.store 12 11, .add 17 11 5, .const 18 64]).length * bc E J +
            (((l.length + 1 - 64) * (4 * bc E J + 2 * bc E J) + bc E J) +
              (200 * bc E J + 0))))))) =
      (3 * kk + 371 + 35 * OUT + 6 * (l.length + 1 - 64)) * bc E J := by
    simp only [List.length_cons, List.length_nil]; ring
  rw [hsum]
  calc (3 * kk + 371 + 35 * OUT + 6 * (l.length + 1 - 64)) * bc E J
      ≤ ((3 * kk + 400) * (OUT + 1)) * (12 * (kk + 10) * ((Nat.size TB + J + 1) * (OUT + 1))) :=
        Nat.mul_le_mul (by nlinarith) hbc
    _ = 12 * (3 * kk + 400) * (kk + 10) * (OUT + 1) ^ 2 * (Nat.size TB + J + 1) := by ring
end HSK.RAM

end


