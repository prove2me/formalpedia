-- Prove2me | Definitions.hex_f1.hex_75.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_B
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_B
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:49:12.77651+00:00
-- url     : https://prove2.me/theorems/f17532f4-1f87-597d-9608-4a01484a0d19
-- title:
--   ENUM library B: structured programs (sequence, branch, loop, call) with a cost-annotated semantics, and a program harness
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13). It defines a small structured language over the micro-operations of library A (straight-line blocks, sequencing, branching on the sign of a register, loops with a decreasing measure, and calls of deterministic subprograms on a memory frame), together with a weakest-precondition semantics carrying an explicit cost bound, and proves it sound for the RAM. It also proves the counted-loop rule, a prologue choosing $K=16^{L+16}$ for an input of $L$ words, and the harness theorem turning a semantic specification of a program body into `Outputs` and `CostWithin` for the whole program.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_be.hex_5e.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_A

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

/-! ## A prologue with an exponentially large frame modulus `K = 16^(L+16)` -/

def KofE (L : ℕ) : ℕ := 16 ^ (L + 16)

def proA : List Instr := [Instr.const 1 8, Instr.sub 0 0 1, Instr.div 0 0 1,
  Instr.const 3 1, Instr.const 5 16, Instr.const 4 1, Instr.const 1 16, Instr.add 7 0 1]

def proLoop : Block := Block.forDown 7 4 (Block.straight [Instr.mul 3 3 5])

def proC : List Instr := [Instr.const 4 11, Instr.mul 4 4 3, Instr.const 5 1, Instr.add 4 4 5]

def proBlk : Block :=
  (Block.straight (pro1 ++ saveCode 8 ++ proA)).seq (proLoop.seq (Block.straight (proC ++ pro2b)))

theorem proBlk_noRand : proBlk.NoRand := by
  unfold proBlk proLoop
  refine Block.NoRand.seq (Block.noRand_straight ?_) (Block.NoRand.seq
    (Block.NoRand.forDown (Block.noRand_straight ?_)) (Block.noRand_straight ?_))
  · intro d hd
    simp only [pro1, proA, List.mem_append, List.mem_cons, List.not_mem_nil] at hd
    rcases hd with (h | h) | h
    · simp at h
    · have : ∀ t, Instr.rand d ∉ saveCode t := by
        intro t; induction t with
        | zero => simp [saveCode]
        | succ t ih => simp [saveCode, ih]
      exact this 8 h
    · simp at h
  · simp
  · simp [proC, pro2b]

theorem wordLen_natAbs_le {v : ℤ} {m : ℕ} (h : v.natAbs ≤ 2 ^ m) : wordLen v ≤ m + 2 := by
  have := wordLen_le_of_lt_two_pow (v := v) (m := m + 1)
    (lt_of_le_of_lt h (by rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega))
  omega

theorem wl_pow16 (k : ℕ) : wordLen ((16 ^ k : ℕ) : ℤ) ≤ 4 * k + 2 := by
  have h : ((16 ^ k : ℕ) : ℤ).natAbs ≤ 2 ^ (4 * k) := by
    rw [Int.natAbs_natCast, pow_mul]; norm_num
  have := wordLen_natAbs_le (m := 4 * k) h
  omega

theorem KofE_ge (L : ℕ) : 2 ^ (4 * L + 64) ≤ KofE L := by
  unfold KofE; rw [show 4 * L + 64 = 4 * (L + 16) by ring, pow_mul]; norm_num

theorem KofE_gt (L : ℕ) : 8 * L + 8 < KofE L := by
  have h1 := KofE_ge L
  have h2 : 8 * L + 8 < 2 ^ (4 * L + 64) := by
    have h3 : L < 16 ^ L := Nat.lt_pow_self (by norm_num)
    have h4 : 2 ^ (4 * L + 64) = 16 ^ L * 2 ^ 64 := by rw [pow_add, pow_mul]; norm_num
    rw [h4]; nlinarith
  omega

theorem spec_proLoop (ω : ℕ → Bool) (L : ℕ) :
    Spec ω proLoop
      (fun c => c.mem 3 = 1 ∧ c.mem 5 = 16 ∧ c.mem 7 = ((L + 16 : ℕ) : ℤ) ∧ c.mem 4 = 1)
      (fun c c' => c'.mem 3 = (KofE L : ℤ) ∧ (∀ a, a ≠ 3 → a ≠ 7 → c'.mem a = c.mem a) ∧
        c'.coins = c.coins ∧
        c'.cost ≤ c.cost + (L + 16) * ((4 * L + 66) * 6 + 100 + forCost 7 4 (L + 16)) +
          (adrLen 7 + 3)) := by
  let I : Config → ℕ → Config → Prop := fun c₀ k c =>
    c.mem 3 = ((16 ^ k : ℕ) : ℤ) ∧ c.mem 5 = 16 ∧ (∀ a, a ≠ 3 → a ≠ 7 → c.mem a = c₀.mem a)
  have h := spec_forDown (ω := ω) (rn := 7) (r1 := 4) (B := Block.straight [Instr.mul 3 3 5])
    (by decide) (L + 16) I ((4 * L + 66) * 6 + 100) ?hI ?hbody
  · refine h.conseq ?_ ?_
    · rintro c _ ⟨h3, h5, h7, h4⟩
      exact ⟨⟨by rw [h3]; simp, h5, fun _ _ _ => rfl⟩, h7, h4⟩
    · rintro c c' _ _ _ ⟨⟨h3, _, hfr⟩, _, _, hco, hcost⟩
      refine ⟨by rw [h3]; simp [KofE], hfr, hco, hcost⟩
  case hI =>
    rintro c₀ k c c' ⟨h3, h5, hfr⟩ hsame _
    exact ⟨by rw [hsame 3 (by decide)]; exact h3, by rw [hsame 5 (by decide)]; exact h5,
      fun a ha3 ha7 => by rw [hsame a ha7]; exact hfr a ha3 ha7⟩
  case hbody =>
    intro c₀ k hk
    refine (spec_straight ω [Instr.mul 3 3 5] (by simp [Instr.NonJump])).conseq
      (fun _ _ _ => trivial) ?_
    rintro c c' _ _ ⟨⟨h3, h5, hfr⟩, h7, h4⟩ rfl
    simp only [execs_cons, execs_nil, exec, Config.write]
    refine ⟨⟨?_, ?_, fun a ha3 ha7 => ?_⟩, ?_, ?_, trivial, ?_⟩
    · show Function.update c.mem 3 (c.mem 3 * c.mem 5) 3 = _
      rw [Function.update_self, h3, h5]; push_cast; ring
    · show Function.update c.mem 3 (c.mem 3 * c.mem 5) 5 = _
      rw [Function.update_of_ne (by decide)]; exact h5
    · show Function.update c.mem 3 (c.mem 3 * c.mem 5) a = _
      rw [Function.update_of_ne ha3]; exact hfr a ha3 ha7
    · show Function.update c.mem 3 (c.mem 3 * c.mem 5) 7 = _
      rw [Function.update_of_ne (by decide)]
    · show Function.update c.mem 3 (c.mem 3 * c.mem 5) 4 = _
      rw [Function.update_of_ne (by decide)]; exact h4
    · show c.cost + _ ≤ _
      rw [h3, h5]
      have w1 : wordLen ((16 ^ k : ℕ) : ℤ) ≤ 4 * L + 66 := by
        have := wl_pow16 k; omega
      have w2 : wordLen (16 : ℤ) = 6 := by decide
      have a3 : adrLen 3 ≤ 21 := adr_small (by omega)
      have a5 : adrLen 5 ≤ 21 := adr_small (by omega)
      rw [w2]
      nlinarith

theorem proA_exec (ω : ℕ → Bool) (c : Config) (L : ℕ) (hL : c.mem 0 = ((8 * L + 8 : ℕ) : ℤ)) :
    (execs proA ω c).mem = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update c.mem 0 (L : ℤ)) 3 1) 5 16) 4 1) 1 16)
        7 ((L + 16 : ℕ) : ℤ) ∧
    (execs proA ω c).coins = c.coins ∧
    (execs proA ω c).cost ≤ c.cost + 20 * (wordLen (((8 * L + 8) : ℕ) : ℤ) + 30) ^ 2 := by
  have eL : (((8 * L + 8 : ℕ) : ℤ) - 8) / 8 = (L : ℤ) := by push_cast; omega
  simp only [proA, execs_cons, execs_nil, exec, Config.write]
  simp (disch := decide) only [Function.update_self, Function.update_of_ne, Function.update_idem,
    hL, eL]
  refine ⟨?_, trivial, ?_⟩
  · funext a
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | omega | (push_cast; ring)
  · set W := wordLen (((8 * L + 8) : ℕ) : ℤ)
    have b1 : ∀ x : ℕ, x ≤ 8 * L + 8 → wordLen (x : ℤ) ≤ W := fun x hx => wl_nat_mono hx
    have v2 : wordLen (((8 * L + 8 : ℕ) : ℤ) - 8) ≤ W := by
      have : ((8 * L + 8 : ℕ) : ℤ) - 8 = ((8 * L : ℕ) : ℤ) := by push_cast; ring
      rw [this]; exact b1 _ (by omega)
    have v3 := b1 L (by omega)
    have c8 : wordLen (8 : ℤ) = 5 := by decide
    have c16 : wordLen (16 : ℤ) = 6 := by decide
    have c1 : wordLen (1 : ℤ) = 2 := by decide
    have a0 := adr_small (k := 0) (by omega)
    have a1 := adr_small (k := 1) (by omega)
    have a3 := adr_small (k := 3) (by omega)
    have a4 := adr_small (k := 4) (by omega)
    have a5 := adr_small (k := 5) (by omega)
    have a7 := adr_small (k := 7) (by omega)
    rw [c8, c16, c1]
    have hsq : (W + 30) ^ 2 = W * W + 60 * W + 900 := by ring
    rw [hsq]
    clear_value W
    generalize wordLen (((8 * L + 8 : ℕ) : ℤ) - 8) = x1 at *
    have : x1 * 5 ≤ 5 * W := by omega
    omega

theorem proC_exec (ω : ℕ → Bool) (c : Config) (L : ℕ) (h0 : c.mem 0 = L)
    (h3 : c.mem 3 = KofE L) :
    (execs (proC ++ pro2b) ω c).mem = Function.update (Function.update (Function.update
      (Function.update c.mem 5 1) (11 * KofE L + 1) (L : ℤ)) 4 0) 0 (KofE L : ℤ) ∧
    (execs (proC ++ pro2b) ω c).coins = c.coins ∧
    (execs (proC ++ pro2b) ω c).cost ≤ c.cost + 20 * (wordLen ((12 * KofE L : ℕ) : ℤ) + 30) ^ 2 := by
  have hK1 : 8 * L + 8 < KofE L := KofE_gt L
  have n3 : (3 : ℕ) ≠ 11 * KofE L + 1 := by omega
  have n5 : (5 : ℕ) ≠ 11 * KofE L + 1 := by omega
  have n0 : (0 : ℕ) ≠ 11 * KofE L + 1 := by omega
  have e4 : (11 : ℤ) * (KofE L : ℤ) + 1 = ((11 * KofE L + 1 : ℕ) : ℤ) := by push_cast; ring
  simp only [proC, pro2b, List.cons_append, List.nil_append, execs_cons, execs_nil, exec,
    Config.write]
  simp (disch := decide) only [Function.update_self, Function.update_of_ne, Function.update_idem,
    h0, h3, e4, Int.natAbs_natCast]
  have e3 : Function.update (Function.update (Function.update (Function.update c.mem 4
      (11 * ((KofE L : ℕ) : ℤ))) 5 1) 4 (((11 * KofE L + 1 : ℕ) : ℤ))) (11 * KofE L + 1) (L : ℤ) 3
      = KofE L := by
    rw [Function.update_of_ne n3, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), h3]
  rw [e3, add_zero]
  refine ⟨?_, trivial, ?_⟩
  · funext a
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | omega | (push_cast; ring)
  · set W := wordLen ((12 * KofE L : ℕ) : ℤ)
    have b1 : ∀ x : ℕ, x ≤ 12 * KofE L → wordLen (x : ℤ) ≤ W := fun x hx => wl_nat_mono hx
    have v1 := b1 (KofE L) (by omega)
    have v2 := b1 (11 * KofE L + 1) (by omega)
    have v3 := b1 L (by omega)
    have v4 : wordLen ((11 : ℤ) * (KofE L : ℤ)) ≤ W := by
      have : (11 : ℤ) * (KofE L : ℤ) = ((11 * KofE L : ℕ) : ℤ) := by push_cast; ring
      rw [this]; exact b1 _ (by omega)
    have c11 : wordLen (11 : ℤ) = 5 := by decide
    have c1 : wordLen (1 : ℤ) = 2 := by decide
    have c0 : wordLen (0 : ℤ) = 1 := by decide
    have a0 := adr_small (k := 0) (by omega)
    have a3 := adr_small (k := 3) (by omega)
    have a4 := adr_small (k := 4) (by omega)
    have a5 := adr_small (k := 5) (by omega)
    rw [c11, c1, c0]
    have hsq : (W + 30) ^ 2 = W * W + 60 * W + 900 := by ring
    rw [hsq]
    clear_value W
    generalize wordLen ((KofE L : ℤ)) = x1 at *
    have : 5 * x1 ≤ 5 * W := by omega
    omega

def CP (L Wi : ℕ) : ℕ := 100 * (wordLen ((12 * KofE L : ℕ) : ℤ) + Wi + 30) ^ 2 +
  (L + 16) * ((4 * L + 66) * 6 + 100 + forCost 7 4 (L + 16)) + (adrLen 7 + 3)

theorem nonJump_proA : ∀ i ∈ pro1 ++ saveCode 8 ++ proA, i.NonJump := by
  have : ∀ t, ∀ i ∈ saveCode t, i.NonJump := by
    intro t; induction t with
    | zero => simp [saveCode]
    | succ t ih => intro i hi; simp only [saveCode, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hi; rcases hi with h | h | h
                   · exact ih i h
                   · subst h; trivial
                   · subst h; trivial
  intro i hi
  simp only [List.mem_append] at hi
  rcases hi with (h | h) | h
  · simp only [pro1, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> trivial
  · exact this 8 i h
  · simp only [proA, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

theorem spec_proBlk (ω : ℕ → Bool) (inp : List ℤ) (hL : 2 ≤ inp.length) :
    Spec ω proBlk (fun c => c = initConfig inp)
      (fun _ c' => c'.mem 0 = KofE inp.length ∧
        (∀ a, 10 ≤ a → c'.mem a = if a = 11 * KofE inp.length + 1 then (inp.length : ℤ)
          else if 8 * inp.length ≤ a ∧ a ≤ 8 * inp.length + 8 then
            initMem inp (a - 8 * inp.length + 1) else initMem inp a) ∧
        c'.coins = 0 ∧ c'.cost ≤ CP inp.length (wordsLen inp)) := by
  set L := inp.length with hLdef
  have hA := spec_straight ω (pro1 ++ saveCode 8 ++ proA) nonJump_proA
  have hB := spec_proLoop ω L
  have hC := spec_straight ω (proC ++ pro2b) (by simp [proC, pro2b, Instr.NonJump])
  have hm0 : (initConfig inp).mem 0 = (L : ℤ) := rfl
  have hL' : 2 ≤ L := hL
  obtain ⟨m1, o1, k1⟩ := pro1_exec ω (initConfig inp) L hm0 hL'
  set c1 := execs pro1 ω (initConfig inp)
  have hWi : ∀ k, 1 ≤ k → wordLen (initMem inp k) ≤ wordsLen inp + 1 := fun k hk =>
    wordLen_initMem_le inp k hk
  have c1_0 : c1.mem 0 = ((8 * L : ℕ) : ℤ) := by
    rw [m1, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  have c1_1 : c1.mem 1 = 1 := by rw [m1]; simp
  have c1_k : ∀ k, 2 ≤ k → k ≤ 9 → c1.mem k = initMem inp k := by
    intro k h2 h9
    rw [m1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]; rfl
  obtain ⟨m2, o2, k2⟩ := save_exec ω (8 * L) (wordsLen inp + 1) (by omega) 8 le_rfl c1 c1_0 c1_1
    (fun k h2 h9 => by rw [c1_k k h2 h9]; exact hWi k (by omega))
  set c2 := execs (saveCode 8) ω c1
  have c2_0 : c2.mem 0 = ((8 * L + 8 : ℕ) : ℤ) := by rw [m2]; simp
  obtain ⟨m3, o3, k3⟩ := proA_exec ω c2 L c2_0
  set c3 := execs proA ω c2
  have hexe : execs (pro1 ++ saveCode 8 ++ proA) ω (initConfig inp) = c3 := by
    simp only [execs_append]; rfl
  have hK8 : 8 * L + 8 < KofE L := KofE_gt L
  -- memory of c3 at addresses ≥ 10
  have c3_hi : ∀ a, 10 ≤ a → c3.mem a = if 8 * L ≤ a ∧ a ≤ 8 * L + 8 then
      initMem inp (a - 8 * L + 1) else initMem inp a := by
    intro a ha
    rw [m3]
    simp (disch := omega) only [Function.update_of_ne]
    rw [m2]
    simp only [show a ≠ 0 by omega, if_false]
    by_cases hs : 8 * L + 1 ≤ a ∧ a ≤ 8 * L + 8
    · rw [if_pos hs, if_pos ⟨by omega, hs.2⟩, c1_k _ (by omega) (by omega)]
    · rw [if_neg hs, m1, Function.update_of_ne (by omega)]
      by_cases h8 : a = 8 * L
      · subst h8; rw [Function.update_self, if_pos ⟨le_rfl, by omega⟩]
        show initMem inp 1 = initMem inp (8 * L - 8 * L + 1); simp
      · rw [Function.update_of_ne h8, Function.update_of_ne (by omega),
          if_neg (fun h => hs ⟨by omega, h.2⟩)]
        rfl
  clear_value c1 c2 c3
  have hA' := hA.conseq (pre' := fun c => c = initConfig inp)
    (post' := fun c c' => c' = { c3 with pc := 0 } ∧ c = initConfig inp)
    (fun _ _ _ => trivial) (fun c c' _ _ hc h => by subst hc; rw [hexe] at h; exact ⟨h, rfl⟩)
  have hBC := spec_seq hB hC (fun _ _ _ _ _ _ => trivial)
  have hall := spec_seq hA' hBC (by
    rintro c c' _ _ _ ⟨hc', _⟩
    subst hc'
    dsimp only
    rw [m3]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Function.update_apply] <;> norm_num)
  refine hall.conseq (fun c _ h => h) ?_
  rintro c c'' _ _ hc ⟨c', _, ⟨hc', -⟩, c4, _, ⟨b3, bfr, bco, bcost⟩, rfl⟩
  subst hc'
  have c3_0 : c3.mem 0 = (L : ℤ) := by rw [m3]; simp
  have c4_0 : c4.mem 0 = (L : ℤ) := by rw [bfr 0 (by decide) (by decide)]; exact c3_0
  obtain ⟨m5, o5, k5⟩ := proC_exec ω c4 L c4_0 b3
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (execs (proC ++ pro2b) ω c4).mem 0 = _
    rw [m5, Function.update_self]
  · intro a ha
    show (execs (proC ++ pro2b) ω c4).mem a = _
    rw [m5, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    by_cases hk : a = 11 * KofE L + 1
    · subst hk; rw [Function.update_self, if_pos rfl]
    rw [Function.update_of_ne hk, if_neg hk, Function.update_of_ne (by omega),
      bfr a (by omega) (by omega), c3_hi a ha]
  · show (execs (proC ++ pro2b) ω c4).coins = 0
    rw [o5, bco]; show c3.coins = 0; rw [o3, o2, o1]; rfl
  · show (execs (proC ++ pro2b) ω c4).cost ≤ _
    have e0 : (initConfig inp).cost = 0 := rfl
    have w1 := wl_nat_mono (show 8 * L ≤ 12 * KofE L by omega)
    have w2 := wl_nat_mono (show 8 * L + 8 ≤ 12 * KofE L by omega)
    have w3 := hWi 1 le_rfl
    have hm1 : (initConfig inp).mem 1 = initMem inp 1 := rfl
    rw [hm1, e0] at k1
    have hc4 : c4.cost ≤ c3.cost + (L + 16) * ((4 * L + 66) * 6 + 100 + forCost 7 4 (L + 16)) +
      (adrLen 7 + 3) := bcost
    unfold CP
    clear m1 m2 m3 m5 c1_k hexe c1_0 c1_1 c2_0 c3_hi bfr b3 hA hB hC hA' hBC hall c3_0 c4_0
    generalize wordLen ((12 * KofE L : ℕ) : ℤ) = W at *
    generalize wordsLen inp = Wi at *
    generalize wordLen ((8 * L : ℕ) : ℤ) = x1 at *
    generalize wordLen ((8 * L + 8 : ℕ) : ℤ) = x2 at *
    generalize wordLen (initMem inp 1) = x3 at *
    generalize (L + 16) * ((4 * L + 66) * 6 + 100 + forCost 7 4 (L + 16)) + (adrLen 7 + 3) = Y at *
    have hsq : (W + Wi + 30) ^ 2 = W * W + Wi * Wi + 2 * W * Wi + 60 * W + 60 * Wi + 900 := by ring
    have hsq2 : (x2 + 30) ^ 2 ≤ (W + 30) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hsq3 : (W + 30) ^ 2 = W * W + 60 * W + 900 := by ring
    rw [hsq]; rw [hsq3] at hsq2
    nlinarith

end VM
end SubsetSumPartialMatch.SubsetSum


namespace SubsetSumPartialMatch.SubsetSum
namespace VM

/-! ## Structured VM programs with a recursive weakest-precondition semantics -/

inductive Stm where
  | ops (os : List Op)
  | seq (a b : Stm)
  | ite (r : ℕ) (a b : Stm)
  | loop (r : ℕ) (a : Stm)
  | call (Q : Program) (rg : ℕ)

def Stm.blk : Stm → Block
  | .ops os => opsB os
  | .seq a b => a.blk.seq b.blk
  | .ite r a b => vIte r a.blk b.blk
  | .loop r a => vWhile r a.blk
  | .call Q rg => vCall Q rg

theorem Op.noRand (o : Op) : (S1 o.code).NoRand := by
  cases o with
  | set r v => exact noRand_pSet r v
  | add r a b => exact noRand_pAdd r a b
  | sub r a b => exact noRand_pSub r a b
  | mul r a b => exact noRand_pMul r a b
  | div r a b => exact noRand_pDiv r a b
  | mod r a b => exact noRand_pMod r a b
  | rd r x y => exact noRand_pRd r x y
  | wr x y s => exact noRand_pWr x y s
  | phys r x => exact noRand_pPhys r x

theorem opsB_noRand : ∀ os : List Op, (opsB os).NoRand
  | [] => Block.noRand_skip
  | o :: os => Block.NoRand.seq (Op.noRand o) (opsB_noRand os)

theorem Stm.noRand : ∀ s : Stm, s.blk.NoRand
  | .ops os => opsB_noRand os
  | .seq a b => Block.NoRand.seq (Stm.noRand a) (Stm.noRand b)
  | .ite _ a b => noRand_vIte (Stm.noRand a) (Stm.noRand b)
  | .loop _ a => noRand_vWhile (Stm.noRand a)
  | .call Q rg => noRand_vCall Q rg

def Sem (K Wb : ℕ) (low : ℕ → ℤ) : Stm → St → (St → Prop) → ℝ → Prop
  | .ops os, σ, R, c => (∀ o ∈ os, o.regs) ∧ okOps K Wb low os σ ∧ R (runOps low os σ) ∧
      (os.length : ℝ) * U K Wb ≤ c
  | .seq a b, σ, R, c => ∃ (R₁ : St → Prop) (c₁ : ℝ), Sem K Wb low a σ R₁ c₁ ∧
      ∀ σ₁, R₁ σ₁ → Sem K Wb low b σ₁ R (c - c₁)
  | .ite r a b, σ, R, c => r < 100 ∧ wordLen (σ 1 r) ≤ Wb ∧
      (0 < σ 1 r → Sem K Wb low a σ R (c - U K Wb)) ∧
      (σ 1 r ≤ 0 → Sem K Wb low b σ R (c - U K Wb))
  | .loop r a, σ, R, c => r < 100 ∧ ∃ (I : St → Prop) (μ : St → ℕ) (cb : ℝ), I σ ∧ 0 ≤ cb ∧
      (∀ x, I x → wordLen (x 1 r) ≤ Wb) ∧
      (∀ x, I x → 0 < x 1 r → Sem K Wb low a x (fun y => I y ∧ μ y < μ x) cb) ∧
      (∀ x, I x → x 1 r ≤ 0 → R x) ∧ ((μ σ : ℝ) + 1) * (cb + U K Wb) ≤ c
  | .call Q rg, σ, R, c => ∃ (inp out : List ℤ) (T : ℝ), Deterministic Q ∧
      Outputs Q blankTape inp out ∧ CostWithin Q blankTape inp T ∧ rg < 100 ∧ 2 ≤ σ 1 rg ∧
      σ 1 rg < K ∧ wordLen (σ 1 rg) ≤ Wb ∧ (∀ i, σ (σ 1 rg).toNat i = initMem inp i) ∧
      (∀ qm : ℕ → ℤ, outputOf ⟨0, qm, 0, 0⟩ = out → R (Function.update σ (σ 1 rg).toNat qm)) ∧
      U K Wb + 200 * (2 * wordLen (K : ℤ) + 20) * T ≤ c

section Sound
variable {K Wb : ℕ} {low : ℕ → ℤ} {ω : ℕ → Bool}

theorem VT_point {B : Block} {P : St → Prop} {Q : St → St → Prop} {C : St → ℝ}
    (h : ∀ σ, P σ → VT K low ω B (fun x => x = σ) (fun _ y => Q σ y) (fun _ => C σ)) :
    VT K low ω B P Q C := by
  intro Pr b hP c hpc ⟨hc, hp⟩
  exact h _ hp Pr b hP c hpc ⟨hc, rfl⟩

theorem VT_false {B : Block} {Q : St → St → Prop} {C : St → ℝ} :
    VT K low ω B (fun _ => False) Q C := by
  intro Pr b hP c hpc ⟨_, hp⟩
  exact hp.elim

theorem U_ge_Pc (Wb : ℕ) : (Pc K Wb : ℝ) * 14 ≤ U K Wb := by
  have := Pc_le_U (K := K) (X := Wb) (Wb := Wb) (by omega) 14 le_rfl
  push_cast at this; linarith

theorem ovh_le {σ : St} {r : ℕ} (h : wordLen (σ 1 r) ≤ Wb) : ovh K r σ ≤ 4 * Pc K Wb := by
  unfold ovh
  have : (Pc K (wordLen (σ 1 r)) : ℝ) ≤ Pc K Wb := Nat.cast_le.mpr (Pc_mono h)
  linarith

theorem Sem.sound : ∀ (s : Stm) (σ : St) (R : St → Prop) (c : ℝ), Sem K Wb low s σ R c →
    VT K low ω s.blk (fun x => x = σ) (fun _ x => R x) (fun _ => c)
  | .ops os, σ, R, c, ⟨hr, hok, hR, hc⟩ =>
    (VT_ops (K := K) (low := low) (ω := ω) Wb os hr).conseq (fun x e => e ▸ hok)
      (fun x y e h => by rw [h, e]; exact hR) (fun _ _ => hc)
  | .seq a b, σ, R, c, ⟨R₁, c₁, ha, hb⟩ => by
    have h₁ := Sem.sound a σ R₁ c₁ ha
    have h₂ : VT K low ω b.blk R₁ (fun _ x => R x) (fun _ => c - c₁) :=
      VT_point fun σ₁ h => Sem.sound b σ₁ R (c - c₁) (hb σ₁ h)
    exact (VT_seq h₁ h₂ (fun _ _ _ h => h) (fun _ => c) (fun _ _ _ _ => by linarith)).conseq
      (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h) (fun _ _ => le_rfl)
  | .ite r a b, σ, R, c, ⟨hr, hw, ha, hb⟩ => by
    have h₁ : VT K low ω a.blk (fun x => x = σ ∧ 0 < x 1 r) (fun _ x => R x)
        (fun _ => c - U K Wb) := VT_point fun x ⟨e, hp⟩ => by
      subst e; exact Sem.sound a x R _ (ha hp)
    have h₂ : VT K low ω b.blk (fun x => x = σ ∧ x 1 r ≤ 0) (fun _ x => R x)
        (fun _ => c - U K Wb) := VT_point fun x ⟨e, hp⟩ => by
      subst e; exact Sem.sound b x R _ (hb hp)
    refine (VT_ite hr h₁ h₂ (fun x e h => ⟨e, h⟩) (fun x e h => ⟨e, h⟩)).conseq (fun _ h => h)
      (fun _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h) ?_
    intro x e; subst e
    have h5 := Pc_le_U (K := K) (X := wordLen (x 1 r)) (Wb := Wb) (by omega) 5 (by norm_num)
    push_cast at h5
    split_ifs <;> linarith
  | .loop r a, σ, R, c, ⟨hr, I, μ, cb, hI, hcb, hw, hB, hex, hc⟩ => by
    have hPc : (0 : ℝ) ≤ Pc K Wb := Nat.cast_nonneg _
    have hU := U_ge_Pc (K := K) Wb
    have hbody : ∀ σ₀ : St, VT K low ω a.blk (fun x => I x ∧ 0 < x 1 r)
        (fun x y => I y ∧ μ y < μ x ∧ cb + ovh K r x + ovh K r y +
          ((μ y : ℝ) * (cb + U K Wb) + 4 * Pc K Wb) ≤ (μ x : ℝ) * (cb + U K Wb) + 4 * Pc K Wb)
        (fun _ => cb) := by
      intro σ₀
      refine (VT_point (Q := fun x y => I y ∧ μ y < μ x) fun x ⟨hx, hp⟩ =>
        Sem.sound a x _ cb (hB x hx hp)).conseq (fun _ h => h) ?_ (fun _ _ => le_rfl)
      rintro x y ⟨hx, _⟩ ⟨hy, hlt⟩
      refine ⟨hy, hlt, ?_⟩
      have o1 := ovh_le (K := K) (hw x hx)
      have o2 := ovh_le (K := K) (hw y hy)
      have : ((μ y : ℕ) : ℝ) + 1 ≤ μ x := by exact_mod_cast hlt
      nlinarith
    have hwh := VT_while (K := K) (low := low) (ω := ω) hr (fun _ x => I x) (fun _ x => μ x)
      (fun _ x => (μ x : ℝ) * (cb + U K Wb) + 4 * Pc K Wb) (fun _ _ => cb) hbody
      (fun _ x hx _ => by
        have := ovh_le (K := K) (hw x hx)
        have : (0 : ℝ) ≤ (μ x : ℝ) * (cb + U K Wb) := by
          have : (0 : ℝ) ≤ U K Wb := U_nonneg Wb
          positivity
        linarith)
    refine hwh.conseq (fun x e => e ▸ hI) (fun _ y _ ⟨hy, hn⟩ => hex y hy hn) ?_
    intro x e; subst e
    have := ovh_le (K := K) (hw x hI)
    nlinarith
  | .call Q rg, σ, R, c, ⟨inp, out, T, hQ, ho, hct, hrg, h2, hK, hw, hinit, hR, hc⟩ => by
    refine (VT_call (K := K) (low := low) (ω := ω) hQ ho hct hrg).conseq
      (fun x e => by subst e; exact ⟨h2, hK, hinit⟩) ?_ ?_
    · rintro x y e ⟨qm, rfl, hq⟩; subst e; exact hR qm hq
    · intro x e; subst e
      have h3 := Pc_le_U (K := K) (X := wordLen (x 1 rg)) (Wb := Wb) (by omega) 3 (by norm_num)
      push_cast at h3
      linarith

theorem Sem.mono : ∀ (s : Stm) (σ : St) (R R' : St → Prop) (c c' : ℝ), Sem K Wb low s σ R c →
    (∀ x, R x → R' x) → c ≤ c' → Sem K Wb low s σ R' c'
  | .ops _, _, _, _, _, _, ⟨h1, h2, h3, h4⟩, hR, hc => ⟨h1, h2, hR _ h3, h4.trans hc⟩
  | .seq a b, σ, R, R', c, c', ⟨R₁, c₁, ha, hb⟩, hR, hc =>
    ⟨R₁, c₁, ha, fun σ₁ h => Sem.mono b σ₁ R R' _ _ (hb σ₁ h) hR (by linarith)⟩
  | .ite r a b, σ, R, R', c, c', ⟨h1, h2, ha, hb⟩, hR, hc =>
    ⟨h1, h2, fun h => Sem.mono a σ R R' _ _ (ha h) hR (by linarith),
      fun h => Sem.mono b σ R R' _ _ (hb h) hR (by linarith)⟩
  | .loop r a, σ, R, R', c, c', ⟨hr, I, μ, cb, hI, hcb, hw, hB, hex, hc0⟩, hR, hc =>
    ⟨hr, I, μ, cb, hI, hcb, hw, hB, fun x h1 h2 => hR _ (hex x h1 h2), hc0.trans hc⟩
  | .call Q rg, σ, R, R', c, c', ⟨inp, out, T, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, hR, hc =>
    ⟨inp, out, T, h1, h2, h3, h4, h5, h6, h7, h8, fun qm hq => hR _ (h9 qm hq), h10.trans hc⟩

theorem Sem.seq' {a b : Stm} {σ : St} {R₁ R : St → Prop} {c₁ c₂ : ℝ}
    (ha : Sem K Wb low a σ R₁ c₁) (hb : ∀ σ₁, R₁ σ₁ → Sem K Wb low b σ₁ R c₂) :
    Sem K Wb low (.seq a b) σ R (c₁ + c₂) :=
  ⟨R₁, c₁, ha, fun σ₁ h => by simpa using hb σ₁ h⟩

theorem Sem.cost_mono {s : Stm} {σ : St} {R : St → Prop} {c c' : ℝ}
    (h : Sem K Wb low s σ R c) (hc : c ≤ c') : Sem K Wb low s σ R c' :=
  Sem.mono s σ R R c c' h (fun _ h => h) hc

theorem Sem.post_mono {s : Stm} {σ : St} {R R' : St → Prop} {c : ℝ}
    (h : Sem K Wb low s σ R c) (hR : ∀ x, R x → R' x) : Sem K Wb low s σ R' c :=
  Sem.mono s σ R R' c c h hR le_rfl

/-! ### Counted loops -/

def Stm.forS (ri rc one : ℕ) (body : Stm) : Stm :=
  .loop rc (.seq body (.ops [.add ri ri one, .sub rc rc one]))

theorem wordLen_le_of_le {a b : ℤ} (h0 : 0 ≤ a) (h : a ≤ b) : wordLen a ≤ wordLen b :=
  wordLen_le_of_abs_le (by rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h)]; exact h)

theorem Sem_for {ri rc one : ℕ} (hri : ri < 100) (hrc : rc < 100) (hone : one < 100)
    (d1 : ri ≠ rc) (d2 : ri ≠ one) (d3 : rc ≠ one) (body : Stm) (N : ℕ) (i₀ : ℤ) (hi₀ : 0 ≤ i₀)
    (J : ℕ → St → Prop) (cb : ℝ) (hcb : 0 ≤ cb) (σ : St) (R : St → Prop)
    (hJ : ∀ k x v w, J k x → J k (vupd (vupd x 1 ri v) 1 rc w))
    (h0 : J 0 σ) (hσc : σ 1 rc = N) (hσi : σ 1 ri = i₀) (hσ1 : σ 1 one = 1)
    (hwi : wordLen (i₀ + N) ≤ Wb) (hwN : wordLen (N : ℤ) ≤ Wb) (hw1 : wordLen (1 : ℤ) ≤ Wb)
    (hbody : ∀ k x, k < N → J k x → x 1 ri = i₀ + k → x 1 rc = ((N - k : ℕ) : ℤ) →
      x 1 one = 1 → Sem K Wb low body x
        (fun y => J (k + 1) y ∧ y 1 ri = x 1 ri ∧ y 1 rc = x 1 rc ∧ y 1 one = 1) cb)
    (hexit : ∀ x, J N x → x 1 ri = i₀ + N → x 1 rc = 0 → x 1 one = 1 → R x) :
    Sem K Wb low (Stm.forS ri rc one body) σ R ((N + 1) * (cb + 3 * U K Wb)) := by
  have hU := U_nonneg (K := K) Wb
  let I : St → Prop := fun x => ∃ k ≤ N, J k x ∧ x 1 ri = i₀ + k ∧
    x 1 rc = ((N - k : ℕ) : ℤ) ∧ x 1 one = 1
  refine ⟨hrc, I, fun x => (x 1 rc).toNat, cb + 2 * U K Wb,
    ⟨0, Nat.zero_le _, h0, by rw [hσi]; simp, by rw [hσc]; simp, hσ1⟩, by positivity, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨k, hk, _, _, hc, _⟩
    rw [hc]; exact (wordLen_le_of_le (by positivity) (by omega)).trans hwN
  · rintro x ⟨k, hk, hJk, hri', hrc', h1⟩ hpos
    have hkN : k < N := by rw [hrc'] at hpos; omega
    refine Sem.cost_mono (Sem.seq' (c₂ := 2 * U K Wb) (hbody k x hkN hJk hri' hrc' h1) ?_) le_rfl
    rintro y ⟨hJ1, hyi, hyc, hy1⟩
    refine ⟨by simp [Op.regs]; omega, ?_, ?_, by norm_num⟩
    · simp only [okOps, Op.ok, Op.sem, vupd_reg_ne _ _ _ _ d1, vupd_reg_ne _ _ _ _ d1.symm,
        vupd_reg_ne _ _ _ _ d2, vupd_reg_ne _ _ _ _ d2.symm, vupd_reg_ne _ _ _ _ d3,
        vupd_reg_ne _ _ _ _ d3.symm, vupd_same, and_true, hyi, hyc, hy1, hri', hrc']
      refine ⟨⟨(wordLen_le_of_le (by omega) (by omega)).trans hwi, hw1⟩,
        (wordLen_le_of_le (by omega) (by omega)).trans hwN, hw1⟩
    · simp only [runOps, Op.sem]
      simp only [vupd_reg_ne _ _ _ _ d1, vupd_reg_ne _ _ _ _ d1.symm,
        vupd_reg_ne _ _ _ _ d2, vupd_reg_ne _ _ _ _ d2.symm, vupd_reg_ne _ _ _ _ d3,
        vupd_reg_ne _ _ _ _ d3.symm, vupd_same, hyi, hyc, hy1, hri', hrc']
      refine ⟨⟨k + 1, hkN, hJ (k + 1) y _ _ hJ1, ?_, ?_, ?_⟩, ?_⟩
      · rw [vupd_reg_ne _ _ _ _ d1, vupd_same]; push_cast; ring
      · rw [vupd_same]; push_cast; omega
      · rw [vupd_reg_ne _ _ _ _ d3.symm, vupd_reg_ne _ _ _ _ d2.symm, hy1]
      · omega
  · rintro x ⟨k, hk, hJk, hri', hrc', h1⟩ hle
    have hkN : k = N := by rw [hrc'] at hle; omega
    subst hkN
    exact hexit x hJk hri' (by rw [hrc']; simp) h1
  · show ((((σ 1 rc).toNat : ℕ) : ℝ) + 1) * _ ≤ _
    rw [hσc]; simp only [Int.toNat_natCast]
    nlinarith

end Sound

end VM
end SubsetSumPartialMatch.SubsetSum


namespace SubsetSumPartialMatch.SubsetSum
namespace VM

/-! ## Whole programs: prologue, constants, input copy, a structured body, epilogue -/

def progBlk (s : Stm) : Block :=
  proBlk.seq ((opsB setupOps).seq (P_in.seq (s.blk.seq (epiCode 98 99))))

theorem progBlk_det (s : Stm) : Deterministic (progBlk s).toProgram := by
  refine Block.NoRand.toProgram ?_
  have hpc : ∀ r, (pcopy r).NoRand := fun r => noRand_vFor (opsB_noRand _)
  have hin : P_in.NoRand := (((opsB_noRand _).seq (hpc 15)).seq (opsB_noRand _)).seq (hpc 44)
  have hsub : ∀ k d, Instr.rand d ∉ subsFrom k := by
    intro k; induction k with
    | zero => simp [subsFrom]
    | succ k ih => intro d; simp [subsFrom, ih]
  have hlds : ∀ k d, Instr.rand d ∉ loadsUpTo k := by
    intro k; induction k with
    | zero => simp [loadsUpTo]
    | succ k ih => intro d; simp [loadsUpTo, ih]
  have hepi : (epiCode 98 99).NoRand := by
    unfold epiCode
    refine (Block.noRand_straight ?_).seq ((Block.NoRand.forDown (Block.noRand_straight ?_)).seq
      (Block.noRand_straight ?_))
    · intro d; simp [ldR, regAddr, epiSetup2]
    · intro d; simp [epiBody]
    · intro d hd
      simp only [List.mem_append] at hd
      rcases hd with (h | h) | h
      · simp [tailA1] at h
      · exact hsub 9 d h
      · exact hlds 10 d h
  exact proBlk_noRand.seq ((opsB_noRand _).seq (hin.seq ((Stm.noRand s).seq hepi)))

theorem initMem_big (inp : List ℤ) {a : ℕ} (h : inp.length < a) : initMem inp a = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
  show inp.getD j 0 = 0
  rw [List.getD_eq_default _ _ (by omega)]

/-- The frame view at the start of the body. -/
def InitSt (inp : List ℤ) (σ : St) : Prop :=
  Kregs inp.length σ ∧ (∀ i, σ 2 i = initMem inp i) ∧
    ∀ t i, t ≠ 1 → t ≠ 2 → σ t i = if t = 5 ∧ i = 0 then 1 else 0

/-- The frame view at the end of the body: register 98 bounds the output length, register 99
holds the output frame `tO`, whose cell 0 is the length and cells `1, …` the words. -/
def FinSt (nE tO Wv : ℕ) (out : List ℤ) (σ : St) : Prop :=
  σ 1 98 = nE ∧ σ 1 99 = tO ∧ 0 ≤ σ tO 0 ∧ (σ tO 0).toNat ≤ nE + 9 ∧
    (∀ i < nE + 10, wordLen (σ tO i) ≤ Wv) ∧
    (List.range (σ tO 0).toNat).map (fun i => σ tO (i + 1)) = out

def epiBound (K nE tO Wv : ℕ) : ℝ :=
  3 * Pc K (wordLen (nE : ℤ)) + 3 * Pc K (wordLen (tO : ℤ)) +
    8 * wordLen ((frameAddr K tO 10 : ℕ) : ℤ) + 300 +
    (nE * (7 * wordLen (((nE + 13) * K : ℕ) : ℤ) + 2 * Wv + 300 + forCost 7 4 nE) +
      (adrLen 7 + 3)) + 40 * (wordLen ((frameAddr K tO 9 : ℕ) : ℤ) + Wv + 100)

theorem KofE_ge20 (L : ℕ) (hL : 1 ≤ L) : 8 * L + 20 ≤ KofE L := by
  have h3 : L < 16 ^ L := Nat.lt_pow_self (by norm_num)
  have h5 : 16 ^ (L + 1) ≤ 16 ^ (L + 16) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h6 : 16 ^ (L + 1) = 16 ^ L * 16 := pow_succ 16 L
  unfold KofE; nlinarith

theorem KofE_ge1024 (L : ℕ) : 1024 ≤ KofE L := by
  have h5 : 16 ^ 3 ≤ 16 ^ (L + 16) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold KofE; norm_num at h5 ⊢; omega

theorem prog_spec (s : Stm) (inp : List ℤ) (hL : 2 ≤ inp.length) (V Wb : ℕ)
    (hinp : ∀ k, (initMem inp k).natAbs ≤ V) (hV : 8 * inp.length + 20 ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb) (out : List ℤ) (c : ℝ) (nE tO Wv : ℕ)
    (htO : tO < KofE inp.length) (hnE : 10 + nE < KofE inp.length) (hc : 0 ≤ c)
    (hs : ∀ (low : ℕ → ℤ) (σ : St), InitSt inp σ →
      Sem (KofE inp.length) Wb low s σ (FinSt nE tO Wv out) c) :
    Outputs (progBlk s).toProgram blankTape inp out ∧
    CostWithin (progBlk s).toProgram blankTape inp
      (CP inp.length (wordsLen inp) + 16 * U (KofE inp.length) Wb +
        ((inp.length + 9) * (3 * U (KofE inp.length) Wb + oFor (KofE inp.length) Wb) +
          4 * oFor (KofE inp.length) Wb + 3 * U (KofE inp.length) Wb) + c +
        epiBound (KofE inp.length) nE tO Wv) := by
  set L := inp.length with hLdef
  set K := KofE L with hKdef
  have hK8 : 8 * L + 8 < K := KofE_gt L
  have hK20 : 8 * L + 20 ≤ K := KofE_ge20 L (by omega)
  have hK1024 : 1024 ≤ K := KofE_ge1024 L
  set PreR : Config → Prop := fun c => c.mem 0 = K ∧
    (∀ a, 10 ≤ a → c.mem a = if a = 11 * K + 1 then (L : ℤ)
      else if 8 * L ≤ a ∧ a ≤ 8 * L + 8 then initMem inp (a - 8 * L + 1) else initMem inp a)
  have hrest : Spec blankTape ((opsB setupOps).seq (P_in.seq (s.blk.seq (epiCode 98 99)))) PreR
      (fun x y => outputOf y = out ∧
        (y.cost : ℝ) ≤ (x.cost : ℝ) + (16 * U K Wb + ((L + 9) * (3 * U K Wb + oFor K Wb) +
          4 * oFor K Wb + 3 * U K Wb) + c + epiBound K nE tO Wv)) := by
    refine Spec.of_forall fun c₀ _ ⟨h0, hmem⟩ => ?_
    have hctx : CtxM K c₀.mem c₀.mem := ⟨h0, hK1024, fun a _ _ => rfl⟩
    have hfa : ∀ t i, t < K → K ≤ frameAddr K t i := fun t i _ => le_frameAddr K t i
    have hσ0 : Vm K c₀.mem 1 10 = L ∧ Vm K c₀.mem 1 44 = 0 ∧
        ∀ t, t ≠ 1 → ∀ i, Vm K c₀.mem t i = 0 := by
      have hz : ∀ t i, t < K → ¬ (t = 1 ∧ i = 10) → Vm K c₀.mem t i = 0 := by
        intro t i ht hn
        unfold Vm; rw [if_pos ht, hmem _ (by have := hfa t i ht; omega)]
        have hne : frameAddr K t i ≠ 11 * K + 1 := by
          intro h
          have : frameAddr K t i = frameAddr K 1 10 := by rw [h]; unfold frameAddr; ring
          exact hn ((frameAddr_eq_iff ht (by omega)).mp this)
        have := hfa t i ht
        rw [if_neg hne, if_neg (by omega)]
        exact initMem_big inp (by omega)
      refine ⟨?_, hz 1 44 (by omega) (by omega), fun t ht i => ?_⟩
      · unfold Vm; rw [if_pos (by omega), hmem _ (by have := le_frameAddr K 1 10; omega)]
        rw [if_pos (by unfold frameAddr; ring)]
      · by_cases htK : t < K
        · exact hz t i htK (fun h => ht h.1)
        · unfold Vm; rw [if_neg htK]
    have hA := VT_setup (K := K) (low := c₀.mem) (ω := blankTape) L V Wb hL (by omega) (by omega)
      hVW hW
    have hB := (VT_in (K := K) (low := c₀.mem) (ω := blankTape) inp V Wb hL (by omega)
      (fun k h1 h9 => by
        rw [hmem _ (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
        congr 1; omega)
      (fun k h1 h9 => by
        rw [hmem _ h1, if_neg (by omega), if_neg (by omega)])
      hinp hV hVW hW).strengthen
      (fun σ => (Kregs L σ ∧ σ 2 0 = L ∧ ∀ i, i ≠ 0 → σ 2 i = 0) ∧
        ∀ t i, t ≠ 1 → t ≠ 2 → σ t i = if t = 5 ∧ i = 0 then 1 else 0) (fun σ h => h.1)
    have hC : VT K c₀.mem blankTape s.blk (InitSt inp) (fun _ x => FinSt nE tO Wv out x)
        (fun _ => c) := VT_point fun σ h => Sem.sound s σ _ c (hs c₀.mem σ h)
    have hD : Spec blankTape (epiCode 98 99)
        (fun c => CtxM K c₀.mem c.mem ∧ FinSt nE tO Wv out (Vm K c.mem))
        (fun c c' => outputOf c' = out ∧ (c'.cost : ℝ) ≤ c.cost + epiBound K nE tO Wv) := by
      refine Spec.of_forall fun c₁ _ ⟨hc1, hf⟩ => ?_
      obtain ⟨f98, f99, fpos, fle, fw, fout⟩ := hf
      have h1K : 1 < K := by omega
      refine (spec_epiCode blankTape K 98 99 nE tO (Vm K c₁.mem tO 0).toNat Wv (by norm_num)
        (by norm_num) (by omega) htO hnE fle).conseq ?_ ?_
      · intro c _ e; subst e
        refine ⟨hc1.1, by rw [Vm_frame c.mem 98 h1K, f98], by rw [Vm_frame c.mem 99 h1K, f99],
          by rw [Vm_frame c.mem 0 htO]; omega, fun i hi => by rw [Vm_frame c.mem i htO]; exact fw i hi⟩
      · rintro c c' _ _ e ⟨ho, _, hcost⟩; subst e
        refine ⟨?_, ?_⟩
        · rw [ho, ← fout]
          exact List.map_congr_left fun i _ => Vm_frame c.mem (i + 1) htO
        · have := (Nat.cast_le (α := ℝ)).mpr hcost
          unfold epiBound
          push_cast at this ⊢
          linarith
    have hall := spec_seq hA (spec_seq hB (spec_seq hC hD ?m3) ?m2) ?m1
    case m3 =>
      rintro c c' _ _ _ ⟨hc', hq, _⟩; exact ⟨hc', hq⟩
    case m2 =>
      rintro c c' _ _ _ ⟨hc', ⟨⟨_, hz'⟩, ⟨hk, h2, hfr⟩⟩, _⟩
      exact ⟨hc', hk, h2, fun t i h1 h2' => by rw [hfr t i h1 h2']; exact hz' t i h1 h2'⟩
    case m1 =>
      rintro c c' _ _ _ ⟨hc', ⟨hk, h20, h50, hz⟩, _⟩
      refine ⟨hc', ⟨hk, h20, fun i hi => by rw [hz 2 i (by omega) (by omega) (by omega)]⟩,
        fun t i h1 h2 => ?_⟩
      split_ifs with h5
      · obtain ⟨rfl, rfl⟩ := h5; exact h50
      · exact hz t i h1 (by omega) h5
    refine (hall.conseq (pre' := fun c => c = c₀) (fun c _ e => by
      subst e; exact ⟨hctx, hσ0.1, hσ0.2.1, hσ0.2.2⟩) ?_)
    rintro c c4 _ _ e ⟨c1, _, ⟨_, _, k1, _⟩, c2, _, ⟨_, _, k2, _⟩, c3, _, ⟨_, _, k3, _⟩, ho, k4⟩
    subst e
    simp only [] at k1 k2 k3
    exact ⟨ho, by linarith⟩
  have hfull := spec_seq (spec_proBlk blankTape inp hL) hrest
    (fun _ c' _ _ _ ⟨h0, hm, _⟩ => ⟨h0, hm⟩)
  obtain ⟨c', _, ⟨c1, _, ⟨_, _, _, k1⟩, ho, k2⟩, hout, hcw⟩ := spec_toProgram hfull inp rfl
  have e0 : (initConfig inp).cost = 0 := rfl
  rw [ho] at hout
  refine ⟨hout, hcw.mono ?_⟩
  have : (c1.cost : ℝ) ≤ CP L (wordsLen inp) := by exact_mod_cast k1
  linarith

end VM
end SubsetSumPartialMatch.SubsetSum


