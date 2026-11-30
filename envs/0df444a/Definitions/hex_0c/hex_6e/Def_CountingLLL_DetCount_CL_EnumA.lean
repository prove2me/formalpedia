-- Prove2me | Definitions.hex_0c.hex_6e.Def_CountingLLL_DetCount_CL_EnumA
-- name    : CountingLLL_DetCount_CL_EnumA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:06:58.152152+00:00
-- url     : https://prove2.me/theorems/0c6ee7a7-136a-5430-8b54-ba9090976a5f
-- title:
--   Counting LLL II, Theorem 1.2 program verification: EnumA
-- statement:
--   Library unit `EnumA` of the machine-checked proof of Theorem 1.2 (deterministic approximate counting) of *A Counting and Sampling Lovász Local Lemma II*: a structured program language compiled to the bit-cost oracle RAM, the counting program (truncated 2-tree expansion estimator of Section 4, computed by a depth-first search over the decisions of Algorithm 1), its specifications, and fully proved correctness and cost lemmas. The unit consists of definitions and proved supporting lemmas only; it states no open problems.
-- source:
--   A Counting and Sampling Lovász Local Lemma II, Section 4 (Algorithm 1, Lemmas 4.1-4.3, Proof of Theorem 1.2)

import Definitions.hex_4f.hex_12.Def_CountingLLL_DetCount_CL_Core
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP
section gen
variable {Φ : CSP} {W : ℕ}
theorem stp {S T : Stmt} {s : St} {Q : St → Prop} (s₁ : St) (h₁ : Exec Φ W procsHL S s s₁)
    (h₂ : ∃ s₂, Exec Φ W procsHL T s₁ s₂ ∧ Q s₂) :
    ∃ s₂, Exec Φ W procsHL (.seq S T) s s₂ ∧ Q s₂ := by
  obtain ⟨s₂, h, hq⟩ := h₂
  exact ⟨s₂, .seq _ _ _ _ _ h₁ h, hq⟩
theorem stpB {S T : Stmt} {s : St} {P Q : St → Prop}
    (h₁ : ∃ s₁, Exec Φ W procsHL S s s₁ ∧ P s₁)
    (h₂ : ∀ s₁, P s₁ → ∃ s₂, Exec Φ W procsHL T s₁ s₂ ∧ Q s₂) :
    ∃ s₂, Exec Φ W procsHL (.seq S T) s s₂ ∧ Q s₂ := by
  obtain ⟨s₁, e₁, p₁⟩ := h₁
  obtain ⟨s₂, e₂, q₂⟩ := h₂ s₁ p₁
  exact ⟨s₂, .seq _ _ _ _ _ e₁ e₂, q₂⟩
theorem iteT' {a b : ℕ} {S T : Stmt} {s : St} {Q : St → Prop} (ha : a < NL) (hb : b < NL)
    (h : s.loc a < s.loc b) (hS : ∃ s', Exec Φ W procsHL S s s' ∧ Q s'.tick) :
    ∃ s', Exec Φ W procsHL (.ite a b S T) s s' ∧ Q s' := by
  obtain ⟨s', e, q⟩ := hS
  exact ⟨_, .iteT _ _ _ _ _ _ ha hb h e, q⟩
theorem iteF' {a b : ℕ} {S T : Stmt} {s : St} {Q : St → Prop} (ha : a < NL) (hb : b < NL)
    (h : ¬ s.loc a < s.loc b) (hT : ∃ s', Exec Φ W procsHL T s s' ∧ Q s'.tick) :
    ∃ s', Exec Φ W procsHL (.ite a b S T) s s' ∧ Q s' := by
  obtain ⟨s', e, q⟩ := hT
  exact ⟨_, .iteF _ _ _ _ _ _ ha hb h e, q⟩
theorem stpA {A B C : Stmt} {s : St} {Q : St → Prop}
    (h : ∃ s₂, Exec Φ W procsHL (.seq A (.seq B C)) s s₂ ∧ Q s₂) :
    ∃ s₂, Exec Φ W procsHL (.seq (.seq A B) C) s s₂ ∧ Q s₂ := by
  obtain ⟨s₂, e, q⟩ := h
  cases e with
  | seq _ _ _ s₁ _ e₁ e₂ =>
    cases e₂ with
    | seq _ _ _ s₃ _ e₃ e₄ => exact ⟨s₂, .seq _ _ _ _ _ (.seq _ _ _ _ _ e₁ e₃) e₄, q⟩
theorem xadd {d a b : ℕ} (s : St) (v : ℤ) (hv : s.loc a + s.loc b = v) (hz : bl v ≤ W)
    (hd : d < NL := by decide) (ha : a < NL := by decide) (hb : b < NL := by decide) :
    Exec Φ W procsHL (.add d a b) s ((s.setLoc d v).tick) := by
  subst hv; exact .add _ _ _ _ hd ha hb hz
theorem xsub {d a b : ℕ} (s : St) (v : ℤ) (hv : s.loc a - s.loc b = v) (hz : bl v ≤ W)
    (hd : d < NL := by decide) (ha : a < NL := by decide) (hb : b < NL := by decide) :
    Exec Φ W procsHL (.sub d a b) s ((s.setLoc d v).tick) := by
  subst hv; exact .sub _ _ _ _ hd ha hb hz
theorem xmul {d a b : ℕ} (s : St) (v : ℤ) (hv : s.loc a * s.loc b = v) (hz : bl v ≤ W)
    (hd : d < NL := by decide) (ha : a < NL := by decide) (hb : b < NL := by decide) :
    Exec Φ W procsHL (.mul d a b) s ((s.setLoc d v).tick) := by
  subst hv; exact .mul _ _ _ _ hd ha hb hz
theorem xastore {j a b : ℕ} (s : St) (i : ℕ) (v : ℤ) (hi : s.loc a = i) (hv : s.loc b = v)
    (hj1 : 1 ≤ j := by decide) (hj : j < NA := by decide) (ha : a < NL := by decide)
    (hb : b < NL := by decide) :
    Exec Φ W procsHL (.astore j a b) s ((s.setArr j i v).tick) := by
  have h0 : 0 ≤ s.loc a := by rw [hi]; positivity
  have := Exec.astore (Φ := Φ) (W := W) (procs := procsHL) j a b s hj1 hj ha hb h0
  rw [hi, hv, Int.toNat_natCast] at this
  exact this
theorem skp {s : St} {Q : St → Prop} (h : Q s) : ∃ s', Exec Φ W procsHL .skip s s' ∧ Q s' :=
  ⟨s, .skip s, h⟩
end gen
@[simp] theorem toNat_mul_add (a b c : ℕ) : ((a : ℤ) * (b : ℤ) + (c : ℤ)).toNat = a * b + c := by
  rw [← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast]
@[simp] theorem toNat_add' (a c : ℕ) : ((a : ℤ) + (c : ℤ)).toNat = a + c := by
  rw [← Int.natCast_add, Int.toNat_natCast]
theorem blB {Φ : CSP} {W Lt : ℕ} (hW : capBits Φ Lt ≤ W) (x : ℤ) (h0 : 0 ≤ x)
    (hx : x ≤ (idxB Φ Lt : ℤ)) : bl x ≤ W := by
  unfold bl
  have h1 : x.natAbs ≤ idxB Φ Lt := by omega
  have h2 := Nat.size_le_size h1
  unfold capBits at hW
  omega
theorem idx_le {Φ : CSP} {Lt a b : ℕ} (ha : a ≤ Lt + Φ.m) (hb : b ≤ Φ.m) :
    a * Φ.m + b ≤ idxB Φ Lt := by
  unfold idxB
  have h1 : a * Φ.m + b ≤ (Lt + Φ.m + 1) * (Φ.m + 1) := by nlinarith
  have h2 : (Lt + Φ.m + 1) * (Φ.m + 1) ≤ (Lt + 4) * (Φ.m + Φ.n + 4) ^ 4 := by
    have e1 : Φ.m + 1 ≤ (Φ.m + Φ.n + 4) := by omega
    have e2 : 1 ≤ (Φ.m + Φ.n + 4) := by omega
    have e3 : (Φ.m + Φ.n + 4) ≤ (Φ.m + Φ.n + 4) ^ 2 := by nlinarith
    have e4 : (Φ.m + Φ.n + 4) ^ 2 ≤ (Φ.m + Φ.n + 4) ^ 3 := by
      rw [pow_succ]; nlinarith
    have e5 : (Φ.m + Φ.n + 4) ^ 3 ≤ (Φ.m + Φ.n + 4) ^ 4 := by
      rw [pow_succ (Φ.m + Φ.n + 4) 3]; nlinarith
    have e6 : Lt + Φ.m + 1 ≤ (Lt + 4) * (Φ.m + Φ.n + 4) := by nlinarith
    calc (Lt + Φ.m + 1) * (Φ.m + 1) ≤ ((Lt + 4) * (Φ.m + Φ.n + 4)) * (Φ.m + Φ.n + 4) :=
          Nat.mul_le_mul e6 e1
      _ = (Lt + 4) * (Φ.m + Φ.n + 4) ^ 2 := by ring
      _ ≤ (Lt + 4) * (Φ.m + Φ.n + 4) ^ 4 := Nat.mul_le_mul_left _ (e3.trans e4 |>.trans e5 |> fun h => by
          exact le_trans (by nlinarith) e5)
  omega
def Bit (x : ℤ) (P : Prop) : Prop := (P ∧ x = 1) ∨ (¬ P ∧ x = 0)
def adjP (Φ : CSP) (c c' : Fin Φ.m) : Prop := c ≠ c' ∧ Φ.Overlap c c'
theorem bit_congr {x : ℤ} {P Q : Prop} (h : Bit x P) (e : P ↔ Q) : Bit x Q := by
  unfold Bit at *; rw [← e]; exact h
theorem exists_lt_succ {m : ℕ} (G : Fin m → Prop) (b : Fin m) :
    (∃ b' : Fin m, b'.val < b.val + 1 ∧ G b') ↔ (∃ b' : Fin m, b'.val < b.val ∧ G b') ∨ G b := by
  constructor
  · rintro ⟨b', h1, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
    · exact Or.inl ⟨b', h, h2⟩
    · exact Or.inr (by rwa [← Fin.ext h])
  · rintro (⟨b', h1, h2⟩ | h)
    · exact ⟨b', by omega, h2⟩
    · exact ⟨b, by omega, h⟩
def Fr (s s' : St) (l : List ℕ) : Prop :=
  s'.raw = s.raw ∧ s'.arr = s.arr ∧ s'.depth = s.depth ∧ s'.oracle = s.oracle ∧
    ∀ i, i ∉ l → s'.loc i = s.loc i
theorem fr_trans {a b c : St} {l1 l2 l : List ℕ} (h1 : Fr a b l1) (h2 : Fr b c l2)
    (s1 : ∀ i ∈ l1, i ∈ l) (s2 : ∀ i ∈ l2, i ∈ l) : Fr a c l := by
  obtain ⟨r1, a1, d1, o1, f1⟩ := h1
  obtain ⟨r2, a2, d2, o2, f2⟩ := h2
  refine ⟨r2.trans r1, a2.trans a1, d2.trans d1, o2.trans o1, fun i hi => ?_⟩
  rw [f2 i (fun h => hi (s2 i h)), f1 i (fun h => hi (s1 i h))]
theorem fr_set (s : St) (d : ℕ) (z : ℤ) : Fr s ((s.setLoc d z).tick) [d] := by
  refine ⟨rfl, rfl, rfl, rfl, fun i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  simp [Function.update_apply, hi]
theorem fr_tick_r {a b : St} {l : List ℕ} (h : Fr a b l) : Fr a b.tick l := h
theorem fr_tick (s : St) : Fr s s.tick [] := ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
theorem lay_of {Φ : CSP} {s s' : St} (h : Lay Φ s) (ha : s'.arr = s.arr)
    (hl : ∀ i, i = VM ∨ i = VN ∨ i = VZ ∨ i = VO → s'.loc i = s.loc i) : Lay Φ s' := by
  obtain ⟨⟨hm, hn, hz, ho, hq, hsl, hso, hsol, hsv⟩, hadj⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hl VM (by simp), hm]
  · rw [hl VN (by simp), hn]
  · rw [hl VZ (by simp), hz]
  · rw [hl VO (by simp), ho]
  all_goals simp only [ha]; assumption
theorem lay_fr {Φ : CSP} {s s' : St} {l : List ℕ} (h : Lay Φ s) (hf : Fr s s' l)
    (hl : VM ∉ l ∧ VN ∉ l ∧ VZ ∉ l ∧ VO ∉ l) : Lay Φ s' := by
  refine lay_of h hf.2.1 ?_
  rintro i (rfl | rfl | rfl | rfl)
  · exact hf.2.2.2.2 _ hl.1
  · exact hf.2.2.2.2 _ hl.2.1
  · exact hf.2.2.2.2 _ hl.2.2.1
  · exact hf.2.2.2.2 _ hl.2.2.2
theorem setAt_of {Φ : CSP} {s s' : St} {j lev : ℕ} {S : Finset (Fin Φ.m)} (h : SetAt Φ s j lev S)
    (ha : s'.arr = s.arr) : SetAt Φ s' j lev S := by
  intro c; rw [ha]; exact h c
def L33 : List ℕ := [23, 28, 31, 32, 33, 34, 35, 36]
def body33 : Stmt := seqs [
   .add 23 17 33, .aload 34 AFAM 23,
   ifPos 34 (seqs [.mul 31 19 VM, .add 31 31 33, .aload 32 AADJ 31,
                   .mul 35 33 VM, .add 35 35 29, .aload 36 AADJ 35,
                   .mul 32 32 36, ifPos 32 (.lit 28 1) .skip]) .skip]
theorem loop33 {Φ : CSP} {W Lt : ℕ} (hW : capBits Φ Lt ≤ W) {lev : ℕ} (hlev : lev ≤ Lt)
    {E : Finset (Fin Φ.m)} (c t : Fin Φ.m) (p : Prop) (s0 : St)
    (hL : Lay Φ s0) (hE : SetAt Φ s0 AFAM lev E) (h17 : s0.loc 17 = lev * Φ.m)
    (h19 : s0.loc 19 = c.val) (h29 : s0.loc 29 = t.val) (h28 : Bit (s0.loc 28) p) :
    ∃ s', Exec Φ W procsHL (forUp 33 VM body33) s0 s' ∧ Fr s0 s' L33 ∧
      Bit (s'.loc 28) (p ∨ ∃ b ∈ E, adjP Φ c b ∧ adjP Φ b t) ∧
      s'.ops ≤ s0.ops + 16 * (Φ.m + 1) := by
  have hm := hL.m
  have hz := hL.z
  have ho := hL.o
  simp only [VM, VZ, VO] at hm hz ho
  unfold forUp
  refine stp _ (.lit 33 0 _ (by decide) ?_) ?_
  · simp [bl]
  set s1 := (s0.setLoc 33 0).tick with hs1
  let P : ℕ → St → Prop := fun k st => Fr s0 st L33 ∧ st.loc 33 = k ∧
     Bit (st.loc 28) (p ∨ ∃ b : Fin Φ.m, b.val < k ∧ b ∈ E ∧ adjP Φ c b ∧ adjP Φ b t) ∧
     st.ops ≤ s0.ops + 1 + 13 * k
  have hP0 : P 0 s1 := by
    refine ⟨⟨rfl, rfl, rfl, rfl, ?_⟩, ?_, ?_, ?_⟩
    · intro i hi
      simp only [L33, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [hs1, hi.2.2.2.2.1]
    · simp [hs1]
    · have : s1.loc 28 = s0.loc 28 := by simp [hs1]
      rw [this]
      rcases h28 with ⟨hp, e⟩ | ⟨hp, e⟩
      · exact Or.inl ⟨Or.inl hp, e⟩
      · refine Or.inr ⟨?_, e⟩
        rintro (h | ⟨b, hb, _⟩)
        · exact hp h
        · omega
    · simp [hs1]
  have hcond : ∀ k st, k ≤ Φ.m → P k st → (st.loc 33 < st.loc VM ↔ k < Φ.m) := by
    intro k st hk hst
    obtain ⟨⟨_, _, _, _, fl⟩, h33, _, _⟩ := hst
    rw [h33, fl VM (by simp [L33, VM]), VM, hm]
    omega
  have hbody : ∀ k, k < Φ.m → ∀ st, P k st →
      ∃ st', Exec Φ W procsHL (.seq body33 (inc 33)) st st' ∧ P (k + 1) st' := by
    intro k hk st hst
    obtain ⟨⟨fr, fa, fd, fo, fl⟩, h33, hbit, hops⟩ := hst
    have e17 : st.loc 17 = lev * Φ.m := by rw [fl 17 (by simp [L33]), h17]
    have e19 : st.loc 19 = c.val := by rw [fl 19 (by simp [L33]), h19]
    have e29 : st.loc 29 = t.val := by rw [fl 29 (by simp [L33]), h29]
    have e4 : st.loc 4 = Φ.m := by rw [fl 4 (by simp [L33]), hm]
    have e10 : st.loc 10 = 0 := by rw [fl 10 (by simp [L33]), hz]
    have e11 : st.loc 11 = 1 := by rw [fl 11 (by simp [L33]), ho]
    obtain ⟨b, rfl⟩ : ∃ b : Fin Φ.m, b.val = k := ⟨⟨k, hk⟩, rfl⟩
    have hbE := hE b
    have hcb := hL.adj c b
    have hbt := hL.adj b t
    simp only [AFAM, AADJ] at hbE hcb hbt
    have bcm : c.val * Φ.m + b.val ≤ idxB Φ Lt := idx_le (by omega) hk.le
    have bbm : b.val * Φ.m + t.val ≤ idxB Φ Lt := idx_le (by omega) t.isLt.le
    have bcm0 : c.val * Φ.m ≤ idxB Φ Lt := le_trans (Nat.le_add_right _ _) bcm
    have bbm0 : b.val * Φ.m ≤ idxB Φ Lt := le_trans (Nat.le_add_right _ _) bbm
    have blm : lev * Φ.m + b.val ≤ idxB Φ Lt := idx_le (by omega) hk.le
    have hb1 : b.val + 1 ≤ idxB Φ Lt := by
      have := idx_le (Φ := Φ) (Lt := Lt) (a := 0) (b := b.val + 1) (by omega) hk; simpa using this
    have one : (1 : ℕ) ≤ idxB Φ Lt := le_trans (by omega) hb1
    simp only [body33, seqs_cons_cons, seqs_single, ifPos, inc, VM, VZ, VO, AFAM, AADJ]
    refine stpA ?_
    refine stp _ (.add 23 17 33 _ (by decide) (by decide) (by decide) ?_) ?_
    · apply blB hW
      · rw [e17, h33]; positivity
      · rw [e17, h33]; exact_mod_cast blm
    refine stpA ?_
    refine stp _ (.aload 34 6 23 _ (by decide) (by decide) (by decide) (by decide) ?_) ?_
    · simp [e17, h33]; positivity
    refine stpB (P := fun s1 => ∃ s2, Exec Φ W procsHL (.add 33 33 11) s1 s2 ∧ P (b.val + 1) s2)
      ?_ (fun s1 h => h)
    by_cases hb : b ∈ E
    · refine iteT' (by decide) (by decide) ?_ ?_
      · simp [Function.update_apply, e10, e17, h33, fa, hbE, hb]
      refine stp _ (.mul 31 19 4 _ (by decide) (by decide) (by decide) ?_) ?_
      · apply blB hW <;> simp [Function.update_apply, e19, e4] <;> first | positivity | exact_mod_cast bcm0
      refine stp _ (.add 31 31 33 _ (by decide) (by decide) (by decide) ?_) ?_
      · apply blB hW <;> simp [Function.update_apply, e19, e4, h33] <;> first | positivity | exact_mod_cast bcm
      refine stp _ (.aload 32 5 31 _ (by decide) (by decide) (by decide) (by decide) ?_) ?_
      · simp [Function.update_apply, e19, e4, h33]; positivity
      refine stp _ (.mul 35 33 4 _ (by decide) (by decide) (by decide) ?_) ?_
      · apply blB hW <;> simp [Function.update_apply, e4, h33] <;> first | positivity | exact_mod_cast bbm0
      refine stp _ (.add 35 35 29 _ (by decide) (by decide) (by decide) ?_) ?_
      · apply blB hW <;> simp [Function.update_apply, e4, h33, e29] <;> first | positivity | exact_mod_cast bbm
      refine stp _ (.aload 36 5 35 _ (by decide) (by decide) (by decide) (by decide) ?_) ?_
      · simp [Function.update_apply, e4, h33, e29]; positivity
      refine stp _ (.mul 32 32 36 _ (by decide) (by decide) (by decide) ?_) ?_
      · apply blB hW
        · simp only [Function.update_apply, setLoc_loc, tick_loc, setLoc_arr, tick_arr]
          simp [e19, e4, h33, e29, fa, hcb, hbt]
          split_ifs <;> simp
        · simp only [Function.update_apply, setLoc_loc, tick_loc, setLoc_arr, tick_arr]
          simp [e19, e4, h33, e29, fa, hcb, hbt]
          split_ifs <;> simp <;> first | positivity | exact_mod_cast one
      by_cases hg : adjP Φ c b ∧ adjP Φ b t
      · refine iteT' (by decide) (by decide) ?_ ?_
        · simp [Function.update_apply, e10, e19, e4, h33, e29, fa, hcb, hbt]
          simp only [adjP] at hg
          simp [hg]
        refine ⟨_, .lit 28 1 _ (by decide) (blB hW 1 (by norm_num) (by exact_mod_cast one)), ?_⟩
        refine ⟨_, .add 33 33 11 _ (by decide) (by decide) (by decide) ?_, ?_⟩
        · apply blB hW <;> simp [Function.update_apply, h33, e11] <;> first | positivity | exact_mod_cast hb1
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
        · simp [fr]
        · simp [fa]
        · simp [fd]
        · simp [fo]
        · intro i hi
          have hi' := hi
          simp only [L33, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi'
          simp [Function.update_apply, hi'.1, hi'.2.1, hi'.2.2.1, hi'.2.2.2.1, hi'.2.2.2.2.1,
            hi'.2.2.2.2.2.1, hi'.2.2.2.2.2.2.1, hi'.2.2.2.2.2.2.2]
          exact fl i hi
        · simp [Function.update_apply, h33, e11]
        · left
          refine ⟨Or.inr ⟨b, by omega, hb, hg⟩, by simp [Function.update_apply]⟩
        · simp
          omega
      · have NG : ¬ (b ∈ E ∧ adjP Φ c b ∧ adjP Φ b t) := fun h => hg h.2
        refine iteF' (by decide) (by decide) ?_ ?_
        · have : ¬ (adjP Φ c b) ∨ ¬ (adjP Φ b t) := by tauto
          unfold adjP at this
          rcases this with h | h <;>
            simp [Function.update_apply, e10, e19, e4, h33, e29, fa, hcb, hbt, h]
        refine ⟨_, .skip _, ?_⟩
        refine ⟨_, .add 33 33 11 _ (by decide) (by decide) (by decide) ?_, ?_⟩
        · apply blB hW <;> simp [Function.update_apply, h33, e11] <;> first | positivity | exact_mod_cast hb1
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
        · simp [fr]
        · simp [fa]
        · simp [fd]
        · simp [fo]
        · intro i hi
          have hi' := hi
          simp only [L33, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi'
          simp [Function.update_apply, hi'.1, hi'.2.1, hi'.2.2.1, hi'.2.2.2.1, hi'.2.2.2.2.1,
            hi'.2.2.2.2.2.1, hi'.2.2.2.2.2.2.1, hi'.2.2.2.2.2.2.2]
          exact fl i hi
        · simp [Function.update_apply, h33, e11]
        · have e28 : ∀ st' : St, st'.loc 28 = st.loc 28 → Bit (st'.loc 28)
              (p ∨ ∃ b' : Fin Φ.m, b'.val < b.val + 1 ∧ b' ∈ E ∧ adjP Φ c b' ∧ adjP Φ b' t) := by
            intro st' h
            rw [h]
            refine bit_congr hbit ?_
            rw [exists_lt_succ (fun b' => b' ∈ E ∧ adjP Φ c b' ∧ adjP Φ b' t)]
            constructor
            · intro h; rcases h with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
            · intro h; rcases h with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd h NG
          apply e28
          simp [Function.update_apply]
        · simp
          omega
    · have NG : ¬ (b ∈ E ∧ adjP Φ c b ∧ adjP Φ b t) := fun h => hb h.1
      refine iteF' (by decide) (by decide) ?_ ?_
      · simp [Function.update_apply, e10, e17, h33, fa, hbE, hb]
      refine ⟨_, .skip _, ?_⟩
      refine ⟨_, .add 33 33 11 _ (by decide) (by decide) (by decide) ?_, ?_⟩
      · apply blB hW <;> simp [Function.update_apply, h33, e11] <;> first | positivity | exact_mod_cast hb1
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · simp [fr]
      · simp [fa]
      · simp [fd]
      · simp [fo]
      · intro i hi
        have hi' := hi
        simp only [L33, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi'
        simp [Function.update_apply, hi'.1, hi'.2.1, hi'.2.2.1, hi'.2.2.2.1, hi'.2.2.2.2.1,
          hi'.2.2.2.2.2.1, hi'.2.2.2.2.2.2.1, hi'.2.2.2.2.2.2.2]
        exact fl i hi
      · simp [Function.update_apply, h33, e11]
      · have e28 : ∀ st' : St, st'.loc 28 = st.loc 28 → Bit (st'.loc 28)
            (p ∨ ∃ b' : Fin Φ.m, b'.val < b.val + 1 ∧ b' ∈ E ∧ adjP Φ c b' ∧ adjP Φ b' t) := by
          intro st' h
          rw [h]
          refine bit_congr hbit ?_
          rw [exists_lt_succ (fun b' => b' ∈ E ∧ adjP Φ c b' ∧ adjP Φ b' t)]
          constructor
          · intro h; rcases h with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · intro h; rcases h with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd h NG
        apply e28
        simp [Function.update_apply]
      · simp
        omega
  obtain ⟨s', hP, hX⟩ := loop_inv (Φ := Φ) (W := W) (procs := procsHL) (a := 33) (b := VM)
    (S := .seq body33 (inc 33)) (by decide) (by decide) Φ.m P hcond hbody 0 s1 (Nat.zero_le _) hP0
  refine ⟨_, hX, ?_⟩
  obtain ⟨⟨fr, fa, fd, fo, fl⟩, h33, hbit, hops⟩ := hP
  refine ⟨⟨fr, fa, fd, fo, fl⟩, ?_, ?_⟩
  · have e : (p ∨ ∃ b : Fin Φ.m, b.val < Φ.m ∧ b ∈ E ∧ adjP Φ c b ∧ adjP Φ b t) ↔
        (p ∨ ∃ b ∈ E, adjP Φ c b ∧ adjP Φ b t) := by
      constructor
      · rintro (h | ⟨b, _, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨b, h⟩
      · rintro (h | ⟨b, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨b, b.isLt, h⟩
    simp only [Bit, ← e]
    exact hbit
  · simp only
    omega
def L29 : List ℕ := [23, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]
def body29 : Stmt := seqs [
         .add 23 17 29, .aload 30 ATS 23,
         ifPos 30 (seqs [
            .mul 31 19 VM, .add 31 31 29, .aload 32 AADJ 31, ifPos 32 (.lit 27 1) .skip,
            forUp 33 VM body33]) .skip]
theorem loop29 {Φ : CSP} {W Lt : ℕ} (hW : capBits Φ Lt ≤ W) {lev : ℕ} (hlev : lev ≤ Lt)
    {E T : Finset (Fin Φ.m)} (c : Fin Φ.m) (p27 p28 : Prop) (s0 : St)
    (hL : Lay Φ s0) (hE : SetAt Φ s0 AFAM lev E) (hT : SetAt Φ s0 ATS lev T)
    (h17 : s0.loc 17 = lev * Φ.m)
    (h19 : s0.loc 19 = c.val) (h27 : Bit (s0.loc 27) p27) (h28 : Bit (s0.loc 28) p28) :
    ∃ s', Exec Φ W procsHL (forUp 29 VM body29) s0 s' ∧ Fr s0 s' L29 ∧
      Bit (s'.loc 27) (p27 ∨ ∃ t ∈ T, adjP Φ c t) ∧
      Bit (s'.loc 28) (p28 ∨ ∃ t ∈ T, ∃ b ∈ E, adjP Φ c b ∧ adjP Φ b t) ∧
      s'.ops ≤ s0.ops + 32 * (Φ.m + 1) ^ 2 := by
  have hm := hL.m
  have hz := hL.z
  have ho := hL.o
  simp only [VM, VZ, VO] at hm hz ho
  unfold forUp
  refine stp _ (.lit 29 0 _ (by decide) ?_) ?_
  · simp [bl]
  set s1 := (s0.setLoc 29 0).tick with hs1
  let P : ℕ → St → Prop := fun k st => Fr s0 st L29 ∧ st.loc 29 = k ∧
     Bit (st.loc 27) (p27 ∨ ∃ t : Fin Φ.m, t.val < k ∧ t ∈ T ∧ adjP Φ c t) ∧
     Bit (st.loc 28) (p28 ∨ ∃ t : Fin Φ.m, t.val < k ∧ t ∈ T ∧
        ∃ b ∈ E, adjP Φ c b ∧ adjP Φ b t) ∧
     st.ops ≤ s0.ops + 1 + (16 * Φ.m + 25) * k
  have hP0 : P 0 s1 := by
    refine ⟨⟨rfl, rfl, rfl, rfl, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [L29, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [hs1, hi.2.2.2.1]
    · simp [hs1]
    · have : s1.loc 27 = s0.loc 27 := by simp [hs1]
      rw [this]
      refine bit_congr h27 ?_
      constructor
      · exact Or.inl
      · rintro (h | ⟨b, hb, _⟩)
        · exact h
        · omega
    · have : s1.loc 28 = s0.loc 28 := by simp [hs1]
      rw [this]
      refine bit_congr h28 ?_
      constructor
      · exact Or.inl
      · rintro (h | ⟨b, hb, _⟩)
        · exact h
        · omega
    · simp [hs1]
  have hcond : ∀ k st, k ≤ Φ.m → P k st → (st.loc 29 < st.loc VM ↔ k < Φ.m) := by
    intro k st hk hst
    obtain ⟨⟨_, _, _, _, fl⟩, h29, _, _⟩ := hst
    rw [h29, fl VM (by simp [L29, VM]), VM, hm]
    omega
  have hbody : ∀ k, k < Φ.m → ∀ st, P k st →
      ∃ st', Exec Φ W procsHL (.seq body29 (inc 29)) st st' ∧ P (k + 1) st' := by
    intro k hk st hst
    obtain ⟨hfr, h29, hb27, hb28, hops⟩ := hst
    obtain ⟨fr, fa, fd, fo, fl⟩ := hfr
    have e17 : st.loc 17 = lev * Φ.m := by rw [fl 17 (by simp [L29]), h17]
    have e19 : st.loc 19 = c.val := by rw [fl 19 (by simp [L29]), h19]
    have e4 : st.loc 4 = Φ.m := by rw [fl 4 (by simp [L29]), hm]
    have e10 : st.loc 10 = 0 := by rw [fl 10 (by simp [L29]), hz]
    have e11 : st.loc 11 = 1 := by rw [fl 11 (by simp [L29]), ho]
    obtain ⟨t, rfl⟩ : ∃ t : Fin Φ.m, t.val = k := ⟨⟨k, hk⟩, rfl⟩
    have htT := hT t
    have hct := hL.adj c t
    simp only [ATS, AADJ] at htT hct
    have bcm : c.val * Φ.m + t.val ≤ idxB Φ Lt := idx_le (by omega) hk.le
    have bcm0 : c.val * Φ.m ≤ idxB Φ Lt := le_trans (Nat.le_add_right _ _) bcm
    have blm : lev * Φ.m + t.val ≤ idxB Φ Lt := idx_le (by omega) hk.le
    have hb1 : t.val + 1 ≤ idxB Φ Lt := by
      have := idx_le (Φ := Φ) (Lt := Lt) (a := 0) (b := t.val + 1) (by omega) hk; simpa using this
    have one : (1 : ℕ) ≤ idxB Φ Lt := le_trans (by omega) hb1
    simp only [body29, seqs_cons_cons, seqs_single, ifPos, inc, VM, VZ, VO, ATS, AADJ]
    refine stpA ?_
    refine stp _ (.add 23 17 29 _ (by decide) (by decide) (by decide) ?_) ?_
    · apply blB hW
      · rw [e17, h29]; positivity
      · rw [e17, h29]; exact_mod_cast blm
    refine stpA ?_
    refine stp _ (.aload 30 7 23 _ (by decide) (by decide) (by decide) (by decide) ?_) ?_
    · simp [e17, h29]; positivity
    refine stpB (P := fun s1 => ∃ s2, Exec Φ W procsHL (.add 29 29 11) s1 s2 ∧ P (t.val + 1) s2)
      ?_ (fun s1 h => h)
    by_cases ht : t ∈ T
    · refine iteT' (by decide) (by decide) ?_ ?_
      · simp [Function.update_apply, e10, e17, h29, fa, htT, ht]
      refine stp _ (.mul 31 19 4 _ (by decide) (by decide) (by decide) ?_) ?_
      · apply blB hW <;> simp [Function.update_apply, e19, e4] <;>
          first | positivity | exact_mod_cast bcm0
      refine stp _ (.add 31 31 29 _ (by decide) (by decide) (by decide) ?_) ?_
      · apply blB hW <;> simp [Function.update_apply, e19, e4, h29] <;>
          first | positivity | exact_mod_cast bcm
      refine stp _ (.aload 32 5 31 _ (by decide) (by decide) (by decide) (by decide) ?_) ?_
      · simp [Function.update_apply, e19, e4, h29]; positivity
      refine stpB (P := fun s1 => Fr st s1 [23, 27, 30, 31, 32] ∧ s1.loc 29 = t.val ∧
          Bit (s1.loc 27) (p27 ∨ ∃ t' : Fin Φ.m, t'.val < t.val + 1 ∧ t' ∈ T ∧ adjP Φ c t') ∧
          s1.ops ≤ st.ops + 7) ?_ ?_
      · have hfr : ∀ v1 v2 v3 v4 : ℤ, ∀ s9 : St, s9 = ((((st.setLoc 23 v1).tick.setLoc 30 v2).tick.setLoc 31 v3).tick.setLoc 31 v4).tick →
            ∀ v5 : ℤ, Fr st ((s9.setLoc 32 v5).tick) [23, 27, 30, 31, 32] ∧
              Fr st (((s9.setLoc 32 v5).tick.setLoc 27 1).tick) [23, 27, 30, 31, 32] := by
          intro v1 v2 v3 v4 s9 hs9 v5
          subst hs9
          constructor <;> refine ⟨by simp, by simp, by simp, by simp, ?_⟩ <;> intro i hi <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi <;>
            simp [Function.update_apply, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2]
        by_cases ha : adjP Φ c t
        · refine iteT' (by decide) (by decide) ?_ ?_
          · simp only [adjP] at ha
            simp [Function.update_apply, e10, e19, e4, h29, fa, hct, ha]
          refine ⟨_, .lit 27 1 _ (by decide) (blB hW 1 (by norm_num) (by exact_mod_cast one)), ?_⟩
          refine ⟨(hfr _ _ _ _ _ rfl _).2, ?_, ?_, ?_⟩
          · simp [Function.update_apply, h29]
          · left
            refine ⟨Or.inr ⟨t, by omega, ht, ha⟩, by simp [Function.update_apply]⟩
          · simp
        · refine iteF' (by decide) (by decide) ?_ ?_
          · simp only [adjP] at ha
            simp [Function.update_apply, e10, e19, e4, h29, fa, hct, ha]
          refine ⟨_, .skip _, ?_⟩
          refine ⟨(hfr _ _ _ _ _ rfl _).1, ?_, ?_, ?_⟩
          · simp [Function.update_apply, h29]
          · have e27 : ∀ s9 : St, s9.loc 27 = st.loc 27 → Bit (s9.loc 27)
                (p27 ∨ ∃ t' : Fin Φ.m, t'.val < t.val + 1 ∧ t' ∈ T ∧ adjP Φ c t') := by
              intro s9 h
              rw [h]
              refine bit_congr hb27 ?_
              rw [exists_lt_succ (fun t' => t' ∈ T ∧ adjP Φ c t')]
              constructor
              · intro h; rcases h with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
              · intro h; rcases h with h | h | h
                · exact Or.inl h
                · exact Or.inr h
                · exact absurd h.2 ha
            apply e27
            simp [Function.update_apply]
          · simp
      · rintro s1 ⟨fr1, h29', b27', ops1⟩
        have hfst : Fr s0 st L29 := ⟨fr, fa, fd, fo, fl⟩
        have L1 : Lay Φ s1 := lay_fr (lay_fr hL hfst (by simp [L29, VM, VN, VZ, VO]))
          fr1 (by simp [VM, VN, VZ, VO])
        have hE1 : SetAt Φ s1 AFAM lev E := setAt_of hE (fr1.2.1.trans fa)
        have f1 := fr1.2.2.2.2
        have h17' : s1.loc 17 = lev * Φ.m := by rw [f1 17 (by simp), e17]
        have h19' : s1.loc 19 = c.val := by rw [f1 19 (by simp), e19]
        have b28' : Bit (s1.loc 28) (p28 ∨ ∃ t' : Fin Φ.m, t'.val < t.val ∧ t' ∈ T ∧
            ∃ b ∈ E, adjP Φ c b ∧ adjP Φ b t') := by rw [f1 28 (by simp)]; exact hb28
        obtain ⟨s2, e2, fr2, b28, ops2⟩ := loop33 hW hlev c t _ s1 L1 hE1 h17' h19' h29' b28'
        refine ⟨_, e2, ?_⟩
        have f2 := fr2.2.2.2.2
        have g29 : s2.loc 29 = t.val := by rw [f2 29 (by simp [L33]), h29']
        have g11 : s2.loc 11 = 1 := by rw [f2 11 (by simp [L33]), f1 11 (by simp), e11]
        refine ⟨_, .add 29 29 11 _ (by decide) (by decide) (by decide) ?_, ?_⟩
        · apply blB hW <;> simp [g29, g11] <;> first | positivity | exact_mod_cast hb1
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · refine fr_trans (l := L29) (fr_trans (l := L29) (fr_trans (l := L29) hfst fr1
            (by simp) (by simp [L29])) fr2 (by simp) (by simp [L29, L33]))
            (fr_trans (l := [29]) (fr_tick s2) (fr_set _ _ _) (by simp) (by simp))
            (by simp) (by simp [L29])
        · simp [g29, g11]
        · have : s2.loc 27 = s1.loc 27 := f2 27 (by simp [L33])
          simpa [Function.update_apply, this] using b27'
        · have e28 : ∀ s9 : St, s9.loc 28 = s2.loc 28 → Bit (s9.loc 28) (p28 ∨ ∃ t' : Fin Φ.m,
              t'.val < t.val + 1 ∧ t' ∈ T ∧ ∃ b ∈ E, adjP Φ c b ∧ adjP Φ b t') := by
            intro s9 h
            rw [h]
            refine bit_congr b28 ?_
            rw [exists_lt_succ (fun t' => t' ∈ T ∧ ∃ b ∈ E, adjP Φ c b ∧ adjP Φ b t')]
            constructor
            · rintro ((h | h) | h)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr ⟨ht, h⟩)
            · rintro (h | h | h)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr h)
              · exact Or.inr h.2
          apply e28
          simp [Function.update_apply]
        · simp only [setLoc_ops, tick_ops]
          have : (16 * Φ.m + 25) * (t.val + 1) = (16 * Φ.m + 25) * t.val + 16 * Φ.m + 25 := by ring
          rw [this]
          generalize (16 * Φ.m + 25) * t.val = A at hops ⊢
          omega
    · refine iteF' (by decide) (by decide) ?_ ?_
      · simp [Function.update_apply, e10, e17, h29, fa, htT, ht]
      refine ⟨_, .skip _, ?_⟩
      refine ⟨_, .add 29 29 11 _ (by decide) (by decide) (by decide) ?_, ?_⟩
      · apply blB hW <;> simp [Function.update_apply, h29, e11] <;>
          first | positivity | exact_mod_cast hb1
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · simp [fr]
      · simp [fa]
      · simp [fd]
      · simp [fo]
      · intro i hi
        have hi' := hi
        simp only [L29, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi'
        simp [Function.update_apply, hi'.1, hi'.2.2.2.1, hi'.2.2.2.2.1]
        exact fl i hi
      · simp [Function.update_apply, h29, e11]
      · have e27 : ∀ s9 : St, s9.loc 27 = st.loc 27 → Bit (s9.loc 27)
            (p27 ∨ ∃ t' : Fin Φ.m, t'.val < t.val + 1 ∧ t' ∈ T ∧ adjP Φ c t') := by
          intro s9 h
          rw [h]
          refine bit_congr hb27 ?_
          rw [exists_lt_succ (fun t' => t' ∈ T ∧ adjP Φ c t')]
          constructor
          · intro h; rcases h with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · intro h; rcases h with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd h.1 ht
        apply e27
        simp [Function.update_apply]
      · have e28 : ∀ s9 : St, s9.loc 28 = st.loc 28 → Bit (s9.loc 28) (p28 ∨ ∃ t' : Fin Φ.m,
            t'.val < t.val + 1 ∧ t' ∈ T ∧ ∃ b ∈ E, adjP Φ c b ∧ adjP Φ b t') := by
          intro s9 h
          rw [h]
          refine bit_congr hb28 ?_
          rw [exists_lt_succ (fun t' => t' ∈ T ∧ ∃ b ∈ E, adjP Φ c b ∧ adjP Φ b t')]
          constructor
          · intro h; rcases h with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · intro h; rcases h with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd h.1 ht
        apply e28
        simp [Function.update_apply]
      · simp
        have : (16 * Φ.m + 25) * (t.val + 1) = (16 * Φ.m + 25) * t.val + 16 * Φ.m + 25 := by ring
        rw [this]
        generalize (16 * Φ.m + 25) * t.val = A at hops ⊢
        omega
  obtain ⟨s', hP, hX⟩ := loop_inv (Φ := Φ) (W := W) (procs := procsHL) (a := 29) (b := VM)
    (S := .seq body29 (inc 29)) (by decide) (by decide) Φ.m P hcond hbody 0 s1 (Nat.zero_le _) hP0
  refine ⟨_, hX, ?_⟩
  obtain ⟨⟨fr, fa, fd, fo, fl⟩, h29, hb27, hb28, hops⟩ := hP
  refine ⟨⟨fr, fa, fd, fo, fl⟩, ?_, ?_, ?_⟩
  · refine bit_congr hb27 ?_
    constructor
    · rintro (h | ⟨b, _, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨b, h⟩
    · rintro (h | ⟨b, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨b, b.isLt, h⟩
  · refine bit_congr hb28 ?_
    constructor
    · rintro (h | ⟨b, _, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨b, h⟩
    · rintro (h | ⟨b, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨b, b.isLt, h⟩
  · simp only
    have h1 : (16 * Φ.m + 25) * Φ.m + Φ.m + 2 ≤ 32 * (Φ.m + 1) ^ 2 := by nlinarith
    generalize (16 * Φ.m + 25) * Φ.m = A at h1 hops
    generalize 32 * (Φ.m + 1) ^ 2 = B at h1 ⊢
    omega
end CountingLLL.DetCount.HL
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP
theorem cand_iff' {Φ : CSP} {E T R : Finset (Fin Φ.m)} (hTE : T ⊆ E) (c : Fin Φ.m) :
    c ∈ candSet Φ E T R ↔ c ∈ E ∧ c ∉ R ∧ c ∉ T ∧ ¬ (∃ t ∈ T, adjP Φ c t) ∧
      ∃ t ∈ T, ∃ b ∈ E, adjP Φ c b ∧ adjP Φ b t := by
  rw [candSet_iff Φ hTE c]
  simp only [adjP, not_exists, not_and]
def LX : List ℕ := [20, 23, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]
theorem testX_spec {Φ : CSP} {W Lt : ℕ} (hW : capBits Φ Lt ≤ W) {lev : ℕ} (hlev : lev ≤ Lt)
    {E T R : Finset (Fin Φ.m)} (c : Fin Φ.m) (s : St)
    (hL : Lay Φ s) (hE : SetAt Φ s AFAM lev E) (hT : SetAt Φ s ATS lev T) (hTE : T ⊆ E)
    (h17 : s.loc 17 = lev * Φ.m) (h19 : s.loc 19 = c.val) (h20 : s.loc 20 = 0)
    (cE : c ∈ E) (cT : c ∉ T) (cR : c ∉ R) :
    ∃ s', Exec Φ W procsHL (seqs [.lit 27 0, .lit 28 0, forUp 29 VM body29,
        ifPos 27 .skip (ifPos 28 (.lit 20 1) .skip)]) s s' ∧ Fr s s' LX ∧
      Bit (s'.loc 20) (c ∈ candSet Φ E T R) ∧ s'.ops ≤ s.ops + 32 * (Φ.m + 1) ^ 2 + 6 := by
  have hz := hL.z
  have ho := hL.o
  simp only [VZ, VO] at hz ho
  have hc' := cand_iff' (R := R) hTE c
  simp only [seqs_cons_cons, seqs_single, ifPos, VZ]
  refine stp _ (.lit 27 0 _ (by decide) (by simp [bl])) ?_
  refine stp _ (.lit 28 0 _ (by decide) (by simp [bl])) ?_
  have hfr1 : Fr s ((((s.setLoc 27 0).tick).setLoc 28 0).tick) [27, 28] := by
    refine ⟨rfl, rfl, rfl, rfl, fun i hi => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [Function.update_apply, hi.1, hi.2]
  obtain ⟨s2, e2, fr2, b27, b28, ops2⟩ := loop29 (E := E) (T := T) hW hlev c False False _
    (lay_fr hL hfr1 (by simp [VM, VN, VZ, VO])) (setAt_of hE rfl) (setAt_of hT rfl)
    (by simp [Function.update_apply, h17]) (by simp [Function.update_apply, h19])
    (Or.inr ⟨not_false, by simp⟩) (Or.inr ⟨not_false, by simp⟩)
  refine stp _ e2 ?_
  have hfr2 : Fr s s2 LX := fr_trans hfr1 fr2 (by simp [LX]) (by simp [LX, L29])
  have f2 := hfr2.2.2.2.2
  have g10 : s2.loc 10 = 0 := by rw [f2 10 (by simp [LX]), hz]
  have g20 : s2.loc 20 = 0 := by rw [fr2.2.2.2.2 20 (by simp [L29])]; simp [Function.update_apply, h20]
  simp only [false_or] at b27 b28
  simp only [setLoc_ops, tick_ops] at ops2
  rcases b27 with ⟨h27, e27⟩ | ⟨h27, e27⟩
  · refine iteT' (by decide) (by decide) (by rw [g10, e27]; norm_num) ?_
    refine ⟨_, .skip _, hfr2, Or.inr ⟨fun h => (hc'.1 h).2.2.2.1 h27, g20⟩, ?_⟩
    simp; omega
  · refine iteF' (by decide) (by decide) (by rw [g10, e27]; norm_num) ?_
    rcases b28 with ⟨h28, e28⟩ | ⟨h28, e28⟩
    · refine iteT' (by decide) (by decide) (by rw [g10, e28]; norm_num) ?_
      refine ⟨_, .lit 20 1 _ (by decide) (blB hW 1 (by norm_num) ?_), ?_, ?_, ?_⟩
      · unfold idxB
        have : 1 ≤ (Φ.m + Φ.n + 4) ^ 4 := Nat.one_le_pow _ _ (by omega)
        push_cast; nlinarith
      · exact fr_tick_r (fr_tick_r (fr_trans (l := LX) hfr2 (fr_set s2 20 1) (by simp) (by simp [LX])))
      · exact Or.inl ⟨hc'.2 ⟨cE, cR, cT, h27, h28⟩, by simp⟩
      · simp; omega
    · refine iteF' (by decide) (by decide) (by rw [g10, e28]; norm_num) ?_
      refine ⟨_, .skip _, hfr2, Or.inr ⟨fun h => h28 (hc'.1 h).2.2.2.2, g20⟩, ?_⟩
      simp; omega
def LT : List ℕ := [20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]
theorem test_spec {Φ : CSP} {W Lt : ℕ} (hW : capBits Φ Lt ≤ W) {lev : ℕ} (hlev : lev ≤ Lt)
    {E T R : Finset (Fin Φ.m)} (c : Fin Φ.m) (s0 : St)
    (hL : Lay Φ s0) (hE : SetAt Φ s0 AFAM lev E) (hT : SetAt Φ s0 ATS lev T)
    (hR : SetAt Φ s0 ARS lev R) (hTE : T ⊆ E)
    (h17 : s0.loc 17 = lev * Φ.m) (h19 : s0.loc 19 = c.val) :
    ∃ s', Exec Φ W procsHL testHL s0 s' ∧ Fr s0 s' LT ∧
      Bit (s'.loc 20) (c ∈ candSet Φ E T R) ∧ s'.ops ≤ s0.ops + 48 * (Φ.m + 1) ^ 2 := by
  have hm := hL.m
  have hz := hL.z
  have ho := hL.o
  simp only [VM, VZ, VO] at hm hz ho
  have hcE := hE c
  have hcT := hT c
  have hcR := hR c
  simp only [AFAM, ATS, ARS] at hcE hcT hcR
  have blc : lev * Φ.m + c.val ≤ idxB Φ Lt := idx_le (by omega) c.isLt.le
  have one : (1 : ℕ) ≤ idxB Φ Lt := by
    unfold idxB
    have : 1 ≤ (Φ.m + Φ.n + 4) ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hsq : 1 ≤ (Φ.m + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  simp only [testHL, seqs_cons_cons, seqs_single, ifPos, ifZero, VZ, VO, AFAM, ATS, ARS]
  refine stp _ (.add 23 17 19 _ (by decide) (by decide) (by decide) ?_) ?_
  · apply blB hW <;> simp [h17, h19] <;> first | positivity | exact_mod_cast blc
  refine stp _ (.aload 24 6 23 _ (by decide) (by decide) (by decide) (by decide) ?_) ?_
  · simp [h17, h19]; positivity
  refine stp _ (.aload 25 7 23 _ (by decide) (by decide) (by decide) (by decide) ?_) ?_
  · simp [h17, h19]; positivity
  refine stp _ (.aload 26 8 23 _ (by decide) (by decide) (by decide) (by decide) ?_) ?_
  · simp [h17, h19]; positivity
  refine stp _ (.lit 20 0 _ (by decide) (by simp [bl])) ?_
  have hpre : ∀ v1 v2 v3 v4 : ℤ, Fr s0 (((((((s0.setLoc 23 v1).tick.setLoc 24 v2).tick.setLoc 25 v3).tick.setLoc 26 v4).tick).setLoc 20 0).tick) LT := by
    intro v1 v2 v3 v4
    refine ⟨by simp, by simp, by simp, by simp, fun i hi => ?_⟩
    simp only [LT, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [Function.update_apply, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1]
  have hc' := cand_iff' (R := R) hTE c
  by_cases cE : c ∈ E
  · refine iteT' (by decide) (by decide) ?_ ?_
    · simp [Function.update_apply, hz, h17, h19, hcE, cE]
    by_cases cT : c ∈ T
    · refine iteF' (by decide) (by decide) ?_ ?_
      · simp [Function.update_apply, ho, h17, h19, hcT, cT]
      refine ⟨_, .skip _, ?_⟩
      refine ⟨hpre _ _ _ _, Or.inr ⟨fun h => (hc'.1 h).2.2.1 cT, by simp⟩, by simp; omega⟩
    by_cases cR : c ∈ R
    · refine iteT' (by decide) (by decide) ?_ ?_
      · simp [Function.update_apply, ho, h17, h19, hcT, cT]
      refine iteF' (by decide) (by decide) ?_ ?_
      · simp [Function.update_apply, ho, h17, h19, hcR, cR]
      refine ⟨_, .skip _, ?_⟩
      refine ⟨hpre _ _ _ _, Or.inr ⟨fun h => (hc'.1 h).2.1 cR, by simp⟩, by simp; omega⟩
    refine iteT' (by decide) (by decide) ?_ ?_
    · simp [Function.update_apply, ho, h17, h19, hcT, cT]
    refine iteT' (by decide) (by decide) ?_ ?_
    · simp [Function.update_apply, ho, h17, h19, hcR, cR]
    obtain ⟨s', e, fr', bit', ops'⟩ := testX_spec (R := R) hW hlev c _
      (lay_fr hL (hpre _ _ _ _) (by simp [LT, VM, VN, VZ, VO])) (setAt_of hE rfl)
      (setAt_of hT rfl) hTE (by simp [Function.update_apply, h17])
      (by simp [Function.update_apply, h19]) (by simp [Function.update_apply]) cE cT cR
    refine ⟨s', e, fr_trans (hpre _ _ _ _) fr' (by simp) (by simp [LT, LX]), bit', ?_⟩
    simp at ops' ⊢
    omega
  · refine iteF' (by decide) (by decide) ?_ ?_
    · simp [Function.update_apply, hz, h17, h19, hcE, cE]
    refine ⟨_, .skip _, ?_⟩
    refine ⟨hpre _ _ _ _, Or.inr ⟨fun h => cE (hc'.1 h).1, by simp⟩, by simp; omega⟩
def LS : List ℕ := [18, 19, 21, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]
theorem search_spec {Φ : CSP} {W Lt : ℕ} (hW : capBits Φ Lt ≤ W) {lev : ℕ} (hlev : lev ≤ Lt)
    {E T R : Finset (Fin Φ.m)} (s0 : St)
    (hL : Lay Φ s0) (hE : SetAt Φ s0 AFAM lev E) (hT : SetAt Φ s0 ATS lev T)
    (hR : SetAt Φ s0 ARS lev R) (hTE : T ⊆ E) (h17 : s0.loc 17 = lev * Φ.m) :
    ∃ s', Exec Φ W procsHL searchHL s0 s' ∧ Fr s0 s' LS ∧
      (∀ h : (candSet Φ E T R).Nonempty, s'.loc 18 = 1 ∧
        s'.loc 21 = (((candSet Φ E T R).min' h).val : ℤ)) ∧
      (candSet Φ E T R = ∅ → s'.loc 18 = 0) ∧
      s'.ops ≤ s0.ops + 64 * (Φ.m + 1) ^ 3 := by
  have hm := hL.m
  have hz := hL.z
  have ho := hL.o
  simp only [VM, VZ, VO] at hm hz ho
  set C := candSet Φ E T R with hC
  let N : ℕ := if h : C.Nonempty then (C.min' h).val + 1 else Φ.m
  have hNm : N ≤ Φ.m := by
    simp only [N]; split_ifs with h
    · exact (C.min' h).isLt
    · exact le_rfl
  have bm : Φ.m ≤ idxB Φ Lt := by
    have := idx_le (Φ := Φ) (Lt := Lt) (a := 0) (b := Φ.m) (by omega) le_rfl; simpa using this
  simp only [searchHL, seqs_cons_cons, seqs_single, ifPos, inc, mov, VM, VZ, VO]
  refine stp _ (.lit 18 0 _ (by decide) (by simp [bl])) ?_
  refine stp _ (.lit 19 0 _ (by decide) (by simp [bl])) ?_
  set s1 := (((s0.setLoc 18 0).tick).setLoc 19 0).tick with hs1
  let P : ℕ → St → Prop := fun k st => Fr s0 st LS ∧
    st.ops ≤ s0.ops + 2 + (48 * (Φ.m + 1) ^ 2 + 4) * k ∧
    (k < N → st.loc 19 = k ∧ st.loc 18 = 0) ∧
    (k = N → st.loc 19 = Φ.m ∧ (∀ h : C.Nonempty, st.loc 18 = 1 ∧
        st.loc 21 = ((C.min' h).val : ℤ)) ∧ (C = ∅ → st.loc 18 = 0))
  have hP0 : P 0 s1 := by
    refine ⟨⟨rfl, rfl, rfl, rfl, ?_⟩, by simp [hs1], ?_, ?_⟩
    · intro i hi
      simp only [LS, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [hs1, Function.update_apply, hi.1, hi.2.1]
    · intro _; simp [hs1]
    · intro h0
      have hne : ¬ C.Nonempty := by
        intro h; simp only [N, h, dite_true] at h0; omega
      have : Φ.m = 0 := by simp only [N, hne, dite_false] at h0; omega
      refine ⟨by simp [hs1, this], fun h => absurd h hne, fun _ => by simp [hs1]⟩
  have hcond : ∀ k st, k ≤ N → P k st → (st.loc 19 < st.loc 4 ↔ k < N) := by
    intro k st hk hst
    obtain ⟨⟨_, _, _, _, fl⟩, _, h1, h2⟩ := hst
    have e4 : st.loc 4 = Φ.m := by rw [fl 4 (by simp [LS]), hm]
    rcases Nat.lt_or_ge k N with h | h
    · rw [(h1 h).1, e4]; constructor <;> intro _ <;> omega
    · have hkN : k = N := by omega
      rw [(h2 hkN).1, e4]; constructor <;> intro h' <;> omega
  have hbody : ∀ k, k < N → ∀ st, P k st → ∃ st', Exec Φ W procsHL
      (.seq testHL (.ite 10 20 (.seq (.lit 18 1) (.seq (.add 21 19 10) (.add 19 4 10)))
        (.add 19 19 11))) st st' ∧ P (k + 1) st' := by
    intro k hk st hst
    obtain ⟨hfr, hops, h1, _⟩ := hst
    obtain ⟨e19, e18⟩ := h1 hk
    have fl := hfr.2.2.2.2
    have hkm : k < Φ.m := lt_of_lt_of_le hk hNm
    obtain ⟨c, rfl⟩ : ∃ c : Fin Φ.m, c.val = k := ⟨⟨k, hkm⟩, rfl⟩
    have Lst : Lay Φ st := lay_fr hL hfr (by simp [LS, VM, VN, VZ, VO])
    obtain ⟨s2, e2, fr2, bit2, ops2⟩ := test_spec (R := R) hW hlev c st Lst
      (setAt_of hE hfr.2.1) (setAt_of hT hfr.2.1) (setAt_of hR hfr.2.1) hTE
      (by rw [fl 17 (by simp [LS]), h17]) e19
    refine stp _ e2 ?_
    have hf2 : Fr s0 s2 LS := fr_trans hfr fr2 (by simp) (by simp [LS, LT])
    have f2 := hf2.2.2.2.2
    have g4 : s2.loc 4 = Φ.m := by rw [f2 4 (by simp [LS]), hm]
    have g10 : s2.loc 10 = 0 := by rw [f2 10 (by simp [LS]), hz]
    have g11 : s2.loc 11 = 1 := by rw [f2 11 (by simp [LS]), ho]
    have g19 : s2.loc 19 = c.val := by rw [fr2.2.2.2.2 19 (by simp [LT]), e19]
    have g18 : s2.loc 18 = 0 := by rw [fr2.2.2.2.2 18 (by simp [LT]), e18]
    rcases bit2 with ⟨hc, e20⟩ | ⟨hc, e20⟩
    · 
      have hne : C.Nonempty := ⟨c, hc⟩
      have hmin : C.min' hne = c := by
        have h1 : C.min' hne ≤ c := C.min'_le c hc
        have h2 : c.val < N := hk
        simp only [N, hne, dite_true] at h2
        apply le_antisymm h1
        rw [Fin.le_iff_val_le_val]; omega
      have hN : N = c.val + 1 := by simp only [N, hne, dite_true, hmin]
      refine iteT' (by decide) (by decide) (by rw [g10, e20]; norm_num) ?_
      refine stp _ (.lit 18 1 _ (by decide) (blB hW 1 (by norm_num) ?_)) ?_
      · have := idx_le (Φ := Φ) (Lt := Lt) (a := 0) (b := c.val + 1) (by omega) hkm
        simp at this; push_cast; omega
      refine stp _ (.add 21 19 10 _ (by decide) (by decide) (by decide) ?_) ?_
      · apply blB hW <;> simp [Function.update_apply, g19, g10]
        exact_mod_cast hkm.le.trans bm
      refine ⟨_, .add 19 4 10 _ (by decide) (by decide) (by decide) ?_, ?_⟩
      · apply blB hW <;> simp [Function.update_apply, g4, g10]
        exact_mod_cast bm
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine fr_tick_r (fr_trans (l := LS) (l2 := [18, 21, 19]) hf2 ?_ (by simp) (by simp [LS]))
        refine ⟨rfl, rfl, rfl, rfl, fun i hi => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
        simp [Function.update_apply, hi.1, hi.2.1, hi.2.2]
      · simp
        have : (48 * (Φ.m + 1) ^ 2 + 4) * (c.val + 1) =
            (48 * (Φ.m + 1) ^ 2 + 4) * c.val + 48 * (Φ.m + 1) ^ 2 + 4 := by ring
        rw [this]
        generalize (48 * (Φ.m + 1) ^ 2 + 4) * c.val = A at hops ⊢
        omega
      · intro h; omega
      · intro _
        refine ⟨by simp [Function.update_apply, g4, g10], fun h => ?_, fun h => ?_⟩
        · refine ⟨by simp [Function.update_apply], ?_⟩
          have : C.min' h = c := by rw [← hmin]
          simp [Function.update_apply, g19, g10, this]
        · rw [h] at hne; exact absurd hne Finset.not_nonempty_empty
    · refine iteF' (by decide) (by decide) (by rw [g10, e20]; norm_num) ?_
      refine ⟨_, .add 19 19 11 _ (by decide) (by decide) (by decide) ?_, ?_⟩
      · apply blB hW <;> simp [Function.update_apply, g19, g11]
        · positivity
        · exact_mod_cast (Nat.succ_le_of_lt hkm).trans bm
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine fr_tick_r (fr_trans (l := LS) hf2 (fr_set _ _ _) (by simp) (by simp [LS]))
      · simp
        have : (48 * (Φ.m + 1) ^ 2 + 4) * (c.val + 1) =
            (48 * (Φ.m + 1) ^ 2 + 4) * c.val + 48 * (Φ.m + 1) ^ 2 + 4 := by ring
        rw [this]
        generalize (48 * (Φ.m + 1) ^ 2 + 4) * c.val = A at hops ⊢
        omega
      · intro _
        refine ⟨by simp [Function.update_apply, g19, g11], by simp [Function.update_apply, g18]⟩
      · intro hN
        have hne : ¬ C.Nonempty := by
          intro h
          have h2 := hN
          simp only [N, h, dite_true] at h2
          have : C.min' h = c := Fin.ext (by omega)
          exact hc (this ▸ C.min'_mem h)
        have hNm' : N = Φ.m := by simp only [N, hne, dite_false]
        refine ⟨by simp [Function.update_apply, g19, g11]; omega, fun h => absurd h hne,
          fun _ => by simp [Function.update_apply, g18]⟩
  obtain ⟨s', hP, hX⟩ := loop_inv (Φ := Φ) (W := W) (procs := procsHL) (a := 19) (b := 4)
    (S := .seq testHL (.ite 10 20 (.seq (.lit 18 1) (.seq (.add 21 19 10) (.add 19 4 10)))
        (.add 19 19 11))) (by decide) (by decide) N P hcond hbody 0 s1 (Nat.zero_le _) hP0
  refine ⟨_, hX, ?_⟩
  obtain ⟨hfr, hops, _, h2⟩ := hP
  obtain ⟨_, hf, he⟩ := h2 rfl
  refine ⟨hfr, hf, he, ?_⟩
  simp only
  have h1 : (48 * (Φ.m + 1) ^ 2 + 4) * N + N + 3 ≤ 64 * (Φ.m + 1) ^ 3 := by
    have : (48 * (Φ.m + 1) ^ 2 + 4) * N ≤ (48 * (Φ.m + 1) ^ 2 + 4) * Φ.m :=
      Nat.mul_le_mul_left _ hNm
    nlinarith
  generalize (48 * (Φ.m + 1) ^ 2 + 4) * N = A at h1 hops
  generalize 64 * (Φ.m + 1) ^ 3 = B at h1 ⊢
  omega
def NX (Φ : CSP) : ℕ := 128 * (Φ.m + Φ.n + 2) ^ 4
def Nn (Φ : CSP) : ℕ := 64 * (Φ.m + 1) ^ 3 + 16
def SPost (Φ : CSP) (Lb lev : ℕ) (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m)
    (Bs : Finset (Finset (Fin Φ.m))) (h cst k : ℕ) (s s' : St) : Prop :=
  0 < s'.loc R1 ∧
  ((s'.loc R0 : ℝ) / (s'.loc R1 : ℝ) = (s.loc R0 : ℝ) / (s.loc R1 : ℝ) +
    ∑ T' ∈ Bs, leafTerm Φ Lb E c₀ T') ∧
  |s'.loc R0| ≤ 2 ^ (h + ∑ T' ∈ Bs, leafCost Φ Lb E c₀ T') ∧
  s'.loc R1 ≤ 2 ^ (h + ∑ T' ∈ Bs, leafCost Φ Lb E c₀ T') ∧
  Lay Φ s' ∧
  (∀ i < (lev + 1) * Φ.m,
    s'.arr AFAM i = s.arr AFAM i ∧ s'.arr ATS i = s.arr ATS i ∧ s'.arr ARS i = s.arr ARS i) ∧
  s'.ops + Bs.card * NX Φ ≤ s.ops + cst + ∑ T' ∈ Bs, leafCost Φ Lb E c₀ T' + k * Bs.card * Nn Φ ∧
  s'.oracle ≤ s.oracle + ∑ T' ∈ Bs, leafCost Φ Lb E c₀ T'
theorem spost_comp {Φ : CSP} {Lb lev : ℕ} {E : Finset (Fin Φ.m)} {c₀ : Fin Φ.m}
    {B1 B2 : Finset (Finset (Fin Φ.m))} {h c1 c2 k : ℕ} {s s1 s2 : St}
    (h1 : SPost Φ Lb lev E c₀ B1 h c1 k s s1)
    (h2 : SPost Φ Lb lev E c₀ B2 (h + ∑ T' ∈ B1, leafCost Φ Lb E c₀ T') c2 k s1 s2)
    (hd : Disjoint B1 B2) : SPost Φ Lb lev E c₀ (B1 ∪ B2) h (c1 + c2) k s s2 := by
  obtain ⟨p1, r1, a1, b1, l1, ar1, o1, q1⟩ := h1
  obtain ⟨p2, r2, a2, b2, l2, ar2, o2, q2⟩ := h2
  unfold SPost
  rw [Finset.sum_union hd, Finset.sum_union hd, Finset.card_union_of_disjoint hd]
  refine ⟨p2, ?_, ?_, ?_, l2, ?_, ?_, ?_⟩
  · rw [r2, r1]; ring
  · rw [← Nat.add_assoc]; exact a2
  · rw [← Nat.add_assoc]; exact b2
  · intro i hi
    obtain ⟨x1, y1, z1⟩ := ar1 i hi
    obtain ⟨x2, y2, z2⟩ := ar2 i hi
    exact ⟨x2.trans x1, y2.trans y1, z2.trans z1⟩
  · have e1 : (B1.card + B2.card) * NX Φ = B1.card * NX Φ + B2.card * NX Φ := by ring
    have e2 : k * (B1.card + B2.card) * Nn Φ = k * B1.card * Nn Φ + k * B2.card * Nn Φ := by ring
    rw [e1, e2]
    generalize B1.card * NX Φ = x1 at o1 ⊢
    generalize B2.card * NX Φ = x2 at o2 ⊢
    generalize k * B1.card * Nn Φ = y1 at o1 ⊢
    generalize k * B2.card * Nn Φ = y2 at o2 ⊢
    omega
  · omega
theorem spost_mono {Φ : CSP} {Lb lev : ℕ} {E : Finset (Fin Φ.m)} {c₀ : Fin Φ.m}
    {B : Finset (Finset (Fin Φ.m))} {h c c' k : ℕ} {s s' s'' : St}
    (h1 : SPost Φ Lb lev E c₀ B h c k s s')
    (hloc : s''.loc R0 = s'.loc R0 ∧ s''.loc R1 = s'.loc R1) (ha : s''.arr = s'.arr)
    (hlay : Lay Φ s'') (ho : s''.ops ≤ s'.ops + (c' - c)) (hc : c ≤ c')
    (hq : s''.oracle = s'.oracle) : SPost Φ Lb lev E c₀ B h c' k s s'' := by
  obtain ⟨p1, r1, a1, b1, _, ar1, o1, q1⟩ := h1
  refine ⟨hloc.2 ▸ p1, by rw [hloc.1, hloc.2]; exact r1, hloc.1 ▸ a1, hloc.2 ▸ b1, hlay,
    fun i hi => by rw [ha]; exact ar1 i hi, by omega, by omega⟩
theorem lay_of' {Φ : CSP} {s s' : St} (h : Lay Φ s)
    (ha : ∀ j, j = AQ ∨ j = ASOFF ∨ j = ASLEN ∨ j = ASV ∨ j = AADJ → s'.arr j = s.arr j)
    (hl : ∀ i, i = VM ∨ i = VN ∨ i = VZ ∨ i = VO → s'.loc i = s.loc i) : Lay Φ s' := by
  obtain ⟨⟨hm, hn, hz, ho, hq, hsl, hso, hsol, hsv⟩, hadj⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hl VM (by simp), hm]
  · rw [hl VN (by simp), hn]
  · rw [hl VZ (by simp), hz]
  · rw [hl VO (by simp), ho]
  · intro v; rw [ha AQ (by simp)]; exact hq v
  · intro c; rw [ha ASLEN (by simp)]; exact hsl c
  · intro c; rw [ha ASOFF (by simp)]; exact hso c
  · intro c; rw [ha ASOFF (by simp)]; exact hsol c
  · intro c j hj; rw [ha ASOFF (by simp), ha ASV (by simp)]; exact hsv c j hj
  · intro c c'; rw [ha AADJ (by simp)]; exact hadj c c'
theorem lay_store {Φ : CSP} {s : St} (h : Lay Φ s) (j i : ℕ) (z : ℤ) (hj : j = ATS ∨ j = ARS) :
    Lay Φ (s.setArr j i z) := by
  refine lay_of' h (fun j' hj' => ?_) (fun _ _ => rfl)
  simp only [setArr_arr, Function.update_apply]
  rw [if_neg]
  rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl | rfl <;> decide
theorem lay_setLoc {Φ : CSP} {s : St} (h : Lay Φ s) (d : ℕ) (z : ℤ)
    (hd : d ≠ VM ∧ d ≠ VN ∧ d ≠ VZ ∧ d ≠ VO) : Lay Φ (s.setLoc d z) := by
  refine lay_of' h (fun _ _ => rfl) (fun i hi => ?_)
  simp only [setLoc_loc, Function.update_apply]
  rw [if_neg]
  rintro rfl
  rcases hi with rfl | rfl | rfl | rfl
  · exact hd.1 rfl
  · exact hd.2.1 rfl
  · exact hd.2.2.1 rfl
  · exact hd.2.2.2 rfl
theorem lay_tick {Φ : CSP} {s : St} (h : Lay Φ s) : Lay Φ s.tick :=
  lay_of' h (fun _ _ => rfl) (fun _ _ => rfl)
def ECl (Φ : CSP) (W Lt Lb d : ℕ) : Prop :=
  ∀ (E T R : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (lev h : ℕ) (s : St),
    Φ.m - T.card - R.card = d → EnumPre Φ W Lt Lb E T R c₀ lev h s →
    ∃ s', Exec Φ W procsHL (.call PENUM) s s' ∧
      SPost Φ Lb lev E c₀ (Below Φ E c₀ Lb T R) h 0 (d + 1) s s' ∧
      (∀ i, NR ≤ i → s'.loc i = s.loc i) ∧ s'.depth = s.depth
structure NS (Φ : CSP) (W Lt Lb : ℕ) (E T R : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (lev h : ℕ)
    (s : St) : Prop where
  lay : Lay Φ s
  fam : SetAt Φ s AFAM lev E
  ts : SetAt Φ s ATS lev T
  rs : SetAt Φ s ARS lev R
  reach : Reach Φ E c₀ Lb T R
  c0E : c₀ ∈ E
  Lb1 : 1 ≤ Lb
  vlev : s.loc VLEV = lev
  vc0 : s.loc VC0 = c₀.val
  vl : s.loc VL = Lb
  vt : s.loc VT = T.card
  r1 : 0 < s.loc R1
  r0b : |s.loc R0| ≤ 2 ^ h
  r1b : s.loc R1 ≤ 2 ^ h
  levLb : lev + Lb ≤ Lt
  cap : capBits Φ Lt ≤ W
  l17 : s.loc 17 = lev * Φ.m
theorem setAt_set {Φ : CSP} {s : St} {j lev : ℕ} {S : Finset (Fin Φ.m)} (h : SetAt Φ s j lev S)
    (c : Fin Φ.m) (hc : c ∉ S) : SetAt Φ (s.setArr j (lev * Φ.m + c.val) 1) j lev (insert c S) := by
  intro x
  simp only [setArr_arr, Function.update_self]
  by_cases hx : x = c
  · subst hx; simp
  · have : lev * Φ.m + x.val ≠ lev * Φ.m + c.val := by
      intro e; exact hx (Fin.ext (by omega))
    rw [Function.update_of_ne this, h x]
    simp [Finset.mem_insert, hx]
theorem setAt_other {Φ : CSP} {s : St} {j j' lev i : ℕ} {z : ℤ} {S : Finset (Fin Φ.m)}
    (h : SetAt Φ s j lev S) (hj : j' ≠ j) : SetAt Φ (s.setArr j' i z) j lev S := by
  intro x
  simp only [setArr_arr, Function.update_of_ne hj.symm]
  exact h x
theorem setAt_low {Φ : CSP} {s s' : St} {j lev : ℕ} {S : Finset (Fin Φ.m)}
    (h : SetAt Φ s j lev S) (he : ∀ i < (lev + 1) * Φ.m, s'.arr j i = s.arr j i) :
    SetAt Φ s' j lev S := by
  intro x
  rw [he _ (by have := x.isLt; nlinarith)]
  exact h x
theorem idx_lt {Φ : CSP} {lev : ℕ} (c : Fin Φ.m) : lev * Φ.m + c.val < (lev + 1) * Φ.m := by
  have := c.isLt; nlinarith
theorem procs_enum : procsHL[PENUM]? = some enumHL := rfl
end CountingLLL.DetCount.HL
end


