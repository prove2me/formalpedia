-- Prove2me | Definitions.hex_fe.hex_df.Def_CountingLLL_DetCount_CL_LeafB
-- name    : CountingLLL_DetCount_CL_LeafB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:20:41.582103+00:00
-- url     : https://prove2.me/theorems/fedf44c1-5809-5d41-8647-feeb38343992
-- title:
--   Counting LLL II, Theorem 1.2 program verification: LeafB
-- statement:
--   Library unit `LeafB` of the machine-checked proof of Theorem 1.2 (deterministic approximate counting) of *A Counting and Sampling Lovász Local Lemma II*: a structured program language compiled to the bit-cost oracle RAM, the counting program (truncated 2-tree expansion estimator of Section 4, computed by a depth-first search over the decisions of Algorithm 1), its specifications, and fully proved correctness and cost lemmas. The unit consists of definitions and proved supporting lemmas only; it states no open problems.
-- source:
--   A Counting and Sampling Lovász Local Lemma II, Section 4 (Algorithm 1, Lemmas 4.1-4.3, Proof of Theorem 1.2)

import Definitions.hex_4f.hex_12.Def_CountingLLL_DetCount_CL_Core
import Theorems.hex_1f.hex_d7.Thm_CountingLLL_DetCount_lemma_4_3
import Definitions.hex_c6.hex_e5.Def_CountingLLL_DetCount_CL_Lists
import Definitions.hex_6d.hex_dd.Def_CountingLLL_DetCount_CL_Count
import Theorems.hex_5c.hex_54.Thm_CountingLLL_DetCount_conditional_probability_free1
import Theorems.hex_49.hex_71.Thm_CountingLLL_DetCount_condition11_partition_positive
section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP
section gen
variable {Φ : CSP} {W : ℕ} {procs : List Stmt}
theorem lb_bl_le_of_abs {z : ℤ} (h : |z| < 2 ^ W) : bl z ≤ W := by
  unfold bl
  apply Nat.size_le.mpr
  have : ((z.natAbs : ℕ) : ℤ) < ((2 ^ W : ℕ) : ℤ) := by
    push_cast; exact h
  exact_mod_cast this
theorem lb_bl_le_of_nat {k N : ℕ} (hk : k ≤ N) (h : (N : ℤ) < 2 ^ W) : bl (k : ℤ) ≤ W := by
  apply lb_bl_le_of_abs
  rw [abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt (by exact_mod_cast hk) h
theorem lb_forUp_rule (i n : ℕ) (hi : i < NL) (hn : n < NL) (hin : i ≠ n) (body : Stmt) (N : ℕ)
    (P : ℕ → St → Prop) (s : St) (hsN : s.loc n = N) (hW : (N : ℤ) < 2 ^ W)
    (h0 : P 0 ((s.setLoc i 0).tick))
    (hbody : ∀ k < N, ∀ s1, P k s1 → s1.loc i = k → s1.loc n = N →
      ∃ s2, Exec Φ W procs body s1 s2 ∧ s2.loc i = k ∧ s2.loc n = N ∧ s2.loc VO = 1 ∧
        P (k + 1) ((s2.setLoc i ((k : ℤ) + 1)).tick)) :
    ∃ s', P N s' ∧ s'.loc i = N ∧
      Exec Φ W procs (forUp i n body) s { s' with ops := s'.ops + (N + 1) } := by
  have hVO : VO < NL := by decide
  obtain ⟨s', ⟨hP, hi', -⟩, hL⟩ := loop_inv (Φ := Φ) (W := W) (procs := procs)
    (S := .seq body (inc i)) hi hn N (fun k s => P k s ∧ s.loc i = k ∧ s.loc n = N)
    (by
      rintro k s - ⟨-, h1, h2⟩
      rw [h1, h2]; exact_mod_cast Iff.rfl)
    (by
      rintro k hk s1 ⟨hP, h1, h2⟩
      obtain ⟨s2, hE, e1, e2, e3, hP2⟩ := hbody k hk s1 hP h1 h2
      have hadd := Exec.add (Φ := Φ) (W := W) (procs := procs) i i VO s2 hi hi hVO
        (by rw [e1, e3]; exact_mod_cast lb_bl_le_of_nat (W := W) (k := k + 1) (N := N) hk hW)
      rw [e1, e3] at hadd
      refine ⟨_, Exec.seq _ _ _ _ _ hE hadd, hP2, ?_, ?_⟩
      · simp
      · simp [hin.symm, e2])
    0 ((s.setLoc i 0).tick) (Nat.zero_le _)
    ⟨h0, by simp, by simp [hin.symm, hsN]⟩
  refine ⟨s', hP, hi', ?_⟩
  have hlit := Exec.lit (Φ := Φ) (W := W) (procs := procs) i 0 s hi (by simp [bl])
  exact Exec.seq _ _ _ _ _ hlit (by simpa using hL)
structure lb_LStep (s s' : St) (d : ℕ) (v : ℤ) : Prop where
  loc : s'.loc = Function.update s.loc d v
  arr : s'.arr = s.arr
  raw : s'.raw = s.raw
  depth : s'.depth = s.depth
  oracle : s'.oracle = s.oracle
  ops : s'.ops = s.ops + 1
structure lb_AStep (s s' : St) (j i : ℕ) (v : ℤ) : Prop where
  loc : s'.loc = s.loc
  arr : s'.arr = Function.update s.arr j (Function.update (s.arr j) i v)
  raw : s'.raw = s.raw
  depth : s'.depth = s.depth
  oracle : s'.oracle = s.oracle
  ops : s'.ops = s.ops + 1
theorem lb_st_lit (d : ℕ) (z : ℤ) (s : St) (hd : d < NL) (hz : bl z ≤ W) :
    ∃ s', Exec Φ W procs (.lit d z) s s' ∧ lb_LStep s s' d z :=
  ⟨_, Exec.lit d z s hd hz, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
theorem lb_st_add (d a b : ℕ) (s : St) (hd : d < NL) (ha : a < NL) (hb : b < NL)
    (hz : bl (s.loc a + s.loc b) ≤ W) :
    ∃ s', Exec Φ W procs (.add d a b) s s' ∧ lb_LStep s s' d (s.loc a + s.loc b) :=
  ⟨_, Exec.add d a b s hd ha hb hz, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
theorem lb_st_sub (d a b : ℕ) (s : St) (hd : d < NL) (ha : a < NL) (hb : b < NL)
    (hz : bl (s.loc a - s.loc b) ≤ W) :
    ∃ s', Exec Φ W procs (.sub d a b) s s' ∧ lb_LStep s s' d (s.loc a - s.loc b) :=
  ⟨_, Exec.sub d a b s hd ha hb hz, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
theorem lb_st_mul (d a b : ℕ) (s : St) (hd : d < NL) (ha : a < NL) (hb : b < NL)
    (hz : bl (s.loc a * s.loc b) ≤ W) :
    ∃ s', Exec Φ W procs (.mul d a b) s s' ∧ lb_LStep s s' d (s.loc a * s.loc b) :=
  ⟨_, Exec.mul d a b s hd ha hb hz, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
theorem lb_st_aload (d j a : ℕ) (s : St) (hd : d < NL) (hj1 : 1 ≤ j) (hj : j < NA) (ha : a < NL)
    (h0 : 0 ≤ s.loc a) :
    ∃ s', Exec Φ W procs (.aload d j a) s s' ∧ lb_LStep s s' d (s.arr j (s.loc a).toNat) :=
  ⟨_, Exec.aload d j a s hd hj1 hj ha h0, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
theorem lb_st_astore (j a b : ℕ) (s : St) (hj1 : 1 ≤ j) (hj : j < NA) (ha : a < NL) (hb : b < NL)
    (h0 : 0 ≤ s.loc a) :
    ∃ s', Exec Φ W procs (.astore j a b) s s' ∧ lb_AStep s s' j (s.loc a).toNat (s.loc b) :=
  ⟨_, Exec.astore j a b s hj1 hj ha hb h0, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
theorem lb_W_pos_of {N : ℕ} (h : ((N + 1 : ℕ) : ℤ) < 2 ^ W) (hN : 1 ≤ N) : 1 ≤ W := by
  rcases Nat.eq_zero_or_pos W with h' | h'
  · subst h'
    have : ((N + 1 : ℕ) : ℤ) < 1 := by simpa using h
    omega
  · exact h'
theorem lb_bl_le_one {z : ℤ} (hz : |z| ≤ 1) (hW : 1 ≤ W) : bl z ≤ W := by
  apply lb_bl_le_of_abs
  have : (2 : ℤ) ≤ 2 ^ W := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) hW
  linarith
theorem lb_sign_run (s : St) (t : ℕ) (ht : 1 ≤ t) (hVT : s.loc VT = t) (hVZ : s.loc VZ = 0)
    (hVO : s.loc VO = 1) (htW : (t : ℤ) < 2 ^ W) (h40 : |s.loc 40| < 2 ^ W) :
    ∃ s', Exec Φ W procs signHL s s' ∧ s'.loc 40 = (-1) ^ (t - 1) * s.loc 40 ∧
      (∀ i, i ≠ 40 → i ≠ 42 → i ≠ 43 → i ≠ 22 → s'.loc i = s.loc i) ∧
      s'.arr = s.arr ∧ s'.raw = s.raw ∧ s'.depth = s.depth ∧ s'.oracle = s.oracle ∧
      s'.ops ≤ s.ops + 3 * t + 6 := by
  have hW1 : 1 ≤ W := by
    rcases Nat.eq_zero_or_pos W with h | h
    · subst h; have : (t : ℤ) < 1 := by simpa using htW
      omega
    · exact h
  have hl1 := Exec.lit (Φ := Φ) (W := W) (procs := procs) 42 1 s (by decide)
    (lb_bl_le_one (by simp) hW1)
  set s1 := (s.setLoc 42 1).tick with hs1
  have hsub := Exec.sub (Φ := Φ) (W := W) (procs := procs) 43 VT VO s1 (by decide) (by decide)
    (by decide) (by
      have : s1.loc VT - s1.loc VO = ((t - 1 : ℕ) : ℤ) := by
        simp [hs1, VT, VO] at hVT hVO ⊢; rw [hVT, hVO]; push_cast [ht]; ring
      rw [this]; exact lb_bl_le_of_nat (N := t) (by omega) htW)
  set s2 := (s1.setLoc 43 (s1.loc VT - s1.loc VO)).tick with hs2
  have h43 : s2.loc 43 = ((t - 1 : ℕ) : ℤ) := by
    simp [hs2, hs1, VT, VO] at hVT hVO ⊢; rw [hVT, hVO]; push_cast [ht]; ring
  obtain ⟨s3, ⟨e42, efr, earr, eraw, edep, eor, eops⟩, -, hloop⟩ :=
    lb_forUp_rule (Φ := Φ) (W := W) (procs := procs) 22 43 (by decide) (by decide) (by decide)
    (.sub 42 VZ 42) (t - 1)
    (fun k s' => s'.loc 42 = (-1) ^ k ∧ (∀ i, i ≠ 42 → i ≠ 22 → s'.loc i = s2.loc i) ∧
      s'.arr = s.arr ∧ s'.raw = s.raw ∧ s'.depth = s.depth ∧ s'.oracle = s.oracle ∧
      s'.ops = s2.ops + 1 + 2 * k) s2 h43
    (lt_of_le_of_lt (by exact_mod_cast Nat.sub_le t 1) htW)
    (by
      refine ⟨by simp [hs2, hs1], ?_, by simp [hs2, hs1], by simp [hs2, hs1], by simp [hs2, hs1],
        by simp [hs2, hs1], by simp⟩
      intro i h1 h2; simp [Function.update_apply, h2])
    (by
      rintro k hk s' ⟨e42, efr, earr, eraw, edep, eor, eops⟩ hi hn
      have hz : s'.loc VZ = 0 := by
        rw [efr VZ (by decide) (by decide)]; simp [hs2, hs1, VZ] at hVZ ⊢; exact hVZ
      have hsb := Exec.sub (Φ := Φ) (W := W) (procs := procs) 42 VZ 42 s' (by decide) (by decide)
        (by decide) (by
          rw [hz, e42]; apply lb_bl_le_one _ hW1
          rcases neg_one_pow_eq_or ℤ k with h | h <;> rw [h] <;> simp)
      refine ⟨_, hsb, ?_, ?_, ?_, ?_⟩
      · simp [hi]
      · simp [hn]
      · have h1 := efr VO (by decide) (by decide)
        simp [hs2, hs1, VO] at hVO h1 ⊢; rw [h1, hVO]
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hz, e42, pow_succ]
        · intro i h1 h2; simp [Function.update_apply, h1, h2, efr i h1 h2]
        · simp [earr]
        · simp [eraw]
        · simp [edep]
        · simp [eor]
        · simp [eops]; ring)
  have hmul := Exec.mul (Φ := Φ) (W := W) (procs := procs) 40 40 42
    { s3 with ops := s3.ops + (t - 1 + 1) } (by decide) (by decide) (by decide) (by
      have : s3.loc 40 = s.loc 40 := by
        rw [efr 40 (by decide) (by decide)]; simp [hs2, hs1]
      simp only [this, e42]
      rcases neg_one_pow_eq_or ℤ (t - 1) with h | h <;> rw [h] <;> simp <;>
        exact lb_bl_le_of_abs (by simpa using h40))
  refine ⟨_, Exec.seq _ _ _ _ _ hl1 (Exec.seq _ _ _ _ _ hsub (Exec.seq _ _ _ _ _ hloop hmul)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : s3.loc 40 = s.loc 40 := by
      rw [efr 40 (by decide) (by decide)]; simp [hs2, hs1]
    simp [this, e42, mul_comm]
  · intro i h1 h2 h3 h4
    simp [Function.update_apply, h1, efr i h2 h4, hs2, hs1, h3, h2]
  · simp [earr]
  · simp [eraw]
  · simp [edep]
  · simp [eor]
  · simp [eops, hs2, hs1]; omega
end gen
end CountingLLL.DetCount.HL
end

section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP
section math
variable {Φ : CSP}
theorem lb_enumRest_mem' (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (T : Finset (Fin Φ.m))
    (j : Fin (Φ.ell E c₀ T)) : Φ.enumRest E c₀ T j ∈ Φ.rest E c₀ T :=
  Finset.orderEmbOfFin_mem _ _ _
theorem lb_enumRest_strictMono (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (T : Finset (Fin Φ.m)) :
    StrictMono (Φ.enumRest E c₀ T) :=
  ((Φ.rest E c₀ T).orderEmbOfFin rfl).strictMono
theorem lb_enumRest_surj {E : Finset (Fin Φ.m)} {c₀ : Fin Φ.m} {T : Finset (Fin Φ.m)} {c : Fin Φ.m}
    (hc : c ∈ Φ.rest E c₀ T) : ∃ j, Φ.enumRest E c₀ T j = c := by
  have : c ∈ Set.range (Φ.enumRest E c₀ T) := by
    unfold enumRest
    have h := Finset.range_orderEmbOfFin (Φ.rest E c₀ T) (rfl : (Φ.rest E c₀ T).card = Φ.ell E c₀ T)
    have : c ∈ Set.range ((Φ.rest E c₀ T).orderEmbOfFin rfl) := by rw [h]; exact hc
    obtain ⟨j, hj⟩ := this
    exact ⟨j, hj⟩
  obtain ⟨j, hj⟩ := this
  exact ⟨j, hj⟩
theorem lb_validEnum_enumRest : Φ.ValidEnum Φ.enumRest := by
  intro E c₀ T _
  exact ⟨(lb_enumRest_strictMono E c₀ T).injective, lb_enumRest_mem' E c₀ T⟩
theorem lb_mem_prefixFam_enumRest (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (T B : Finset (Fin Φ.m))
    (j : Fin (Φ.ell E c₀ T)) (c : Fin Φ.m) :
    c ∈ Φ.prefixFam B (Φ.enumRest E c₀ T) j ↔
      c ∈ B ∨ (c ∈ Φ.rest E c₀ T ∧ c.val ≤ (Φ.enumRest E c₀ T j).val) := by
  unfold prefixFam
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨j', hj', rfl⟩
    exact ⟨lb_enumRest_mem' E c₀ T j', (lb_enumRest_strictMono E c₀ T).monotone hj'⟩
  · rintro ⟨hc, hle⟩
    obtain ⟨j', rfl⟩ := lb_enumRest_surj hc
    exact ⟨j', (lb_enumRest_strictMono E c₀ T).le_iff_le.mp hle, rfl⟩
theorem lb_mem_rest_iff {E : Finset (Fin Φ.m)} {c₀ : Fin Φ.m} {T : Finset (Fin Φ.m)}
    (hT : T ⊆ E) (hR : Φ.rejected E c₀ T ⊆ E) (c : Fin Φ.m) :
    c ∈ Φ.rest E c₀ T ↔ c ≠ c₀ ∧ (c ∈ T ∨ c ∈ Φ.rejected E c₀ T) := by
  unfold rest free
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨hE, hn⟩
    refine ⟨fun h => hn (Or.inl h), ?_⟩
    by_contra h
    exact hn (Or.inr ⟨hE, h⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨h2.elim (fun h => hT h) (fun h => hR h), ?_⟩
    rintro (h | ⟨-, h⟩)
    · exact h1 h
    · exact h h2
theorem lb_mem_free_iff {E : Finset (Fin Φ.m)} {c₀ : Fin Φ.m} {T : Finset (Fin Φ.m)} (c : Fin Φ.m) :
    c ∈ Φ.free E c₀ T ↔ c ∈ E ∧ c ∉ T ∧ c ∉ Φ.rejected E c₀ T := by
  unfold free
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
theorem lb_two_pmax_lt (hΦ : Φ.Condition11) : 2 * Φ.pmax < 1 := by
  unfold Condition11 at hΦ
  have hp : 0 ≤ Φ.pmax := by unfold pmax; exact NNReal.coe_nonneg _
  have he : 2 < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
  have hD : 1 ≤ ((Φ.Dmax : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (Φ.Dmax : ℝ) + 1 := by linarith [(Nat.cast_nonneg Φ.Dmax : (0 : ℝ) ≤ _)]
    nlinarith
  have h1 : 4 * Real.exp 1 * Φ.pmax ≤ 4 * Real.exp 1 * Φ.pmax * ((Φ.Dmax : ℝ) + 1) ^ 2 :=
    le_mul_of_one_le_right (by positivity) hD
  have h2 : 8 * Φ.pmax ≤ 4 * Real.exp 1 * Φ.pmax := by nlinarith
  linarith
theorem lb_rhat_lt_one (hΦ : Φ.Condition11) {E : Finset (Fin Φ.m)} {c₀ : Fin Φ.m} (hc : c₀ ∈ E)
    (L : ℕ) : Φ.rhat L E c₀ < 1 := by
  have := (lemma_4_3 Φ hΦ E c₀ hc L Φ.enumRest lb_validEnum_enumRest).2.1
  have := lb_two_pmax_lt hΦ
  unfold rhat; linarith
theorem lb_lay_congr {s s' : St} (h : Lay Φ s) (h4 : s'.loc VM = s.loc VM)
    (h5 : s'.loc VN = s.loc VN) (h10 : s'.loc VZ = s.loc VZ) (h11 : s'.loc VO = s.loc VO)
    (ha : ∀ j, j ≤ 5 → s'.arr j = s.arr j) : Lay Φ s' := by
  have hq := ha AQ (by decide)
  have hso := ha ASOFF (by decide)
  have hsl := ha ASLEN (by decide)
  have hsv := ha ASV (by decide)
  have had := ha AADJ (by decide)
  exact { m := by rw [h4]; exact h.m
          n := by rw [h5]; exact h.n
          z := by rw [h10]; exact h.z
          o := by rw [h11]; exact h.o
          q := by intro v; rw [hq]; exact h.q v
          slen := by intro c; rw [hsl]; exact h.slen c
          soff := by intro c; rw [hso]; exact h.soff c
          soff_le := by intro c; rw [hso]; exact h.soff_le c
          sv := by intro c j hj; rw [hsv, hso]; exact h.sv c j hj
          adj := by intro c c'; rw [had]; exact h.adj c c' }
end math
section ifne
variable {Φ : CSP} {W : ℕ} {procs : List Stmt}
theorem lb_ifNe_ne {a b : ℕ} {S T : Stmt} {s s' : St} (ha : a < NL) (hb : b < NL)
    (h : s.loc a ≠ s.loc b) (hS : Exec Φ W procs S s s') :
    ∃ n, n ≤ 2 ∧ Exec Φ W procs (ifNe a b S T) s { s' with ops := s'.ops + n } := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · exact ⟨1, by omega, Exec.iteT a b S _ s s' ha hb h1 hS⟩
  · refine ⟨2, le_rfl, ?_⟩
    have hi := Exec.iteT (Φ := Φ) (W := W) (procs := procs) b a S T s s' hb ha h1 hS
    exact Exec.iteF a b S _ s _ ha hb (by omega) hi
theorem lb_ifNe_eq {a b : ℕ} {S T : Stmt} {s s' : St} (ha : a < NL) (hb : b < NL)
    (h : s.loc a = s.loc b) (hT : Exec Φ W procs T s s') :
    Exec Φ W procs (ifNe a b S T) s { s' with ops := s'.ops + 2 } := by
  have hi := Exec.iteF (Φ := Φ) (W := W) (procs := procs) b a S T s s' hb ha (by omega) hT
  exact Exec.iteF a b S _ s _ ha hb (by omega) hi
end ifne
end CountingLLL.DetCount.HL
end

section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP
section fam
variable {Φ : CSP} {W : ℕ} {procs : List Stmt}
theorem lb_cond28_run (s : St) (hz : s.loc VZ = 0) (ho : s.loc VO = 1) (h28 : s.loc 28 = 0)
    (hW : 1 ≤ W) :
    ∃ s', Exec Φ W procs (ifPos 25 (ifZero 27 (.lit 28 1) .skip) .skip) s s' ∧
      s'.loc = Function.update s.loc 28 (if 0 < s.loc 25 ∧ s.loc 27 < 1 then 1 else 0) ∧
      s'.arr = s.arr ∧ s'.raw = s.raw ∧ s'.depth = s.depth ∧ s'.oracle = s.oracle ∧
      s'.ops ≤ s.ops + 3 := by
  have hl := Exec.lit (Φ := Φ) (W := W) (procs := procs) 28 1 s (by decide) (lb_bl_le_one (by simp) hW)
  by_cases h1 : 0 < s.loc 25
  · by_cases h2 : s.loc 27 < 1
    · have hi := Exec.iteT (Φ := Φ) (W := W) (procs := procs) 27 VO (.lit 28 1) .skip s _
        (by decide) (by decide) (by rw [ho]; exact h2) hl
      have ho' := Exec.iteT (Φ := Φ) (W := W) (procs := procs) VZ 25 (ifZero 27 (.lit 28 1) .skip)
        .skip s _ (by decide) (by decide) (by rw [hz]; exact h1) hi
      refine ⟨_, ho', ?_, rfl, rfl, rfl, rfl, by simp⟩
      simp [h1, h2]
    · have hi := Exec.iteF (Φ := Φ) (W := W) (procs := procs) 27 VO (.lit 28 1) .skip s _
        (by decide) (by decide) (by rw [ho]; exact h2) (Exec.skip s)
      have ho' := Exec.iteT (Φ := Φ) (W := W) (procs := procs) VZ 25 (ifZero 27 (.lit 28 1) .skip)
        .skip s _ (by decide) (by decide) (by rw [hz]; exact h1) hi
      refine ⟨_, ho', ?_, rfl, rfl, rfl, rfl, by simp [St.tick]⟩
      show s.loc = _
      rw [if_neg (by tauto), show (0:ℤ) = s.loc 28 from h28.symm, Function.update_eq_self]
  · have ho' := Exec.iteF (Φ := Φ) (W := W) (procs := procs) VZ 25 (ifZero 27 (.lit 28 1) .skip)
      .skip s _ (by decide) (by decide) (by rw [hz]; exact h1) (Exec.skip s)
    refine ⟨_, ho', ?_, rfl, rfl, rfl, rfl, by simp [St.tick]⟩
    show s.loc = _
    rw [if_neg (by tauto), show (0:ℤ) = s.loc 28 from h28.symm, Function.update_eq_self]
theorem lb_setAt_val {s : St} {j lev : ℕ} {S : Finset (Fin Φ.m)} (h : SetAt Φ s j lev S)
    (c : Fin Φ.m) : s.arr j (lev * Φ.m + c.val) = if c ∈ S then 1 else 0 := h c
theorem lb_childFam_run (s : St) (lev : ℕ) (E T R F : Finset (Fin Φ.m))
    (hF : ∀ c, c ∈ F ↔ c ∈ E ∧ c ∉ T ∧ c ∉ R) (hm0 : 0 < Φ.m)
    (hlev : s.loc VLEV = lev) (hm : s.loc VM = Φ.m) (hz : s.loc VZ = 0) (ho : s.loc VO = 1)
    (h17 : s.loc 17 = ((lev * Φ.m : ℕ) : ℤ))
    (hE : SetAt Φ s AFAM lev E) (hT : SetAt Φ s ATS lev T) (hR : SetAt Φ s ARS lev R)
    (hW : (((lev + 2) * Φ.m + 2 : ℕ) : ℤ) < 2 ^ W) :
    ∃ s', Exec Φ W procs childFamHL s s' ∧ SetAt Φ s' AFAM (lev + 1) F ∧
      s'.loc 44 = ((lev + 1 : ℕ) : ℤ) ∧ s'.loc 45 = (((lev + 1) * Φ.m : ℕ) : ℤ) ∧
      (∀ i, (i < 22 ∨ 28 < i) → i ≠ 44 → i ≠ 45 → s'.loc i = s.loc i) ∧
      (∀ j, j ≠ AFAM → s'.arr j = s.arr j) ∧
      (∀ i, i < (lev + 1) * Φ.m → s'.arr AFAM i = s.arr AFAM i) ∧
      s'.raw = s.raw ∧ s'.depth = s.depth ∧ s'.oracle = s.oracle ∧
      s'.ops ≤ s.ops + 13 * Φ.m + 4 := by
  have hW1 : 1 ≤ W := by
    rcases Nat.eq_zero_or_pos W with h | h
    · subst h
      have : (((lev + 2) * Φ.m + 2 : ℕ) : ℤ) < 1 := by simpa using hW
      omega
    · exact h
  have bnd : ∀ x : ℕ, x ≤ (lev + 2) * Φ.m + 2 → bl (x : ℤ) ≤ W := fun x hx =>
    lb_bl_le_of_nat hx hW
  have hmA : lev + 1 ≤ (lev + 1) * Φ.m := Nat.le_mul_of_pos_right _ hm0
  have meA : (lev + 2) * Φ.m = (lev + 1) * Φ.m + Φ.m := by ring
  have ha := Exec.add (Φ := Φ) (W := W) (procs := procs) 44 VLEV VO s (by decide) (by decide)
    (by decide) (by rw [hlev, ho]; exact_mod_cast bnd (lev + 1) (by omega))
  set s1 := (s.setLoc 44 (s.loc VLEV + s.loc VO)).tick with hs1
  have h44 : s1.loc 44 = ((lev + 1 : ℕ) : ℤ) := by simp [hs1, hlev, ho]
  have hm1 : s1.loc VM = Φ.m := by simp [hs1, VM] at hm ⊢; exact hm
  have hmu := Exec.mul (Φ := Φ) (W := W) (procs := procs) 45 44 VM s1 (by decide) (by decide)
    (by decide) (by rw [h44, hm1]; exact_mod_cast bnd ((lev + 1) * Φ.m) (by omega))
  set s2 := (s1.setLoc 45 (s1.loc 44 * s1.loc VM)).tick with hs2
  have fr2 : ∀ i, i ≠ 44 → i ≠ 45 → s2.loc i = s.loc i := by
    intro i h1 h2; simp [hs2, hs1, h1, h2]
  have h44' : s2.loc 44 = ((lev + 1 : ℕ) : ℤ) := by simp [hs2, h44]
  have h45 : s2.loc 45 = (((lev + 1) * Φ.m : ℕ) : ℤ) := by
    simp [hs2, h44, hm1]
  have hm2 : s2.loc VM = Φ.m := by rw [fr2 VM (by decide) (by decide), hm]
  obtain ⟨s3, ⟨fr3, arr3, fam3, old3, raw3, dep3, or3, ops3⟩, -, hloop⟩ :=
    lb_forUp_rule (Φ := Φ) (W := W) (procs := procs) 22 VM (by decide) (by decide) (by decide)
    (seqs [.add 23 17 22, .aload 25 AFAM 23, .aload 24 ATS 23, .aload 26 ARS 23, .add 27 24 26,
       .lit 28 0, ifPos 25 (ifZero 27 (.lit 28 1) .skip) .skip,
       .add 23 45 22, .astore AFAM 23 28]) Φ.m
    (fun k s' => (∀ i, (i < 22 ∨ 28 < i) → s'.loc i = s2.loc i) ∧
      (∀ j, j ≠ AFAM → s'.arr j = s.arr j) ∧
      (∀ c : Fin Φ.m, c.val < k →
        s'.arr AFAM ((lev + 1) * Φ.m + c.val) = if c ∈ F then 1 else 0) ∧
      (∀ i, (i < (lev + 1) * Φ.m ∨ (lev + 1) * Φ.m + k ≤ i) → s'.arr AFAM i = s.arr AFAM i) ∧
      s'.raw = s.raw ∧ s'.depth = s.depth ∧ s'.oracle = s.oracle ∧
      s'.ops ≤ s2.ops + 1 + 12 * k) s2 hm2 (lt_of_le_of_lt
        (by exact_mod_cast (show Φ.m ≤ (lev + 2) * Φ.m + 2 by omega)) hW)
    (by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi; have : i ≠ 22 := by omega
        simp [this]
      · intro j hj; simp [hs2, hs1]
      · intro c hc; omega
      · intro i _; simp [hs2, hs1]
      · simp [hs2, hs1]
      · simp [hs2, hs1]
      · simp [hs2, hs1]
      · simp)
    (by
      rintro k hk t0 ⟨fr, arr, fam, old, raw, dep, ora, ops⟩ h22 hn
      let c : Fin Φ.m := ⟨k, hk⟩
      have l17 : t0.loc 17 = ((lev * Φ.m : ℕ) : ℤ) := by
        rw [fr 17 (by omega), fr2 17 (by decide) (by decide), h17]
      have l45 : t0.loc 45 = (((lev + 1) * Φ.m : ℕ) : ℤ) := by rw [fr 45 (by omega), h45]
      have lz : t0.loc VZ = 0 := by
        rw [fr VZ (by decide), fr2 VZ (by decide) (by decide), hz]
      have lo : t0.loc VO = 1 := by
        rw [fr VO (by decide), fr2 VO (by decide) (by decide), ho]
      have me1 : (lev + 1) * Φ.m = lev * Φ.m + Φ.m := by ring
      have me2 : (lev + 2) * Φ.m = lev * Φ.m + 2 * Φ.m := by ring
      have hidx : lev * Φ.m + k < (lev + 1) * Φ.m := by omega
      have hb1 : lev * Φ.m + k ≤ (lev + 2) * Φ.m + 2 := by omega
      have hb2 : (lev + 1) * Φ.m + k ≤ (lev + 2) * Φ.m + 2 := by omega
      have rdF : t0.arr AFAM (lev * Φ.m + k) = s.arr AFAM (lev * Φ.m + k) := old _ (Or.inl hidx)
      obtain ⟨t1, e1, h1⟩ := lb_st_add (Φ := Φ) (W := W) (procs := procs) 23 17 22 t0 (by decide)
        (by decide) (by decide) (by
          rw [l17, h22]
          have := bnd (lev * Φ.m + k) hb1
          push_cast at this ⊢; exact this)
      have l23 : t1.loc 23 = ((lev * Φ.m + k : ℕ) : ℤ) := by
        rw [h1.loc, Function.update_self, l17, h22]; push_cast; ring
      obtain ⟨t2, e2, h2⟩ := lb_st_aload (Φ := Φ) (W := W) (procs := procs) 25 AFAM 23 t1
        (by decide) (by decide) (by decide) (by decide) (by rw [l23]; exact Int.natCast_nonneg _)
      have l23b : t2.loc 23 = ((lev * Φ.m + k : ℕ) : ℤ) := by
        rw [h2.loc, Function.update_of_ne (by decide), l23]
      obtain ⟨t3, e3, h3⟩ := lb_st_aload (Φ := Φ) (W := W) (procs := procs) 24 ATS 23 t2
        (by decide) (by decide) (by decide) (by decide) (by rw [l23b]; exact Int.natCast_nonneg _)
      have l23c : t3.loc 23 = ((lev * Φ.m + k : ℕ) : ℤ) := by
        rw [h3.loc, Function.update_of_ne (by decide), l23b]
      obtain ⟨t4, e4, h4⟩ := lb_st_aload (Φ := Φ) (W := W) (procs := procs) 26 ARS 23 t3
        (by decide) (by decide) (by decide) (by decide) (by rw [l23c]; exact Int.natCast_nonneg _)
      have v25 : t4.loc 25 = if c ∈ E then 1 else 0 := by
        rw [h4.loc, Function.update_of_ne (by decide), h3.loc, Function.update_of_ne (by decide),
          h2.loc, Function.update_self, l23, h1.arr, Int.toNat_natCast, rdF]
        exact lb_setAt_val hE c
      have v24 : t4.loc 24 = if c ∈ T then 1 else 0 := by
        rw [h4.loc, Function.update_of_ne (by decide), h3.loc, Function.update_self, l23b,
          h2.arr, h1.arr, Int.toNat_natCast, arr ATS (by decide)]
        exact lb_setAt_val hT c
      have v26 : t4.loc 26 = if c ∈ R then 1 else 0 := by
        rw [h4.loc, Function.update_self, l23c, h3.arr, h2.arr, h1.arr, Int.toNat_natCast,
          arr ARS (by decide)]
        exact lb_setAt_val hR c
      obtain ⟨t5, e5, h5⟩ := lb_st_add (Φ := Φ) (W := W) (procs := procs) 27 24 26 t4 (by decide)
        (by decide) (by decide) (by
          rw [v24, v26]
          split_ifs
          · exact_mod_cast bnd 2 (by omega)
          · exact_mod_cast bnd 1 (by omega)
          · exact_mod_cast bnd 1 (by omega)
          · exact_mod_cast bnd 0 (by omega))
      obtain ⟨t6, e6, h6⟩ := lb_st_lit (Φ := Φ) (W := W) (procs := procs) 28 0 t5 (by decide)
        (by simp [bl])
      have q25 : t6.loc 25 = if c ∈ E then 1 else 0 := by
        rw [h6.loc, Function.update_of_ne (by decide), h5.loc, Function.update_of_ne (by decide), v25]
      have q27 : t6.loc 27 = (if c ∈ T then 1 else 0) + (if c ∈ R then 1 else 0) := by
        rw [h6.loc, Function.update_of_ne (by decide), h5.loc, Function.update_self, v24, v26]
      have q4 : ∀ i, i ≠ 23 → i ≠ 24 → i ≠ 25 → i ≠ 26 → i ≠ 27 → i ≠ 28 → t6.loc i = t0.loc i := by
        intro i a1 a2 a3 a4 a5 a6
        rw [h6.loc, Function.update_of_ne a6, h5.loc, Function.update_of_ne a5, h4.loc,
          Function.update_of_ne a4, h3.loc, Function.update_of_ne a2, h2.loc,
          Function.update_of_ne a3, h1.loc, Function.update_of_ne a1]
      have a6 : t6.arr = t0.arr := by rw [h6.arr, h5.arr, h4.arr, h3.arr, h2.arr, h1.arr]
      obtain ⟨t7, e7, l7, a7, r7, d7, o7, p7⟩ := lb_cond28_run (Φ := Φ) (W := W) (procs := procs) t6
        (by rw [q4 VZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), lz])
        (by rw [q4 VO (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), lo])
        (by rw [h6.loc, Function.update_self]) hW1
      have v28 : t7.loc 28 = if c ∈ F then 1 else 0 := by
        rw [l7, Function.update_self, q25, q27]
        by_cases a : c ∈ E <;> by_cases b : c ∈ T <;> by_cases d : c ∈ R <;>
          simp [a, b, d, hF]
      have q7 : ∀ i, i ≠ 23 → i ≠ 24 → i ≠ 25 → i ≠ 26 → i ≠ 27 → i ≠ 28 → t7.loc i = t0.loc i := by
        intro i a1 a2 a3 a4 a5 a6
        rw [l7, Function.update_of_ne a6, q4 i a1 a2 a3 a4 a5 a6]
      obtain ⟨t8, e8, h8⟩ := lb_st_add (Φ := Φ) (W := W) (procs := procs) 23 45 22 t7 (by decide)
        (by decide) (by decide) (by
          rw [q7 45 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            q7 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), l45, h22]
          have := bnd ((lev + 1) * Φ.m + k) hb2
          push_cast at this ⊢; exact this)
      have l23' : t8.loc 23 = (((lev + 1) * Φ.m + k : ℕ) : ℤ) := by
        rw [h8.loc, Function.update_self,
          q7 45 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          q7 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), l45, h22]
        push_cast; ring
      have l28' : t8.loc 28 = if c ∈ F then 1 else 0 := by
        rw [h8.loc, Function.update_of_ne (by decide), v28]
      obtain ⟨t9, e9, h9⟩ := lb_st_astore (Φ := Φ) (W := W) (procs := procs) AFAM 23 28 t8 (by decide)
        (by decide) (by decide) (by decide) (by rw [l23']; exact Int.natCast_nonneg _)
      have hex : Exec Φ W procs (seqs [.add 23 17 22, .aload 25 AFAM 23, .aload 24 ATS 23,
          .aload 26 ARS 23, .add 27 24 26, .lit 28 0, ifPos 25 (ifZero 27 (.lit 28 1) .skip) .skip,
          .add 23 45 22, .astore AFAM 23 28]) t0 t9 :=
        Exec.seq _ _ _ _ _ e1 (Exec.seq _ _ _ _ _ e2 (Exec.seq _ _ _ _ _ e3 (Exec.seq _ _ _ _ _ e4
          (Exec.seq _ _ _ _ _ e5 (Exec.seq _ _ _ _ _ e6 (Exec.seq _ _ _ _ _ e7
          (Exec.seq _ _ _ _ _ e8 e9)))))))
      have q9 : ∀ i, i ≠ 23 → i ≠ 24 → i ≠ 25 → i ≠ 26 → i ≠ 27 → i ≠ 28 → t9.loc i = t0.loc i := by
        intro i a1 a2 a3 a4 a5 a6
        rw [h9.loc, h8.loc, Function.update_of_ne a1, q7 i a1 a2 a3 a4 a5 a6]
      have a9 : t9.arr = Function.update t0.arr AFAM
          (Function.update (t0.arr AFAM) ((lev + 1) * Φ.m + k) (if c ∈ F then 1 else 0)) := by
        rw [h9.arr, h8.arr, a7, a6, l23', l28', Int.toNat_natCast]
      have p9 : t9.ops ≤ t0.ops + 11 := by
        rw [h9.ops, h8.ops]; have := p7; rw [h6.ops, h5.ops, h4.ops, h3.ops, h2.ops, h1.ops] at this
        omega
      refine ⟨t9, hex, ?_, ?_, ?_, ?_⟩
      · rw [q9 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h22]
      · rw [q9 VM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hn]
      · rw [q9 VO (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), lo]
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          simp only [St.setLoc, St.tick]
          rw [Function.update_of_ne (by omega), q9 i (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega), fr i hi]
        · intro j hj
          simp only [St.setLoc, St.tick]
          rw [a9, Function.update_of_ne hj, arr j hj]
        · intro c' hc'
          simp only [St.setLoc, St.tick]
          rw [a9, Function.update_self]
          by_cases hcc : c'.val = k
          · have : c' = c := Fin.ext hcc
            subst this; rw [Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact fam c' (by omega)
        · intro i hi
          simp only [St.setLoc, St.tick]
          rw [a9, Function.update_self, Function.update_of_ne (by omega)]
          exact old i (by omega)
        · simp only [St.setLoc, St.tick]; rw [h9.raw, h8.raw, r7, h6.raw, h5.raw, h4.raw, h3.raw,
            h2.raw, h1.raw, raw]
        · simp only [St.setLoc, St.tick]; rw [h9.depth, h8.depth, d7, h6.depth, h5.depth,
            h4.depth, h3.depth, h2.depth, h1.depth, dep]
        · simp only [St.setLoc, St.tick]; rw [h9.oracle, h8.oracle, o7, h6.oracle, h5.oracle,
            h4.oracle, h3.oracle, h2.oracle, h1.oracle, ora]
        · simp only [St.setLoc, St.tick]; omega)
  refine ⟨_, Exec.seq _ _ _ _ _ ha (Exec.seq _ _ _ _ _ hmu hloop), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro c'; exact fam3 c' c'.isLt
  · simp only; rw [fr3 44 (by omega), h44']
  · simp only; rw [fr3 45 (by omega), h45]
  · intro i hi h1 h2; simp only; rw [fr3 i hi, fr2 i h1 h2]
  · intro j hj; exact arr3 j hj
  · intro i hi; exact old3 i (Or.inl hi)
  · exact raw3
  · exact dep3
  · exact or3
  · show s3.ops + (Φ.m + 1) ≤ _
    have : s2.ops = s.ops + 2 := by simp [hs2, hs1]
    omega
end fam
end CountingLLL.DetCount.HL
end

section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP
section loop
variable {Φ : CSP}
noncomputable def lb_cRj (Lb : ℕ) (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (T : Finset (Fin Φ.m))
    (j : Fin (Φ.ell E c₀ T)) : ℕ :=
  costR Φ (Lb - T.card) (Φ.prefixFam (Φ.free E c₀ T) (Φ.enumRest E c₀ T) j) (Φ.enumRest E c₀ T j)
noncomputable def lb_rj (Lb : ℕ) (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (T : Finset (Fin Φ.m))
    (j : Fin (Φ.ell E c₀ T)) : ℝ :=
  Φ.rhat (Lb - T.card) (Φ.prefixFam (Φ.free E c₀ T) (Φ.enumRest E c₀ T) j) (Φ.enumRest E c₀ T j)
def lb_innerHL : Stmt := seqs [.add 23 45 22, .astore AFAM 23 VO, mov VLEV 44, mov VC0 22, mov VL 46,
  .call PRHAT, .mul 40 40 R1, .sub 47 R1 R0, .mul 41 41 47]
theorem lb_idx_lt {W Lt x : ℕ} (hcap : capBits Φ Lt ≤ W) (hx : x ≤ idxB Φ Lt) : (x : ℤ) < 2 ^ W := by
  have h1 : Nat.size (idxB Φ Lt) ≤ W := le_trans (by unfold capBits; omega) hcap
  have h2 : idxB Φ Lt < 2 ^ W := lt_of_lt_of_le (Nat.lt_size_self _)
    (Nat.pow_le_pow_right (by norm_num) h1)
  exact_mod_cast lt_of_le_of_lt hx h2
theorem lb_idx_le {Lt lev : ℕ} (h : lev + 1 ≤ Lt) : (lev + 2) * Φ.m + 2 ≤ idxB Φ Lt := by
  unfold idxB
  have hX : Φ.m + Φ.n + 4 ≤ (Φ.m + Φ.n + 4) ^ 4 := by
    calc Φ.m + Φ.n + 4 = (Φ.m + Φ.n + 4) ^ 1 := by ring
      _ ≤ (Φ.m + Φ.n + 4) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (lev + 2) * Φ.m + 2 ≤ (Lt + 4) * (Φ.m + Φ.n + 4) := by
        have e : (lev + 2) * (Φ.m + Φ.n + 4) = (lev + 2) * Φ.m + (lev + 2) * (Φ.n + 4) := by ring
        have h2 : 2 * 1 ≤ (lev + 2) * (Φ.n + 4) := Nat.mul_le_mul (by omega) (by omega)
        have h3 := Nat.mul_le_mul_right (Φ.m + Φ.n + 4) (show lev + 2 ≤ Lt + 4 by omega)
        omega
    _ ≤ (Lt + 4) * (Φ.m + Φ.n + 4) ^ 4 := Nat.mul_le_mul_left _ hX
set_option maxHeartbeats 1000000 in
theorem lb_inner_run (hΦ : Φ.Condition11) {W Lt Lb lev : ℕ} {E T : Finset (Fin Φ.m)} {c₀ : Fin Φ.m}
    (hRS : RhatSpec Φ W Lt (Lb - T.card))
    (hTE : T ⊆ E) (hRE : Φ.rejected E c₀ T ⊆ E)
    (hlevLt : lev + 1 + (Lb - T.card) ≤ Lt) (hcap : capBits Φ Lt ≤ W)
    (k : ℕ) (hk : k < Φ.m) (j : Fin (Φ.ell E c₀ T)) (hj : (Φ.enumRest E c₀ T j).val = k)
    (t : St) (hLay : Lay Φ t)
    (hfam : ∀ c : Fin Φ.m, t.arr AFAM ((lev + 1) * Φ.m + c.val) =
      if c ∈ Φ.free E c₀ T ∨ (c ∈ Φ.rest E c₀ T ∧ c.val < k) then 1 else 0)
    (h22 : t.loc 22 = k) (h44 : t.loc 44 = ((lev + 1 : ℕ) : ℤ))
    (h45 : t.loc 45 = (((lev + 1) * Φ.m : ℕ) : ℤ)) (h46 : t.loc 46 = ((Lb - T.card : ℕ) : ℤ))
    (hdep : t.depth + (Lb - T.card + 3) * DP Φ < 2 ^ W)
    (h41 : 0 < t.loc 41) (B B' : ℤ) (hB : |t.loc 40| ≤ B) (hB' : t.loc 41 ≤ B')
    (hbB : B * 2 ^ lb_cRj Lb E c₀ T j < 2 ^ W) (hbB' : B' * 2 ^ (lb_cRj Lb E c₀ T j + 1) < 2 ^ W) :
    ∃ t', Exec Φ W procsHL lb_innerHL t t' ∧ Lay Φ t' ∧
      (∀ c : Fin Φ.m, t'.arr AFAM ((lev + 1) * Φ.m + c.val) =
        if c ∈ Φ.free E c₀ T ∨ (c ∈ Φ.rest E c₀ T ∧ c.val < k + 1) then 1 else 0) ∧
      (∀ i < (lev + 1) * Φ.m, t'.arr AFAM i = t.arr AFAM i ∧ t'.arr ATS i = t.arr ATS i ∧
        t'.arr ARS i = t.arr ARS i) ∧
      (∀ i, i ∈ [17, 22, 37, 38, 39, 44, 45, 46] → t'.loc i = t.loc i) ∧
      0 < t'.loc 41 ∧
      ((t'.loc 40 : ℝ) / (t'.loc 41 : ℝ) =
        (t.loc 40 : ℝ) / (t.loc 41 : ℝ) * (1 / (1 - lb_rj Lb E c₀ T j))) ∧
      |t'.loc 40| ≤ B * 2 ^ lb_cRj Lb E c₀ T j ∧ t'.loc 41 ≤ B' * 2 ^ (lb_cRj Lb E c₀ T j + 1) ∧
      t'.depth = t.depth ∧ t'.ops ≤ t.ops + lb_cRj Lb E c₀ T j + 9 ∧
      t'.oracle ≤ t.oracle + lb_cRj Lb E c₀ T j := by
  set c : Fin Φ.m := Φ.enumRest E c₀ T j with hc
  have hcr : c ∈ Φ.rest E c₀ T := lb_enumRest_mem' E c₀ T j
  have hidx : (lev + 2) * Φ.m + 2 ≤ idxB Φ Lt := lb_idx_le (by omega)
  have me1 : (lev + 2) * Φ.m = (lev + 1) * Φ.m + Φ.m := by ring
  have bnd : ∀ x : ℕ, x ≤ (lev + 2) * Φ.m + 2 → bl (x : ℤ) ≤ W := fun x hx =>
    lb_bl_le_of_nat (N := idxB Φ Lt) (by omega) (lb_idx_lt hcap le_rfl)
  have lz : t.loc VZ = 0 := hLay.z
  have lo : t.loc VO = 1 := hLay.o
  have hmA : lev + 1 ≤ (lev + 1) * Φ.m := Nat.le_mul_of_pos_right _ (by omega)
  have me3 : (lev + 1 + 1) * Φ.m = (lev + 1) * Φ.m + Φ.m := by ring
  have hX1 : 1 ≤ (Φ.m + Φ.n + 4) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hLb' : Lb - T.card ≤ idxB Φ Lt := by
    unfold idxB; have := Nat.le_mul_of_pos_right (Lt + 4) hX1; omega
  obtain ⟨u1, e1, h1⟩ := lb_st_add (Φ := Φ) (W := W) (procs := procsHL) 23 45 22 t (by decide)
    (by decide) (by decide) (by
      rw [h45, h22]; have := bnd ((lev + 1) * Φ.m + k) (by omega); push_cast at this ⊢; exact this)
  have l23 : u1.loc 23 = (((lev + 1) * Φ.m + k : ℕ) : ℤ) := by
    rw [h1.loc, Function.update_self, h45, h22]; push_cast; ring
  obtain ⟨u2, e2, h2⟩ := lb_st_astore (Φ := Φ) (W := W) (procs := procsHL) AFAM 23 VO u1 (by decide)
    (by decide) (by decide) (by decide) (by rw [l23]; exact Int.natCast_nonneg _)
  have q2 : ∀ i, i ≠ 23 → u2.loc i = t.loc i := by
    intro i hi; rw [h2.loc, h1.loc, Function.update_of_ne hi]
  obtain ⟨u3, e3, h3⟩ := lb_st_add (Φ := Φ) (W := W) (procs := procsHL) VLEV 44 VZ u2 (by decide)
    (by decide) (by decide) (by
      rw [q2 44 (by decide), q2 VZ (by decide), h44, lz, add_zero]
      exact bnd _ (by omega))
  obtain ⟨u4, e4, h4⟩ := lb_st_add (Φ := Φ) (W := W) (procs := procsHL) VC0 22 VZ u3 (by decide)
    (by decide) (by decide) (by
      rw [h3.loc, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        q2 22 (by decide), q2 VZ (by decide), h22, lz, add_zero]
      exact bnd _ (by omega))
  obtain ⟨u5, e5, h5⟩ := lb_st_add (Φ := Φ) (W := W) (procs := procsHL) VL 46 VZ u4 (by decide)
    (by decide) (by decide) (by
      rw [h4.loc, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        h3.loc, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        q2 46 (by decide), q2 VZ (by decide), h46, lz, add_zero]
      exact lb_bl_le_of_nat (N := idxB Φ Lt) hLb' (lb_idx_lt hcap le_rfl))
  have q5 : ∀ i, i ≠ 23 → i ≠ VLEV → i ≠ VC0 → i ≠ VL → u5.loc i = t.loc i := by
    intro i a1 a2 a3 a4
    rw [h5.loc, Function.update_of_ne a4, h4.loc, Function.update_of_ne a3, h3.loc,
      Function.update_of_ne a2, q2 i a1]
  have a5 : u5.arr = Function.update t.arr AFAM
      (Function.update (t.arr AFAM) ((lev + 1) * Φ.m + k) 1) := by
    rw [h5.arr, h4.arr, h3.arr, h2.arr, h1.arr, l23, Int.toNat_natCast, h1.loc,
      Function.update_of_ne (by decide), lo]
  have v6 : u5.loc VLEV = ((lev + 1 : ℕ) : ℤ) := by
    rw [h5.loc, Function.update_of_ne (by decide), h4.loc, Function.update_of_ne (by decide),
      h3.loc, Function.update_self, q2 44 (by decide), q2 VZ (by decide), h44, lz, add_zero]
  have v7 : u5.loc VC0 = (c.val : ℤ) := by
    rw [h5.loc, Function.update_of_ne (by decide), h4.loc, Function.update_self,
      h3.loc, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      q2 22 (by decide), q2 VZ (by decide), h22, lz, add_zero, hj]
  have v8 : u5.loc VL = ((Lb - T.card : ℕ) : ℤ) := by
    rw [h5.loc, Function.update_self, h4.loc, Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), h3.loc, Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), q2 46 (by decide), q2 VZ (by decide), h46, lz, add_zero]
  have lay5 : Lay Φ u5 := lb_lay_congr hLay (q5 _ (by decide) (by decide) (by decide) (by decide))
    (q5 _ (by decide) (by decide) (by decide) (by decide))
    (q5 _ (by decide) (by decide) (by decide) (by decide))
    (q5 _ (by decide) (by decide) (by decide) (by decide))
    (by intro j hj; rw [a5, Function.update_of_ne (by unfold AFAM; omega)])
  have fam5 : SetAt Φ u5 AFAM (lev + 1)
      (Φ.prefixFam (Φ.free E c₀ T) (Φ.enumRest E c₀ T) j) := by
    intro c'
    rw [a5, Function.update_self]
    by_cases hcc : c'.val = k
    · rw [show (lev + 1) * Φ.m + c'.val = (lev + 1) * Φ.m + k by rw [hcc], Function.update_self]
      rw [if_pos]
      rw [lb_mem_prefixFam_enumRest]
      have : c' = c := Fin.ext (by rw [hcc, hc, hj])
      subst this
      exact Or.inr ⟨hcr, le_rfl⟩
    · rw [Function.update_of_ne (by omega), hfam c']
      refine if_congr ?_ rfl rfl
      rw [lb_mem_prefixFam_enumRest, ← hc, hj]
      have : c'.val < k ↔ c'.val ≤ k := by omega
      rw [this]
  have dep5 : u5.depth + (Lb - T.card + 3) * DP Φ < 2 ^ W := by
    rw [h5.depth, h4.depth, h3.depth, h2.depth, h1.depth]; exact hdep
  obtain ⟨u6, e6, p1, pr, pb0, pb1, lay6, fam6, ts6, loc6, dep6, ops6, or6⟩ :=
    hRS u5 _ c (lev + 1) lay5 fam5
      ((lb_mem_prefixFam_enumRest E c₀ T (Φ.free E c₀ T) j c).mpr (Or.inr ⟨hcr, le_rfl⟩))
      v6 v7 v8 hlevLt hcap dep5
  have l40 : u6.loc 40 = t.loc 40 := by
    rw [loc6 40 (by decide), q5 40 (by decide) (by decide) (by decide) (by decide)]
  have l41 : u6.loc 41 = t.loc 41 := by
    rw [loc6 41 (by decide), q5 41 (by decide) (by decide) (by decide) (by decide)]
  set R0v := u6.loc R0 with hR0v
  set R1v := u6.loc R1 with hR1v
  have hr : (R0v : ℝ) / (R1v : ℝ) = lb_rj Lb E c₀ T j := pr
  have hcE' : c ∈ Φ.prefixFam (Φ.free E c₀ T) (Φ.enumRest E c₀ T) j :=
    (lb_mem_prefixFam_enumRest E c₀ T _ j c).mpr (Or.inr ⟨hcr, le_rfl⟩)
  have hlt : R0v < R1v := by
    have h1' := lb_rhat_lt_one hΦ hcE' (Lb - T.card)
    have : (R0v : ℝ) / R1v < 1 := by rw [hr]; exact h1'
    have hp : (0 : ℝ) < R1v := by exact_mod_cast p1
    rw [div_lt_one hp] at this; exact_mod_cast this
  have hpow : (0 : ℤ) < 2 ^ lb_cRj Lb E c₀ T j := by positivity
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hB
  have m1 : |t.loc 40 * R1v| ≤ B * 2 ^ lb_cRj Lb E c₀ T j := by
    rw [abs_mul, abs_of_pos p1]
    exact mul_le_mul hB pb1 (le_of_lt p1) hB0
  obtain ⟨u7, e7, h7⟩ := lb_st_mul (Φ := Φ) (W := W) (procs := procsHL) 40 40 R1 u6 (by decide)
    (by decide) (by decide) (by rw [l40]; exact lb_bl_le_of_abs (lt_of_le_of_lt m1 hbB))
  have s47 : |R1v - R0v| ≤ 2 ^ (lb_cRj Lb E c₀ T j + 1) := by
    rw [abs_of_pos (by omega), pow_succ]
    have := neg_abs_le R0v
    unfold lb_cRj at *
    linarith
  obtain ⟨u8, e8, h8⟩ := lb_st_sub (Φ := Φ) (W := W) (procs := procsHL) 47 R1 R0 u7 (by decide)
    (by decide) (by decide) (by
      rw [h7.loc, Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
      apply lb_bl_le_of_abs
      refine lt_of_le_of_lt s47 (lt_of_le_of_lt ?_ hbB')
      have hB'1 : 1 ≤ B' := by omega
      exact le_mul_of_one_le_left (by positivity) hB'1)
  have l47 : u8.loc 47 = R1v - R0v := by
    rw [h8.loc, Function.update_self, h7.loc, Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]
  have l41' : u8.loc 41 = t.loc 41 := by
    rw [h8.loc, Function.update_of_ne (by decide), h7.loc, Function.update_of_ne (by decide), l41]
  have m2 : |t.loc 41 * (R1v - R0v)| ≤ B' * 2 ^ (lb_cRj Lb E c₀ T j + 1) := by
    rw [abs_mul, abs_of_pos h41]
    exact mul_le_mul hB' s47 (abs_nonneg _) (by omega)
  obtain ⟨u9, e9, h9⟩ := lb_st_mul (Φ := Φ) (W := W) (procs := procsHL) 41 41 47 u8 (by decide)
    (by decide) (by decide) (by rw [l41', l47]; exact lb_bl_le_of_abs (lt_of_le_of_lt m2 hbB'))
  have f40 : u9.loc 40 = t.loc 40 * R1v := by
    rw [h9.loc, Function.update_of_ne (by decide), h8.loc, Function.update_of_ne (by decide),
      h7.loc, Function.update_self, l40]
  have f41 : u9.loc 41 = t.loc 41 * (R1v - R0v) := by
    rw [h9.loc, Function.update_self, l41', l47]
  have hex : Exec Φ W procsHL lb_innerHL t u9 :=
    Exec.seq _ _ _ _ _ e1 (Exec.seq _ _ _ _ _ e2 (Exec.seq _ _ _ _ _ e3 (Exec.seq _ _ _ _ _ e4
      (Exec.seq _ _ _ _ _ e5 (Exec.seq _ _ _ _ _ e6 (Exec.seq _ _ _ _ _ e7
      (Exec.seq _ _ _ _ _ e8 e9)))))))
  have a9 : u9.arr = u6.arr := by rw [h9.arr, h8.arr, h7.arr]
  have q9 : ∀ i, NR ≤ i → i ≠ 40 → i ≠ 41 → i ≠ 47 → u9.loc i = u6.loc i := by
    intro i _ a1 a2 a3
    rw [h9.loc, Function.update_of_ne a2, h8.loc, Function.update_of_ne a3, h7.loc,
      Function.update_of_ne a1]
  refine ⟨u9, hex, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lb_lay_congr lay6 (by rw [q9 _ (by decide) (by decide) (by decide) (by decide)])
      (by rw [q9 _ (by decide) (by decide) (by decide) (by decide)])
      (by rw [q9 _ (by decide) (by decide) (by decide) (by decide)])
      (by rw [q9 _ (by decide) (by decide) (by decide) (by decide)])
      (by intro j _; rw [a9])
  · intro c'
    rw [a9, fam6 _ (by have := c'.isLt; omega), a5, Function.update_self]
    by_cases hcc : c'.val = k
    · rw [show (lev + 1) * Φ.m + c'.val = (lev + 1) * Φ.m + k by rw [hcc], Function.update_self]
      have : c' = c := Fin.ext (by rw [hcc, hc, hj])
      subst this
      rw [if_pos (Or.inr ⟨hcr, by omega⟩)]
    · rw [Function.update_of_ne (by omega), hfam c']
      refine if_congr ?_ rfl rfl
      have : c'.val < k ↔ c'.val < k + 1 := by omega
      rw [this]
  · intro i hi
    have hi' : i < (lev + 1 + 1) * Φ.m := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [a9, fam6 i hi', a5, Function.update_self, Function.update_of_ne (by omega)]
    · rw [a9, (ts6 i hi).1, a5, Function.update_of_ne (by decide)]
    · rw [a9, (ts6 i hi).2, a5, Function.update_of_ne (by decide)]
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    have hNR : NR ≤ i := by unfold NR; omega
    rw [q9 i hNR (by omega) (by omega) (by omega), loc6 i hNR]
    exact q5 i (by omega) (by unfold VLEV; omega) (by unfold VC0; omega) (by unfold VL; omega)
  · rw [f41]; exact mul_pos h41 (by omega)
  · rw [f40, f41, ← hr]
    have hp : (0 : ℝ) < R1v := by exact_mod_cast p1
    have hq : (0 : ℝ) < (R1v : ℝ) - R0v := by
      have : (R0v : ℝ) < R1v := by exact_mod_cast hlt
      linarith
    have h41r : (0 : ℝ) < t.loc 41 := by exact_mod_cast h41
    push_cast
    field_simp
  · rw [f40]; exact m1
  · rw [f41]; exact le_trans (le_abs_self _) m2
  · rw [h9.depth, h8.depth, h7.depth, dep6, h5.depth, h4.depth, h3.depth, h2.depth, h1.depth]
  · rw [h9.ops, h8.ops, h7.ops]
    have : u5.ops = t.ops + 5 := by rw [h5.ops, h4.ops, h3.ops, h2.ops, h1.ops]
    have h6' : u6.ops ≤ u5.ops + lb_cRj Lb E c₀ T j := ops6
    omega
  · rw [h9.oracle, h8.oracle, h7.oracle]
    have : u5.oracle = t.oracle := by
      rw [h5.oracle, h4.oracle, h3.oracle, h2.oracle, h1.oracle]
    have h6' : u6.oracle ≤ u5.oracle + lb_cRj Lb E c₀ T j := or6
    omega
end loop
end CountingLLL.DetCount.HL
end

section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP
section loop2
variable {Φ : CSP}
noncomputable def lb_Gk (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (T : Finset (Fin Φ.m)) (k : ℕ) :
    Finset (Fin (Φ.ell E c₀ T)) :=
  Finset.univ.filter (fun j => (Φ.enumRest E c₀ T j).val < k)
theorem lb_Gk_zero (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (T : Finset (Fin Φ.m)) :
    lb_Gk E c₀ T 0 = ∅ := by
  unfold lb_Gk; ext j; simp
theorem lb_Gk_m (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (T : Finset (Fin Φ.m)) :
    lb_Gk E c₀ T Φ.m = Finset.univ := by
  unfold lb_Gk; ext j; simp
theorem lb_Gk_succ_of {E : Finset (Fin Φ.m)} {c₀ : Fin Φ.m} {T : Finset (Fin Φ.m)} {k : ℕ}
    {j : Fin (Φ.ell E c₀ T)} (hj : (Φ.enumRest E c₀ T j).val = k) :
    lb_Gk E c₀ T (k + 1) = insert j (lb_Gk E c₀ T k) ∧ j ∉ lb_Gk E c₀ T k := by
  refine ⟨?_, by unfold lb_Gk; simp [hj]⟩
  unfold lb_Gk; ext j'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h
    by_cases h' : (Φ.enumRest E c₀ T j').val = k
    · left
      exact (lb_enumRest_strictMono E c₀ T).injective (Fin.ext (by rw [h', hj]))
    · right; omega
  · rintro (rfl | h) <;> omega
theorem lb_Gk_succ_not {E : Finset (Fin Φ.m)} {c₀ : Fin Φ.m} {T : Finset (Fin Φ.m)} {k : ℕ}
    (h : ∀ j, (Φ.enumRest E c₀ T j).val ≠ k) : lb_Gk E c₀ T (k + 1) = lb_Gk E c₀ T k := by
  unfold lb_Gk; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have := h j; omega
def lb_childBody : Stmt := seqs [.add 23 17 22, .aload 24 ATS 23, .aload 26 ARS 23, .add 27 24 26,
  ifPos 27 (ifNe 22 37 lb_innerHL .skip) .skip]
theorem lb_childLoopHL_eq : childLoopHL = .seq (.sub 46 VL VT) (forUp 22 VM lb_childBody) := rfl
theorem lb_pow_sum_mono {A : ℤ} (hA : 0 ≤ A) {a b : ℕ} (h : a ≤ b) : A * 2 ^ a ≤ A * 2 ^ b :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hA
end loop2
section loop3
variable {Φ : CSP} {W : ℕ} {procs : List Stmt}
theorem lb_skip_case {S : Stmt} (w : St) (hz : w.loc VZ = 0)
    (h : w.loc 27 ≤ 0 ∨ w.loc 22 = w.loc 37) :
    ∃ n, n ≤ 3 ∧ Exec Φ W procs (ifPos 27 (ifNe 22 37 S .skip) .skip) w
      { w with ops := w.ops + n } := by
  by_cases h27 : w.loc 27 ≤ 0
  · refine ⟨1, by omega, ?_⟩
    exact Exec.iteF VZ 27 _ _ w w (by decide) (by decide) (by rw [hz]; omega) (Exec.skip w)
  · have h2 : w.loc 22 = w.loc 37 := h.resolve_left h27
    refine ⟨3, le_rfl, ?_⟩
    have := lb_ifNe_eq (Φ := Φ) (W := W) (procs := procs) (S := S) (by decide) (by decide) h2
      (Exec.skip w)
    exact Exec.iteT VZ 27 _ _ w _ (by decide) (by decide) (by rw [hz]; omega) this
end loop3
section loop4
variable {Φ : CSP}
set_option maxHeartbeats 2000000 in
theorem lb_childLoop_run (hΦ : Φ.Condition11) {W Lt Lb lev : ℕ} {E T : Finset (Fin Φ.m)}
    {c₀ : Fin Φ.m}
    (hRS : RhatSpec Φ W Lt (Lb - T.card))
    (hTE : T ⊆ E) (hRE : Φ.rejected E c₀ T ⊆ E) (hc₀T : c₀ ∈ T) (hTLb : T.card ≤ Lb)
    (hlevLt : lev + Lb ≤ Lt) (hcap : capBits Φ Lt ≤ W)
    (s : St) (hLay : Lay Φ s)
    (hF : SetAt Φ s AFAM (lev + 1) (Φ.free E c₀ T))
    (hT : SetAt Φ s ATS lev T) (hR : SetAt Φ s ARS lev (Φ.rejected E c₀ T))
    (h17 : s.loc 17 = ((lev * Φ.m : ℕ) : ℤ)) (h37 : s.loc 37 = (c₀.val : ℤ))
    (h44 : s.loc 44 = ((lev + 1 : ℕ) : ℤ)) (h45 : s.loc 45 = (((lev + 1) * Φ.m : ℕ) : ℤ))
    (hVL : s.loc VL = Lb) (hVT : s.loc VT = T.card)
    (hdep : s.depth + (Lb + 2) * DP Φ < 2 ^ W)
    (h41 : 0 < s.loc 41) (A : ℤ) (hA : |s.loc 40| ≤ A) (hA' : s.loc 41 ≤ A)
    (hbits : A * 2 ^ (∑ j, (lb_cRj Lb E c₀ T j + 1)) < 2 ^ W) :
    ∃ s', Exec Φ W procsHL childLoopHL s s' ∧ Lay Φ s' ∧
      (∀ i < (lev + 1) * Φ.m, s'.arr AFAM i = s.arr AFAM i ∧ s'.arr ATS i = s.arr ATS i ∧
        s'.arr ARS i = s.arr ARS i) ∧
      s'.loc 38 = s.loc 38 ∧ s'.loc 39 = s.loc 39 ∧
      0 < s'.loc 41 ∧
      ((s'.loc 40 : ℝ) / (s'.loc 41 : ℝ) =
        (s.loc 40 : ℝ) / (s.loc 41 : ℝ) * ∏ j, (1 / (1 - lb_rj Lb E c₀ T j))) ∧
      |s'.loc 40| ≤ A * 2 ^ (∑ j, lb_cRj Lb E c₀ T j) ∧
      s'.loc 41 ≤ A * 2 ^ (∑ j, (lb_cRj Lb E c₀ T j + 1)) ∧
      s'.depth = s.depth ∧ s'.ops ≤ s.ops + 14 * Φ.m + 3 + ∑ j, (lb_cRj Lb E c₀ T j + 13) ∧
      s'.oracle ≤ s.oracle + ∑ j, lb_cRj Lb E c₀ T j := by
  have hT1 : 1 ≤ T.card := Finset.card_pos.mpr ⟨c₀, hc₀T⟩
  have hm0 : 0 < Φ.m := Fin.pos c₀
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) hA
  have hidx : (lev + 2) * Φ.m + 2 ≤ idxB Φ Lt := lb_idx_le (by omega)
  have me1 : (lev + 2) * Φ.m = (lev + 1) * Φ.m + Φ.m := by ring
  have me2 : (lev + 1) * Φ.m = lev * Φ.m + Φ.m := by ring
  have bnd : ∀ x : ℕ, x ≤ idxB Φ Lt → bl (x : ℤ) ≤ W := fun x hx =>
    lb_bl_le_of_nat (N := idxB Φ Lt) hx (lb_idx_lt hcap le_rfl)
  have hLbi : Lb - T.card ≤ idxB Φ Lt := by
    unfold idxB
    have := Nat.le_mul_of_pos_right (Lt + 4) (Nat.one_le_pow 4 (Φ.m + Φ.n + 4) (by omega)); omega
  obtain ⟨s1, e1, h1⟩ := lb_st_sub (Φ := Φ) (W := W) (procs := procsHL) 46 VL VT s (by decide)
    (by decide) (by decide) (by
      rw [hVL, hVT, ← Nat.cast_sub hTLb]; exact bnd _ hLbi)
  have l46 : s1.loc 46 = ((Lb - T.card : ℕ) : ℤ) := by
    rw [h1.loc, Function.update_self, hVL, hVT, Nat.cast_sub hTLb]
  have q1 : ∀ i, i ≠ 46 → s1.loc i = s.loc i := by
    intro i hi; rw [h1.loc, Function.update_of_ne hi]
  have hm1 : s1.loc VM = Φ.m := by rw [q1 VM (by decide)]; exact hLay.m
  obtain ⟨sF, ⟨layF, lowF, famF, locF, p41F, ratF, b40F, b41F, depF, opsF, orF⟩, -, hloop⟩ :=
    lb_forUp_rule (Φ := Φ) (W := W) (procs := procsHL) 22 VM (by decide) (by decide) (by decide)
    lb_childBody Φ.m
    (fun k t => Lay Φ t ∧
      (∀ i < (lev + 1) * Φ.m, t.arr AFAM i = s.arr AFAM i ∧ t.arr ATS i = s.arr ATS i ∧
        t.arr ARS i = s.arr ARS i) ∧
      (∀ c : Fin Φ.m, t.arr AFAM ((lev + 1) * Φ.m + c.val) =
        if c ∈ Φ.free E c₀ T ∨ (c ∈ Φ.rest E c₀ T ∧ c.val < k) then 1 else 0) ∧
      (∀ i, i ∈ [17, 37, 38, 39, 44, 45, 46] → t.loc i = s1.loc i) ∧
      0 < t.loc 41 ∧
      ((t.loc 40 : ℝ) / (t.loc 41 : ℝ) =
        (s.loc 40 : ℝ) / (s.loc 41 : ℝ) * ∏ j ∈ lb_Gk E c₀ T k, (1 / (1 - lb_rj Lb E c₀ T j))) ∧
      |t.loc 40| ≤ A * 2 ^ (∑ j ∈ lb_Gk E c₀ T k, lb_cRj Lb E c₀ T j) ∧
      t.loc 41 ≤ A * 2 ^ (∑ j ∈ lb_Gk E c₀ T k, (lb_cRj Lb E c₀ T j + 1)) ∧
      t.depth = s.depth ∧
      t.ops ≤ s1.ops + 1 + 13 * k + ∑ j ∈ lb_Gk E c₀ T k, (lb_cRj Lb E c₀ T j + 13) ∧
      t.oracle ≤ s.oracle + ∑ j ∈ lb_Gk E c₀ T k, lb_cRj Lb E c₀ T j)
    s1 hm1 (lb_idx_lt hcap (by omega))
    (by
      simp only [tick_loc, setLoc_loc, tick_arr, setLoc_arr, tick_depth, setLoc_depth,
        tick_ops, setLoc_ops, tick_oracle, setLoc_oracle, lb_Gk_zero, Finset.prod_empty,
        Finset.sum_empty, pow_zero, mul_one, add_zero, mul_zero]
      refine ⟨lb_lay_congr hLay ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [tick_loc, setLoc_loc, Function.update_of_ne (by decide), q1 _ (by decide)]
      · rw [tick_loc, setLoc_loc, Function.update_of_ne (by decide), q1 _ (by decide)]
      · rw [tick_loc, setLoc_loc, Function.update_of_ne (by decide), q1 _ (by decide)]
      · rw [tick_loc, setLoc_loc, Function.update_of_ne (by decide), q1 _ (by decide)]
      · intro j _; rw [tick_arr, setLoc_arr, h1.arr]
      · intro i _; rw [h1.arr]; exact ⟨rfl, rfl, rfl⟩
      · intro c; rw [h1.arr, hF c]
        refine if_congr ?_ rfl rfl
        simp
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rw [Function.update_of_ne (by omega)]
      · rw [Function.update_of_ne (by decide), q1 _ (by decide)]; exact h41
      · rw [Function.update_of_ne (by decide), q1 _ (by decide),
          Function.update_of_ne (by decide), q1 _ (by decide)]
      · rw [Function.update_of_ne (by decide), q1 _ (by decide)]; exact hA
      · rw [Function.update_of_ne (by decide), q1 _ (by decide)]; exact hA'
      · rw [h1.depth]
      · omega
      · rw [h1.oracle])
    (by
      rintro k hk t0 ⟨lay0, low0, fam0, loc0, p41, rat0, b40, b41, dep0, ops0, or0⟩ h22 hn
      let c : Fin Φ.m := ⟨k, hk⟩
      have l17 : t0.loc 17 = ((lev * Φ.m : ℕ) : ℤ) := by
        rw [loc0 17 (by decide), q1 17 (by decide), h17]
      have lz : t0.loc VZ = 0 := lay0.z
      have lo : t0.loc VO = 1 := lay0.o
      have hidx1 : lev * Φ.m + k < (lev + 1) * Φ.m := by omega
      obtain ⟨w1, f1, g1⟩ := lb_st_add (Φ := Φ) (W := W) (procs := procsHL) 23 17 22 t0 (by decide)
        (by decide) (by decide) (by
          rw [l17, h22]; have := bnd (lev * Φ.m + k) (by omega); push_cast at this ⊢; exact this)
      have l23 : w1.loc 23 = ((lev * Φ.m + k : ℕ) : ℤ) := by
        rw [g1.loc, Function.update_self, l17, h22]; push_cast; ring
      obtain ⟨w2, f2, g2⟩ := lb_st_aload (Φ := Φ) (W := W) (procs := procsHL) 24 ATS 23 w1
        (by decide) (by decide) (by decide) (by decide) (by rw [l23]; exact Int.natCast_nonneg _)
      have l23b : w2.loc 23 = ((lev * Φ.m + k : ℕ) : ℤ) := by
        rw [g2.loc, Function.update_of_ne (by decide), l23]
      obtain ⟨w3, f3, g3⟩ := lb_st_aload (Φ := Φ) (W := W) (procs := procsHL) 26 ARS 23 w2
        (by decide) (by decide) (by decide) (by decide) (by rw [l23b]; exact Int.natCast_nonneg _)
      have v24 : w3.loc 24 = if c ∈ T then 1 else 0 := by
        rw [g3.loc, Function.update_of_ne (by decide), g2.loc, Function.update_self, l23,
          g1.arr, Int.toNat_natCast, (low0 _ hidx1).2.1]
        exact hT c
      have v26 : w3.loc 26 = if c ∈ Φ.rejected E c₀ T then 1 else 0 := by
        rw [g3.loc, Function.update_self, l23b, g2.arr, g1.arr, Int.toNat_natCast,
          (low0 _ hidx1).2.2]
        exact hR c
      obtain ⟨w4, f4, g4⟩ := lb_st_add (Φ := Φ) (W := W) (procs := procsHL) 27 24 26 w3 (by decide)
        (by decide) (by decide) (by
          rw [v24, v26]
          split_ifs
          · exact bnd 2 (by omega)
          · exact bnd 1 (by omega)
          · exact bnd 1 (by omega)
          · exact bnd 0 (by omega))
      have q4 : ∀ i, i ≠ 23 → i ≠ 24 → i ≠ 26 → i ≠ 27 → w4.loc i = t0.loc i := by
        intro i a1 a2 a3 a4
        rw [g4.loc, Function.update_of_ne a4, g3.loc, Function.update_of_ne a3, g2.loc,
          Function.update_of_ne a2, g1.loc, Function.update_of_ne a1]
      have a4 : w4.arr = t0.arr := by rw [g4.arr, g3.arr, g2.arr, g1.arr]
      have v27 : w4.loc 27 = (if c ∈ T then 1 else 0) + (if c ∈ Φ.rejected E c₀ T then 1 else 0) := by
        rw [g4.loc, Function.update_self, v24, v26]
      have hb4 : Exec Φ W procsHL (seqs [.add 23 17 22, .aload 24 ATS 23, .aload 26 ARS 23,
          .add 27 24 26]) t0 w4 :=
        Exec.seq _ _ _ _ _ f1 (Exec.seq _ _ _ _ _ f2 (Exec.seq _ _ _ _ _ f3 f4))
      have hexb : ∀ X, Exec Φ W procsHL (ifPos 27 (ifNe 22 37 lb_innerHL .skip) .skip) w4 X →
          Exec Φ W procsHL lb_childBody t0 X := by
        intro X hX
        exact Exec.seq _ _ _ _ _ f1 (Exec.seq _ _ _ _ _ f2 (Exec.seq _ _ _ _ _ f3
          (Exec.seq _ _ _ _ _ f4 hX)))
      have ops4 : w4.ops = t0.ops + 4 := by rw [g4.ops, g3.ops, g2.ops, g1.ops]
      have lay4 : Lay Φ w4 := lb_lay_congr lay0 (q4 _ (by decide) (by decide) (by decide) (by decide))
        (q4 _ (by decide) (by decide) (by decide) (by decide))
        (q4 _ (by decide) (by decide) (by decide) (by decide))
        (q4 _ (by decide) (by decide) (by decide) (by decide)) (by intro j _; rw [a4])
      by_cases hcr : c ∈ Φ.rest E c₀ T
      · 
        obtain ⟨j, hj⟩ := lb_enumRest_surj hcr
        have hjk : (Φ.enumRest E c₀ T j).val = k := by rw [hj]
        obtain ⟨hGs, hjG⟩ := lb_Gk_succ_of hjk
        have hne : c ≠ c₀ := ((lb_mem_rest_iff hTE hRE c).mp hcr).1
        have hTR : c ∈ T ∨ c ∈ Φ.rejected E c₀ T := ((lb_mem_rest_iff hTE hRE c).mp hcr).2
        have h27 : 0 < w4.loc 27 := by
          rw [v27]; rcases hTR with h | h <;> simp [h] <;> split_ifs <;> omega
        have h2237 : w4.loc 22 ≠ w4.loc 37 := by
          rw [q4 22 (by decide) (by decide) (by decide) (by decide),
            q4 37 (by decide) (by decide) (by decide) (by decide), h22,
            loc0 37 (by decide), q1 37 (by decide), h37]
          intro h; apply hne; exact Fin.ext (by exact_mod_cast h)
        have sumle : ∑ j' ∈ lb_Gk E c₀ T k, (lb_cRj Lb E c₀ T j' + 1) + (lb_cRj Lb E c₀ T j + 1) ≤
            ∑ j', (lb_cRj Lb E c₀ T j' + 1) := by
          have e := Finset.sum_insert (s := lb_Gk E c₀ T k) (f := fun j' => lb_cRj Lb E c₀ T j' + 1) hjG
          have e2 := Finset.sum_le_sum_of_subset (f := fun j' => lb_cRj Lb E c₀ T j' + 1)
            (Finset.subset_univ (insert j (lb_Gk E c₀ T k)))
          omega
        have sumle0 : ∑ j' ∈ lb_Gk E c₀ T k, lb_cRj Lb E c₀ T j' + lb_cRj Lb E c₀ T j ≤
            ∑ j', (lb_cRj Lb E c₀ T j' + 1) := by
          have : ∑ j' ∈ lb_Gk E c₀ T k, lb_cRj Lb E c₀ T j' ≤ ∑ j' ∈ lb_Gk E c₀ T k, (lb_cRj Lb E c₀ T j' + 1) :=
            Finset.sum_le_sum (fun _ _ => Nat.le_succ _)
          omega
        obtain ⟨t', ei, layi, fami, lowi, loci, p41i, rati, b40i, b41i, depi, opsi, ori⟩ :=
          lb_inner_run (lev := lev) hΦ hRS hTE hRE (by omega) hcap k hk j hjk w4 lay4
            (by intro c'; rw [a4]; exact fam0 c')
            (by rw [q4 22 (by decide) (by decide) (by decide) (by decide), h22])
            (by rw [q4 44 (by decide) (by decide) (by decide) (by decide),
                  loc0 44 (by decide), q1 44 (by decide), h44])
            (by rw [q4 45 (by decide) (by decide) (by decide) (by decide),
                  loc0 45 (by decide), q1 45 (by decide), h45])
            (by rw [q4 46 (by decide) (by decide) (by decide) (by decide),
                  loc0 46 (by decide), l46])
            (by rw [g4.depth, g3.depth, g2.depth, g1.depth, dep0]
                exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _
                  (show Lb - T.card + 3 ≤ Lb + 2 by omega)) _) hdep)
            (by rw [q4 41 (by decide) (by decide) (by decide) (by decide)]; exact p41)
            (A * 2 ^ (∑ j' ∈ lb_Gk E c₀ T k, lb_cRj Lb E c₀ T j'))
            (A * 2 ^ (∑ j' ∈ lb_Gk E c₀ T k, (lb_cRj Lb E c₀ T j' + 1)))
            (by rw [q4 40 (by decide) (by decide) (by decide) (by decide)]; exact b40)
            (by rw [q4 41 (by decide) (by decide) (by decide) (by decide)]; exact b41)
            (by
              rw [mul_assoc, ← pow_add]
              exact lt_of_le_of_lt (lb_pow_sum_mono hA0 sumle0) hbits)
            (by
              rw [mul_assoc, ← pow_add]
              exact lt_of_le_of_lt (lb_pow_sum_mono hA0 sumle) hbits)
        obtain ⟨n, hn2, eN⟩ := lb_ifNe_ne (Φ := Φ) (W := W) (procs := procsHL) (T := .skip)
          (by decide) (by decide) h2237 ei
        have eI := Exec.iteT VZ 27 _ Stmt.skip w4 _ (by decide) (by decide)
          (by rw [q4 VZ (by decide) (by decide) (by decide) (by decide), lz]; exact h27) eN
        refine ⟨_, hexb _ eI, ?_, ?_, ?_, ?_⟩
        · simp only [St.tick]
          rw [loci 22 (by decide), q4 22 (by decide) (by decide) (by decide) (by decide), h22]
        · simp only [St.tick]; exact layi.m
        · simp only [St.tick]; exact layi.o
        · simp only [St.setLoc, St.tick]
          refine ⟨lb_lay_congr layi ?_ ?_ ?_ ?_ (fun _ _ => rfl), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_⟩
          · dsimp only; rw [Function.update_of_ne (by decide)]
          · dsimp only; rw [Function.update_of_ne (by decide)]
          · dsimp only; rw [Function.update_of_ne (by decide)]
          · dsimp only; rw [Function.update_of_ne (by decide)]
          · intro i hi
            obtain ⟨x1, x2, x3⟩ := lowi i hi
            obtain ⟨y1, y2, y3⟩ := low0 i hi
            rw [x1, x2, x3, a4]; exact ⟨y1, y2, y3⟩
          · intro c'; rw [fami c']
          · intro i hi
            have hi' := hi
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi'
            rw [Function.update_of_ne (by omega), loci i (by
                simp only [List.mem_cons, List.not_mem_nil, or_false]; omega),
              q4 i (by omega) (by omega) (by omega) (by omega), loc0 i hi]
          · rw [Function.update_of_ne (by decide)]; exact p41i
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), rati,
              q4 40 (by decide) (by decide) (by decide) (by decide),
              q4 41 (by decide) (by decide) (by decide) (by decide), rat0, hGs,
              Finset.prod_insert hjG]
            ring
          · rw [Function.update_of_ne (by decide), hGs, Finset.sum_insert hjG]
            refine le_trans b40i (le_of_eq ?_)
            rw [mul_assoc, ← pow_add, add_comm]
          · rw [Function.update_of_ne (by decide), hGs, Finset.sum_insert hjG]
            refine le_trans b41i (le_of_eq ?_)
            rw [mul_assoc, ← pow_add, add_comm]
          · rw [depi, g4.depth, g3.depth, g2.depth, g1.depth, dep0]
          · rw [hGs, Finset.sum_insert hjG]
            omega
          · rw [hGs, Finset.sum_insert hjG]
            have : w4.oracle = t0.oracle := by
              rw [g4.oracle, g3.oracle, g2.oracle, g1.oracle]
            omega
      · 
        have hnj : ∀ j, (Φ.enumRest E c₀ T j).val ≠ k := by
          intro j hj; apply hcr
          have : Φ.enumRest E c₀ T j = c := Fin.ext hj
          rw [← this]; exact lb_enumRest_mem' E c₀ T j
        have hGs := lb_Gk_succ_not hnj
        have hcase : w4.loc 27 ≤ 0 ∨ w4.loc 22 = w4.loc 37 := by
          rw [lb_mem_rest_iff hTE hRE c] at hcr
          by_cases hc0 : c = c₀
          · right
            rw [q4 22 (by decide) (by decide) (by decide) (by decide),
              q4 37 (by decide) (by decide) (by decide) (by decide), h22,
              loc0 37 (by decide), q1 37 (by decide), h37, ← hc0]
          · left
            have : c ∉ T ∧ c ∉ Φ.rejected E c₀ T := by tauto
            rw [v27]; simp [this.1, this.2]
        obtain ⟨n, hn3, eS⟩ := lb_skip_case (Φ := Φ) (W := W) (procs := procsHL) (S := lb_innerHL) w4
          (by rw [q4 VZ (by decide) (by decide) (by decide) (by decide), lz]) hcase
        refine ⟨_, hexb _ eS, ?_, ?_, ?_, ?_⟩
        · simp only; rw [q4 22 (by decide) (by decide) (by decide) (by decide), h22]
        · simp only; rw [q4 VM (by decide) (by decide) (by decide) (by decide), hn]
        · simp only; rw [q4 VO (by decide) (by decide) (by decide) (by decide), lo]
        · simp only [St.setLoc, St.tick]
          refine ⟨lb_lay_congr lay4 ?_ ?_ ?_ ?_ (fun _ _ => rfl), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_⟩
          · dsimp only; rw [Function.update_of_ne (by decide)]
          · dsimp only; rw [Function.update_of_ne (by decide)]
          · dsimp only; rw [Function.update_of_ne (by decide)]
          · dsimp only; rw [Function.update_of_ne (by decide)]
          · intro i hi; rw [a4]; exact low0 i hi
          · intro c'; rw [a4, fam0 c']
            refine if_congr ?_ rfl rfl
            by_cases hcc : c'.val = k
            · have : c' = c := Fin.ext hcc
              subst this
              simp only [hcr, false_and, or_false]
            · have : c'.val < k ↔ c'.val < k + 1 := by omega
              rw [this]
          · intro i hi
            have hi' := hi
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi'
            rw [Function.update_of_ne (by omega), q4 i (by omega) (by omega) (by omega) (by omega),
              loc0 i hi]
          · rw [Function.update_of_ne (by decide), q4 41 (by decide) (by decide) (by decide)
              (by decide)]; exact p41
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              q4 40 (by decide) (by decide) (by decide) (by decide),
              q4 41 (by decide) (by decide) (by decide) (by decide), hGs]; exact rat0
          · rw [Function.update_of_ne (by decide), q4 40 (by decide) (by decide) (by decide)
              (by decide), hGs]; exact b40
          · rw [Function.update_of_ne (by decide), q4 41 (by decide) (by decide) (by decide)
              (by decide), hGs]; exact b41
          · rw [g4.depth, g3.depth, g2.depth, g1.depth, dep0]
          · rw [hGs]; omega
          · rw [hGs, g4.oracle, g3.oracle, g2.oracle, g1.oracle]; exact or0)
  refine ⟨_, by rw [lb_childLoopHL_eq]; exact Exec.seq _ _ _ _ _ e1 hloop, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact lb_lay_congr layF rfl rfl rfl rfl (fun _ _ => rfl)
  · exact lowF
  · show sF.loc 38 = _; rw [locF 38 (by decide), q1 38 (by decide)]
  · show sF.loc 39 = _; rw [locF 39 (by decide), q1 39 (by decide)]
  · exact p41F
  · show (sF.loc 40 : ℝ) / sF.loc 41 = _; rw [ratF, lb_Gk_m]
  · show |sF.loc 40| ≤ _; rw [← lb_Gk_m E c₀ T]; exact b40F
  · show sF.loc 41 ≤ _; rw [← lb_Gk_m E c₀ T]; exact b41F
  · exact depF
  · show sF.ops + (Φ.m + 1) ≤ _
    rw [lb_Gk_m] at opsF; rw [h1.ops] at opsF; omega
  · show sF.oracle ≤ _; rw [← lb_Gk_m E c₀ T]; exact orF
end loop4
end CountingLLL.DetCount.HL
end

section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP
section accum
variable {Φ : CSP} {W : ℕ} {procs : List Stmt}
theorem lb_accum_run (s : St) (h30 : |s.loc 38 * s.loc 41| < 2 ^ W)
    (h31 : |s.loc 40 * s.loc 39| < 2 ^ W)
    (hsum : |s.loc 38 * s.loc 41 + s.loc 40 * s.loc 39| < 2 ^ W)
    (hR1 : |s.loc 39 * s.loc 41| < 2 ^ W) :
    ∃ s', Exec Φ W procs accumHL s s' ∧
      s'.loc R0 = s.loc 38 * s.loc 41 + s.loc 40 * s.loc 39 ∧ s'.loc R1 = s.loc 39 * s.loc 41 ∧
      s'.arr = s.arr ∧ s'.depth = s.depth ∧ s'.oracle = s.oracle ∧ s'.ops = s.ops + 4 ∧
      (∀ i, NR ≤ i → i ≠ 30 → i ≠ 31 → s'.loc i = s.loc i) := by
  obtain ⟨u1, e1, g1⟩ := lb_st_mul (Φ := Φ) (W := W) (procs := procs) 30 38 41 s (by decide)
    (by decide) (by decide) (lb_bl_le_of_abs h30)
  obtain ⟨u2, e2, g2⟩ := lb_st_mul (Φ := Φ) (W := W) (procs := procs) 31 40 39 u1 (by decide)
    (by decide) (by decide) (by
      rw [g1.loc, Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
      exact lb_bl_le_of_abs h31)
  have v30 : u2.loc 30 = s.loc 38 * s.loc 41 := by
    rw [g2.loc, Function.update_of_ne (by decide), g1.loc, Function.update_self]
  have v31 : u2.loc 31 = s.loc 40 * s.loc 39 := by
    rw [g2.loc, Function.update_self, g1.loc, Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]
  obtain ⟨u3, e3, g3⟩ := lb_st_add (Φ := Φ) (W := W) (procs := procs) R0 30 31 u2 (by decide)
    (by decide) (by decide) (by rw [v30, v31]; exact lb_bl_le_of_abs hsum)
  have q3 : ∀ i, i ≠ R0 → i ≠ 30 → i ≠ 31 → u3.loc i = s.loc i := by
    intro i a1 a2 a3
    rw [g3.loc, Function.update_of_ne a1, g2.loc, Function.update_of_ne a3, g1.loc,
      Function.update_of_ne a2]
  obtain ⟨u4, e4, g4⟩ := lb_st_mul (Φ := Φ) (W := W) (procs := procs) R1 39 41 u3 (by decide)
    (by decide) (by decide) (by
      rw [q3 39 (by decide) (by decide) (by decide), q3 41 (by decide) (by decide) (by decide)]
      exact lb_bl_le_of_abs hR1)
  refine ⟨u4, Exec.seq _ _ _ _ _ e1 (Exec.seq _ _ _ _ _ e2 (Exec.seq _ _ _ _ _ e3 e4)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g4.loc, Function.update_of_ne (by decide), g3.loc, Function.update_self, v30, v31]
  · rw [g4.loc, Function.update_self, q3 39 (by decide) (by decide) (by decide),
      q3 41 (by decide) (by decide) (by decide)]
  · rw [g4.arr, g3.arr, g2.arr, g1.arr]
  · rw [g4.depth, g3.depth, g2.depth, g1.depth]
  · rw [g4.oracle, g3.oracle, g2.oracle, g1.oracle]
  · rw [g4.ops, g3.ops, g2.ops, g1.ops]
  · intro i hi a1 a2
    have : i ≠ R1 := by unfold NR at hi; unfold R1; omega
    rw [g4.loc, Function.update_of_ne this, q3 i (by unfold NR at hi; unfold R0; omega) a1 a2]
end accum
variable (Φ : CSP)
theorem lb_leafAsg_pos (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (T : Finset (Fin Φ.m)) :
    1 ≤ leafAsg Φ E c₀ T := by
  unfold leafAsg
  exact Finset.one_le_prod' (fun v _ => by have := Φ.two_le_q v; omega)
set_option maxHeartbeats 2000000 in
theorem leafB_spec (hΦ : Φ.Condition11) (W Lt Lb : ℕ) : LeafBSpec Φ W Lt Lb := by
  intro E T c₀ lev h s hLay hE hT hR hTT hTLb hc₀ hLb1 hVLEV hVC0 hVL hVT h17 h37 h39 h38 h39b
    h40 h4041 h41 h41A hrat hlevLt hcap hW hdep hRS
  obtain ⟨hRE, -, hTE, hc₀T⟩ := rejected_props Φ hTT
  have hT1 : 1 ≤ T.card := Finset.card_pos.mpr ⟨c₀, hc₀T⟩
  have hm0 : 0 < Φ.m := Fin.pos c₀
  have hTm : T.card ≤ Φ.m := by
    have := Finset.card_le_univ T; simpa using this
  have hA1 := lb_leafAsg_pos Φ E c₀ T
  set A := leafAsg Φ E c₀ T with hAdef
  set S0 := ∑ j, lb_cRj Lb E c₀ T j with hS0
  set S1 := ∑ j, (lb_cRj Lb E c₀ T j + 1) with hS1
  have hS01 : S0 ≤ S1 := Finset.sum_le_sum (fun _ _ => Nat.le_succ _)
  have hLC : A + S1 + 1 ≤ leafCost Φ Lb E c₀ T := by
    have e1 : S1 ≤ ∑ j : Fin (Φ.ell E c₀ T), (costR Φ (Lb - T.card)
        (Φ.prefixFam (Φ.free E c₀ T) (Φ.enumRest E c₀ T) j) (Φ.enumRest E c₀ T j) +
          256 * (Φ.m + 1)) :=
      Finset.sum_le_sum (fun j _ => by unfold lb_cRj; omega)
    have hP : 1 ≤ (Φ.m + Φ.n + 2) ^ 4 * (Φ.kmax + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e2 : A + 1 ≤ 256 * (Φ.m + Φ.n + 2) ^ 4 * (Φ.kmax + 1) * A := by
      have : 256 * A ≤ 256 * (Φ.m + Φ.n + 2) ^ 4 * (Φ.kmax + 1) * A := by
        rw [mul_assoc 256, mul_assoc 256]
        exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left A hP)
      omega
    unfold leafCost; rw [← hAdef]; omega
  have hpowA : (A : ℤ) ≤ 2 ^ A := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hKey : (2 : ℤ) ^ h * A * 2 ^ S1 * 2 ≤ 2 ^ (h + leafCost Φ Lb E c₀ T) := by
    calc (2 : ℤ) ^ h * A * 2 ^ S1 * 2 ≤ 2 ^ h * 2 ^ A * 2 ^ S1 * 2 := by gcongr
      _ = 2 ^ (h + A + S1 + 1) := by rw [pow_add, pow_add, pow_add, pow_one]
      _ ≤ 2 ^ (h + leafCost Φ Lb E c₀ T) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hKW : (2 : ℤ) ^ (h + leafCost Φ Lb E c₀ T) < 2 ^ W :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have h40A : |s.loc 40| ≤ A := by rw [abs_of_nonneg h40]; omega
  obtain ⟨s1, e1, l40, fr1, arr1, raw1, dep1, or1, ops1⟩ :=
    lb_sign_run (Φ := Φ) (W := W) (procs := procsHL) s T.card hT1 hVT hLay.z hLay.o
      (lb_idx_lt hcap (by unfold idxB; have := Nat.one_le_pow 4 (Φ.m + Φ.n + 4) (by omega); nlinarith))
      (lt_of_le_of_lt h40A (lt_of_le_of_lt hpowA (pow_lt_pow_right₀ (by norm_num) (by omega))))
  obtain ⟨s2, e2, famS2, l44, l45, fr2, arrj2, low2, raw2, dep2, or2, ops2⟩ :=
    lb_childFam_run (Φ := Φ) (W := W) (procs := procsHL) s1 lev E T (Φ.rejected E c₀ T)
      (Φ.free E c₀ T) (fun c => lb_mem_free_iff c) hm0
      (by rw [fr1 _ (by decide) (by decide) (by decide) (by decide)]; exact hVLEV)
      (by rw [fr1 _ (by decide) (by decide) (by decide) (by decide)]; exact hLay.m)
      (by rw [fr1 _ (by decide) (by decide) (by decide) (by decide)]; exact hLay.z)
      (by rw [fr1 _ (by decide) (by decide) (by decide) (by decide)]; exact hLay.o)
      (by rw [fr1 _ (by decide) (by decide) (by decide) (by decide)]; exact h17)
      (by intro c; rw [arr1]; exact hE c) (by intro c; rw [arr1]; exact hT c)
      (by intro c; rw [arr1]; exact hR c)
      (lb_idx_lt hcap (lb_idx_le (by omega)))
  have f2 : ∀ i, (i < 22 ∨ 28 < i) → i ≠ 44 → i ≠ 45 → i ≠ 40 → i ≠ 42 → i ≠ 43 →
      s2.loc i = s.loc i := by
    intro i hi a1 a2 a3 a4 a5
    rw [fr2 i hi a1 a2, fr1 i a3 a4 a5 (by omega)]
  have lay2 : Lay Φ s2 := lb_lay_congr hLay
    (f2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (f2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (f2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (f2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by intro j hj; rw [arrj2 j (by unfold AFAM; omega), arr1])
  have l40' : s2.loc 40 = (-1) ^ (T.card - 1) * s.loc 40 := by
    rw [fr2 40 (by decide) (by decide) (by decide), l40]
  have l41' : s2.loc 41 = s.loc 41 := by
    rw [fr2 41 (by decide) (by decide) (by decide), fr1 41 (by decide) (by decide) (by decide)
      (by decide)]
  have habs40 : |s2.loc 40| = |s.loc 40| := by
    rw [l40', abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  obtain ⟨s3, e3, lay3, low3, l38, l39, p41, rat3, b40, b41, dep3, ops3, or3⟩ :=
    lb_childLoop_run (Φ := Φ) hΦ (hRS (Lb - T.card) (by omega)) hTE hRE hc₀T hTLb hlevLt hcap s2
      lay2 famS2 (by intro c; rw [arrj2 ATS (by decide), arr1]; exact hT c)
      (by intro c; rw [arrj2 ARS (by decide), arr1]; exact hR c)
      (by rw [f2 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)];
          exact h17)
      (by rw [f2 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)];
          exact h37)
      l44 l45
      (by rw [f2 VL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)];
          exact hVL)
      (by rw [f2 VT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)];
          exact hVT)
      (by rw [dep2, dep1]; exact hdep) (by rw [l41']; exact h41) A
      (by rw [habs40]; exact h40A) (by rw [l41']; exact h41A)
      (by
        calc (A : ℤ) * 2 ^ S1 ≤ 2 ^ h * A * 2 ^ S1 * 2 := by
              have : (1 : ℤ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
              have h0 : (0 : ℤ) ≤ A * 2 ^ S1 := by positivity
              have h2 : (A : ℤ) * 2 ^ S1 * 1 ≤ A * 2 ^ S1 * (2 ^ h * 2) :=
                mul_le_mul_of_nonneg_left (by linarith) h0
              linarith [show (2 : ℤ) ^ h * A * 2 ^ S1 * 2 = A * 2 ^ S1 * (2 ^ h * 2) by ring]
          _ < 2 ^ W := lt_of_le_of_lt hKey hKW)
  have v38 : s3.loc 38 = s.loc 38 := by
    rw [l38, f2 38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  have v39 : s3.loc 39 = s.loc 39 := by
    rw [l39, f2 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  have hh0 : (0 : ℤ) < 2 ^ h := by positivity
  have hS0' : (A : ℤ) * 2 ^ S0 ≤ A * 2 ^ S1 := lb_pow_sum_mono (by positivity) hS01
  have B1 : |s3.loc 38 * s3.loc 41| ≤ 2 ^ h * A * 2 ^ S1 := by
    rw [abs_mul, v38, abs_of_pos p41, mul_assoc]
    exact mul_le_mul h38 b41 (le_of_lt p41) (le_of_lt hh0)
  have B2 : |s3.loc 40 * s3.loc 39| ≤ 2 ^ h * A * 2 ^ S1 := by
    rw [abs_mul, v39, abs_of_pos h39, mul_comm, mul_assoc]
    exact mul_le_mul h39b (le_trans b40 hS0') (abs_nonneg _) (le_of_lt hh0)
  have B3 : |s3.loc 39 * s3.loc 41| ≤ 2 ^ h * A * 2 ^ S1 := by
    rw [abs_mul, v39, abs_of_pos h39, abs_of_pos p41, mul_assoc]
    exact mul_le_mul h39b b41 (le_of_lt p41) (le_of_lt hh0)
  have B4 : |s3.loc 38 * s3.loc 41 + s3.loc 40 * s3.loc 39| ≤ 2 ^ h * A * 2 ^ S1 * 2 :=
    le_trans (abs_add_le _ _) (by linarith)
  have hK0 : (0 : ℤ) ≤ 2 ^ h * A * 2 ^ S1 := by positivity
  obtain ⟨s4, e4, r0, r1, arr4, dep4, or4, ops4, fr4⟩ :=
    lb_accum_run (Φ := Φ) (W := W) (procs := procsHL) s3
      (lt_of_le_of_lt B1 (by linarith)) (lt_of_le_of_lt B2 (by linarith))
      (lt_of_le_of_lt B4 (by linarith)) (lt_of_le_of_lt B3 (by linarith))
  refine ⟨s4, Exec.seq _ _ _ _ _ e1 (Exec.seq _ _ _ _ _ e2 (Exec.seq _ _ _ _ _ e3 e4)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r1]; exact mul_pos (by rw [v39]; exact h39) p41
  · rw [r0, r1, v38, v39]
    have hq : (s3.loc 40 : ℝ) / s3.loc 41 = (-1) ^ (T.card - 1) * Φ.treeCoeff E c₀ T *
        ∏ j : Fin (Φ.ell E c₀ T), 1 / (1 - Φ.rhat (Lb - T.card)
          (Φ.prefixFam (Φ.free E c₀ T) (Φ.enumRest E c₀ T) j) (Φ.enumRest E c₀ T j)) := by
      rw [rat3, l40', l41', ← hrat]; unfold lb_rj; push_cast; ring
    have p39 : (0 : ℝ) < s.loc 39 := by exact_mod_cast h39
    have p41r : (0 : ℝ) < s3.loc 41 := by exact_mod_cast p41
    unfold leafTerm; rw [← hq]
    push_cast
    field_simp
  · rw [r0]; exact le_trans B4 hKey
  · rw [r1]; exact le_trans (le_abs_self _) (le_trans B3 (by linarith))
  · exact lb_lay_congr lay3 (fr4 _ (by decide) (by decide) (by decide))
      (fr4 _ (by decide) (by decide) (by decide)) (fr4 _ (by decide) (by decide) (by decide))
      (fr4 _ (by decide) (by decide) (by decide)) (fun j _ => by rw [arr4])
  · intro i hi
    obtain ⟨x1, x2, x3⟩ := low3 i hi
    rw [arr4, x1, x2, x3, low2 i hi, arrj2 ATS (by decide), arrj2 ARS (by decide), arr1]
    exact ⟨rfl, rfl, rfl⟩
  · rw [dep4, dep3, dep2, dep1]
  · have e5 : ∑ j : Fin (Φ.ell E c₀ T), (lb_cRj Lb E c₀ T j + 13) ≤
        ∑ j : Fin (Φ.ell E c₀ T), (costR Φ (Lb - T.card)
          (Φ.prefixFam (Φ.free E c₀ T) (Φ.enumRest E c₀ T) j) (Φ.enumRest E c₀ T j) +
            64 * (Φ.m + 1)) :=
      Finset.sum_le_sum (fun j _ => by unfold lb_cRj; omega)
    have e6 : 30 * Φ.m + 17 ≤ 64 * (Φ.m + Φ.n + 2) ^ 2 := by
      have h := Nat.mul_le_mul (show Φ.m + 2 ≤ Φ.m + Φ.n + 2 by omega)
        (show 2 ≤ Φ.m + Φ.n + 2 by omega)
      rw [sq]; omega
    omega
  · rw [or4]
    have : s2.oracle = s.oracle := by rw [or2, or1]
    have e7 : S0 = ∑ j : Fin (Φ.ell E c₀ T), costR Φ (Lb - T.card)
        (Φ.prefixFam (Φ.free E c₀ T) (Φ.enumRest E c₀ T) j) (Φ.enumRest E c₀ T j) := rfl
    omega
theorem lb_ops_arith (X K A : ℕ) (hX : 2 ≤ X) (hK : 1 ≤ K) (hA : 1 ≤ A) :
    1 + 40 * X ^ 2 + 40 * X ^ 2 * K + 64 * A * X * K + 64 * X ^ 2 + 128 * X ^ 4 ≤
      256 * X ^ 4 * K * A := by
  have h2 : 4 ≤ X ^ 2 := by nlinarith
  have h4 : 4 * X ^ 2 ≤ X ^ 4 := by nlinarith
  have h3 : 8 * X ≤ X ^ 4 := by nlinarith
  have hKA : 1 ≤ K * A := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have q1 : X ^ 4 ≤ X ^ 4 * (K * A) := Nat.le_mul_of_pos_right _ hKA
  have q2 : X ^ 2 * K ≤ X ^ 2 * (K * A) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hA)
  have q3 : X ^ 2 * (K * A) * 4 ≤ X ^ 4 * (K * A) := by nlinarith
  have q4 : X * (K * A) * 8 ≤ X ^ 4 * (K * A) := by nlinarith
  have e1 : 256 * X ^ 4 * K * A = 256 * (X ^ 4 * (K * A)) := by ring
  have e2 : 64 * A * X * K = 64 * (X * (K * A)) := by ring
  have e3 : 40 * X ^ 2 * K = 40 * (X ^ 2 * K) := by ring
  have hQ : 1 ≤ X ^ 4 * (K * A) := le_trans (by nlinarith) q1
  omega
theorem lb_or_arith (X K A m : ℕ) (hm : m + 1 ≤ X) (hK : 1 ≤ K) :
    A * (m + 1) ≤ 256 * X ^ 4 * K * A := by
  have hX : X ≤ X ^ 4 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have : m + 1 ≤ 256 * X ^ 4 * K := by
    have := Nat.le_mul_of_pos_right (X ^ 4) hK
    nlinarith
  calc A * (m + 1) ≤ A * (256 * X ^ 4 * K) := Nat.mul_le_mul_left _ this
    _ = 256 * X ^ 4 * K * A := by ring
theorem lb_prob_free_pos (hΦ : Φ.Condition11) (S : Finset (Fin Φ.m)) :
    0 < Φ.prob (Φ.SatAll S) := by
  have hZ := condition11_partition_positive Φ hΦ S
  unfold CSP.prob; unfold CSP.Z at hZ
  apply div_pos
  · obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hZ
    exact_mod_cast Finset.card_pos.mpr ⟨σ, by simpa using hσ⟩
  · have : 0 < Fintype.card Φ.Config :=
      Fintype.card_pos_iff.mpr ⟨fun v => ⟨0, by have := Φ.two_le_q v; omega⟩⟩
    exact_mod_cast this
set_option maxHeartbeats 2000000 in
theorem leaf_of_rhat (hΦ : Φ.Condition11) (W Lt Lb : ℕ) (h : ∀ L' < Lb, RhatSpec Φ W Lt L') :
    LeafSpec Φ W Lt Lb := by
  intro E T c₀ lev hh s ⟨hLay, hE, hT, hR, hTT, hTLb, hc₀, hLb1, hVLEV, hVC0, hVL, hVT, h17,
    h1pos, h0b, h1b, hlevLt, hcap, hW, hdep⟩
  obtain ⟨hRE, -, hTE, hc₀T⟩ := rejected_props Φ hTT
  have hm0 : 0 < Φ.m := Fin.pos c₀
  have hFp : progFree1 Φ E T (Φ.rejected E c₀ T) = Φ.free1 E c₀ T := (free1_eq_prog Φ hTT).symm
  have hAC : leafAsg Φ E c₀ T ≤ leafCost Φ Lb E c₀ T := by
    unfold leafCost
    have hP : 1 ≤ 256 * (Φ.m + Φ.n + 2) ^ 4 * (Φ.kmax + 1) :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    have := Nat.le_mul_of_pos_left (leafAsg Φ E c₀ T) hP
    omega
  have hhW : (2 : ℤ) ^ hh < 2 ^ W := pow_lt_pow_right₀ (by norm_num) (by omega)
  obtain ⟨s0, e0, g0⟩ := lb_st_add (Φ := Φ) (W := W) (procs := procsHL) 37 VC0 VZ s (by decide)
    (by decide) (by decide) (by
      rw [hVC0, hLay.z, add_zero]
      have hI := lb_idx_le (Φ := Φ) (lev := 0) (Lt := Lt) (by omega)
      exact lb_bl_le_of_nat (N := idxB Φ Lt) (by have := c₀.isLt; omega) (lb_idx_lt hcap le_rfl))
  have q0 : ∀ i, i ≠ 37 → s0.loc i = s.loc i := by
    intro i hi; rw [g0.loc, Function.update_of_ne hi]
  have v37 : s0.loc 37 = (c₀.val : ℤ) := by
    rw [g0.loc, Function.update_self, hVC0, hLay.z, add_zero]
  have lay0 : Lay Φ s0 := lb_lay_congr hLay (q0 _ (by decide)) (q0 _ (by decide))
    (q0 _ (by decide)) (q0 _ (by decide)) (fun j _ => by rw [g0.arr])
  obtain ⟨s1, e1, l1nt, l1tl, l1nf, l1f1, a1, f1, -, d1, o1, p1⟩ :=
    lists_spec Φ W Lt E T (Φ.rejected E c₀ T) lev s0 lay0 (by intro c; rw [g0.arr]; exact hE c)
      (by intro c; rw [g0.arr]; exact hT c) (by intro c; rw [g0.arr]; exact hR c) hTE
      (by rw [q0 17 (by decide)]; exact h17) (by omega) hcap
  rw [hFp] at l1nf l1f1
  have lay1 : Lay Φ s1 := lb_lay_congr lay0 (f1 _ (by decide) (by decide) (by decide))
    (f1 _ (by decide) (by decide) (by decide)) (f1 _ (by decide) (by decide) (by decide))
    (f1 _ (by decide) (by decide) (by decide))
    (fun j hj => a1 j (by unfold ATL; omega) (by unfold AF1; omega))
  obtain ⟨s2, e2, wl, hnd, hwl, l2nw, l2wl, l2pos, a2, f2, -, d2, o2, p2⟩ :=
    vars_spec Φ W Lt T (Φ.free1 E c₀ T) s1 lay1 l1tl l1nt l1f1 l1nf hcap
  have lay2 : Lay Φ s2 := lb_lay_congr lay1 (f2 _ (by decide) (by decide))
    (f2 _ (by decide) (by decide)) (f2 _ (by decide) (by decide)) (f2 _ (by decide) (by decide))
    (fun j hj => a2 j (by unfold AMARK; omega) (by unfold APOS; omega) (by unfold AWL; omega))
  have fr02 : ∀ i, i ≠ VNT → i ≠ VNF → i ≠ VNW → (i < 22 ∨ 33 ≤ i) → s2.loc i = s0.loc i := by
    intro i a b c d; rw [f2 i c (by omega), f1 i a b d]
  have r0 : s2.loc R0 = s.loc R0 := by
    rw [fr02 _ (by decide) (by decide) (by decide) (by decide), q0 _ (by decide)]
  have r1 : s2.loc R1 = s.loc R1 := by
    rw [fr02 _ (by decide) (by decide) (by decide) (by decide), q0 _ (by decide)]
  have hdisj : Disjoint T (Φ.free1 E c₀ T) := by
    rw [← hFp]
    refine Finset.disjoint_left.mpr (fun c hcT hcF => ?_)
    unfold progFree1 at hcF
    simp only [Finset.mem_filter] at hcF
    exact hcF.2.1 hcT
  have hdn : s2.depth + Φ.n + 3 < 2 ^ W := by
    rw [d2, d1, g0.depth]
    have : Φ.n + 3 ≤ (Lb + 2) * DP Φ := by
      unfold DP; have := Nat.mul_le_mul_right (Φ.m + Φ.n + 4) (show 1 ≤ Lb + 2 by omega); omega
    omega
  obtain ⟨s3, e3, l38, l39, h40, h4041, h41A, hpos, a3, f3, d3, p3, o3⟩ :=
    count_spec Φ W Lt T (Φ.free1 E c₀ T) wl s2 lay2
      (by intro i hi; rw [a2 ATL (by decide) (by decide) (by decide)]; exact l1tl i hi)
      (by rw [f2 _ (by decide) (by decide)]; exact l1nt)
      (by intro i hi; rw [a2 AF1 (by decide) (by decide) (by decide)]; exact l1f1 i hi)
      (by rw [f2 _ (by decide) (by decide)]; exact l1nf)
      hnd hwl l2nw l2wl l2pos hcap (by
        have : (∏ v ∈ (T ∪ Φ.free1 E c₀ T).biUnion Φ.scope, Φ.q v) = leafAsg Φ E c₀ T := rfl
        omega) hdn
      (by rw [r0]; exact lt_of_le_of_lt h0b hhW)
      (by rw [r1, abs_of_pos h1pos]; exact lt_of_le_of_lt h1b hhW) hdisj
  obtain ⟨p41, hrat⟩ := hpos (condition11_partition_positive Φ hΦ _)
  rw [← conditional_probability_free1 Φ E T c₀ hTT (lb_prob_free_pos Φ hΦ _)] at hrat
  have fr3 : ∀ i, i ≠ VNT → i ≠ VNF → i ≠ VNW → (i < 22 ∨ 33 ≤ i) →
      i ∉ [R0, R1, 2, 3, VIDX, 38, 39, 40, 41] → s3.loc i = s0.loc i := by
    intro i a b c d e; rw [f3 i e, fr02 i a b c d]
  have arr3 : ∀ j, j ≤ 8 → s3.arr j = s.arr j := by
    intro j hj
    rw [a3 j (by unfold AVAL; omega), a2 j (by unfold AMARK; omega) (by unfold APOS; omega)
      (by unfold AWL; omega), a1 j (by unfold ATL; omega) (by unfold AF1; omega), g0.arr]
  have lay3 : Lay Φ s3 := lb_lay_congr lay2 (f3 _ (by decide)) (f3 _ (by decide))
    (f3 _ (by decide)) (f3 _ (by decide))
    (fun j hj => a3 j (by unfold AVAL; omega))
  have lv : ∀ i, i ∈ [VLEV, VC0, VL, VT, 17] → s3.loc i = s.loc i := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      rw [fr3 _ (by decide) (by decide) (by decide) (by decide) (by decide), q0 _ (by decide)]
  obtain ⟨s4, e4, p4, rat4, b40, b41, lay4, low4, dep4, ops4, or4⟩ :=
    leafB_spec Φ hΦ W Lt Lb E T c₀ lev hh s3 lay3
      (by intro c; rw [arr3 _ (by decide)]; exact hE c)
      (by intro c; rw [arr3 _ (by decide)]; exact hT c)
      (by intro c; rw [arr3 _ (by decide)]; exact hR c)
      hTT hTLb hc₀ hLb1
      (by rw [lv VLEV (by simp)]; exact hVLEV) (by rw [lv VC0 (by simp)]; exact hVC0)
      (by rw [lv VL (by simp)]; exact hVL) (by rw [lv VT (by simp)]; exact hVT)
      (by rw [lv 17 (by simp)]; exact h17)
      (by rw [fr3 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact v37)
      (by rw [l39, r1]; exact h1pos) (by rw [l38, r0]; exact h0b) (by rw [l39, r1]; exact h1b)
      h40 h4041 p41 h41A hrat hlevLt hcap hW
      (by rw [d3, d2, d1, g0.depth]; exact hdep) h
  have hex : Exec Φ W procsHL leafHL s s4 :=
    Exec.seq _ _ _ _ _ e0 (Exec.seq _ _ _ _ _ e1 (Exec.seq _ _ _ _ _ e2
      (Exec.seq _ _ _ _ _ e3 e4)))
  refine ⟨s4, hex, p4, ?_, b40, b41, lay4, ?_, ?_, ?_, ?_⟩
  · rw [rat4, l38, l39, r0, r1]
  · intro i hi
    obtain ⟨x1, x2, x3⟩ := low4 i hi
    rw [x1, x2, x3, arr3 _ (by decide), arr3 _ (by decide), arr3 _ (by decide)]
    exact ⟨rfl, rfl, rfl⟩
  · rw [dep4, d3, d2, d1, g0.depth]
  · have hs := lb_ops_arith (Φ.m + Φ.n + 2) (Φ.kmax + 1) (leafAsg Φ E c₀ T) (by omega) (by omega)
      (lb_leafAsg_pos Φ E c₀ T)
    have e5 : ∑ j : Fin (Φ.ell E c₀ T), (costR Φ (Lb - T.card)
        (Φ.prefixFam (Φ.free E c₀ T) (Φ.enumRest E c₀ T) j) (Φ.enumRest E c₀ T j) +
          64 * (Φ.m + 1)) ≤
        ∑ j : Fin (Φ.ell E c₀ T), (costR Φ (Lb - T.card)
        (Φ.prefixFam (Φ.free E c₀ T) (Φ.enumRest E c₀ T) j) (Φ.enumRest E c₀ T j) +
          256 * (Φ.m + 1)) :=
      Finset.sum_le_sum (fun j _ => by omega)
    have hp3 : (∏ v ∈ (T ∪ Φ.free1 E c₀ T).biUnion Φ.scope, Φ.q v) = leafAsg Φ E c₀ T := rfl
    rw [hp3] at p3
    rw [g0.ops] at p1
    unfold leafCost
    omega
  · have hp3 : (∏ v ∈ (T ∪ Φ.free1 E c₀ T).biUnion Φ.scope, Φ.q v) = leafAsg Φ E c₀ T := rfl
    rw [hp3] at o3
    have ho := lb_or_arith (Φ.m + Φ.n + 2) (Φ.kmax + 1) (leafAsg Φ E c₀ T) Φ.m (by omega)
      (by omega)
    have e6 : ∑ j : Fin (Φ.ell E c₀ T), costR Φ (Lb - T.card)
        (Φ.prefixFam (Φ.free E c₀ T) (Φ.enumRest E c₀ T) j) (Φ.enumRest E c₀ T j) ≤
        ∑ j : Fin (Φ.ell E c₀ T), (costR Φ (Lb - T.card)
        (Φ.prefixFam (Φ.free E c₀ T) (Φ.enumRest E c₀ T) j) (Φ.enumRest E c₀ T j) +
          256 * (Φ.m + 1)) :=
      Finset.sum_le_sum (fun j _ => by omega)
    rw [o2, o1, g0.oracle] at o3
    unfold leafCost
    omega
end CountingLLL.DetCount.HL
end


