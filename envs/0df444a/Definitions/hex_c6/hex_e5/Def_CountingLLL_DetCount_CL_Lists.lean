-- Prove2me | Definitions.hex_c6.hex_e5.Def_CountingLLL_DetCount_CL_Lists
-- name    : CountingLLL_DetCount_CL_Lists
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:07:41.103234+00:00
-- url     : https://prove2.me/theorems/c6e56bf3-7aca-5f19-b488-6876a56a8264
-- title:
--   Counting LLL II, Theorem 1.2 program verification: Lists
-- statement:
--   Library unit `Lists` of the machine-checked proof of Theorem 1.2 (deterministic approximate counting) of *A Counting and Sampling Lovász Local Lemma II*: a structured program language compiled to the bit-cost oracle RAM, the counting program (truncated 2-tree expansion estimator of Section 4, computed by a depth-first search over the decisions of Algorithm 1), its specifications, and fully proved correctness and cost lemmas. The unit consists of definitions and proved supporting lemmas only; it states no open problems.
-- source:
--   A Counting and Sampling Lovász Local Lemma II, Section 4 (Algorithm 1, Lemmas 4.1-4.3, Proof of Theorem 1.2)

import Definitions.hex_4f.hex_12.Def_CountingLLL_DetCount_CL_Core
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP
namespace ListsAux
section wp
variable {Φ : CSP} {W : ℕ} {procs : List Stmt}
def WP (Φ : CSP) (W : ℕ) (procs : List Stmt) (S : Stmt) (Q : St → Prop) (s : St) : Prop :=
  ∃ s', Exec Φ W procs S s s' ∧ Q s'
theorem wp_mono {S : Stmt} {Q Q' : St → Prop} {s : St} (h : WP Φ W procs S Q s)
    (hQ : ∀ t, Q t → Q' t) : WP Φ W procs S Q' s := by
  obtain ⟨s', h1, h2⟩ := h; exact ⟨s', h1, hQ _ h2⟩
theorem wp_seq {S T : Stmt} {Q : St → Prop} {s : St} (h : WP Φ W procs S (WP Φ W procs T Q) s) :
    WP Φ W procs (.seq S T) Q s := by
  obtain ⟨s₁, h1, s₂, h2, hQ⟩ := h
  exact ⟨s₂, Exec.seq _ _ _ _ _ h1 h2, hQ⟩
theorem wp_skip {Q : St → Prop} {s : St} (h : Q s) : WP Φ W procs .skip Q s :=
  ⟨s, Exec.skip s, h⟩
theorem wp_lit {d : ℕ} {z : ℤ} {Q : St → Prop} {s : St} (hd : d < NL) (hz : bl z ≤ W)
    (h : Q ((s.setLoc d z).tick)) : WP Φ W procs (.lit d z) Q s :=
  ⟨_, Exec.lit d z s hd hz, h⟩
theorem wp_add {d a b : ℕ} {Q : St → Prop} {s : St} (hd : d < NL) (ha : a < NL) (hb : b < NL)
    (hz : bl (s.loc a + s.loc b) ≤ W) (h : Q ((s.setLoc d (s.loc a + s.loc b)).tick)) :
    WP Φ W procs (.add d a b) Q s :=
  ⟨_, Exec.add d a b s hd ha hb hz, h⟩
theorem wp_mul {d a b : ℕ} {Q : St → Prop} {s : St} (hd : d < NL) (ha : a < NL) (hb : b < NL)
    (hz : bl (s.loc a * s.loc b) ≤ W) (h : Q ((s.setLoc d (s.loc a * s.loc b)).tick)) :
    WP Φ W procs (.mul d a b) Q s :=
  ⟨_, Exec.mul d a b s hd ha hb hz, h⟩
theorem wp_aload {d j a : ℕ} {Q : St → Prop} {s : St} (hd : d < NL) (hj1 : 1 ≤ j) (hj : j < NA)
    (ha : a < NL) (h0 : 0 ≤ s.loc a) (h : Q ((s.setLoc d (s.arr j (s.loc a).toNat)).tick)) :
    WP Φ W procs (.aload d j a) Q s :=
  ⟨_, Exec.aload d j a s hd hj1 hj ha h0, h⟩
theorem wp_astore {j a b : ℕ} {Q : St → Prop} {s : St} (hj1 : 1 ≤ j) (hj : j < NA)
    (ha : a < NL) (hb : b < NL) (h0 : 0 ≤ s.loc a)
    (h : Q ((s.setArr j (s.loc a).toNat (s.loc b)).tick)) :
    WP Φ W procs (.astore j a b) Q s :=
  ⟨_, Exec.astore j a b s hj1 hj ha hb h0, h⟩
theorem wp_ite {a b : ℕ} {S T : Stmt} {Q : St → Prop} {s : St} (ha : a < NL) (hb : b < NL)
    (h1 : s.loc a < s.loc b → WP Φ W procs S (fun t => Q t.tick) s)
    (h2 : ¬ s.loc a < s.loc b → WP Φ W procs T (fun t => Q t.tick) s) :
    WP Φ W procs (.ite a b S T) Q s := by
  by_cases hc : s.loc a < s.loc b
  · obtain ⟨s', e, hq⟩ := h1 hc; exact ⟨_, Exec.iteT a b S T s s' ha hb hc e, hq⟩
  · obtain ⟨s', e, hq⟩ := h2 hc; exact ⟨_, Exec.iteF a b S T s s' ha hb hc e, hq⟩
theorem wp_loop {a b : ℕ} {S : Stmt} {Q : St → Prop} (ha : a < NL) (hb : b < NL) (N : ℕ)
    (P : ℕ → St → Prop)
    (hcond : ∀ k s, k ≤ N → P k s → (s.loc a < s.loc b ↔ k < N))
    (hbody : ∀ k, k < N → ∀ s, P k s → WP Φ W procs S (P (k + 1)) s)
    (hQ : ∀ s', P N s' → Q { s' with ops := s'.ops + (N + 1) }) (s : St) (hP : P 0 s) :
    WP Φ W procs (.loop a b S) Q s := by
  obtain ⟨s', hP', e⟩ := loop_inv (Φ := Φ) (W := W) (procs := procs) ha hb N P hcond hbody 0 s
    (Nat.zero_le _) hP
  exact ⟨_, e, by simpa using hQ s' hP'⟩
end wp
theorem bl_le {Φ : CSP} {W Lt : ℕ} (hW : capBits Φ Lt ≤ W) (z : ℤ) (h0 : 0 ≤ z)
    (h : z ≤ idxB Φ Lt) : bl z ≤ W := by
  unfold bl
  have h1 : z.natAbs ≤ idxB Φ Lt := by omega
  have h2 : Nat.size z.natAbs ≤ Nat.size (idxB Φ Lt) := Nat.size_le_size h1
  have h3 : Nat.size (idxB Φ Lt) ≤ capBits Φ Lt := by unfold capBits; omega
  omega
theorem one_le_idxB (Φ : CSP) (Lt : ℕ) : 1 ≤ idxB Φ Lt := by
  unfold idxB; exact Nat.one_le_iff_ne_zero.2 (by positivity)
theorem bl_one_le {Φ : CSP} {W Lt : ℕ} (hW : capBits Φ Lt ≤ W) : bl 1 ≤ W :=
  bl_le hW 1 (by norm_num) (by exact_mod_cast one_le_idxB Φ Lt)
theorem bl_zero_le (W : ℕ) : bl 0 ≤ W := by simp [bl]
open Classical in
noncomputable def pre (Φ : CSP) (S : Finset (Fin Φ.m)) (k : ℕ) : List ℤ :=
  ((List.range k).filter (fun i => decide (∃ h : i < Φ.m, (⟨i, h⟩ : Fin Φ.m) ∈ S))).map
    (fun i : ℕ => (i : ℤ))
theorem pre_zero (Φ : CSP) (S : Finset (Fin Φ.m)) : pre Φ S 0 = [] := by
  simp [pre]
theorem pre_succ_mem (Φ : CSP) (S : Finset (Fin Φ.m)) (k : ℕ) (hk : k < Φ.m)
    (h : (⟨k, hk⟩ : Fin Φ.m) ∈ S) : pre Φ S (k + 1) = pre Φ S k ++ [(k : ℤ)] := by
  classical
  simp only [pre, List.range_succ, List.filter_append, List.map_append]
  congr 1
  simp [hk, h]
theorem pre_succ_not (Φ : CSP) (S : Finset (Fin Φ.m)) (k : ℕ) (hk : k < Φ.m)
    (h : (⟨k, hk⟩ : Fin Φ.m) ∉ S) : pre Φ S (k + 1) = pre Φ S k := by
  classical
  simp only [pre, List.range_succ, List.filter_append, List.map_append]
  simp [hk, h]
theorem pre_length_le (Φ : CSP) (S : Finset (Fin Φ.m)) (k : ℕ) : (pre Φ S k).length ≤ k := by
  unfold pre
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)
theorem pre_full (Φ : CSP) (S : Finset (Fin Φ.m)) : pre Φ S Φ.m = sortedZ Φ S := by
  classical
  unfold pre sortedZ
  have e : (S.sort (· ≤ ·)).map (fun c => (c.val : ℤ)) =
      ((S.sort (· ≤ ·)).map Fin.val).map (fun i : ℕ => (i : ℤ)) := by simp
  rw [e]
  congr 1
  symm
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · rw [List.pairwise_map]
    exact (Finset.sortedLT_sort S).pairwise.imp (fun h => h)
  · exact List.Pairwise.filter _ List.pairwise_lt_range
  · intro a
    simp only [List.mem_map, Finset.mem_sort, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨c.isLt, c.isLt, hc⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨_, h3, rfl⟩
theorem sortedZ_length (Φ : CSP) (S : Finset (Fin Φ.m)) : (sortedZ Φ S).length = S.card := by
  simp [sortedZ]
theorem listAt_push {s : St} {j : ℕ} {l : List ℤ} (h : ListAt s j l) (v : ℤ) :
    ListAt (s.setArr j l.length v) j (l ++ [v]) := by
  intro i hi
  simp only [St.setArr, Function.update_self]
  rw [List.length_append, List.length_singleton] at hi
  by_cases hil : i < l.length
  · rw [Function.update_of_ne (by omega), h i hil, List.getElem_append_left hil]
  · have : i = l.length := by omega
    subst this
    simp
theorem ex_succ {m : ℕ} (T : Finset (Fin m)) (R : Fin m → Prop) (j : ℕ) (hj : j < m) :
    (∃ u ∈ T, u.val < j + 1 ∧ R u) ↔ (∃ u ∈ T, u.val < j ∧ R u) ∨ (⟨j, hj⟩ ∈ T ∧ R ⟨j, hj⟩) := by
  constructor
  · rintro ⟨u, hu, hlt, hR⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
    · exact Or.inl ⟨u, hu, h, hR⟩
    · right
      have : u = ⟨j, hj⟩ := Fin.ext h
      subst this; exact ⟨hu, hR⟩
  · rintro (⟨u, hu, hlt, hR⟩ | ⟨hu, hR⟩)
    · exact ⟨u, hu, by omega, hR⟩
    · exact ⟨_, hu, by simp, hR⟩
open Classical in
theorem inner_spec {Φ : CSP} {W Lt : ℕ} (hW : capBits Φ Lt ≤ W) (T : Finset (Fin Φ.m))
    (lev k : ℕ) (hk : k < Φ.m) (hlev : lev ≤ Lt) (st : St)
    (hm : st.loc VM = Φ.m) (hz : st.loc VZ = 0) (ho : st.loc VO = 1)
    (h17 : st.loc 17 = lev * Φ.m) (h22 : st.loc 22 = k) (h27 : st.loc 27 = 0)
    (hT : SetAt Φ st ATS lev T)
    (hadj : ∀ c c' : Fin Φ.m,
      st.arr AADJ (c.val * Φ.m + c'.val) = if c ≠ c' ∧ Φ.Overlap c c' then 1 else 0) :
    WP Φ W procsHL (forUp 29 VM (seqs [.add 23 17 29, .aload 30 ATS 23,
                      ifPos 30 (seqs [.mul 31 22 VM, .add 31 31 29, .aload 32 AADJ 31,
                                      ifPos 32 (.lit 27 1) .skip]) .skip]))
      (fun t => t.loc 27 = (if ∃ u ∈ T, (⟨k, hk⟩ : Fin Φ.m) ≠ u ∧ Φ.Overlap ⟨k, hk⟩ u
                              then 1 else 0) ∧
        t.arr = st.arr ∧
        (∀ i, i ≠ 23 → i ≠ 27 → i ≠ 29 → i ≠ 30 → i ≠ 31 → i ≠ 32 → t.loc i = st.loc i) ∧
        t.raw = st.raw ∧ t.depth = st.depth ∧ t.oracle = st.oracle ∧
        t.ops ≤ st.ops + 10 * Φ.m + 2) st := by
  have hidx : (lev + 1) * Φ.m + Φ.m * Φ.m ≤ idxB Φ Lt := by
    unfold idxB
    have h1 : (lev + 1) * Φ.m ≤ (Lt + 4) * (Φ.m + Φ.n + 4) := by
      apply Nat.mul_le_mul <;> omega
    have h2 : Φ.m * Φ.m ≤ (Φ.m + Φ.n + 4) * (Φ.m + Φ.n + 4) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (Φ.m + Φ.n + 4) ≤ (Φ.m + Φ.n + 4) ^ 4 := by
      calc (Φ.m + Φ.n + 4) = (Φ.m + Φ.n + 4) ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (Φ.m + Φ.n + 4) * (Φ.m + Φ.n + 4) ≤ (Φ.m + Φ.n + 4) ^ 4 := by
      rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have h5 : (Lt + 4) * (Φ.m + Φ.n + 4) ≤ (Lt + 4) * (Φ.m + Φ.n + 4) ^ 4 :=
      Nat.mul_le_mul le_rfl h3
    have h6 : (Φ.m + Φ.n + 4) ^ 4 ≤ (Lt + 4) * (Φ.m + Φ.n + 4) ^ 4 := by
      apply Nat.le_mul_of_pos_left; omega
    nlinarith
  let P : ℕ → St → Prop := fun j t =>
    t.loc 29 = j ∧
    t.loc 27 = (if ∃ u ∈ T, u.val < j ∧ (⟨k, hk⟩ : Fin Φ.m) ≠ u ∧ Φ.Overlap ⟨k, hk⟩ u
                then 1 else 0) ∧
    t.arr = st.arr ∧
    (∀ i, i ≠ 23 → i ≠ 27 → i ≠ 29 → i ≠ 30 → i ≠ 31 → i ≠ 32 → t.loc i = st.loc i) ∧
    t.raw = st.raw ∧ t.depth = st.depth ∧ t.oracle = st.oracle ∧ t.ops ≤ st.ops + 1 + 9 * j
  apply wp_seq
  apply wp_lit (by decide) (by simp [bl])
  apply wp_loop (by decide) (by decide) Φ.m P
  · rintro j t hj ⟨h29, -, -, hfr, -⟩
    rw [h29, hfr VM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm]
    omega
  · rintro j hj t ⟨h29, h27', harr, hfr, hraw, hdep, hor, hops⟩
    have h17t : t.loc 17 = lev * Φ.m := by rw [hfr 17 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), h17]
    have h22t : t.loc 22 = k := by rw [hfr 22 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), h22]
    have hmt : t.loc 4 = Φ.m := by rw [hfr 4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact hm
    have hzt : t.loc 10 = 0 := by rw [hfr 10 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact hz
    have hot : t.loc 11 = 1 := by rw [hfr 11 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact ho
    have hTt : ∀ u : Fin Φ.m, t.arr 7 (lev * Φ.m + u.val) = if u ∈ T then 1 else 0 := by
      intro u; rw [harr]; exact hT u
    have hadjt : ∀ c c' : Fin Φ.m, t.arr 5 (c.val * Φ.m + c'.val) =
        if c ≠ c' ∧ Φ.Overlap c c' then 1 else 0 := by
      intro c c'; rw [harr]; exact hadj c c'
    have hlm : lev * Φ.m + j ≤ (lev + 1) * Φ.m := by rw [Nat.succ_mul]; omega
    have hkm : k * Φ.m + j < Φ.m * Φ.m := by
      have : k * Φ.m + Φ.m ≤ Φ.m * Φ.m := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk
      omega
    have hb1 : k * Φ.m ≤ idxB Φ Lt := by omega
    have hb2 : k * Φ.m + j ≤ idxB Φ Lt := by omega
    have hb3 : j + 1 ≤ idxB Φ Lt := by
      have : Φ.m ≤ (lev + 1) * Φ.m := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hex := ex_succ T (fun u => (⟨k, hk⟩ : Fin Φ.m) ≠ u ∧ Φ.Overlap ⟨k, hk⟩ u) j hj
    simp only [VM, VZ, VO, ATS, AADJ, ifPos, inc]
    apply wp_seq
    apply wp_seq
    apply wp_add (by decide) (by decide) (by decide)
      (bl_le hW _ (by rw [h17t, h29]; positivity) (by rw [h17t, h29]; push_cast; omega))
    apply wp_seq
    apply wp_aload (by decide) (by decide) (by decide) (by decide)
      (by simp only [setLoc_loc, Function.update_self, tick_loc]; rw [h17t, h29]; positivity)
    have hval : ((t.setLoc 23 (t.loc 17 + t.loc 29)).tick.arr 7
        ((t.setLoc 23 (t.loc 17 + t.loc 29)).tick.loc 23).toNat) =
          if (⟨j, hj⟩ : Fin Φ.m) ∈ T then 1 else 0 := by
      simp only [setLoc_loc, Function.update_self, tick_loc, tick_arr, setLoc_arr]
      rw [h17t, h29]
      have : ((lev * Φ.m : ℕ) + (j : ℤ)).toNat = lev * Φ.m + (⟨j, hj⟩ : Fin Φ.m).val := by
        push_cast; omega
      push_cast at this ⊢
      rw [this]; exact hTt ⟨j, hj⟩
    rw [hval]
    apply wp_ite (by decide) (by decide)
    · intro hc
      have huT : (⟨j, hj⟩ : Fin Φ.m) ∈ T := by
        by_contra hn
        simp [hn, Function.update_apply, hzt] at hc
      simp only [huT, if_true]
      apply wp_seq
      apply wp_mul (by decide) (by decide) (by decide)
        (bl_le hW _ (by simp [h22t, hmt]; positivity)
          (by simp [h22t, hmt]; exact_mod_cast hb1))
      apply wp_seq
      apply wp_add (by decide) (by decide) (by decide)
        (bl_le hW _ (by simp [h22t, hmt, h29]; positivity)
          (by simp [h22t, hmt, h29]; exact_mod_cast hb2))
      apply wp_seq
      apply wp_aload (by decide) (by decide) (by decide) (by decide)
        (by simp [Function.update_apply, h22t, hmt, h29]; positivity)
      have hval2 : ∀ x : St, x.arr = t.arr → x.loc 31 = k * Φ.m + j →
          x.arr 5 (x.loc 31).toNat =
            if (⟨k, hk⟩ : Fin Φ.m) ≠ ⟨j, hj⟩ ∧ Φ.Overlap ⟨k, hk⟩ ⟨j, hj⟩ then 1 else 0 := by
        intro x hx h31
        rw [hx, h31]
        have : ((k : ℤ) * (Φ.m : ℤ) + (j : ℤ)).toNat =
            (⟨k, hk⟩ : Fin Φ.m).val * Φ.m + (⟨j, hj⟩ : Fin Φ.m).val := by
          push_cast; omega
        rw [this]; exact hadjt _ _
      rw [hval2 _ (by simp) (by simp [Function.update_apply, h22t, hmt, h29])]
      apply wp_ite (by decide) (by decide)
      · intro hc2
        have hR : (⟨k, hk⟩ : Fin Φ.m) ≠ ⟨j, hj⟩ ∧ Φ.Overlap ⟨k, hk⟩ ⟨j, hj⟩ := by
          by_contra hn
          rw [if_neg hn] at hc2
          simp [Function.update_apply, hzt] at hc2
        apply wp_lit (by decide) (bl_one_le hW)
        apply wp_add (by decide) (by decide) (by decide)
          (bl_le hW _ (by simp [Function.update_apply, h29, hot]; positivity)
            (by simp [Function.update_apply, h29, hot]; exact_mod_cast hb3))
        refine ⟨by simp [Function.update_apply, h29, hot], ?_, by simp [harr], ?_,
          by simp [hraw], by simp [hdep], by simp [hor], by simp; omega⟩
        · rw [if_pos (hex.2 (Or.inr ⟨huT, hR⟩))]
          simp
        · intro i h1 h2 h3 h4 h5 h6
          simp [Function.update_apply, h1, h2, h3, h4, h5, h6]
          exact hfr i h1 h2 h3 h4 h5 h6
      · intro hc2
        have hR : ¬ ((⟨k, hk⟩ : Fin Φ.m) ≠ ⟨j, hj⟩ ∧ Φ.Overlap ⟨k, hk⟩ ⟨j, hj⟩) := by
          intro hn
          rw [if_pos hn] at hc2
          simp [Function.update_apply, hzt] at hc2
        apply wp_skip
        apply wp_add (by decide) (by decide) (by decide)
          (bl_le hW _ (by simp [Function.update_apply, h29, hot]; positivity)
            (by simp [Function.update_apply, h29, hot]; exact_mod_cast hb3))
        refine ⟨by simp [Function.update_apply, h29, hot], ?_, by simp [harr], ?_,
          by simp [hraw], by simp [hdep], by simp [hor], by simp; omega⟩
        · simp only [setLoc_loc, tick_loc, Function.update_apply]
          simp only [show (27 : ℕ) ≠ 29 by decide, show (27 : ℕ) ≠ 32 by decide,
            show (27 : ℕ) ≠ 31 by decide, show (27 : ℕ) ≠ 30 by decide,
            show (27 : ℕ) ≠ 23 by decide, if_false]
          rw [h27']
          congr 1
          apply propext
          rw [hex]
          constructor
          · intro h; exact Or.inl h
          · rintro (h | h)
            · exact h
            · exact absurd h.2 hR
        · intro i h1 h2 h3 h4 h5 h6
          simp [Function.update_apply, h1, h2, h3, h4, h5, h6]
          exact hfr i h1 h2 h3 h4 h5 h6
    · intro hc
      have huT : (⟨j, hj⟩ : Fin Φ.m) ∉ T := by
        intro hn
        simp [hn, Function.update_apply, hzt] at hc
      apply wp_skip
      apply wp_add (by decide) (by decide) (by decide)
        (bl_le hW _ (by simp [Function.update_apply, h29, hot]; positivity)
          (by simp [Function.update_apply, h29, hot]; exact_mod_cast hb3))
      refine ⟨by simp [Function.update_apply, h29, hot], ?_, by simp [harr], ?_,
        by simp [hraw], by simp [hdep], by simp [hor], by simp; omega⟩
      · simp only [setLoc_loc, tick_loc, Function.update_apply]
        simp only [show (27 : ℕ) ≠ 29 by decide, show (27 : ℕ) ≠ 30 by decide,
          show (27 : ℕ) ≠ 23 by decide, if_false]
        rw [h27']
        congr 1
        apply propext
        rw [hex]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | h)
          · exact h
          · exact absurd h.1 huT
      · intro i h1 h2 h3 h4 h5 h6
        simp [Function.update_apply, h1, h2, h3, h4, h5, h6]
        exact hfr i h1 h2 h3 h4 h5 h6
  · intro t ⟨_, h27', harr, hfr, hraw, hdep, hor, hops⟩
    refine ⟨?_, harr, hfr, hraw, hdep, hor, by simp only; omega⟩
    simp only
    rw [h27']
    congr 1
    apply propext
    constructor
    · rintro ⟨u, hu, -, h⟩; exact ⟨u, hu, h⟩
    · rintro ⟨u, hu, h⟩; exact ⟨u, hu, u.isLt, h⟩
  · refine ⟨by simp, ?_, by simp, ?_, by simp, by simp, by simp, by simp⟩
    · simp only [tick_loc, setLoc_loc]
      rw [Function.update_of_ne (by decide), h27]
      simp
    · intro i h1 h2 h3 h4 h5 h6
      simp [Function.update_of_ne h3]
def LInv (Φ : CSP) (s0 : St) (T F : Finset (Fin Φ.m)) (k : ℕ) (st : St) : Prop :=
  st.loc 22 = k ∧ st.loc 15 = (pre Φ T k).length ∧ ListAt st 14 (pre Φ T k) ∧
  st.loc 16 = (pre Φ F k).length ∧ ListAt st 13 (pre Φ F k) ∧
  (∀ j, j ≠ 14 → j ≠ 13 → st.arr j = s0.arr j) ∧
  (∀ i, i ≠ 15 → i ≠ 16 → (i < 22 ∨ 33 ≤ i) → st.loc i = s0.loc i) ∧
  st.raw = s0.raw ∧ st.depth = s0.depth ∧ st.oracle = s0.oracle ∧
  st.ops ≤ s0.ops + 3 + k * (12 * Φ.m + 30)
def PreF (Φ : CSP) (s0 : St) (T F : Finset (Fin Φ.m)) (k : ℕ) (x : St) : Prop :=
  x.loc 22 = k ∧ x.loc 15 = (pre Φ T (k + 1)).length ∧ ListAt x 14 (pre Φ T (k + 1)) ∧
  x.loc 16 = (pre Φ F (k + 1)).length ∧ ListAt x 13 (pre Φ F (k + 1)) ∧
  (∀ j, j ≠ 14 → j ≠ 13 → x.arr j = s0.arr j) ∧
  (∀ i, i ≠ 15 → i ≠ 16 → (i < 22 ∨ 33 ≤ i) → x.loc i = s0.loc i) ∧
  x.raw = s0.raw ∧ x.depth = s0.depth ∧ x.oracle = s0.oracle
theorem finish {Φ : CSP} {W Lt : ℕ} (hW : capBits Φ Lt ≤ W) {s0 : St}
    {T F : Finset (Fin Φ.m)} {k : ℕ} (hk : k + 1 ≤ idxB Φ Lt) (ho : s0.loc 11 = 1) {x : St}
    (h : PreF Φ s0 T F k x) (hops : x.ops + 1 ≤ s0.ops + 3 + (k + 1) * (12 * Φ.m + 30)) :
    WP Φ W procsHL (inc 22) (LInv Φ s0 T F (k + 1)) x := by
  obtain ⟨h22, h15, hTL, h16, hFL, harr, hloc, hraw, hdep, hor⟩ := h
  have h11 : x.loc 11 = 1 := by rw [hloc 11 (by decide) (by decide) (by omega)]; exact ho
  unfold inc
  simp only [VO]
  apply wp_add (by decide) (by decide) (by decide)
    (bl_le hW _ (by rw [h22, h11]; positivity) (by rw [h22, h11]; exact_mod_cast hk))
  refine ⟨by simp [h22, h11], by simp [h15], ?_, by simp [h16], ?_, by simpa using harr, ?_,
    by simp [hraw], by simp [hdep], by simp [hor], by simp; omega⟩
  · intro i hi; simpa using hTL i hi
  · intro i hi; simpa using hFL i hi
  · intro i h1 h2 h3
    have : i ≠ 22 := by omega
    simp [Function.update_apply, this]
    exact hloc i h1 h2 h3
theorem listAt_of_arr {x s : St} {j : ℕ} {l : List ℤ} (h : ListAt s j l) (v : ℤ)
    (hx : x.arr j = Function.update (s.arr j) l.length v) : ListAt x j (l ++ [v]) := by
  have := listAt_push h v
  intro i hi
  rw [hx]
  have e := this i hi
  simpa [St.setArr] using e
theorem listAt_of_arr_eq {x s : St} {j : ℕ} {l : List ℤ} (h : ListAt s j l)
    (hx : x.arr j = s.arr j) : ListAt x j l := by
  intro i hi; rw [hx]; exact h i hi
theorem mem_progFree1 (Φ : CSP) (E T R : Finset (Fin Φ.m)) (c : Fin Φ.m) :
    c ∈ progFree1 Φ E T R ↔ c ∈ E ∧ c ∉ T ∧ c ∉ R ∧ ∃ t ∈ T, c ≠ t ∧ Φ.Overlap c t := by
  classical
  unfold progFree1
  simp [Finset.mem_filter]
theorem preF_keep {Φ : CSP} {s0 : St} {T F : Finset (Fin Φ.m)} {k : ℕ} {t x : St} (hk : k < Φ.m)
    (hcT : (⟨k, hk⟩ : Fin Φ.m) ∉ T) (hcF : (⟨k, hk⟩ : Fin Φ.m) ∉ F)
    (ht : LInv Φ s0 T F k t)
    (h22 : x.loc 22 = k) (h15 : x.loc 15 = t.loc 15) (h16 : x.loc 16 = t.loc 16)
    (harr : x.arr = t.arr) (hloc : ∀ i, (i < 22 ∨ 33 ≤ i) → x.loc i = t.loc i)
    (hraw : x.raw = t.raw) (hdep : x.depth = t.depth) (hor : x.oracle = t.oracle) :
    PreF Φ s0 T F k x := by
  obtain ⟨-, t15, tTL, t16, tFL, tarr, tloc, traw, tdep, tor, -⟩ := ht
  rw [PreF, pre_succ_not Φ T k hk hcT, pre_succ_not Φ F k hk hcF]
  refine ⟨h22, by rw [h15, t15], listAt_of_arr_eq tTL (by rw [harr]), by rw [h16, t16],
    listAt_of_arr_eq tFL (by rw [harr]), fun j h1 h2 => by rw [harr]; exact tarr j h1 h2,
    fun i h1 h2 h3 => by rw [hloc i h3]; exact tloc i h1 h2 h3, by rw [hraw, traw],
    by rw [hdep, tdep], by rw [hor, tor]⟩
theorem preF_pushF {Φ : CSP} {s0 : St} {T F : Finset (Fin Φ.m)} {k : ℕ} {t x : St}
    (hk : k < Φ.m) (hcT : (⟨k, hk⟩ : Fin Φ.m) ∉ T) (hcF : (⟨k, hk⟩ : Fin Φ.m) ∈ F)
    (ht : LInv Φ s0 T F k t)
    (h22 : x.loc 22 = k) (h15 : x.loc 15 = t.loc 15) (h16 : x.loc 16 = t.loc 16 + 1)
    (harr : ∀ j, j ≠ 13 → x.arr j = t.arr j)
    (h13 : x.arr 13 = Function.update (t.arr 13) (pre Φ F k).length k)
    (hloc : ∀ i, i ≠ 16 → (i < 22 ∨ 33 ≤ i) → x.loc i = t.loc i)
    (hraw : x.raw = t.raw) (hdep : x.depth = t.depth) (hor : x.oracle = t.oracle) :
    PreF Φ s0 T F k x := by
  obtain ⟨-, t15, tTL, t16, tFL, tarr, tloc, traw, tdep, tor, -⟩ := ht
  rw [PreF, pre_succ_not Φ T k hk hcT, pre_succ_mem Φ F k hk hcF]
  refine ⟨h22, by rw [h15, t15], listAt_of_arr_eq tTL (by rw [harr 14 (by decide)]),
    by rw [h16, t16]; simp, listAt_of_arr tFL _ h13,
    fun j h1 h2 => by rw [harr j h2]; exact tarr j h1 h2,
    fun i h1 h2 h3 => by rw [hloc i h2 h3]; exact tloc i h1 h2 h3, by rw [hraw, traw],
    by rw [hdep, tdep], by rw [hor, tor]⟩
theorem outer_body {Φ : CSP} {W Lt : ℕ} (hW : capBits Φ Lt ≤ W) (E T R : Finset (Fin Φ.m))
    (lev : ℕ) (hlev : lev ≤ Lt) (s0 : St) (hlay : Lay Φ s0) (hE : SetAt Φ s0 AFAM lev E)
    (hT : SetAt Φ s0 ATS lev T) (hR : SetAt Φ s0 ARS lev R) (h17 : s0.loc 17 = lev * Φ.m)
    (k : ℕ) (hk : k < Φ.m) (t : St) (ht : LInv Φ s0 T (progFree1 Φ E T R) k t) :
    WP Φ W procsHL (.seq (seqs [
     .add 23 17 22, .aload 24 ATS 23,
     ifPos 24 (seqs [.astore ATL VNT 22, inc VNT])
       (seqs [.aload 25 AFAM 23, .aload 26 ARS 23,
              ifPos 25 (ifZero 26 (seqs [
                  .lit 27 0,
                  forUp 29 VM (seqs [.add 23 17 29, .aload 30 ATS 23,
                      ifPos 30 (seqs [.mul 31 22 VM, .add 31 31 29, .aload 32 AADJ 31,
                                      ifPos 32 (.lit 27 1) .skip]) .skip]),
                  ifPos 27 (seqs [.astore AF1 VNF 22, inc VNF]) .skip]) .skip) .skip])]) (inc 22))
      (LInv Φ s0 T (progFree1 Φ E T R) (k + 1)) t := by
  obtain ⟨h22, h15, hTL, h16, hFL, harr, hloc, hraw, hdep, hor, hops⟩ := ht
  set F := progFree1 Φ E T R with hF
  set c : Fin Φ.m := ⟨k, hk⟩ with hc
  have hidx : (lev + 1) * Φ.m + Φ.m * Φ.m ≤ idxB Φ Lt := by
    unfold idxB
    have h1 : (lev + 1) * Φ.m ≤ (Lt + 4) * (Φ.m + Φ.n + 4) := by
      apply Nat.mul_le_mul <;> omega
    have h2 : Φ.m * Φ.m ≤ (Φ.m + Φ.n + 4) * (Φ.m + Φ.n + 4) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (Φ.m + Φ.n + 4) ≤ (Φ.m + Φ.n + 4) ^ 4 := by
      calc (Φ.m + Φ.n + 4) = (Φ.m + Φ.n + 4) ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (Φ.m + Φ.n + 4) * (Φ.m + Φ.n + 4) ≤ (Φ.m + Φ.n + 4) ^ 4 := by
      rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have h5 : (Lt + 4) * (Φ.m + Φ.n + 4) ≤ (Lt + 4) * (Φ.m + Φ.n + 4) ^ 4 :=
      Nat.mul_le_mul le_rfl h3
    have h6 : (Φ.m + Φ.n + 4) ^ 4 ≤ (Lt + 4) * (Φ.m + Φ.n + 4) ^ 4 := by
      apply Nat.le_mul_of_pos_left; omega
    nlinarith
  have hlm : lev * Φ.m + k ≤ (lev + 1) * Φ.m := by rw [Nat.succ_mul]; omega
  have hmI : Φ.m ≤ idxB Φ Lt := by
    have : Φ.m ≤ (lev + 1) * Φ.m := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hb0 : lev * Φ.m + k ≤ idxB Φ Lt := by omega
  have hb1 : k + 1 ≤ idxB Φ Lt := by omega
  have hTl := pre_length_le Φ T k
  have hFl := pre_length_le Φ F k
  have h17t : t.loc 17 = lev * Φ.m := by rw [hloc 17 (by decide) (by decide) (by omega)]; exact h17
  have hmt : t.loc 4 = Φ.m := by rw [hloc 4 (by decide) (by decide) (by omega)]; exact hlay.m
  have hzt : t.loc 10 = 0 := by rw [hloc 10 (by decide) (by decide) (by omega)]; exact hlay.z
  have hot : t.loc 11 = 1 := by rw [hloc 11 (by decide) (by decide) (by omega)]; exact hlay.o
  have ho0 : s0.loc 11 = 1 := hlay.o
  have hTt : ∀ u : Fin Φ.m, t.arr 7 (lev * Φ.m + u.val) = if u ∈ T then 1 else 0 := by
    intro u; rw [harr 7 (by decide) (by decide)]; exact hT u
  have hEt : ∀ u : Fin Φ.m, t.arr 6 (lev * Φ.m + u.val) = if u ∈ E then 1 else 0 := by
    intro u; rw [harr 6 (by decide) (by decide)]; exact hE u
  have hRt : ∀ u : Fin Φ.m, t.arr 8 (lev * Φ.m + u.val) = if u ∈ R then 1 else 0 := by
    intro u; rw [harr 8 (by decide) (by decide)]; exact hR u
  have hidx23 : ((lev * Φ.m : ℕ) + (k : ℤ)).toNat = lev * Φ.m + c.val := by
    rw [hc]; push_cast; omega
  have hexp : (k + 1) * (12 * Φ.m + 30) = k * (12 * Φ.m + 30) + 12 * Φ.m + 30 := by ring
  have hmemF := mem_progFree1 Φ E T R c
  rw [← hF] at hmemF
  simp only [VM, VZ, VO, ATS, AADJ, AFAM, ARS, ATL, AF1, VNT, VNF, ifPos, ifZero, inc]
  apply wp_seq
  apply wp_seq
  apply wp_add (by decide) (by decide) (by decide)
    (bl_le hW _ (by rw [h17t, h22]; positivity) (by rw [h17t, h22]; exact_mod_cast hb0))
  apply wp_seq
  apply wp_aload (by decide) (by decide) (by decide) (by decide)
    (by simp only [setLoc_loc, Function.update_self, tick_loc]; rw [h17t, h22]; positivity)
  have e23 : ((t.setLoc 23 (t.loc 17 + t.loc 22)).tick.loc 23).toNat = lev * Φ.m + c.val := by
    simp only [setLoc_loc, Function.update_self, tick_loc]
    rw [h17t, h22]; push_cast at hidx23 ⊢; exact hidx23
  rw [e23]
  simp only [tick_arr, setLoc_arr]
  rw [hTt c]
  apply wp_ite (by decide) (by decide)
  · 
    intro hcT
    have hcT' : c ∈ T := by
      by_contra hn; rw [if_neg hn] at hcT; simp [Function.update_apply, hzt] at hcT
    have hcF : c ∉ F := fun h => (hmemF.1 h).2.1 hcT'
    rw [if_pos hcT']
    apply wp_seq
    apply wp_astore (by decide) (by decide) (by decide) (by decide)
      (by simp [Function.update_apply, h15])
    apply wp_add (by decide) (by decide) (by decide)
      (bl_le hW _ (by simp [Function.update_apply, h15, hot]; positivity)
        (by simp [Function.update_apply, h15, hot]; exact_mod_cast (by omega : (pre Φ T k).length + 1 ≤ idxB Φ Lt)))
    apply finish hW hb1 ho0 _ (by simp; linarith)
    unfold PreF
    rw [pre_succ_mem Φ T k hk hcT', pre_succ_not Φ F k hk hcF]
    refine ⟨by simp [Function.update_apply, h22], by simp [Function.update_apply, h15, hot], ?_,
      by simp [Function.update_apply, h16], ?_, ?_, ?_, by simp [hraw], by simp [hdep],
      by simp [hor]⟩
    · apply listAt_of_arr hTL
      simp [Function.update_apply, h15, h22]
    · apply listAt_of_arr_eq hFL; simp
    · intro j h1 h2; simp [Function.update_apply, h1]; exact harr j h1 h2
    · intro i h1 h2 h3
      have h4 : i ≠ 23 := by omega
      have h5 : i ≠ 24 := by omega
      simp [Function.update_apply, h1, h4, h5]
      exact hloc i h1 h2 h3
  · 
    intro hcT
    have hcT' : c ∉ T := by
      intro hn; rw [if_pos hn] at hcT; simp [Function.update_apply, hzt] at hcT
    rw [if_neg hcT']
    apply wp_seq
    apply wp_aload (by decide) (by decide) (by decide) (by decide)
      (by simp [Function.update_apply, h17t, h22]; positivity)
    apply wp_seq
    apply wp_aload (by decide) (by decide) (by decide) (by decide)
      (by simp [Function.update_apply, h17t, h22]; positivity)
    have e23' : ∀ x : St, x.loc 23 = t.loc 17 + t.loc 22 → (x.loc 23).toNat = lev * Φ.m + c.val := by
      intro x hx; rw [hx, h17t, h22]; push_cast at hidx23 ⊢; exact hidx23
    rw [e23' _ (by simp [Function.update_apply]), e23' _ (by simp [Function.update_apply])]
    simp only [tick_arr, setLoc_arr]
    rw [hEt c, hRt c]
    have hLI : LInv Φ s0 T F k t := ⟨h22, h15, hTL, h16, hFL, harr, hloc, hraw, hdep, hor, hops⟩
    apply wp_ite (by decide) (by decide)
    · intro hcE
      have hcE' : c ∈ E := by
        by_contra hn; rw [if_neg hn] at hcE; simp [Function.update_apply, hzt] at hcE
      rw [if_pos hcE']
      apply wp_ite (by decide) (by decide)
      · intro hcR
        have hcR' : c ∉ R := by
          intro hn; rw [if_pos hn] at hcR; simp [Function.update_apply, hot] at hcR
        rw [if_neg hcR']
        apply wp_seq
        apply wp_lit (by decide) (bl_zero_le W)
        apply wp_seq
        refine wp_mono (inner_spec hW T lev k hk hlev _
          (by simp [VM, Function.update_apply, hmt]) (by simp [VZ, Function.update_apply, hzt])
          (by simp [VO, Function.update_apply, hot]) (by simp [Function.update_apply, h17t])
          (by simp [Function.update_apply, h22]) (by simp [Function.update_apply])
          (by intro u; simp [ATS]; exact hTt u)
          (by intro u u'; simp [AADJ]; rw [harr 5 (by decide) (by decide)]; exact hlay.adj u u'))
          ?_
        rintro x ⟨x27, xarr, xloc, xraw, xdep, xor, xops⟩
        have x10 : x.loc 10 = 0 := by
          rw [xloc 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
          simp [Function.update_apply, hzt]
        have x22 : x.loc 22 = k := by
          rw [xloc 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
          simp [Function.update_apply, h22]
        have x16 : x.loc 16 = t.loc 16 := by
          rw [xloc 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
          simp [Function.update_apply]
        have x15 : x.loc 15 = t.loc 15 := by
          rw [xloc 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
          simp [Function.update_apply]
        have x11 : x.loc 11 = 1 := by
          rw [xloc 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
          simp [Function.update_apply, hot]
        have xarr' : x.arr = t.arr := by rw [xarr]; simp
        have xloc' : ∀ i, (i < 22 ∨ 33 ≤ i) → x.loc i = t.loc i := by
          intro i hi
          rw [xloc i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
          have h4 : i ≠ 23 := by omega
          have h5 : i ≠ 24 := by omega
          have h6 : i ≠ 25 := by omega
          have h7 : i ≠ 26 := by omega
          have h8 : i ≠ 27 := by omega
          simp [Function.update_apply, h4, h5, h6, h7, h8]
        have xops' : x.ops ≤ t.ops + 5 + 10 * Φ.m + 2 := by
          have := xops; simp only [tick_ops, setLoc_ops] at this; omega
        have xraw' : x.raw = t.raw := by rw [xraw]; simp
        have xdep' : x.depth = t.depth := by rw [xdep]; simp
        have xor' : x.oracle = t.oracle := by rw [xor]; simp
        have hFl1 : (pre Φ F k).length + 1 ≤ idxB Φ Lt := by omega
        apply wp_ite (by decide) (by decide)
        · intro hf
          have hex : ∃ u ∈ T, c ≠ u ∧ Φ.Overlap c u := by
            by_contra hn; rw [x27, if_neg hn, x10] at hf; simp at hf
          have hcF : c ∈ F := hmemF.2 ⟨hcE', hcT', hcR', hex⟩
          apply wp_seq
          apply wp_astore (by decide) (by decide) (by decide) (by decide)
            (by rw [x16, h16]; positivity)
          apply wp_add (by decide) (by decide) (by decide)
            (bl_le hW _ (by simp [Function.update_apply, x16, h16, x11]; positivity)
              (by simp [Function.update_apply, x16, h16, x11]; exact_mod_cast hFl1))
          apply finish hW hb1 ho0 _ (by simp; linarith)
          apply preF_pushF hk hcT' hcF hLI
          · simp [Function.update_apply, x22]
          · simp [Function.update_apply, x15]
          · simp [Function.update_apply, x16, x11]
          · intro j hj; simp [Function.update_apply, hj, xarr']
          · simp [x16, h16, x22, xarr']
          · intro i h1 h2
            simp [Function.update_apply, h1]
            exact xloc' i h2
          · simp [xraw']
          · simp [xdep']
          · simp [xor']
        · intro hf
          have hex : ¬ ∃ u ∈ T, c ≠ u ∧ Φ.Overlap c u := by
            intro hn; rw [x27, if_pos hn, x10] at hf; simp at hf
          have hcF : c ∉ F := fun h => hex (hmemF.1 h).2.2.2
          apply wp_skip
          apply finish hW hb1 ho0 _ (by simp; linarith)
          apply preF_keep hk hcT' hcF hLI
          · simp [x22]
          · simp [x15]
          · simp [x16]
          · simp [xarr']
          · intro i hi; simp; exact xloc' i hi
          · simp [xraw']
          · simp [xdep']
          · simp [xor']
      · intro hcR
        have hcR' : c ∈ R := by
          by_contra hn; rw [if_neg hn] at hcR; simp [Function.update_apply, hot] at hcR
        have hcF : c ∉ F := fun h => (hmemF.1 h).2.2.1 hcR'
        apply wp_skip
        apply finish hW hb1 ho0 _ (by simp; linarith)
        apply preF_keep hk hcT' hcF hLI <;> simp [Function.update_apply, h22]
        intro i hi
        have h4 : i ≠ 23 := by omega
        have h5 : i ≠ 24 := by omega
        have h6 : i ≠ 25 := by omega
        have h7 : i ≠ 26 := by omega
        simp [h4, h5, h6, h7]
    · intro hcE
      have hcE' : c ∉ E := by
        intro hn; rw [if_pos hn] at hcE; simp [Function.update_apply, hzt] at hcE
      have hcF : c ∉ F := fun h => hcE' (hmemF.1 h).1
      apply wp_skip
      apply finish hW hb1 ho0 _ (by simp; linarith)
      apply preF_keep hk hcT' hcF hLI <;> simp [Function.update_apply, h22]
      intro i hi
      have h4 : i ≠ 23 := by omega
      have h5 : i ≠ 24 := by omega
      have h6 : i ≠ 25 := by omega
      have h7 : i ≠ 26 := by omega
      simp [h4, h5, h6, h7]
def WLAt (Φ : CSP) (x : St) (wl : List (Fin Φ.n)) : Prop :=
  wl.Nodup ∧ x.loc 14 = wl.length ∧ ListAt x 10 (wl.map (fun v => (v.val : ℤ))) ∧
  (∀ j (hj : j < wl.length), x.arr 11 (wl[j]'hj).val = j) ∧
  (∀ v : Fin Φ.n, x.arr 9 v.val = if v ∈ wl then 1 else 0)
theorem wl_congr {Φ : CSP} {x y : St} {wl : List (Fin Φ.n)} (h : WLAt Φ x wl)
    (h14 : y.loc 14 = x.loc 14) (h9 : y.arr 9 = x.arr 9) (h10 : y.arr 10 = x.arr 10)
    (h11 : y.arr 11 = x.arr 11) : WLAt Φ y wl := by
  obtain ⟨hnd, hl, hL, hP, hM⟩ := h
  refine ⟨hnd, by rw [h14, hl], listAt_of_arr_eq hL h10, fun j hj => by rw [h11]; exact hP j hj,
    fun v => by rw [h9]; exact hM v⟩
theorem wl_push {Φ : CSP} {x y : St} {wl : List (Fin Φ.n)} (h : WLAt Φ x wl) (v : Fin Φ.n)
    (hv : v ∉ wl) (h14 : y.loc 14 = x.loc 14 + 1)
    (h9 : y.arr 9 = Function.update (x.arr 9) v.val 1)
    (h10 : y.arr 10 = Function.update (x.arr 10) wl.length v.val)
    (h11 : y.arr 11 = Function.update (x.arr 11) v.val wl.length) :
    WLAt Φ y (wl ++ [v]) := by
  obtain ⟨hnd, hl, hL, hP, hM⟩ := h
  refine ⟨?_, by rw [h14, hl]; simp, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, List.nodup_singleton v, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    intro e; subst e; exact hv ha
  · have := listAt_of_arr (x := y) hL (v.val : ℤ) (by rw [h10]; simp)
    simpa using this
  · intro j hj
    rw [h11]
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hjl : j < wl.length
    · rw [List.getElem_append_left hjl]
      have hne : (wl[j]'hjl).val ≠ v.val := by
        intro e
        exact hv (Fin.ext e ▸ List.getElem_mem hjl)
      rw [Function.update_of_ne hne]
      exact hP j hjl
    · have : j = wl.length := by omega
      subst this
      simp
  · intro u
    rw [h9]
    by_cases hu : u = v
    · subst hu; simp
    · have hne : u.val ≠ v.val := fun e => hu (Fin.ext e)
      rw [Function.update_of_ne hne, hM u]
      simp [hu]
theorem wl_length_le {Φ : CSP} {x : St} {wl : List (Fin Φ.n)} (h : WLAt Φ x wl) :
    wl.length ≤ Φ.n := by
  have := h.1.length_le_card
  simpa using this
theorem idxB_lin (Φ : CSP) (Lt : ℕ) : Φ.m + Φ.n + 4 ≤ idxB Φ Lt := by
  unfold idxB
  have h4 : (Φ.m + Φ.n + 4) ≤ (Φ.m + Φ.n + 4) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h6 : (Φ.m + Φ.n + 4) ^ 4 ≤ (Lt + 4) * (Φ.m + Φ.n + 4) ^ 4 := by
    apply Nat.le_mul_of_pos_left; omega
  omega
theorem idxB_sq (Φ : CSP) (Lt : ℕ) : (Φ.m + Φ.n + 4) ^ 2 ≤ idxB Φ Lt := by
  unfold idxB
  have h4 : (Φ.m + Φ.n + 4) ^ 2 ≤ (Φ.m + Φ.n + 4) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have h6 : (Φ.m + Φ.n + 4) ^ 4 ≤ (Lt + 4) * (Φ.m + Φ.n + 4) ^ 4 := by
    apply Nat.le_mul_of_pos_left; omega
  omega
theorem card_scope_le_n (Φ : CSP) (c : Fin Φ.m) : (Φ.scope c).card ≤ Φ.n := by
  have := Finset.card_le_univ (Φ.scope c); simpa using this
theorem card_scope_le_kmax (Φ : CSP) (c : Fin Φ.m) : (Φ.scope c).card ≤ Φ.kmax :=
  Finset.le_sup (f := fun c => (Φ.scope c).card) (Finset.mem_univ c)
theorem scopeList_length (Φ : CSP) (c : Fin Φ.m) : (scopeList Φ c).length = (Φ.scope c).card := by
  simp [scopeList]
set_option maxHeartbeats 1000000 in
theorem addv_spec {Φ : CSP} {W Lt : ℕ} (hW : capBits Φ Lt ≤ W) (s0 : St) (hlay : Lay Φ s0)
    (c : Fin Φ.m) (x : St) (wl : List (Fin Φ.n)) (hwl : WLAt Φ x wl)
    (h24 : x.loc 24 = c.val) (h10 : x.loc 10 = 0) (h11 : x.loc 11 = 1)
    (harr : ∀ j, j ≠ 9 → j ≠ 10 → j ≠ 11 → x.arr j = s0.arr j) :
    WP Φ W procsHL (addVarsHL 24)
      (fun y => ∃ wl', WLAt Φ y wl' ∧
        wl'.toFinset = wl.toFinset ∪ Φ.scope c ∧
        (∀ j, j ≠ 9 → j ≠ 10 → j ≠ 11 → y.arr j = x.arr j) ∧
        (∀ i, i ≠ 14 → i ≠ 25 → i ≠ 26 → i ≠ 27 → i ≠ 28 → i ≠ 29 → i ≠ 30 → y.loc i = x.loc i) ∧
        y.raw = x.raw ∧ y.depth = x.depth ∧ y.oracle = x.oracle ∧
        y.ops ≤ x.ops + 10 * Φ.kmax + 5) x := by
  classical
  have hsq := idxB_sq Φ Lt
  have hcn := card_scope_le_n Φ c
  have hck := card_scope_le_kmax Φ c
  have hoff0 := hlay.soff c
  have hoffle := hlay.soff_le c
  set off := s0.arr ASOFF c.val with hoff
  set sl := scopeList Φ c with hsl
  have hsll : sl.length = (Φ.scope c).card := scopeList_length Φ c
  have hmn : Φ.m * Φ.n + Φ.n + 1 ≤ (Φ.m + Φ.n + 4) ^ 2 := by nlinarith
  have hoffN : off.toNat ≤ Φ.m * Φ.n := by omega
  have hnI : Φ.n + 1 ≤ idxB Φ Lt := by omega
  unfold addVarsHL
  simp only [ASOFF, ASLEN, ASV, AMARK, APOS, AWL, VNW, VO, ifZero, forUp, inc]
  apply wp_seq
  apply wp_aload (by decide) (by decide) (by decide) (by decide) (by rw [h24]; positivity)
  apply wp_seq
  apply wp_aload (by decide) (by decide) (by decide) (by decide)
    (by simp [Function.update_apply, h24])
  have e2 : x.arr 2 c.val = off := by rw [harr 2 (by decide) (by decide) (by decide)]; rfl
  have e3 : x.arr 3 c.val = (Φ.scope c).card := by
    rw [harr 3 (by decide) (by decide) (by decide)]; exact hlay.slen c
  have e4 : ∀ (j : ℕ) (hj : j < sl.length), x.arr 4 (off.toNat + j) = ((sl[j]'hj).val : ℤ) := by
    intro j hj; rw [harr 4 (by decide) (by decide) (by decide)]; exact hlay.sv c j hj
  simp only [setLoc_loc, Function.update_apply, tick_loc, setLoc_arr, tick_arr, h24,
    show (24 : ℕ) ≠ 25 by decide, if_false, Int.toNat_natCast, e2, e3, if_true]
  let x1 := ((x.setLoc 25 off).tick.setLoc 26 ((Φ.scope c).card : ℤ)).tick
  let P : ℕ → St → Prop := fun j y =>
    y.loc 27 = j ∧ y.loc 25 = off ∧ y.loc 26 = (Φ.scope c).card ∧
    (∃ wl', WLAt Φ y wl' ∧ wl'.toFinset = wl.toFinset ∪ (sl.take j).toFinset) ∧
    (∀ j, j ≠ 9 → j ≠ 10 → j ≠ 11 → y.arr j = x.arr j) ∧
    (∀ i, i ≠ 14 → i ≠ 25 → i ≠ 26 → i ≠ 27 → i ≠ 28 → i ≠ 29 → i ≠ 30 → y.loc i = x.loc i) ∧
    y.raw = x.raw ∧ y.depth = x.depth ∧ y.oracle = x.oracle ∧
    y.ops ≤ x.ops + 3 + 9 * j
  apply wp_seq
  apply wp_lit (by decide) (bl_zero_le W)
  apply wp_loop (by decide) (by decide) (Φ.scope c).card P
  · rintro j y _ ⟨h27, -, h26, -⟩
    rw [h27, h26]; omega
  · rintro j hj y ⟨h27, h25, h26, ⟨wl', hw', hset⟩, yarr, yloc, yraw, ydep, yor, yops⟩
    have hjl : j < sl.length := by omega
    obtain ⟨v, hv⟩ : ∃ v, sl[j]'hjl = v := ⟨_, rfl⟩
    have y10 : y.loc 10 = 0 := by
      rw [yloc 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]; exact h10
    have y11 : y.loc 11 = 1 := by
      rw [yloc 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]; exact h11
    have hwn := wl_length_le hw'
    obtain ⟨hnd, h14w, hLw, hPw, hMw⟩ := hw'
    apply wp_seq
    apply wp_seq
    apply wp_add (by decide) (by decide) (by decide)
      (bl_le hW _ (by rw [h25, h27]; positivity)
        (by rw [h25, h27]; have : (off.toNat : ℤ) = off := Int.toNat_of_nonneg hoff0
            omega))
    apply wp_seq
    apply wp_aload (by decide) (by decide) (by decide) (by decide)
      (by simp [Function.update_apply, h25, h27]; omega)
    have e28 : (((y.setLoc 28 (y.loc 25 + y.loc 27)).tick.loc 28).toNat) = off.toNat + j := by
      simp [Function.update_apply, h25, h27]; omega
    simp only [e28, tick_arr, setLoc_arr]
    rw [yarr 4 (by decide) (by decide) (by decide), e4 j hjl, hv]
    apply wp_seq
    apply wp_aload (by decide) (by decide) (by decide) (by decide)
      (by simp [Function.update_apply])
    simp only [setLoc_loc, Function.update_apply, tick_loc, setLoc_arr, tick_arr,
      show (29 : ℕ) ≠ 28 by decide, if_false, if_true, Int.toNat_natCast, hMw v]
    have hset' : (sl.take (j + 1)).toFinset = (sl.take j).toFinset ∪ {v} := by
      rw [List.take_succ_eq_append_getElem hjl, List.toFinset_append, hv]; simp
    apply wp_ite (by decide) (by decide)
    · intro hc
      have hvw : v ∉ wl' := by
        intro hn; rw [if_pos hn] at hc; simp [Function.update_apply, y11] at hc
      rw [if_neg hvw]
      have hwl1 : wl'.length + 1 ≤ idxB Φ Lt := by omega
      have hj1 : j + 1 ≤ idxB Φ Lt := by omega
      apply wp_seq
      apply wp_astore (by decide) (by decide) (by decide) (by decide)
        (by simp [Function.update_apply])
      apply wp_seq
      apply wp_astore (by decide) (by decide) (by decide) (by decide)
        (by simp [Function.update_apply])
      apply wp_seq
      apply wp_astore (by decide) (by decide) (by decide) (by decide)
        (by simp [Function.update_apply, h14w])
      apply wp_add (by decide) (by decide) (by decide)
        (bl_le hW _ (by simp [Function.update_apply, h14w, y11]; positivity)
          (by simp [Function.update_apply, h14w, y11]; exact_mod_cast hwl1))
      apply wp_add (by decide) (by decide) (by decide)
        (bl_le hW _ (by simp [Function.update_apply, h27, y11]; positivity)
          (by simp [Function.update_apply, h27, y11]; exact_mod_cast hj1))
      refine ⟨by simp [Function.update_apply, h27, y11], by simp [Function.update_apply, h25],
        by simp [Function.update_apply, h26], ⟨wl' ++ [v], ?_, ?_⟩, ?_, ?_, by simp [yraw],
        by simp [ydep], by simp [yor], by simp; omega⟩
      · apply wl_push ⟨hnd, h14w, hLw, hPw, hMw⟩ v hvw
        · simp [Function.update_apply, y11]
        · simp [y11]
        · simp [Function.update_apply, h14w]
        · simp [Function.update_apply, h14w]
      · rw [List.toFinset_append, hset, hset', Finset.union_assoc]
        simp
      · intro j' h1 h2 h3
        simp only [tick_arr, setLoc_arr, setArr_arr, Function.update_of_ne h1,
          Function.update_of_ne h2, Function.update_of_ne h3]
        exact yarr j' h1 h2 h3
      · intro i h1 h2 h3 h4 h5 h6 h7
        simp only [tick_loc, setLoc_loc, setArr_loc, Function.update_of_ne h1,
          Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h4,
          Function.update_of_ne h5, Function.update_of_ne h6, Function.update_of_ne h7]
        exact yloc i h1 h2 h3 h4 h5 h6 h7
    · intro hc
      have hvw : v ∈ wl' := by
        by_contra hn; rw [if_neg hn] at hc; simp [Function.update_apply, y11] at hc
      rw [if_pos hvw]
      apply wp_skip
      apply wp_add (by decide) (by decide) (by decide)
        (bl_le hW _ (by simp [Function.update_apply, h27, y11]; positivity)
          (by simp [Function.update_apply, h27, y11]; omega))
      refine ⟨by simp [Function.update_apply, h27, y11], by simp [Function.update_apply, h25],
        by simp [Function.update_apply, h26], ⟨wl', ?_, ?_⟩, ?_, ?_, by simp [yraw],
        by simp [ydep], by simp [yor], by simp; omega⟩
      · exact wl_congr ⟨hnd, h14w, hLw, hPw, hMw⟩ (by simp [Function.update_apply])
          (by simp) (by simp) (by simp)
      · have hv' : v ∈ wl.toFinset ∪ (sl.take j).toFinset := by
          rw [← hset]; exact List.mem_toFinset.2 hvw
        rw [hset, hset']
        ext u; simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton]
        simp only [Finset.mem_union, List.mem_toFinset] at hv'
        constructor
        · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inl h)
        · rintro (h | h | h); exact Or.inl h; exact Or.inr h; subst h; exact hv'
      · intro j' h1 h2 h3; simp; exact yarr j' h1 h2 h3
      · intro i h1 h2 h3 h4 h5 h6 h7
        simp [Function.update_apply, h1, h2, h3, h4, h5, h6, h7]
        exact yloc i h1 h2 h3 h4 h5 h6 h7
  · rintro y ⟨-, -, -, ⟨wl', hw', hset⟩, yarr, yloc, yraw, ydep, yor, yops⟩
    refine ⟨wl', wl_congr hw' (by simp) (by simp) (by simp) (by simp), ?_, ?_, ?_, yraw, ydep,
      yor, by simp only; omega⟩
    · rw [hset, ← hsll, List.take_length]
      simp [hsl, scopeList]
    · intro j h1 h2 h3; exact yarr j h1 h2 h3
    · intro i h1 h2 h3 h4 h5 h6 h7; exact yloc i h1 h2 h3 h4 h5 h6 h7
  · refine ⟨by simp, by simp [Function.update_apply], by simp [Function.update_apply],
      ⟨wl, wl_congr hwl (by simp [Function.update_apply]) (by simp) (by simp) (by simp),
        by simp⟩, by simp, ?_, by simp, by simp, by simp, by simp⟩
    intro i h1 h2 h3 h4 h5 h6 h7
    simp [Function.update_apply, h1, h2, h3, h4, h5, h6, h7]
set_option maxHeartbeats 1000000 in
theorem listloop_spec {Φ : CSP} {W Lt : ℕ} (hW : capBits Φ Lt ≤ W) (s0 : St) (hlay : Lay Φ s0)
    (aj cl : ℕ) (haj : aj = 13 ∨ aj = 14) (hcl : cl = 15 ∨ cl = 16)
    (S B : Finset (Fin Φ.m)) (y0 : St) (wl : List (Fin Φ.n)) (hwl : WLAt Φ y0 wl)
    (hset : wl.toFinset = B.biUnion Φ.scope)
    (hL : ListAt y0 aj (sortedZ Φ S)) (hcnt : y0.loc cl = S.card) (h10 : y0.loc 10 = 0)
    (h11 : y0.loc 11 = 1) (harr : ∀ j, j ≠ 9 → j ≠ 10 → j ≠ 11 → y0.arr j = s0.arr j) :
    WP Φ W procsHL (forUp 22 cl (seqs [.aload 24 aj 22, addVarsHL 24]))
      (fun y => ∃ wl', WLAt Φ y wl' ∧ wl'.toFinset = (B ∪ S).biUnion Φ.scope ∧
        (∀ j, j ≠ 9 → j ≠ 10 → j ≠ 11 → y.arr j = y0.arr j) ∧
        (∀ i, i ≠ 14 → (i < 22 ∨ 31 ≤ i) → y.loc i = y0.loc i) ∧
        y.raw = y0.raw ∧ y.depth = y0.depth ∧ y.oracle = y0.oracle ∧
        y.ops ≤ y0.ops + 2 + S.card * (10 * Φ.kmax + 8)) y0 := by
  classical
  have hsq := idxB_sq Φ Lt
  have hSm : S.card ≤ Φ.m := by have := Finset.card_le_univ S; simpa using this
  have hmI : Φ.m + 1 ≤ idxB Φ Lt := by have := idxB_lin Φ Lt; omega
  have haj1 : 1 ≤ aj := by omega
  have haj2 : aj < NA := by unfold NA; omega
  have hcl2 : cl < NL := by unfold NL; omega
  set sl := S.sort (· ≤ ·) with hsl
  have hsll : sl.length = S.card := Finset.length_sort _
  let P : ℕ → St → Prop := fun i y =>
    y.loc 22 = i ∧
    (∃ wl', WLAt Φ y wl' ∧ wl'.toFinset = (B ∪ (sl.take i).toFinset).biUnion Φ.scope) ∧
    (∀ j, j ≠ 9 → j ≠ 10 → j ≠ 11 → y.arr j = y0.arr j) ∧
    (∀ i, i ≠ 14 → (i < 22 ∨ 31 ≤ i) → y.loc i = y0.loc i) ∧
    y.raw = y0.raw ∧ y.depth = y0.depth ∧ y.oracle = y0.oracle ∧
    y.ops ≤ y0.ops + 1 + i * (10 * Φ.kmax + 7)
  unfold forUp
  apply wp_seq
  apply wp_lit (by decide) (bl_zero_le W)
  apply wp_loop (by decide) hcl2 S.card P
  · rintro i y _ ⟨h22, -, -, yloc, -⟩
    rw [h22, yloc cl (by omega) (by omega), hcnt]
    omega
  · rintro i hi y ⟨h22, ⟨wl', hw', hs'⟩, yarr, yloc, yraw, ydep, yor, yops⟩
    have hil : i < sl.length := by omega
    have y10 : y.loc 10 = 0 := by rw [yloc 10 (by decide) (by decide)]; exact h10
    have y11 : y.loc 11 = 1 := by rw [yloc 11 (by decide) (by decide)]; exact h11
    have hval : y.arr aj i = ((sl[i]'hil).val : ℤ) := by
      rw [yarr aj (by omega) (by omega) (by omega)]
      have := hL i (by rw [sortedZ_length]; omega)
      rw [this]; simp [sortedZ, hsl]
    apply wp_seq
    apply wp_seq
    apply wp_aload (by decide) haj1 haj2 (by decide) (by rw [h22]; positivity)
    simp only [h22, Int.toNat_natCast, hval]
    refine wp_mono (addv_spec hW s0 hlay (sl[i]'hil) _ wl' ?_ (by simp) (by simp [y10])
      (by simp [y11]) ?_) ?_
    · exact wl_congr hw' (by simp) (by simp) (by simp) (by simp)
    · intro j h1 h2 h3; simp; rw [yarr j h1 h2 h3]; exact harr j h1 h2 h3
    rintro z ⟨wl'', hw'', hs'', zarr, zloc, zraw, zdep, zor, zops⟩
    have z22 : z.loc 22 = i := by
      rw [zloc 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]; simp [h22]
    have z11 : z.loc 11 = 1 := by
      rw [zloc 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]; simp [y11]
    unfold inc
    simp only [VO]
    apply wp_add (by decide) (by decide) (by decide)
      (bl_le hW _ (by rw [z22, z11]; positivity) (by rw [z22, z11]; push_cast; omega))
    refine ⟨by simp [z22, z11], ⟨wl'', wl_congr hw'' (by simp) (by simp) (by simp) (by simp), ?_⟩,
      ?_, ?_, by simp [zraw, yraw], by simp [zdep, ydep], by simp [zor, yor], ?_⟩
    · rw [hs'', hs', List.take_succ_eq_append_getElem hil, List.toFinset_append]
      ext u; simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, List.mem_append,
        List.mem_singleton]
      constructor
      · rintro (⟨a, ha, hu⟩ | hu)
        · rcases ha with ha | ha
          · exact ⟨a, Or.inl ha, hu⟩
          · exact ⟨a, Or.inr (Or.inl ha), hu⟩
        · exact ⟨_, Or.inr (Or.inr rfl), hu⟩
      · rintro ⟨a, ha | ha | rfl, hu⟩
        · exact Or.inl ⟨a, Or.inl ha, hu⟩
        · exact Or.inl ⟨a, Or.inr ha, hu⟩
        · exact Or.inr hu
    · intro j h1 h2 h3; simp; rw [zarr j h1 h2 h3]; simp; exact yarr j h1 h2 h3
    · intro i' h1 h2
      have h3 : i' ≠ 22 := by omega
      simp [Function.update_apply, h3]
      rw [zloc i' h1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      have h4 : i' ≠ 24 := by omega
      simp [Function.update_apply, h4]
      exact yloc i' h1 h2
    · simp
      have := zops; simp at this
      have e : (i + 1) * (10 * Φ.kmax + 7) = i * (10 * Φ.kmax + 7) + 10 * Φ.kmax + 7 := by ring
      omega
  · rintro y ⟨-, ⟨wl', hw', hs'⟩, yarr, yloc, yraw, ydep, yor, yops⟩
    refine ⟨wl', wl_congr hw' (by simp) (by simp) (by simp) (by simp), ?_, yarr, yloc, yraw,
      ydep, yor, ?_⟩
    · rw [hs', ← hsll, List.take_length, hsl, Finset.sort_toFinset]
    · simp only
      have e : S.card * (10 * Φ.kmax + 8) = S.card * (10 * Φ.kmax + 7) + S.card := by ring
      omega
  · refine ⟨by simp, ⟨wl, wl_congr hwl (by simp [Function.update_apply]) (by simp) (by simp)
      (by simp), by simp [hset]⟩, by simp, ?_, by simp, by simp, by simp, by simp⟩
    intro i h1 h2
    have h3 : i ≠ 22 := by omega
    simp [Function.update_apply, h3]
theorem clear_spec {Φ : CSP} {W Lt : ℕ} (hW : capBits Φ Lt ≤ W) (s : St) (hlay : Lay Φ s) :
    WP Φ W procsHL (forUp 22 VN (.astore AMARK 22 VZ))
      (fun y => (∀ v : Fin Φ.n, y.arr 9 v.val = 0) ∧ (∀ j, j ≠ 9 → y.arr j = s.arr j) ∧
        (∀ i, i ≠ 22 → y.loc i = s.loc i) ∧ y.raw = s.raw ∧ y.depth = s.depth ∧
        y.oracle = s.oracle ∧ y.ops ≤ s.ops + 3 * Φ.n + 2) s := by
  have hsq := idxB_sq Φ Lt
  have hnI : Φ.n + 1 ≤ idxB Φ Lt := by have := idxB_lin Φ Lt; omega
  have h5 : s.loc 5 = Φ.n := hlay.n
  have h10 : s.loc 10 = 0 := hlay.z
  have h11 : s.loc 11 = 1 := hlay.o
  let P : ℕ → St → Prop := fun i y =>
    y.loc 22 = i ∧ (∀ v, v < i → y.arr 9 v = 0) ∧ (∀ j, j ≠ 9 → y.arr j = s.arr j) ∧
    (∀ i, i ≠ 22 → y.loc i = s.loc i) ∧ y.raw = s.raw ∧ y.depth = s.depth ∧
    y.oracle = s.oracle ∧ y.ops ≤ s.ops + 1 + 2 * i
  unfold forUp
  simp only [VN, AMARK, VZ, inc, VO]
  apply wp_seq
  apply wp_lit (by decide) (bl_zero_le W)
  apply wp_loop (by decide) (by decide) Φ.n P
  · rintro i y _ ⟨h22, -, -, yloc, -⟩
    rw [h22, yloc 5 (by decide), h5]; omega
  · rintro i hi y ⟨h22, hm, yarr, yloc, yraw, ydep, yor, yops⟩
    have y10 : y.loc 10 = 0 := by rw [yloc 10 (by decide)]; exact h10
    have y11 : y.loc 11 = 1 := by rw [yloc 11 (by decide)]; exact h11
    apply wp_seq
    apply wp_astore (by decide) (by decide) (by decide) (by decide) (by rw [h22]; positivity)
    apply wp_add (by decide) (by decide) (by decide)
      (bl_le hW _ (by simp [h22, y11]; positivity) (by simp [h22, y11]; omega))
    refine ⟨by simp [h22, y11], ?_, ?_, ?_, by simp [yraw], by simp [ydep], by simp [yor],
      by simp; omega⟩
    · intro v hv
      simp only [tick_arr, setLoc_arr, setArr_arr, Function.update_self, h22, Int.toNat_natCast,
        y10]
      by_cases hvi : v = i
      · subst hvi; simp
      · rw [Function.update_of_ne hvi]; exact hm v (by omega)
    · intro j hj
      simp only [tick_arr, setLoc_arr, setArr_arr, Function.update_of_ne hj]
      exact yarr j hj
    · intro i' hi'
      simp only [tick_loc, setLoc_loc, setArr_loc, Function.update_of_ne hi']
      exact yloc i' hi'
  · rintro y ⟨-, hm, yarr, yloc, yraw, ydep, yor, yops⟩
    exact ⟨fun v => hm v.val v.isLt, yarr, yloc, yraw, ydep, yor, by simp only; omega⟩
  · refine ⟨by simp, fun v hv => absurd hv (Nat.not_lt_zero _), by simp, ?_, by simp, by simp,
      by simp, by simp⟩
    intro i hi
    simp [Function.update_of_ne hi]
end ListsAux
variable (Φ : CSP)
open ListsAux in
theorem lists_spec (W Lt : ℕ) : ListsSpec Φ W Lt := by
  intro E T R lev s hlay hE hT hR _hTE h17 hlev hW
  show WP Φ W procsHL listsHL _ s
  have hm4 : s.loc 4 = Φ.m := hlay.m
  unfold listsHL
  simp only [VNT, VNF, VM]
  apply wp_seq
  apply wp_lit (by decide) (bl_zero_le W)
  apply wp_seq
  apply wp_lit (by decide) (bl_zero_le W)
  apply wp_seq
  apply wp_lit (by decide) (bl_zero_le W)
  apply wp_loop (by decide) (by decide) Φ.m (LInv Φ s T (progFree1 Φ E T R))
  · rintro k st _ ⟨h22, -, -, -, -, -, hloc, -⟩
    rw [h22, hloc 4 (by decide) (by decide) (by omega), hm4]
    omega
  · intro k hk st hst
    exact outer_body hW E T R lev hlev s hlay hE hT hR h17 k hk st hst
  · rintro st ⟨-, h15, hTL, h16, hFL, harr, hloc, hraw, hdep, hor, hops⟩
    rw [pre_full] at h15 hTL h16 hFL
    refine ⟨by simp [VNT, h15, sortedZ_length], fun i hi => hTL i hi,
      by simp [VNF, h16, sortedZ_length], fun i hi => hFL i hi, ?_, ?_, hraw, hdep, hor, ?_⟩
    · intro j h1 h2; exact harr j h1 h2
    · intro i h1 h2 h3; exact hloc i h1 h2 h3
    · simp only
      have : Φ.m * (12 * Φ.m + 30) + Φ.m + 4 ≤ 40 * (Φ.m + Φ.n + 2) ^ 2 := by
        have h2 := Nat.pow_le_pow_left (by omega : Φ.m + 2 ≤ Φ.m + Φ.n + 2) 2
        nlinarith
      nlinarith
  · refine ⟨by simp, by simp [pre_zero], by intro i hi; simp [pre_zero] at hi,
      by simp [pre_zero], by intro i hi; simp [pre_zero] at hi, by simp, ?_, by simp, by simp,
      by simp, by simp⟩
    intro i h1 h2 h3
    have : i ≠ 22 := by omega
    simp [Function.update_apply, h1, h2, this]
open ListsAux in
theorem vars_spec (W Lt : ℕ) : VarsSpec Φ W Lt := by
  classical
  intro T F s hlay hTL hVNT hFL hVNF hW
  show WP Φ W procsHL varsHL _ s
  have hTm : T.card ≤ Φ.m := by have := Finset.card_le_univ T; simpa using this
  have hFm : F.card ≤ Φ.m := by have := Finset.card_le_univ F; simpa using this
  unfold varsHL
  apply wp_seq
  refine wp_mono (clear_spec hW s hlay) ?_
  rintro s1 ⟨m1, arr1, loc1, raw1, dep1, or1, ops1⟩
  simp only [VNW, VNT, ATL, VNF, AF1]
  apply wp_seq
  apply wp_lit (by decide) (bl_zero_le W)
  have hw0 : WLAt Φ ((s1.setLoc 14 0).tick) [] := by
    refine ⟨List.nodup_nil, by simp, fun i hi => by simp at hi, fun j hj => by simp at hj, ?_⟩
    intro v; simp [m1 v]
  apply wp_seq
  refine wp_mono (listloop_spec hW s hlay 14 15 (by decide) (by decide) T ∅ _ [] hw0 (by simp)
    (fun i hi => by simp; rw [arr1 14 (by decide)]; exact hTL i hi)
    (by simp; rw [loc1 15 (by decide)]; exact hVNT)
    (by simp; rw [loc1 10 (by decide)]; exact hlay.z)
    (by simp; rw [loc1 11 (by decide)]; exact hlay.o)
    (fun j h1 h2 h3 => by simp; exact arr1 j h1)) ?_
  rintro y1 ⟨wl1, hw1, hs1, arr2, loc2, raw2, dep2, or2, ops2⟩
  refine wp_mono (listloop_spec hW s hlay 13 16 (by decide) (by decide) F (∅ ∪ T) y1 wl1 hw1 hs1
    (fun i hi => by rw [arr2 13 (by decide) (by decide) (by decide)]; simp;
                    rw [arr1 13 (by decide)]; exact hFL i hi)
    (by rw [loc2 16 (by decide) (by omega)]; simp; rw [loc1 16 (by decide)]; exact hVNF)
    (by rw [loc2 10 (by decide) (by omega)]; simp; rw [loc1 10 (by decide)]; exact hlay.z)
    (by rw [loc2 11 (by decide) (by omega)]; simp; rw [loc1 11 (by decide)]; exact hlay.o)
    (fun j h1 h2 h3 => by rw [arr2 j h1 h2 h3]; simp; exact arr1 j h1)) ?_
  rintro y2 ⟨wl2, hw2, hs2, arr3, loc3, raw3, dep3, or3, ops3⟩
  obtain ⟨hnd, h14, hL, hP, -⟩ := hw2
  refine ⟨wl2, hnd, by rw [hs2]; simp, by simpa [VNW] using h14, by simpa [AWL] using hL,
    by simpa [APOS] using hP, ?_, ?_, by simp [raw3, raw2, raw1], by simp [dep3, dep2, dep1],
    by simp [or3, or2, or1], ?_⟩
  · intro j h1 h2 h3
    try simp only [AMARK, APOS, AWL] at h1 h2 h3
    rw [arr3 j h1 h3 h2, arr2 j h1 h3 h2]; simp; exact arr1 j h1
  · intro i h1 h2
    try simp only [VNW] at h1
    rw [loc3 i h1 h2, loc2 i h1 h2]
    have : i ≠ 22 := by omega
    simp [Function.update_of_ne h1]; exact loc1 i this
  · simp at ops2
    have hk : 0 ≤ Φ.kmax := Nat.zero_le _
    have e1 : T.card * (10 * Φ.kmax + 8) ≤ Φ.m * (10 * Φ.kmax + 8) := Nat.mul_le_mul_right _ hTm
    have e2 : F.card * (10 * Φ.kmax + 8) ≤ Φ.m * (10 * Φ.kmax + 8) := Nat.mul_le_mul_right _ hFm
    have e3 : 3 * Φ.n + 7 + 2 * (Φ.m * (10 * Φ.kmax + 8)) ≤ 40 * (Φ.m + Φ.n + 2) ^ 2 * (Φ.kmax + 1) := by
      have h2 := Nat.pow_le_pow_left (by omega : Φ.m + Φ.n + 2 ≤ Φ.m + Φ.n + 2) 2
      nlinarith [Nat.zero_le (Φ.m * Φ.kmax), Nat.zero_le (Φ.n * Φ.kmax)]
    omega
end CountingLLL.DetCount.HL
end


