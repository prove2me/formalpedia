-- Prove2me | Definitions.hex_4c.hex_b7.Def_CountingLLL_DetCount_CL_MainA
-- name    : CountingLLL_DetCount_CL_MainA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:19:42.428148+00:00
-- url     : https://prove2.me/theorems/4cb7e763-814d-51df-850b-72c7d0aa73bf
-- title:
--   Counting LLL II, Theorem 1.2 program verification: MainA
-- statement:
--   Library unit `MainA` of the machine-checked proof of Theorem 1.2 (deterministic approximate counting) of *A Counting and Sampling Lovász Local Lemma II*: a structured program language compiled to the bit-cost oracle RAM, the counting program (truncated 2-tree expansion estimator of Section 4, computed by a depth-first search over the decisions of Algorithm 1), its specifications, and fully proved correctness and cost lemmas. The unit consists of definitions and proved supporting lemmas only; it states no open problems.
-- source:
--   A Counting and Sampling Lovász Local Lemma II, Section 4 (Algorithm 1, Lemmas 4.1-4.3, Proof of Theorem 1.2)

import Definitions.hex_4f.hex_12.Def_CountingLLL_DetCount_CL_Core
section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL.MainAux
open CountingLLL.DetCount CSP
variable {Φ : CSP} {W : ℕ} {procs : List Stmt}
theorem K {S T : Stmt} {s s₁ : St} {R : St → Prop} (h1 : Exec Φ W procs S s s₁)
    (h2 : ∃ s₂, Exec Φ W procs T s₁ s₂ ∧ R s₂) : ∃ s₂, Exec Φ W procs (.seq S T) s s₂ ∧ R s₂ := by
  obtain ⟨s₂, h, hR⟩ := h2; exact ⟨s₂, .seq _ _ _ _ _ h1 h, hR⟩
theorem KE {S T : Stmt} {s : St} {P R : St → Prop}
    (h1 : ∃ s₁, Exec Φ W procs S s s₁ ∧ P s₁)
    (h2 : ∀ s₁, P s₁ → ∃ s₂, Exec Φ W procs T s₁ s₂ ∧ R s₂) :
    ∃ s₂, Exec Φ W procs (.seq S T) s s₂ ∧ R s₂ := by
  obtain ⟨s₁, h, hP⟩ := h1
  obtain ⟨s₂, h', hR⟩ := h2 s₁ hP
  exact ⟨s₂, .seq _ _ _ _ _ h h', hR⟩
theorem bl_le {z : ℤ} {B : ℕ} (hB : Nat.size B ≤ W) (h : z.natAbs ≤ B) : bl z ≤ W :=
  (Nat.size_le_size h).trans hB
theorem bl_small (z : ℤ) (hz : 0 ≤ z) (hW : (z.toNat).size ≤ W) : bl z ≤ W := by
  unfold bl; rwa [show z.natAbs = z.toNat by omega]
theorem abstr {T : Stmt} {x : St} {R : St → Prop} (P : St → Prop)
    (h : ∀ y, P y → ∃ s₂, Exec Φ W procs T y s₂ ∧ R s₂) (hx : P x) :
    ∃ s₂, Exec Φ W procs T x s₂ ∧ R s₂ := h x hx
theorem fin1 {S : Stmt} {s s' : St} {R : St → Prop} (h : Exec Φ W procs S s s') (hR : R s') :
    ∃ s₂, Exec Φ W procs S s s₂ ∧ R s₂ := ⟨s', h, hR⟩
theorem forUp_rule {i n : ℕ} {body : Stmt} (hi : i < NL) (hn : n < NL) (hiv : i ≠ VO) (N : ℕ)
    (Q : ℕ → St → Prop) (s : St)
    (hb : ∀ k ≤ N, bl (k : ℤ) ≤ W)
    (hN : ∀ k y, k ≤ N → Q k y → y.loc i = k → y.loc n = N ∧ y.loc VO = 1)
    (hstart : Q 0 ((s.setLoc i 0).tick))
    (hbody : ∀ k < N, ∀ y, Q k y → y.loc i = k →
      ∃ y', Exec Φ W procs body y y' ∧ y'.loc i = k ∧ Q (k + 1) ((y'.setLoc i (k + 1)).tick)) :
    ∃ y, Q N y ∧ y.loc i = N ∧
      Exec Φ W procs (forUp i n body) s { y with ops := y.ops + (N + 1) } := by
  have hlit : Exec Φ W procs (.lit i 0) s ((s.setLoc i 0).tick) :=
    Exec.lit i 0 s hi (by simpa using hb 0 (Nat.zero_le _))
  obtain ⟨y, ⟨hQ, hy⟩, hE⟩ := loop_inv (Φ := Φ) (W := W) (procs := procs) (a := i) (b := n)
    (S := .seq body (inc i)) hi hn N (fun k y => Q k y ∧ y.loc i = k)
    (by
      intro k y hk hP
      obtain ⟨h1, h2⟩ := hN k y hk hP.1 hP.2
      rw [hP.2, h1]; exact_mod_cast Iff.rfl)
    (by
      intro k hk y hP
      obtain ⟨y', hE, hi', hQ⟩ := hbody k hk y hP.1 hP.2
      have hvo : y'.loc VO = 1 := by
        have := (hN (k + 1) _ hk hQ (by simp)).2
        simpa [Function.update_apply, Ne.symm hiv] using this
      refine ⟨_, Exec.seq _ _ _ _ _ hE (Exec.add i i VO y' hi hi (by decide) ?_), ?_⟩
      · rw [hi', hvo]; exact_mod_cast hb (k + 1) hk
      · rw [hi', hvo]; exact ⟨by exact_mod_cast hQ, by simp⟩)
    0 _ (Nat.zero_le _) ⟨hstart, by simp⟩
  exact ⟨y, hQ, hy, Exec.seq _ _ _ _ _ hlit (by simpa using hE)⟩
theorem layS_congr {s s' : St} (h : LayS Φ s) (hl : ∀ i ∈ [VM, VN, VZ, VO], s'.loc i = s.loc i)
    (ha : ∀ j ∈ [AQ, ASLEN, ASOFF, ASV], s'.arr j = s.arr j) : LayS Φ s' := by
  have e1 := hl VM (by simp); have e2 := hl VN (by simp); have e3 := hl VZ (by simp)
  have e4 := hl VO (by simp)
  have a1 := ha AQ (by simp); have a2 := ha ASLEN (by simp); have a3 := ha ASOFF (by simp)
  have a4 := ha ASV (by simp)
  exact ⟨by rw [e1]; exact h.m, by rw [e2]; exact h.n, by rw [e3]; exact h.z, by rw [e4]; exact h.o,
    by rw [a1]; exact h.q, by rw [a2]; exact h.slen, by rw [a3]; exact h.soff,
    by rw [a3]; exact h.soff_le, by rw [a3, a4]; exact h.sv⟩
theorem lay_congr {s s' : St} (h : Lay Φ s) (hl : ∀ i ∈ [VM, VN, VZ, VO], s'.loc i = s.loc i)
    (ha : ∀ j ∈ [AQ, ASLEN, ASOFF, ASV, AADJ], s'.arr j = s.arr j) : Lay Φ s' := by
  refine ⟨layS_congr h.toLayS hl (fun j hj => ha j (by simp at hj ⊢; tauto)), ?_⟩
  rw [ha AADJ (by simp)]; exact h.adj
theorem KF {i n : ℕ} {body T : Stmt} {s : St} {R : St → Prop} (N : ℕ) (Q : ℕ → St → Prop)
    (h : ∃ y, Q N y ∧ y.loc i = N ∧
      Exec Φ W procs (forUp i n body) s { y with ops := y.ops + (N + 1) })
    (h2 : ∀ y, Q N y → y.loc i = N →
      ∃ s₂, Exec Φ W procs T { y with ops := y.ops + (N + 1) } s₂ ∧ R s₂) :
    ∃ s₂, Exec Φ W procs (.seq (forUp i n body) T) s s₂ ∧ R s₂ := by
  obtain ⟨y, hQ, hy, hE⟩ := h
  exact K hE (h2 y hQ hy)
theorem forK {i n : ℕ} {body T : Stmt} {s : St} {R : St → Prop} (hi : i < NL) (hn : n < NL)
    (hiv : i ≠ VO) (N : ℕ) (Q : ℕ → St → Prop)
    (hb : ∀ k ≤ N, bl (k : ℤ) ≤ W)
    (hN : ∀ k y, k ≤ N → Q k y → y.loc i = k → y.loc n = N ∧ y.loc VO = 1)
    (hstart : Q 0 ((s.setLoc i 0).tick))
    (hbody : ∀ k < N, ∀ y, Q k y → y.loc i = k →
      ∃ y', Exec Φ W procs body y y' ∧ y'.loc i = k ∧ Q (k + 1) ((y'.setLoc i (k + 1)).tick))
    (h2 : ∀ y, Q N y → y.loc i = N →
      ∃ s₂, Exec Φ W procs T { y with ops := y.ops + (N + 1) } s₂ ∧ R s₂) :
    ∃ s₂, Exec Φ W procs (.seq (forUp i n body) T) s s₂ ∧ R s₂ :=
  KF N Q (forUp_rule hi hn hiv N Q s hb hN hstart hbody) h2
theorem forEnd {i n : ℕ} {body : Stmt} {s : St} {R : St → Prop} (hi : i < NL) (hn : n < NL)
    (hiv : i ≠ VO) (N : ℕ) (Q : ℕ → St → Prop)
    (hb : ∀ k ≤ N, bl (k : ℤ) ≤ W)
    (hN : ∀ k y, k ≤ N → Q k y → y.loc i = k → y.loc n = N ∧ y.loc VO = 1)
    (hstart : Q 0 ((s.setLoc i 0).tick))
    (hbody : ∀ k < N, ∀ y, Q k y → y.loc i = k →
      ∃ y', Exec Φ W procs body y y' ∧ y'.loc i = k ∧ Q (k + 1) ((y'.setLoc i (k + 1)).tick))
    (h2 : ∀ y, Q N y → y.loc i = N → R { y with ops := y.ops + (N + 1) }) :
    ∃ s₂, Exec Φ W procs (forUp i n body) s s₂ ∧ R s₂ := by
  obtain ⟨y, hQ, hy, hE⟩ := forUp_rule hi hn hiv N Q s hb hN hstart hbody
  exact ⟨_, hE, h2 y hQ hy⟩
end CountingLLL.DetCount.HL.MainAux
namespace CountingLLL.DetCount.HL.MainAux
open CountingLLL.DetCount CSP
theorem len_flatten_range {α : Type} (f : ℕ → List α) (m : ℕ) :
    ((List.range m).map f).flatten.length = ∑ i ∈ Finset.range m, (f i).length := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]
theorem getD_flatten_range {α : Type} (f : ℕ → List α) (d : α) :
    ∀ (m c t : ℕ), c < m → (ht : t < (f c).length) →
      ((List.range m).map f).flatten.getD (∑ i ∈ Finset.range c, (f i).length + t) d = (f c)[t] := by
  intro m
  induction m with
  | zero => intro c t hc; omega
  | succ m ih =>
    intro c t hc ht
    rw [List.range_succ, List.map_append, List.flatten_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h | h
    · have hle : ∑ i ∈ Finset.range c, (f i).length + t <
          ((List.range m).map f).flatten.length := by
        rw [len_flatten_range]
        calc ∑ i ∈ Finset.range c, (f i).length + t < ∑ i ∈ Finset.range (c + 1), (f i).length := by
              rw [Finset.sum_range_succ]; omega
          _ ≤ ∑ i ∈ Finset.range m, (f i).length :=
              Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
      rw [List.getD_append _ _ _ _ hle]
      exact ih c t h ht
    · subst h
      rw [List.getD_append_right _ _ _ _ (by rw [len_flatten_range]; omega), len_flatten_range]
      simp [List.getD_eq_getElem?_getD, ht]
variable (Φ : CSP)
noncomputable def slf (i : ℕ) : ℕ := if h : i < Φ.m then (Φ.scope ⟨i, h⟩).card else 0
noncomputable def sof (c : ℕ) : ℕ := ∑ i ∈ Finset.range c, slf Φ i
noncomputable def blk (i : ℕ) : List ℤ :=
  if h : i < Φ.m then ((Φ.scope ⟨i, h⟩).card : ℤ) :: (scopeList Φ ⟨i, h⟩).map (fun v => (v.val : ℤ))
  else []
theorem blk_len (i : ℕ) : (blk Φ i).length = (if i < Φ.m then 1 else 0) + slf Φ i := by
  unfold blk slf; split_ifs <;> simp [scopeList]; omega
theorem blocks_eq : ((List.finRange Φ.m).map (fun c =>
    ((Φ.scope c).card : ℤ) :: (scopeList Φ c).map (fun v => (v.val : ℤ)))) =
    (List.range Φ.m).map (blk Φ) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
  simp at h1
  simp [blk, h1]
theorem sum_blk_len (c : ℕ) (hc : c ≤ Φ.m) :
    ∑ i ∈ Finset.range c, (blk Φ i).length = c + sof Φ c := by
  unfold sof
  rw [Finset.sum_congr rfl (fun i hi => blk_len Φ i), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_congr rfl (fun i hi => by
    rw [if_pos (lt_of_lt_of_le (Finset.mem_range.1 hi) hc)])]
  simp
theorem slf_le (i : ℕ) : slf Φ i ≤ Φ.n := by
  unfold slf; split_ifs
  · exact (Finset.card_le_univ _).trans (by simp)
  · exact Nat.zero_le _
theorem slf_le_k (i : ℕ) : slf Φ i ≤ Φ.kmax := by
  unfold slf; split_ifs with h
  · exact Finset.le_sup (f := fun c => (Φ.scope c).card) (Finset.mem_univ _)
  · exact Nat.zero_le _
theorem sof_le (c : ℕ) : sof Φ c ≤ c * Φ.n := by
  unfold sof
  calc ∑ i ∈ Finset.range c, slf Φ i ≤ ∑ i ∈ Finset.range c, Φ.n :=
        Finset.sum_le_sum (fun i _ => slf_le Φ i)
    _ = c * Φ.n := by simp
theorem sof_le_k (c : ℕ) : sof Φ c ≤ c * Φ.kmax := by
  unfold sof
  calc ∑ i ∈ Finset.range c, slf Φ i ≤ ∑ i ∈ Finset.range c, Φ.kmax :=
        Finset.sum_le_sum (fun i _ => slf_le_k Φ i)
    _ = c * Φ.kmax := by simp
theorem sof_succ (c : ℕ) : sof Φ (c + 1) = sof Φ c + slf Φ c := by
  unfold sof; rw [Finset.sum_range_succ]
theorem ci_nat (s₀ a : ℕ) : countingInput Φ s₀ (a : ℤ) = ((s₀ : ℤ) :: cspWords Φ).getD a 0 := by
  simp [countingInput, listMem]
theorem ci_neg (s₀ : ℕ) (a : ℤ) (h : a < 0) : countingInput Φ s₀ a = 0 := by
  simp [countingInput, listMem, show ¬ 0 ≤ a by omega]
theorem ci_0 (s₀ : ℕ) : countingInput Φ s₀ 0 = s₀ := by
  simpa using ci_nat Φ s₀ 0
theorem ci_1 (s₀ : ℕ) : countingInput Φ s₀ 1 = Φ.n := by
  simpa [cspWords] using ci_nat Φ s₀ 1
theorem ci_2 (s₀ : ℕ) : countingInput Φ s₀ 2 = Φ.m := by
  simpa [cspWords] using ci_nat Φ s₀ 2
theorem ci_q (s₀ v : ℕ) (hv : v < Φ.n) : countingInput Φ s₀ ((3 + v : ℕ) : ℤ) = Φ.q ⟨v, hv⟩ := by
  rw [ci_nat]
  rw [show 3 + v = (2 + v) + 1 by omega, List.getD_cons_succ]
  unfold cspWords
  rw [List.append_assoc, List.append_assoc, List.getD_append_right _ _ _ _ (by simp),
    List.getD_append _ _ _ _ (by simp; omega)]
  simp [List.getD_eq_getElem?_getD, hv]
theorem ci_blk (s₀ c t : ℕ) (hc : c < Φ.m) (ht : t < (blk Φ c).length) :
    countingInput Φ s₀ ((3 + Φ.n + (c + sof Φ c) + t : ℕ) : ℤ) = (blk Φ c)[t] := by
  rw [ci_nat]
  rw [show 3 + Φ.n + (c + sof Φ c) + t = (2 + Φ.n + (c + sof Φ c + t)) + 1 by omega,
    List.getD_cons_succ]
  unfold cspWords
  have hF := getD_flatten_range (blk Φ) 0 Φ.m c t hc ht
  rw [sum_blk_len Φ c hc.le] at hF
  have hlen : c + sof Φ c + t < ((List.range Φ.m).map (blk Φ)).flatten.length := by
    rw [len_flatten_range, sum_blk_len Φ Φ.m le_rfl]
    have := blk_len Φ c
    have h2 : sof Φ (c + 1) ≤ sof Φ Φ.m :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
    rw [sof_succ] at h2
    rw [if_pos hc] at this
    omega
  rw [blocks_eq]
  rw [List.getD_append _ _ _ _ (by simp only [List.length_append]; simp only [List.length_cons,
    List.length_nil, List.length_map, List.length_finRange]; omega)]
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_finRange]
  rw [show 2 + Φ.n + (c + sof Φ c + t) - (0 + 1 + 1 + Φ.n) = c + sof Φ c + t by omega]
  exact hF
theorem ci_blk' (s₀ c t : ℕ) (hc : c < Φ.m) (ht : t < (blk Φ c).length) :
    countingInput Φ s₀ ((3 + Φ.n + (c + sof Φ c) + t : ℕ) : ℤ) = (blk Φ c).getD t 0 := by
  rw [ci_blk Φ s₀ c t hc ht, List.getD_eq_getElem _ _ ht]
theorem blk_len' (c : ℕ) (hc : c < Φ.m) : (blk Φ c).length = slf Φ c + 1 := by
  rw [blk_len, if_pos hc]; omega
theorem blk_0 (c : ℕ) (hc : c < Φ.m) : (blk Φ c).getD 0 0 = (slf Φ c : ℤ) := by
  simp [blk, slf, hc]
theorem blk_succ (c : ℕ) (hc : c < Φ.m) (j : ℕ) (hj : j < (scopeList Φ ⟨c, hc⟩).length) :
    (blk Φ c).getD (j + 1) 0 = (((scopeList Φ ⟨c, hc⟩)[j]'hj).val : ℤ) := by
  simp [blk, hc, List.getD_eq_getElem?_getD, hj]
theorem slf_eq (c : Fin Φ.m) : slf Φ c.val = (Φ.scope c).card := by simp [slf, c.isLt]
theorem scopeList_len (c : Fin Φ.m) : (scopeList Φ c).length = slf Φ c.val := by
  rw [slf_eq]; simp [scopeList]
theorem sof_mono {a b : ℕ} (h : a ≤ b) : sof Φ a ≤ sof Φ b :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)
end CountingLLL.DetCount.HL.MainAux
namespace CountingLLL.DetCount.HL.MainAux
open CountingLLL.DetCount CSP
variable {Φ : CSP} {W : ℕ} {procs : List Stmt}
theorem afam_loop (y : St) (k : ℕ) (h4 : y.loc 4 = Φ.m) (h10 : y.loc 10 = 0) (h11 : y.loc 11 = 1)
    (h37 : y.loc 37 = k) (hb : ∀ j ≤ Φ.m, bl (j : ℤ) ≤ W) :
    ∃ y', Exec Φ W procs (forUp 18 4 (.ite 37 18 (.astore 6 18 10) (.astore 6 18 11))) y y' ∧
      (∀ c < Φ.m, y'.arr 6 c = if c ≤ k then 1 else 0) ∧ (∀ j, j ≠ 6 → y'.arr j = y.arr j) ∧
      (∀ x, x ≠ 18 → y'.loc x = y.loc x) ∧ y'.raw = y.raw ∧ y'.depth = y.depth ∧
      y'.oracle = y.oracle ∧ y'.ops = y.ops + 4 * Φ.m + 2 := by
  obtain ⟨z, hQ, -, hE⟩ := forUp_rule (Φ := Φ) (W := W) (procs := procs) (i := 18) (n := 4)
    (body := .ite 37 18 (.astore 6 18 10) (.astore 6 18 11)) (by decide) (by decide) (by decide)
    Φ.m (fun c z => (∀ c' < c, z.arr 6 c' = if c' ≤ k then 1 else 0) ∧
      (∀ j, j ≠ 6 → z.arr j = y.arr j) ∧ (∀ x, x ≠ 18 → z.loc x = y.loc x) ∧ z.raw = y.raw ∧
      z.depth = y.depth ∧ z.oracle = y.oracle ∧ z.ops = y.ops + 1 + 3 * c) y hb
    (by
      intro c z _ hQ _
      exact ⟨by rw [hQ.2.2.1 4 (by decide), h4], by rw [hQ.2.2.1 VO (by decide)]; exact h11⟩)
    (by
      refine ⟨fun c' hc' => absurd hc' (Nat.not_lt_zero _), fun j _ => rfl, fun x hx => ?_, rfl, rfl,
        rfl, by simp⟩
      simp [Function.update_apply, hx])
    (by
      intro c hc z hQ hz18
      obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hQ
      have z37 : z.loc 37 = k := by rw [q3 37 (by decide), h37]
      by_cases hkc : k < c
      · have hE := Exec.iteT (Φ := Φ) (W := W) (procs := procs) 37 18 (.astore 6 18 10)
          (.astore 6 18 11) z _ (by decide) (by decide) (by rw [z37, hz18]; exact_mod_cast hkc)
          (Exec.astore 6 18 10 z (by decide) (by decide) (by decide) (by decide)
            (by rw [hz18]; positivity))
        refine ⟨_, hE, by simp [hz18], ?_⟩
        refine ⟨fun c' hc' => ?_, fun j hj => ?_, fun x hx => ?_, by simp [q4], by simp [q5],
          by simp [q6], by simp [q7]; ring⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | h
          · simp [hz18, Function.update_apply, show c' ≠ c by omega, q1 c' h]
          · subst h
            simp [hz18, q3 10 (by decide), h10, show ¬ c' ≤ k by omega]
        · simp [Function.update_apply, hj, q2 j hj]
        · simp [Function.update_apply, hx, q3 x hx]
      · have hE := Exec.iteF (Φ := Φ) (W := W) (procs := procs) 37 18 (.astore 6 18 10)
          (.astore 6 18 11) z _ (by decide) (by decide) (by rw [z37, hz18]; exact_mod_cast hkc)
          (Exec.astore 6 18 11 z (by decide) (by decide) (by decide) (by decide)
            (by rw [hz18]; positivity))
        refine ⟨_, hE, by simp [hz18], ?_⟩
        refine ⟨fun c' hc' => ?_, fun j hj => ?_, fun x hx => ?_, by simp [q4], by simp [q5],
          by simp [q6], by simp [q7]; ring⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | h
          · simp [hz18, Function.update_apply, show c' ≠ c by omega, q1 c' h]
          · subst h
            simp [hz18, q3 11 (by decide), h11, show c' ≤ k by omega]
        · simp [Function.update_apply, hj, q2 j hj]
        · simp [Function.update_apply, hx, q3 x hx])
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hQ
  exact ⟨_, hE, q1, q2, q3, q4, q5, q6, by simp [q7]; ring⟩
theorem costR_le_costMax' {L Lt : ℕ} (h : L ≤ Lt) (E : Finset (Fin Φ.m)) (c : Fin Φ.m) :
    costR Φ L E c ≤ costMax Φ Lt := by
  unfold costMax
  refine le_trans ?_ (Finset.le_sup (f := fun L => (Finset.univ : Finset (Finset (Fin Φ.m))).sup
    fun E => (Finset.univ : Finset (Fin Φ.m)).sup fun c => costR Φ L E c)
    (Finset.mem_range.2 (Nat.lt_succ_of_le h)))
  refine le_trans ?_ (Finset.le_sup (f := fun E => (Finset.univ : Finset (Fin Φ.m)).sup
    fun c => costR Φ L E c) (Finset.mem_univ E))
  exact Finset.le_sup (f := fun c => costR Φ L E c) (Finset.mem_univ c)
def qfn (Φ : CSP) (j : ℕ) : ℕ := if h : j < Φ.n then Φ.q ⟨j, h⟩ else 1
theorem qfn_le (j : ℕ) : qfn Φ j ≤ 2 ^ Φ.qmax := by
  unfold qfn
  split_ifs with h
  · exact le_trans (Finset.le_sup (f := Φ.q) (Finset.mem_univ _)) (Nat.lt_two_pow_self).le
  · exact Nat.one_le_two_pow
theorem prod_qfn_le (k : ℕ) (hk : k ≤ Φ.n) : ∏ j ∈ Finset.range k, qfn Φ j ≤ 2 ^ (Φ.qmax * Φ.n) := by
  calc ∏ j ∈ Finset.range k, qfn Φ j ≤ (2 ^ Φ.qmax) ^ (Finset.range k).card :=
        Finset.prod_le_pow_card _ _ _ (fun j _ => qfn_le j)
    _ = 2 ^ (Φ.qmax * k) := by rw [Finset.card_range, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hk)
theorem prod_qfn_n : ∏ j ∈ Finset.range Φ.n, qfn Φ j = ∏ v, Φ.q v := by
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl (fun v _ => ?_)
  simp [qfn, v.isLt]
def pfam (Φ : CSP) (k : ℕ) : Finset (Fin Φ.m) := Finset.univ.filter (fun j : Fin Φ.m => j.val < k + 1)
noncomputable def gf (Φ : CSP) (L k : ℕ) : ℝ :=
  if h : k < Φ.m then 1 - Φ.rhat L (pfam Φ k) ⟨k, h⟩ else 1
theorem prod_gf_m (L : ℕ) :
    ∏ k ∈ Finset.range Φ.m, gf Φ L k =
      ∏ i : Fin Φ.m, (1 - Φ.rhat L (Finset.univ.filter (fun j : Fin Φ.m => j.val < i.val + 1)) i) := by
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl (fun v _ => ?_)
  simp [gf, v.isLt, pfam]
end CountingLLL.DetCount.HL.MainAux
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP MainAux
variable (Φ : CSP)
theorem product_spec (hΦ : Φ.Condition11) (W Lt : ℕ) : ProductSpec Φ W Lt := by
  intro s hL hLT hW hd hR
  have hm : s.loc 4 = Φ.m := hL.m
  have hn : s.loc 5 = Φ.n := hL.n
  have hz : s.loc 10 = 0 := hL.z
  have ho : s.loc 11 = 1 := hL.o
  have hLT' : s.loc 12 = Lt := hLT
  set CM := costMax Φ Lt with hCM
  set E0 := Φ.qmax * Φ.n + (CM + 1) * Φ.m with hE0
  set IB := idxB Φ Lt with hIB
  have hcap : capBits Φ Lt = (Φ.m + Φ.n + 1) * (CM + Φ.qmax + 2) + Nat.size IB := rfl
  have hE0W : E0 < W := by
    have : E0 < (Φ.m + Φ.n + 1) * (CM + Φ.qmax + 2) := by
      rw [hE0]; nlinarith [Nat.zero_le CM, Nat.zero_le Φ.qmax, Nat.zero_le Φ.m, Nat.zero_le Φ.n]
    omega
  have hIBW : Nat.size IB ≤ W := by omega
  have hblE : ∀ z : ℤ, z.natAbs ≤ 2 ^ E0 → bl z ≤ W := fun z h =>
    Nat.size_le.2 (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) hE0W))
  have hblI : ∀ z : ℤ, z.natAbs ≤ IB → bl z ≤ W := fun z h => bl_le hIBW h
  have hIB1 : (Lt + 3) * (Φ.m + Φ.n + 4) + Φ.m + Φ.n + 4 ≤ IB := by
    rw [hIB, idxB]
    have h1 : Φ.m + Φ.n + 4 ≤ (Φ.m + Φ.n + 4) ^ 4 := Nat.le_self_pow (by norm_num) _
    nlinarith
  have hLtIB : Lt ≤ IB := by nlinarith
  have hsmall : ∀ j ≤ Φ.m + Φ.n + 4, bl (j : ℤ) ≤ W := fun j hj => hblI _ (by simp; omega)
  have hdepth : (Lt + 3) * DP Φ < 2 ^ W :=
    lt_of_lt_of_le (lt_of_le_of_lt (by unfold DP; omega) (Nat.lt_size_self IB))
      (Nat.pow_le_pow_right (by norm_num) hIBW)
  have hqk : ∀ k (hk : k < Φ.n), qfn Φ k = Φ.q ⟨k, hk⟩ := fun k hk => by simp [qfn, hk]
  simp only [productHL, seqs]
  refine K (Exec.lit 35 1 s (by decide) (hsmall 1 (by omega))) ?_
  refine K (Exec.lit 36 1 _ (by decide) (hsmall 1 (by omega))) ?_
  refine forK (i := 18) (n := VN) (by decide) (by decide) (by decide) Φ.n (fun k z => z.loc 35 = ((∏ j ∈ Finset.range k, qfn Φ j : ℕ) : ℤ) ∧ z.loc 36 = 1 ∧
      (∀ x, x ∉ [18, 19, 35, 36] → z.loc x = s.loc x) ∧ z.arr = s.arr ∧ z.raw = s.raw ∧
      z.depth = s.depth ∧ z.oracle = s.oracle ∧ z.ops = s.ops + 3 + 3 * k)
    (fun k hk => hsmall k (by omega)) ?_ ?_ ?_ ?_
  · intro k z hk hQ _
    exact ⟨(hQ.2.2.1 5 (by decide)).trans hn, (hQ.2.2.1 11 (by decide)).trans ho⟩
  · refine ⟨by simp, by simp, fun x hx => ?_, by simp, by simp, by simp, by simp, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp [Function.update_apply, hx]
  · intro k hk z hQ hz18
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hQ
    have h19 : z.arr 1 (z.loc 18).toNat = (Φ.q ⟨k, hk⟩ : ℤ) := by
      rw [hz18, q4, Int.toNat_natCast]; exact hL.q ⟨k, hk⟩
    refine ⟨_, Exec.seq _ _ _ _ _
      (Exec.aload 19 1 18 z (by decide) (by decide) (by decide) (by decide) (by rw [hz18]; positivity))
      (Exec.mul 35 35 19 _ (by decide) (by decide) (by decide) (hblE _ ?_)), ?_, ?_⟩
    · have e : (((z.setLoc 19 (z.arr 1 (z.loc 18).toNat)).tick).loc 35 *
          ((z.setLoc 19 (z.arr 1 (z.loc 18).toNat)).tick).loc 19) =
          ((∏ j ∈ Finset.range (k + 1), qfn Φ j : ℕ) : ℤ) := by
        simp [q1, h19, Finset.prod_range_succ, hqk k hk]
      rw [e, Int.natAbs_natCast]
      exact le_trans (prod_qfn_le (k + 1) hk) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · simp [hz18]
    · refine ⟨?_, by simp [q2], fun x hx => ?_, by simp [q4], by simp [q5], by simp [q6],
        by simp [q7]; ring⟩
      · simp [q1, h19, Finset.prod_range_succ, hqk k hk]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        simp [Function.update_apply, hx, q3 x]
  intro z hQ hz18
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hQ
  have hQp : ∏ j ∈ Finset.range Φ.n, qfn Φ j = ∏ v, Φ.q v := prod_qfn_n
  set Qp := ∏ v, Φ.q v with hQpdef
  have hQple : Qp ≤ 2 ^ (Φ.qmax * Φ.n) := hQp ▸ prod_qfn_le Φ.n le_rfl
  have hblE' : ∀ z : ℤ, |z| ≤ 2 ^ E0 → bl z ≤ W := by
    intro z h
    apply hblE
    have : ((z.natAbs : ℕ) : ℤ) ≤ ((2 ^ E0 : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast; exact h
    exact_mod_cast this
  refine forEnd (i := 37) (n := VM) (by decide) (by decide) (by decide) Φ.m
    (fun k y => Lay Φ y ∧ y.loc 12 = Lt ∧ y.depth = 0 ∧ 0 < y.loc 36 ∧ y.loc 36 ≤ 2 ^ (CM * k) ∧
      |y.loc 35| ≤ (Qp : ℤ) * 2 ^ ((CM + 1) * k) ∧
      ((y.loc 35 : ℝ) / (y.loc 36 : ℝ) = (Qp : ℝ) * ∏ j ∈ Finset.range k, gf Φ Lt j) ∧
      y.ops ≤ s.ops + 4 * Φ.n + 5 + k * (CM + 4 * Φ.m + 10) ∧ y.oracle ≤ s.oracle + k * CM)
    (fun k hk => hsmall k (by omega)) ?_ ?_ ?_ ?_
  · intro k y _ hQ _
    exact ⟨hQ.1.m, hQ.1.o⟩
  · refine ⟨lay_congr hL (fun i hi => ?_) (fun j hj => by simp [q4]), ?_, by simp [q6, hd], ?_, ?_,
      ?_, ?_, ?_, by simp [q7]⟩
    · simp only [VM, VN, VZ, VO, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with h | h | h | h <;> subst h <;> simp [q3]
    · simp [q3, hLT']
    · simp [q2]
    · simp [q2]
    · simp [q1, hQp]
    · simp [q1, q2, hQp]
    · simp [q8]; omega
  · intro k hk y hQ hy37
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := hQ
    have y4 : y.loc 4 = Φ.m := l1.m
    have y10 : y.loc 10 = 0 := l1.z
    have y11 : y.loc 11 = 1 := l1.o
    refine KE (afam_loop y k y4 y10 y11 hy37 (fun j hj => hsmall j (by omega))) ?_
    intro y₁ hy₁
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hy₁
    refine K (Exec.lit 6 0 y₁ (by decide) (hsmall 0 (by omega))) ?_
    refine K (Exec.add 7 37 10 _ (by decide) (by decide) (by decide) (hblI _ ?_)) ?_
    · simp [a3 37 (by decide), a3 10 (by decide), hy37, y10]; omega
    refine K (Exec.add 8 12 10 _ (by decide) (by decide) (by decide) (hblI _ ?_)) ?_
    · simp [a3 12 (by decide), a3 10 (by decide), l2, y10]; exact hLtIB
    refine abstr (fun y₄ => Lay Φ y₄ ∧ SetAt Φ y₄ AFAM 0 (pfam Φ k) ∧ y₄.loc VLEV = 0 ∧
        y₄.loc VC0 = ((⟨k, hk⟩ : Fin Φ.m).val : ℤ) ∧ y₄.loc VL = Lt ∧ y₄.depth = 0 ∧
        y₄.loc 35 = y.loc 35 ∧ y₄.loc 36 = y.loc 36 ∧ y₄.loc 37 = k ∧ y₄.loc 12 = Lt ∧
        y₄.ops = y.ops + 4 * Φ.m + 5 ∧ y₄.oracle = y.oracle) ?_ ?_
    rotate_left
    · refine ⟨lay_congr l1 (fun i hi => ?_) (fun j hj => ?_), fun c => ?_, by simp [VLEV],
        by simp [VC0, a3 37 (by decide), a3 10 (by decide), hy37, y10],
        by simp [VL, a3 12 (by decide), a3 10 (by decide), l2, y10], by simp [a5, l3],
        by simp [a3 35 (by decide)], by simp [a3 36 (by decide)], by simp [a3 37 (by decide), hy37],
        by simp [a3 12 (by decide), l2], by simp [a7], by simp [a6]⟩
      · simp only [VM, VN, VZ, VO, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with h | h | h | h <;> subst h <;> simp [a3]
      · simp only [AQ, ASLEN, ASOFF, ASV, AADJ, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with h | h | h | h | h <;> subst h <;> simp [a2]
      · simp [AFAM, a1 c.val c.isLt, pfam, Nat.lt_succ_iff]
    intro y₄ hy₄
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hy₄
    obtain ⟨y₅, hE5, r1, r2, r3, r4, r5, -, -, r9, r10, r11, r12⟩ :=
      hR y₄ (pfam Φ k) ⟨k, hk⟩ 0 b1 b2 (by simp [pfam]) b3 b4 b5 (by omega) hW
        (by rw [b6]; simpa using hdepth)
    set c := costR Φ Lt (pfam Φ k) ⟨k, hk⟩ with hcdef
    have hc : c ≤ CM := costR_le_costMax' le_rfl _ _
    have e35 : y₅.loc 35 = y.loc 35 := by rw [r9 35 (by decide), b7]
    have e36 : y₅.loc 36 = y.loc 36 := by rw [r9 36 (by decide), b8]
    have e37 : y₅.loc 37 = k := by rw [r9 37 (by decide), b9]
    have e12 : y₅.loc 12 = Lt := by rw [r9 12 (by decide), b10]
    have hR0 : |y₅.loc 0| ≤ 2 ^ c := r3
    have hR1 : y₅.loc 1 ≤ 2 ^ c := r4
    have hpc : (2 : ℤ) ^ c ≤ 2 ^ CM := pow_le_pow_right₀ (by norm_num) hc
    have hdiff : |y₅.loc 1 - y₅.loc 0| ≤ 2 ^ (CM + 1) := by
      rw [pow_succ]
      calc |y₅.loc 1 - y₅.loc 0| ≤ |y₅.loc 1| + |y₅.loc 0| := abs_sub _ _
        _ ≤ 2 ^ c + 2 ^ c := by
          have r1' : 0 < y₅.loc 1 := r1
          rw [abs_of_pos r1']; linarith
        _ ≤ _ := by linarith
    have hE0m : (CM + 1) * Φ.m ≤ E0 := by omega
    have hE0k : (CM + 1) * (k + 1) ≤ (CM + 1) * Φ.m := Nat.mul_le_mul_left _ hk
    have hQpz : (Qp : ℤ) ≤ 2 ^ (Φ.qmax * Φ.n) := by exact_mod_cast hQple
    have hnew35 : |y.loc 35 * (y₅.loc 1 - y₅.loc 0)| ≤ (Qp : ℤ) * 2 ^ ((CM + 1) * (k + 1)) := by
      rw [abs_mul]
      calc |y.loc 35| * |y₅.loc 1 - y₅.loc 0| ≤ ((Qp : ℤ) * 2 ^ ((CM + 1) * k)) * 2 ^ (CM + 1) :=
            mul_le_mul l6 hdiff (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hnew36 : y.loc 36 * y₅.loc 1 ≤ 2 ^ (CM * (k + 1)) := by
      calc y.loc 36 * y₅.loc 1 ≤ 2 ^ (CM * k) * 2 ^ CM :=
            mul_le_mul l5 (hR1.trans hpc) r1.le (by positivity)
        _ = _ := by ring
    have hpow1 : (2 : ℤ) ^ (CM * (k + 1)) ≤ 2 ^ E0 :=
      pow_le_pow_right₀ (by norm_num)
        (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ CM)) (hE0k.trans hE0m))
    have hpow2 : (Qp : ℤ) * 2 ^ ((CM + 1) * (k + 1)) ≤ 2 ^ E0 := by
      calc (Qp : ℤ) * 2 ^ ((CM + 1) * (k + 1)) ≤ 2 ^ (Φ.qmax * Φ.n) * 2 ^ ((CM + 1) * Φ.m) :=
            mul_le_mul hQpz (pow_le_pow_right₀ (by norm_num) hE0k) (by positivity) (by positivity)
        _ = 2 ^ E0 := by rw [← pow_add]
    refine K hE5 ?_
    refine K (Exec.sub 17 1 0 _ (by decide) (by decide) (by decide) (hblE' _ ?_)) ?_
    · have hCM1 : CM + 1 ≤ E0 := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hE0m
      exact hdiff.trans (pow_le_pow_right₀ (by norm_num) hCM1)
    have r1' : 0 < y₅.loc 1 := r1
    have r2' : (y₅.loc 0 : ℝ) / (y₅.loc 1 : ℝ) = Φ.rhat Lt (pfam Φ k) ⟨k, hk⟩ := r2
    have hreal : ((y.loc 35 * (y₅.loc 1 - y₅.loc 0) : ℤ) : ℝ) / ((y.loc 36 * y₅.loc 1 : ℤ) : ℝ) =
        (Qp : ℝ) * ∏ j ∈ Finset.range (k + 1), gf Φ Lt j := by
      rw [Finset.prod_range_succ, ← mul_assoc, ← l7]
      simp only [gf, dif_pos hk]
      rw [← r2']
      have h1 : (y.loc 36 : ℝ) ≠ 0 := by exact_mod_cast l4.ne'
      have h2 : (y₅.loc 1 : ℝ) ≠ 0 := by exact_mod_cast r1'.ne'
      push_cast
      field_simp
    refine K (Exec.mul 35 35 17 _ (by decide) (by decide) (by decide) (hblE' _ ?_)) ?_
    · simp [e35]; rw [← abs_mul]; exact hnew35.trans hpow2
    refine fin1 (Exec.mul 36 36 1 _ (by decide) (by decide) (by decide) (hblE' _ ?_)) ?_
    · simp [e36]; rw [← abs_mul]
      rw [abs_of_pos (mul_pos l4 r1')]; exact hnew36.trans hpow1
    refine ⟨by simp [e37], lay_congr r5 (fun i hi => ?_) (fun j hj => by simp), by simp [e12],
      by simp [r10, b6], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [VM, VN, VZ, VO, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with h | h | h | h <;> subst h <;> simp
    · simp [e36]; exact mul_pos l4 r1'
    · simp [e36]; exact hnew36
    · simp [e35]; rw [← abs_mul]; exact hnew35
    · simp [e35, e36]
      rw [← hreal]; push_cast; ring
    · have := r11; simp only [b11] at this
      have hk1 : (k + 1) * (CM + 4 * Φ.m + 10) = k * (CM + 4 * Φ.m + 10) + (CM + 4 * Φ.m + 10) := by
        ring
      simp
      linarith
    · have := r12; simp only [b12] at this
      have hk1 : (k + 1) * CM = k * CM + CM := by ring
      simp
      linarith
  · intro y hQ _
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := hQ
    refine ⟨l4, ?_, ?_, ?_⟩
    · show (y.loc 35 : ℝ) / (y.loc 36 : ℝ) = Zhat Φ Lt
      rw [l7, Zhat, prod_gf_m, hQpdef]; push_cast; ring
    · show y.ops + (Φ.m + 1) ≤ _
      have h := Nat.mul_le_mul_left Φ.m (show CM + 4 * Φ.m + 11 ≤ CM + 256 * (Φ.m + 1) by omega)
      have e : Φ.m * (CM + 4 * Φ.m + 11) = Φ.m * (CM + 4 * Φ.m + 10) + Φ.m := by ring
      linarith
    · show y.oracle ≤ _
      exact l9
end CountingLLL.DetCount.HL
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP MainAux
variable (Φ : CSP)
theorem budget_spec (W s₀ : ℕ) : BudgetSpec Φ W s₀ := by
  intro s hm ho hr hW
  set B := idxB Φ (topBudget Φ s₀) with hBdef
  have hbl : ∀ z : ℤ, z.natAbs ≤ B → bl z ≤ W := fun z h => bl_le hW h
  set t := Nat.log2 (Φ.m + 1) with ht
  have hlog : t = Nat.log 2 (Φ.m + 1) := Nat.log2_eq_log_two
  have hp1 : 2 ^ t ≤ Φ.m + 1 := by rw [hlog]; exact Nat.pow_log_le_self 2 (by omega)
  have hp2 : Φ.m + 1 < 2 ^ (t + 1) := by rw [hlog]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have htm : t ≤ Φ.m := by
    have := Nat.lt_two_pow_self (n := t); omega
  have hTB : topBudget Φ s₀ = 10 * (s₀ + t + 6) := rfl
  have hB1 : topBudget Φ s₀ + 4 ≤ B := by
    rw [hBdef, idxB]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hB2 : 4 * (Φ.m + Φ.n + 4) ≤ B := by
    rw [hBdef, idxB]
    have h3 : 4 ≤ (Φ.m + Φ.n + 4) ^ 3 :=
      le_trans (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ Φ.m + Φ.n + 4 by omega) 3)
    calc 4 * (Φ.m + Φ.n + 4) ≤ (Φ.m + Φ.n + 4) ^ 3 * (Φ.m + Φ.n + 4) := Nat.mul_le_mul_right _ h3
      _ = (Φ.m + Φ.n + 4) ^ 4 := by ring
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  simp only [VM, VO, VLT] at hm ho ⊢
  simp only [budgetHL, seqs, inc, VM, VO, VLT]
  refine K (Exec.lit 17 0 s (by decide) (by simp [bl])) ?_
  refine K (Exec.rload 31 17 _ (by decide) (by decide) (by simp)) ?_
  refine K (Exec.add 32 4 11 _ (by decide) (by decide) (by decide)
    (hbl _ (by simp [hm, ho]; omega))) ?_
  refine K (Exec.add 32 32 11 _ (by decide) (by decide) (by decide)
    (hbl _ (by simp [hm, ho]; omega))) ?_
  refine K (Exec.lit 33 0 _ (by decide) (by simp [bl])) ?_
  refine K (Exec.lit 34 2 _ (by decide) (hbl _ (by simp; omega))) ?_
  refine abstr (fun y => y.loc 34 = 2 ∧ y.loc 33 = 0 ∧ y.loc 32 = Φ.m + 2 ∧ y.loc 31 = s₀ ∧
      (∀ i, i ∉ [17, 19, 31, 32, 33, 34, 12] → y.loc i = s.loc i) ∧ y.arr = s.arr ∧ y.raw = s.raw ∧
      y.depth = s.depth ∧ y.oracle = s.oracle ∧ y.ops = s.ops + 6) ?_ ?_
  rotate_left
  · refine ⟨by simp, by simp, by simp [hm, ho]; ring, by simp [hr], ?_, by simp, by simp, by simp,
      by simp, by simp⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [Function.update_apply, hi]
  intro s₆ h6
  obtain ⟨h34, h33, h32, h31, hfr, harr, hraw, hdep, hor, hops⟩ := h6
  have hpk : ∀ k, k ≤ t → 2 ^ (k + 1) ≤ 2 * (Φ.m + 1) := by
    intro k hk
    calc 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hk)
      _ ≤ _ := by omega
  refine KE (P := fun y => y.loc 34 = 2 ^ (t + 1) ∧ y.loc 33 = t ∧
      (∀ i, i ∉ [17, 19, 31, 32, 33, 34, 12] → y.loc i = s.loc i) ∧ y.loc 31 = s₀ ∧
      y.arr = s.arr ∧ y.raw = s.raw ∧ y.depth = s.depth ∧ y.oracle = s.oracle ∧
      y.ops = s.ops + 6 + 2 * t + (t + 1)) ?_ ?_
  · obtain ⟨y, hP, hE⟩ := loop_inv (Φ := Φ) (W := W) (procs := procsHL)
      (a := 34) (b := 32) (S := .seq (.add 34 34 34) (.add 33 33 11)) (by decide) (by decide) t
      (fun k y => y.loc 34 = 2 ^ (k + 1) ∧ y.loc 33 = k ∧ y.loc 32 = Φ.m + 2 ∧
        (∀ i, i ∉ [33, 34] → y.loc i = s₆.loc i) ∧ y.arr = s₆.arr ∧ y.raw = s₆.raw ∧
        y.depth = s₆.depth ∧ y.oracle = s₆.oracle ∧ y.ops = s₆.ops + 2 * k)
      (by
        intro k y hk hP
        obtain ⟨h1, -, h3, -⟩ := hP
        rw [h1, h3]
        constructor
        · intro hlt
          by_contra hkt
          have : k = t := by omega
          subst this
          have : ((Φ.m : ℤ) + 1) < 2 ^ (t + 1) := by exact_mod_cast hp2
          omega
        · intro hkt
          have : 2 ^ (k + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) hkt
          have : ((2 : ℕ) ^ (k + 1) : ℤ) ≤ ((Φ.m : ℕ) : ℤ) + 1 := by exact_mod_cast (by omega)
          push_cast at this
          omega)
      (by
        intro k hk y hP
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hP
        have hy11 : y.loc 11 = 1 := by rw [h4 11 (by decide), hfr 11 (by decide), ho]
        refine K (Exec.add 34 34 34 y (by decide) (by decide) (by decide) (hbl _ ?_)) ?_
        · rw [h1]
          have := hpk (k + 1) (by omega)
          have e : ((2 : ℤ) ^ (k + 1) + 2 ^ (k + 1)) = ((2 ^ (k + 1 + 1) : ℕ) : ℤ) := by
            push_cast; ring
          rw [e, Int.natAbs_natCast]; exact le_trans this (by omega)
        refine fin1 (Exec.add 33 33 11 _ (by decide) (by decide) (by decide) (hbl _ ?_)) ?_
        · simp [h2, hy11]; omega
        · refine ⟨by simp [h1]; ring, by simp [h2, hy11], by simp [h3], ?_, by simp [h5], by simp [h6],
            by simp [h7], by simp [h8], by simp [h9]; ring⟩
          intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
          simp [hi, h4])
      0 s₆ (Nat.zero_le _) ⟨by simp [h34], by simp [h33], h32, fun _ _ => rfl, rfl, rfl, rfl, rfl,
        by simp⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hP
    refine ⟨_, hE, by simpa using h1, by simpa using h2, ?_, by simpa [h31] using h4 31 (by decide),
      by simp [h5, harr], by simp [h6, hraw], by simp [h7, hdep], by simp [h8, hor],
      by simp [h9, hops]⟩
    intro i hi
    have hi' : i ∉ [33, 34] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi ⊢; omega
    simpa [h4 i hi'] using hfr i hi
  intro y hy
  obtain ⟨h34, h33, hfr', h31', harr', hraw', hdep', hor', hops'⟩ := hy
  have hTBi : ((topBudget Φ s₀ : ℕ) : ℤ) = 10 * ((s₀ : ℤ) + t + 6) := by rw [hTB]; push_cast; ring
  refine K (Exec.add 17 31 33 y (by decide) (by decide) (by decide) (hbl _ ?_)) ?_
  · rw [h31', h33]; omega
  refine K (Exec.lit 19 6 _ (by decide) (hbl _ (by simp; omega))) ?_
  refine K (Exec.add 17 17 19 _ (by decide) (by decide) (by decide) (hbl _ ?_)) ?_
  · simp [h31', h33]; omega
  refine K (Exec.lit 19 10 _ (by decide) (hbl _ (by simp; omega))) ?_
  refine fin1 (Exec.mul 12 17 19 _ (by decide) (by decide) (by decide) (hbl _ ?_)) ?_
  · simp [h31', h33]
    have : (((s₀ : ℤ) + t + 6) * 10).natAbs = topBudget Φ s₀ := by
      rw [show ((s₀ : ℤ) + t + 6) * 10 = ((topBudget Φ s₀ : ℕ) : ℤ) by rw [hTBi]; ring]
      exact Int.natAbs_natCast _
    rw [this]; omega
  refine ⟨?_, by simp [harr'], by simp [hraw'], by simp [hdep'], by simp [hor'], ?_, ?_⟩
  · simp [h31', h33, hTBi]; ring
  · intro i hi
    have hi2 := hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi2
    obtain ⟨a1, a2, -, -, -, -, a7⟩ := hi2
    simp [Function.update_apply, a1, a2, a7, hfr' i hi]
  · simp [hops']; omega
end CountingLLL.DetCount.HL
namespace CountingLLL.DetCount.HL.MainAux
open CountingLLL.DetCount CSP
variable {Φ : CSP} {W : ℕ} {procs : List Stmt}
theorem scope_inner (s₀ : ℕ) (y : St) (c : ℕ) (hc : c < Φ.m) (hraw : y.raw = countingInput Φ s₀)
    (h20 : y.loc 20 = ((3 + Φ.n + (c + sof Φ c) + 1 : ℕ) : ℤ)) (h21 : y.loc 21 = sof Φ c)
    (h22 : y.loc 22 = slf Φ c) (h11 : y.loc 11 = 1)
    (hbl : ∀ z : ℕ, z ≤ 4 + 2 * Φ.n + Φ.m + Φ.m * Φ.n → bl (z : ℤ) ≤ W) :
    ∃ y', Exec Φ W procs (forUp 23 22 (seqs [.add 17 20 23, .rload 19 17, .astore ASV 21 19, inc 21]))
        y y' ∧
      y'.loc 21 = (sof Φ c + slf Φ c : ℕ) ∧ (∀ x, x ∉ [17, 19, 21, 23] → y'.loc x = y.loc x) ∧
      (∀ j < slf Φ c, y'.arr 4 (sof Φ c + j) = (blk Φ c).getD (j + 1) 0) ∧
      (∀ i, i < sof Φ c → y'.arr 4 i = y.arr 4 i) ∧ (∀ x, x ≠ 4 → y'.arr x = y.arr x) ∧
      y'.raw = y.raw ∧ y'.depth = y.depth ∧ y'.oracle = y.oracle ∧
      y'.ops = y.ops + 6 * slf Φ c + 2 := by
  have hsl : slf Φ c ≤ Φ.n := slf_le Φ c
  have hso : sof Φ c + slf Φ c ≤ Φ.m * Φ.n := by
    rw [← sof_succ]; exact (sof_le Φ (c + 1)).trans (Nat.mul_le_mul_right _ hc)
  refine forEnd (i := 23) (n := 22) (by decide) (by decide) (by decide) (slf Φ c)
    (fun j z => z.loc 21 = (sof Φ c + j : ℕ) ∧ (∀ x, x ∉ [17, 19, 21, 23] → z.loc x = y.loc x) ∧
      (∀ j' < j, z.arr 4 (sof Φ c + j') = (blk Φ c).getD (j' + 1) 0) ∧
      (∀ i, i < sof Φ c → z.arr 4 i = y.arr 4 i) ∧ (∀ x, x ≠ 4 → z.arr x = y.arr x) ∧
      z.raw = y.raw ∧ z.depth = y.depth ∧ z.oracle = y.oracle ∧ z.ops = y.ops + 1 + 5 * j)
    (fun k hk => hbl k (by omega)) ?_ ?_ ?_ ?_
  · intro k z _ hQ _
    exact ⟨(hQ.2.1 22 (by decide)).trans h22, (hQ.2.1 11 (by decide)).trans h11⟩
  · refine ⟨by simp [h21], fun x hx => ?_, fun j' hj' => absurd hj' (Nat.not_lt_zero _),
      fun i _ => rfl, fun x _ => rfl, rfl, rfl, rfl, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp [Function.update_apply, hx]
  · intro j hj z hQ hz23
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := hQ
    have z20 : z.loc 20 = ((3 + Φ.n + (c + sof Φ c) + 1 : ℕ) : ℤ) := by
      rw [q2 20 (by decide), h20]
    have hval : countingInput Φ s₀ ((3 + Φ.n + (c + sof Φ c) + (1 + j) : ℕ) : ℤ) =
        (blk Φ c).getD (j + 1) 0 := by
      rw [ci_blk' Φ s₀ c (1 + j) hc (by rw [blk_len' Φ c hc]; omega), Nat.add_comm 1 j]
    have ht : ((sof Φ c : ℤ) + (j : ℤ)).toNat = sof Φ c + j := by omega
    have hval2 := hval
    push_cast at hval2
    simp only [List.getD_eq_getElem?_getD] at hval2
    have hsum : z.loc 20 + z.loc 23 = ((3 + Φ.n + (c + sof Φ c) + (1 + j) : ℕ) : ℤ) := by
      rw [z20, hz23]; push_cast; ring
    refine ⟨_, Exec.seq _ _ _ _ _
      (Exec.add 17 20 23 z (by decide) (by decide) (by decide) (by rw [hsum]; exact hbl _ (by omega)))
      (Exec.seq _ _ _ _ _
        (Exec.rload 19 17 _ (by decide) (by decide) ?_)
        (Exec.seq _ _ _ _ _
          (Exec.astore 4 21 19 _ (by decide) (by decide) (by decide) (by decide) ?_)
          (Exec.add 21 21 11 _ (by decide) (by decide) (by decide) ?_))), ?_, ?_⟩
    · simp [hsum]; positivity
    · simp [q1]; positivity
    · simp [q1, q2 11 (by decide), h11]
      exact_mod_cast hbl (sof Φ c + j + 1) (by omega)
    · simp [hz23]
    · refine ⟨by simp [q1, q2 11 (by decide), h11]; ring, fun x hx => ?_, fun j' hj' => ?_,
        fun i hi => ?_, fun x hx => ?_, by simp [q6], by simp [q7], by simp [q8], by simp [q9]; ring⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        simp [Function.update_apply, hx, q2 x]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | h
        · simp [q1, Function.update_apply, ht, show j' ≠ j by omega, q3 j' h]
        · subst h
          simp [q1, hsum, q6, hraw, ht, hval2]
      · simp [q1, Function.update_apply, ht, show i ≠ sof Φ c + j by omega, q4 i hi]
      · simp [Function.update_apply, hx, q5 x hx]
  · intro z hQ hz23
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := hQ
    exact ⟨q1, q2, q3, q4, q5, q6, q7, q8, by simp [q9]; ring⟩
end CountingLLL.DetCount.HL.MainAux
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP MainAux
variable (Φ : CSP)
theorem parse_spec' (W s₀ : ℕ) (hW : Nat.size (idxB Φ s₀) ≤ W) :
    ∃ s', Exec Φ W procsHL parseHL (initSt (countingInput Φ s₀)) s' ∧
      LayS Φ s' ∧ s'.raw = countingInput Φ s₀ ∧ s'.depth = 0 ∧ s'.oracle = 0 ∧
      s'.ops ≤ 32 * (Φ.m + Φ.n + 2) ^ 2 * (Φ.kmax + 1) ∧
      (∀ j, j ∉ [AQ, ASOFF, ASLEN, ASV] → ∀ i, s'.arr j i = 0) := by
  set raw0 := countingInput Φ s₀ with hraw0
  set B := idxB Φ s₀ with hBdef
  have hB : (Φ.m + Φ.n + 4) ^ 2 ≤ B := by
    rw [hBdef, idxB]
    calc (Φ.m + Φ.n + 4) ^ 2 ≤ (Φ.m + Φ.n + 4) ^ 4 :=
          Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have hsmall : ∀ z : ℕ, z ≤ 4 + 2 * Φ.n + Φ.m + Φ.m * Φ.n → bl (z : ℤ) ≤ W := by
    intro z hz
    refine bl_le hW ?_
    simp only [Int.natAbs_natCast]
    refine le_trans hz (le_trans ?_ hB)
    nlinarith
  have hsm : ∀ z : ℤ, 0 ≤ z → z ≤ ((4 + 2 * Φ.n + Φ.m + Φ.m * Φ.n : ℕ) : ℤ) → bl z ≤ W := by
    intro z h0 hz
    have := hsmall z.toNat (by omega)
    rwa [Int.toNat_of_nonneg h0] at this
  simp only [parseHL, seqs]
  refine K (Exec.lit 10 0 _ (by decide) (hsm 0 le_rfl (by positivity))) ?_
  refine K (Exec.lit 11 1 _ (by decide) (hsm 1 (by norm_num) (by omega))) ?_
  refine K (Exec.lit 17 1 _ (by decide) (hsm 1 (by norm_num) (by omega))) ?_
  refine K (Exec.rload 5 17 _ (by decide) (by decide) (by simp)) ?_
  refine K (Exec.lit 17 2 _ (by decide) (hsm 2 (by norm_num) (by omega))) ?_
  refine K (Exec.rload 4 17 _ (by decide) (by decide) (by simp)) ?_
  refine abstr (fun y => y.loc 4 = Φ.m ∧ y.loc 5 = Φ.n ∧ y.loc 10 = 0 ∧ y.loc 11 = 1 ∧
      y.raw = raw0 ∧ y.arr = (fun _ _ => 0) ∧ y.depth = 0 ∧ y.oracle = 0 ∧ y.ops = 6) ?_ ?_
  rotate_left
  · refine ⟨?_, ?_, by simp, by simp, by simp [initSt], by simp [initSt], by simp [initSt],
      by simp [initSt], by simp [initSt]⟩
    · simp [initSt, ← hraw0]; exact ci_2 Φ s₀
    · simp [initSt, ← hraw0]; exact ci_1 Φ s₀
  intro y₀ hy₀
  obtain ⟨e4, e5, e10, e11, eraw, earr, edep, eor, eops⟩ := hy₀
  refine forK (i := 18) (n := VN) (by decide) (by decide) (by decide) Φ.n
    (fun k y => y.loc 4 = Φ.m ∧ y.loc 5 = Φ.n ∧ y.loc 10 = 0 ∧ y.loc 11 = 1 ∧ y.raw = raw0 ∧
      y.depth = 0 ∧ y.oracle = 0 ∧ y.ops = 7 + 5 * k ∧
      (∀ v : Fin Φ.n, v.val < k → y.arr 1 v = Φ.q v) ∧ (∀ j, j ≠ 1 → y.arr j = fun _ => 0))
    (fun k hk => hsmall k (by omega)) ?_ ?_ ?_ ?_
  · intro k y _ hQ _
    exact ⟨hQ.2.1, hQ.2.2.2.1⟩
  · refine ⟨by simp [e4], by simp [e5], by simp [e10], by simp [e11], by simp [eraw], by simp [edep],
      by simp [eor], by simp [eops], fun v hv => absurd hv (Nat.not_lt_zero _),
      fun j _ => by simp [earr]⟩
  · intro k hk y hQ hy18
    obtain ⟨q4, q5, q10, q11, qraw, qdep, qor, qops, qq, qz⟩ := hQ
    have hsum : (3 : ℤ) + y.loc 18 = ((3 + k : ℕ) : ℤ) := by rw [hy18]; push_cast; ring
    have hq : raw0 ((3 + k : ℕ) : ℤ) = Φ.q ⟨k, hk⟩ := ci_q Φ s₀ k hk
    refine ⟨_, Exec.seq _ _ _ _ _ (Exec.lit 17 3 y (by decide) (hsm 3 (by norm_num) (by omega)))
      (Exec.seq _ _ _ _ _ (Exec.add 17 17 18 _ (by decide) (by decide) (by decide) ?_)
        (Exec.seq _ _ _ _ _ (Exec.rload 19 17 _ (by decide) (by decide) ?_)
          (Exec.astore 1 18 19 _ (by decide) (by decide) (by decide) (by decide) ?_))), ?_, ?_⟩
    · simp only [St.tick, St.setLoc, Function.update_apply]; simp
      rw [hsum]; exact hsmall _ (by omega)
    · simp; rw [hsum]; positivity
    · simp [hy18]
    · simp [hy18]
    · refine ⟨by simp [q4], by simp [q5], by simp [q10], by simp [q11], by simp [qraw],
        by simp [qdep], by simp [qor], by simp [qops]; ring, fun v hv => ?_, fun j hj => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h | h
        · simp [hy18, Function.update_apply, show (v : ℕ) ≠ k by omega, qq v h]
        · have hv' : v = ⟨k, hk⟩ := Fin.ext h
          subst hv'
          simp [hy18, hsum, qraw]
          simpa using hq
      · funext i; simp [Function.update_apply, hj, qz j hj]
  intro y₁ hQ hy18
  obtain ⟨q4, q5, q10, q11, qraw, qdep, qor, qops, qq, qz⟩ := hQ
  have hq' : ∀ v : Fin Φ.n, y₁.arr 1 v = Φ.q v := fun v => qq v v.isLt
  refine K (Exec.lit 20 3 _ (by decide) (hsm 3 (by norm_num) (by omega))) ?_
  refine K (Exec.add 20 20 5 _ (by decide) (by decide) (by decide) ?_) ?_
  · simp [q5]; exact hsm _ (by positivity) (by push_cast; nlinarith)
  refine K (Exec.lit 21 0 _ (by decide) (hsm 0 le_rfl (by positivity))) ?_
  have hsof0 : sof Φ 0 = 0 := by simp [sof]
  refine forEnd (i := 18) (n := VM) (by decide) (by decide) (by decide) Φ.m
    (fun c y => y.loc 4 = Φ.m ∧ y.loc 5 = Φ.n ∧ y.loc 10 = 0 ∧ y.loc 11 = 1 ∧ y.raw = raw0 ∧
      y.depth = 0 ∧ y.oracle = 0 ∧ y.ops = 6 * Φ.n + 12 + 6 * sof Φ c + 8 * c ∧
      (∀ v : Fin Φ.n, y.arr 1 v = Φ.q v) ∧ y.loc 20 = ((3 + Φ.n + (c + sof Φ c) : ℕ) : ℤ) ∧
      y.loc 21 = (sof Φ c : ℤ) ∧ (∀ c' < c, y.arr 3 c' = slf Φ c') ∧
      (∀ c' < c, y.arr 2 c' = sof Φ c') ∧
      (∀ c' < c, ∀ j < slf Φ c', y.arr 4 (sof Φ c' + j) = (blk Φ c').getD (j + 1) 0) ∧
      (∀ j, j ∉ [1, 2, 3, 4] → y.arr j = fun _ => 0))
    (fun k hk => hsmall k (by omega)) ?_ ?_ ?_ ?_
  · intro k y _ hQ _
    exact ⟨hQ.1, hQ.2.2.2.1⟩
  · refine ⟨by simp [q4], by simp [q5], by simp [q10], by simp [q11], by simp [qraw], by simp [qdep],
      by simp [qor], by simp [qops, hsof0]; ring, by simpa using hq', by simp [q5, hsof0],
      by simp [hsof0], fun c' h => absurd h (Nat.not_lt_zero _),
      fun c' h => absurd h (Nat.not_lt_zero _), fun c' h => absurd h (Nat.not_lt_zero _),
      fun j hj => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    simpa using qz j hj.1
  · intro c hc y hQ hy18
    obtain ⟨p4, p5, p10, p11, praw, pdep, por, pops, pq, p20, p21, p3, p2, p4a, pz⟩ := hQ
    have hsl : slf Φ c ≤ Φ.n := slf_le Φ c
    have hso : sof Φ c + slf Φ c ≤ Φ.m * Φ.n := by
      rw [← sof_succ]; exact (sof_le Φ (c + 1)).trans (Nat.mul_le_mul_right _ hc)
    have hcm : c * Φ.n ≤ Φ.m * Φ.n := Nat.mul_le_mul_right _ hc.le
    have hr22 : raw0 (y.loc 20) = (slf Φ c : ℤ) := by
      rw [p20, show 3 + Φ.n + (c + sof Φ c) = 3 + Φ.n + (c + sof Φ c) + 0 by rfl, hraw0,
        ci_blk' Φ s₀ c 0 hc (by rw [blk_len' Φ c hc]; omega), blk_0 Φ c hc]
    refine K (Exec.rload 22 20 y (by decide) (by decide) (by rw [p20]; positivity)) ?_
    refine K (Exec.astore 3 18 22 _ (by decide) (by decide) (by decide) (by decide)
      (by simp [hy18])) ?_
    refine K (Exec.astore 2 18 21 _ (by decide) (by decide) (by decide) (by decide)
      (by simp [hy18])) ?_
    refine K (Exec.add 20 20 11 _ (by decide) (by decide) (by decide) ?_) ?_
    · simp [p20, p11]
      exact_mod_cast hsmall (3 + Φ.n + (c + sof Φ c) + 1) (by omega)
    refine KE (scope_inner s₀ _ c hc (by simp [praw, hraw0]) (by simp [p20, p11]) (by simp [p21])
      (by simp [praw, hr22]) (by simp [p11]) (fun z hz => hsmall z hz)) ?_
    intro y₅ hy₅
    obtain ⟨r21, rfr, r4, r4o, rarr, rraw, rdep, ror, rops⟩ := hy₅
    have r20 : y₅.loc 20 = ((3 + Φ.n + (c + sof Φ c) + 1 : ℕ) : ℤ) := by
      rw [rfr 20 (by decide)]; simp [p20, p11]
    have r22 : y₅.loc 22 = (slf Φ c : ℤ) := by
      rw [rfr 22 (by decide)]; simp [praw, hr22]
    have hnew : y₅.loc 20 + y₅.loc 22 = ((3 + Φ.n + ((c + 1) + sof Φ (c + 1)) : ℕ) : ℤ) := by
      rw [r20, r22, sof_succ]; push_cast; ring
    refine fin1 (Exec.add 20 20 22 _ (by decide) (by decide) (by decide) ?_) ?_
    · rw [hnew]; exact hsmall _ (by rw [sof_succ]; omega)
    have hlocs : ∀ x, x ∉ [17, 19, 21, 23, 22, 20] → y₅.loc x = y.loc x := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      rw [rfr x (by simp; omega)]
      simp [Function.update_apply, hx.2.2.2.2.1, hx.2.2.2.2.2]
    refine ⟨by simp [hlocs 18 (by decide), hy18], ?_⟩
    refine ⟨by simp [hlocs 4 (by decide), p4], by simp [hlocs 5 (by decide), p5],
      by simp [hlocs 10 (by decide), p10], by simp [hlocs 11 (by decide), p11],
      by simp [rraw, praw], by simp [rdep, pdep], by simp [ror, por], ?_, fun v => ?_, ?_, ?_,
      fun c' hc' => ?_, fun c' hc' => ?_, fun c' hc' j hj => ?_, fun j hj => ?_⟩
    · simp [rops, pops, sof_succ]; ring
    · simp [rarr 1 (by decide), pq v]
    · simp [hnew]
    · simp [r21, sof_succ]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | h
      · simp [rarr 3 (by decide), Function.update_apply, hy18, show c' ≠ c by omega, p3 c' h]
      · subst h; simp [rarr 3 (by decide), hy18, praw, hr22]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | h
      · simp [rarr 2 (by decide), Function.update_apply, hy18, show c' ≠ c by omega, p2 c' h]
      · subst h; simp [rarr 2 (by decide), hy18, p21]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | h
      · have hle : sof Φ c' + j < sof Φ c := by
          have := sof_mono Φ (show c' + 1 ≤ c by omega)
          rw [sof_succ] at this; omega
        simp [r4o _ hle, p4a c' h j hj]
      · subst h; simp [r4 j hj]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      simp [rarr j (by omega), Function.update_apply, hj.2.1, hj.2.2.1, pz j (by simp; omega)]
  · intro y hQ _
    obtain ⟨p4, p5, p10, p11, praw, pdep, por, pops, pq, p20, p21, p3, p2, p4a, pz⟩ := hQ
    refine ⟨⟨p4, p5, p10, p11, pq, fun c => ?_, fun c => ?_, fun c => ?_, fun c j hj => ?_⟩,
      praw, pdep, por, ?_, fun j hj i => ?_⟩
    · show y.arr 3 c.val = _
      rw [p3 c c.isLt, slf_eq]
    · show 0 ≤ y.arr 2 c.val
      rw [p2 c c.isLt]; positivity
    · show y.arr 2 c.val ≤ _
      rw [p2 c c.isLt]
      exact_mod_cast (sof_le Φ c).trans (Nat.mul_le_mul_right _ c.isLt.le)
    · show y.arr 4 ((y.arr 2 c.val).toNat + j) = _
      rw [p2 c c.isLt, Int.toNat_natCast, p4a c c.isLt j (by rw [scopeList_len] at hj; exact hj)]
      exact blk_succ Φ c c.isLt j hj
    · show y.ops + (Φ.m + 1) ≤ _
      have hk := sof_le_k Φ Φ.m
      have e : (Φ.m + Φ.n + 2) * (Φ.kmax + 1) =
          Φ.m * Φ.kmax + Φ.n * Φ.kmax + 2 * Φ.kmax + Φ.m + Φ.n + 2 := by ring
      have h2 : (Φ.m + Φ.n + 2) * (Φ.kmax + 1) ≤ (Φ.m + Φ.n + 2) ^ 2 * (Φ.kmax + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
      have e2 : 32 * (Φ.m + Φ.n + 2) ^ 2 * (Φ.kmax + 1) =
          32 * ((Φ.m + Φ.n + 2) ^ 2 * (Φ.kmax + 1)) := by ring
      rw [e2]; omega
    · simp only [AQ, ASOFF, ASLEN, ASV, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      have := pz j (by simp; omega)
      show y.arr j i = 0
      rw [this]
end CountingLLL.DetCount.HL
namespace CountingLLL.DetCount.HL.MainAux
open CountingLLL.DetCount CSP
variable {Φ : CSP} {W : ℕ} {procs : List Stmt}
theorem mem_scope_iff (c : Fin Φ.m) (u : Fin Φ.n) :
    u ∈ Φ.scope c ↔ ∃ j, ∃ h : j < (scopeList Φ c).length, (scopeList Φ c)[j] = u := by
  rw [← Finset.mem_sort (· ≤ ·), List.mem_iff_getElem]; rfl
theorem scopeList_len' (c : Fin Φ.m) : (scopeList Φ c).length = (Φ.scope c).card := by
  simp [scopeList]
theorem mark_loop (y : St) (c : Fin Φ.m) (hL : LayS Φ y)
    (h24 : y.loc 24 = (c.val + 1 : ℕ)) (h25 : y.loc 25 = y.arr 2 c.val)
    (h22 : y.loc 22 = (Φ.scope c).card)
    (hbl : ∀ z : ℕ, z ≤ Φ.m * Φ.n + Φ.n → bl (z : ℤ) ≤ W) :
    ∃ y', Exec Φ W procs
        (forUp 23 22 (seqs [.add 17 25 23, .aload 19 ASV 17, .astore AMARK 19 24])) y y' ∧
      (∀ u ∈ Φ.scope c, y'.arr 9 u.val = (c.val + 1 : ℕ)) ∧
      (∀ v : ℕ, (∃ u ∈ Φ.scope c, u.val = v) ∨ y'.arr 9 v = y.arr 9 v) ∧
      (∀ x, x ≠ 9 → y'.arr x = y.arr x) ∧ (∀ i, i ∉ [17, 19, 23] → y'.loc i = y.loc i) ∧
      y'.raw = y.raw ∧ y'.depth = y.depth ∧ y'.oracle = y.oracle ∧
      y'.ops = y.ops + 5 * (Φ.scope c).card + 2 := by
  have hcard : (Φ.scope c).card ≤ Φ.n := (Finset.card_le_univ _).trans (by simp)
  have hoff0 : 0 ≤ y.arr 2 c.val := hL.soff c
  have hoff1 : y.arr 2 c.val ≤ Φ.m * Φ.n := hL.soff_le c
  have h11 : y.loc 11 = 1 := hL.o
  refine forEnd (i := 23) (n := 22) (by decide) (by decide) (by decide) (Φ.scope c).card
    (fun j z => (∀ j' (h : j' < (scopeList Φ c).length), j' < j →
        z.arr 9 ((scopeList Φ c)[j']).val = (c.val + 1 : ℕ)) ∧
      (∀ v : ℕ, (∃ u ∈ Φ.scope c, u.val = v) ∨ z.arr 9 v = y.arr 9 v) ∧
      (∀ x, x ≠ 9 → z.arr x = y.arr x) ∧ (∀ i, i ∉ [17, 19, 23] → z.loc i = y.loc i) ∧
      z.raw = y.raw ∧ z.depth = y.depth ∧ z.oracle = y.oracle ∧ z.ops = y.ops + 1 + 4 * j)
    (fun k hk => hbl k (by nlinarith)) ?_ ?_ ?_ ?_
  · intro k z _ hQ _
    exact ⟨(hQ.2.2.2.1 22 (by decide)).trans h22, (hQ.2.2.2.1 11 (by decide)).trans h11⟩
  · refine ⟨fun j' _ h => absurd h (Nat.not_lt_zero _), fun v => Or.inr rfl, fun x _ => rfl,
      fun i hi => ?_, rfl, rfl, rfl, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [Function.update_apply, hi]
  · intro j hj z hQ hz23
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hQ
    have hjl : j < (scopeList Φ c).length := by rw [scopeList_len']; exact hj
    have z25 : z.loc 25 = y.arr 2 c.val := by rw [q4 25 (by decide), h25]
    have hsum0 : 0 ≤ z.loc 25 + z.loc 23 := by rw [z25, hz23]; positivity
    have hsv : z.arr 4 (z.loc 25 + z.loc 23).toNat = (((scopeList Φ c)[j]).val : ℤ) := by
      rw [q3 4 (by decide), z25, hz23, show (y.arr 2 c.val + (j : ℤ)).toNat =
        (y.arr 2 c.val).toNat + j by omega]
      exact hL.sv c j hjl
    refine ⟨_, Exec.seq _ _ _ _ _
      (Exec.add 17 25 23 z (by decide) (by decide) (by decide) ?_)
      (Exec.seq _ _ _ _ _ (Exec.aload 19 4 17 _ (by decide) (by decide) (by decide) (by decide) ?_)
        (Exec.astore 9 19 24 _ (by decide) (by decide) (by decide) (by decide) ?_)), ?_, ?_⟩
    · have : (z.loc 25 + z.loc 23).toNat ≤ Φ.m * Φ.n + Φ.n := by rw [z25, hz23]; omega
      have := hbl _ this
      rwa [Int.toNat_of_nonneg hsum0] at this
    · simpa using hsum0
    · simp [hsv]
    · simp [hz23]
    · refine ⟨fun j' h hj' => ?_, fun v => ?_, fun x hx => ?_, fun i hi => ?_, by simp [q5],
        by simp [q6], by simp [q7], by simp [q8]; ring⟩
      · simp only [St.tick, St.setArr, St.setLoc, Function.update_apply]
        simp [hsv, q4 24 (by decide), h24]
        rw [Function.update_apply]
        split_ifs with hne
        · rfl
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h' | h'
          · simpa using q1 j' h h'
          · subst h'; exact absurd rfl hne
      · rcases q2 v with h | h
        · exact Or.inl h
        · by_cases hv : v = ((scopeList Φ c)[j]).val
          · exact Or.inl ⟨_, (mem_scope_iff c _).2 ⟨j, hjl, rfl⟩, hv.symm⟩
          · right
            simp only [St.tick, St.setArr, St.setLoc, Function.update_apply]
            simp [hsv, hv, h]
      · simp [Function.update_apply, hx, q3 x hx]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
        simp [Function.update_apply, hi, q4 i]
  · intro z hQ _
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hQ
    refine ⟨fun u hu => ?_, q2, q3, q4, q5, q6, q7, by simp [q8]; ring⟩
    obtain ⟨j, hj, rfl⟩ := (mem_scope_iff c u).1 hu
    exact q1 j hj (by rw [← scopeList_len']; exact hj)
theorem ifNe_skip_lit (a b d : ℕ) (v : ℤ) (ha : a < NL) (hb : b < NL) (hd : d < NL) (hv : bl v ≤ W)
    (z : St) :
    ∃ z', Exec Φ W procs (ifNe a b .skip (.lit d v)) z z' ∧
      (z.loc a = z.loc b → z'.loc = Function.update z.loc d v) ∧
      (z.loc a ≠ z.loc b → z'.loc = z.loc) ∧ z'.arr = z.arr ∧ z'.raw = z.raw ∧
      z'.depth = z.depth ∧ z'.oracle = z.oracle ∧ z'.ops ≤ z.ops + 3 := by
  unfold ifNe
  by_cases h1 : z.loc a < z.loc b
  · exact ⟨_, Exec.iteT a b _ _ z _ ha hb h1 (Exec.skip z), fun h => absurd h (ne_of_lt h1),
      fun _ => rfl, rfl, rfl, rfl, rfl, by simp [St.tick]⟩
  by_cases h2 : z.loc b < z.loc a
  · exact ⟨_, Exec.iteF a b _ _ z _ ha hb h1 (Exec.iteT b a _ _ z _ hb ha h2 (Exec.skip z)),
      fun h => absurd h (ne_of_gt h2), fun _ => rfl, rfl, rfl, rfl, rfl, by simp [St.tick]⟩
  · exact ⟨_, Exec.iteF a b _ _ z _ ha hb h1 (Exec.iteF b a _ _ z _ hb ha h2
      (Exec.lit d v z hd hv)), fun _ => rfl, fun h => absurd (by omega) h, rfl, rfl, rfl, rfl,
      by simp [St.tick, St.setLoc]⟩
theorem check_loop (y : St) (d : Fin Φ.m) (c : ℕ) (S : Finset (Fin Φ.n)) (hL : LayS Φ y)
    (h28 : y.loc 28 = y.arr 2 d.val) (h29 : y.loc 29 = (Φ.scope d).card)
    (h24 : y.loc 24 = (c + 1 : ℕ)) (h27 : y.loc 27 = 0)
    (hmark : ∀ u : Fin Φ.n, y.arr 9 u.val = (c + 1 : ℕ) ↔ u ∈ S)
    (hbl : ∀ z : ℕ, z ≤ Φ.m * Φ.n + Φ.n → bl (z : ℤ) ≤ W) :
    ∃ y', Exec Φ W procs
        (forUp 23 29 (seqs [.add 17 28 23, .aload 19 ASV 17, .aload 30 AMARK 19,
          ifNe 30 24 .skip (.lit 27 1)])) y y' ∧
      (y'.loc 27 = 1 ↔ ∃ u ∈ Φ.scope d, u ∈ S) ∧ (y'.loc 27 = 0 ∨ y'.loc 27 = 1) ∧
      y'.arr = y.arr ∧ (∀ i, i ∉ [17, 19, 23, 27, 30] → y'.loc i = y.loc i) ∧
      y'.raw = y.raw ∧ y'.depth = y.depth ∧ y'.oracle = y.oracle ∧
      y'.ops ≤ y.ops + 8 * (Φ.scope d).card + 2 := by
  have hcard : (Φ.scope d).card ≤ Φ.n := (Finset.card_le_univ _).trans (by simp)
  have hoff0 : 0 ≤ y.arr 2 d.val := hL.soff d
  have hoff1 : y.arr 2 d.val ≤ Φ.m * Φ.n := hL.soff_le d
  have h11 : y.loc 11 = 1 := hL.o
  refine forEnd (i := 23) (n := 29) (by decide) (by decide) (by decide) (Φ.scope d).card
    (fun j z => z.arr = y.arr ∧ (∀ i, i ∉ [17, 19, 23, 27, 30] → z.loc i = y.loc i) ∧
      (z.loc 27 = 1 ↔ ∃ j', ∃ h : j' < (scopeList Φ d).length, j' < j ∧ (scopeList Φ d)[j'] ∈ S) ∧
      (z.loc 27 = 0 ∨ z.loc 27 = 1) ∧
      z.raw = y.raw ∧ z.depth = y.depth ∧ z.oracle = y.oracle ∧ z.ops ≤ y.ops + 1 + 7 * j)
    (fun k hk => hbl k (by nlinarith)) ?_ ?_ ?_ ?_
  · intro k z _ hQ _
    exact ⟨(hQ.2.1 29 (by decide)).trans h29, (hQ.2.1 11 (by decide)).trans h11⟩
  · refine ⟨rfl, fun i hi => ?_, ?_, ?_, rfl, rfl, rfl, by simp⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [Function.update_apply, hi]
    · simp [h27]
    · simp [h27]
  · intro j hj z hQ hz23
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hQ
    have hjl : j < (scopeList Φ d).length := by rw [scopeList_len']; exact hj
    have z28 : z.loc 28 = y.arr 2 d.val := by rw [q2 28 (by decide), h28]
    have z24 : z.loc 24 = (c + 1 : ℕ) := by rw [q2 24 (by decide), h24]
    have hsum0 : 0 ≤ z.loc 28 + z.loc 23 := by rw [z28, hz23]; positivity
    have hsv : z.arr 4 (z.loc 28 + z.loc 23).toNat = (((scopeList Φ d)[j]).val : ℤ) := by
      rw [q1, z28, hz23, show (y.arr 2 d.val + (j : ℤ)).toNat =
        (y.arr 2 d.val).toNat + j by omega]
      exact hL.sv d j hjl
    have hb1 : bl (1 : ℤ) ≤ W := hbl 1 (by nlinarith)
    have hbs : bl (z.loc 28 + z.loc 23) ≤ W := by
      have : (z.loc 28 + z.loc 23).toNat ≤ Φ.m * Φ.n + Φ.n := by rw [z28, hz23]; omega
      have := hbl _ this
      rwa [Int.toNat_of_nonneg hsum0] at this
    obtain ⟨z₁, hA, hz1⟩ : ∃ z₁, Exec Φ W procs (.add 17 28 23) z z₁ ∧
        z₁ = (z.setLoc 17 (z.loc 28 + z.loc 23)).tick :=
      ⟨_, Exec.add 17 28 23 z (by decide) (by decide) (by decide) hbs, rfl⟩
    obtain ⟨z₂, hB, hz2⟩ : ∃ z₂, Exec Φ W procs (.aload 19 ASV 17) z₁ z₂ ∧
        z₂ = (z₁.setLoc 19 (z₁.arr 4 (z₁.loc 17).toNat)).tick :=
      ⟨_, Exec.aload 19 4 17 _ (by decide) (by decide) (by decide) (by decide)
        (by simpa [hz1] using hsum0), rfl⟩
    have z219 : z₂.loc 19 = (((scopeList Φ d)[j]).val : ℤ) := by simp [hz2, hz1, hsv]
    obtain ⟨z₃, hC, hz3⟩ : ∃ z₃, Exec Φ W procs (.aload 30 AMARK 19) z₂ z₃ ∧
        z₃ = (z₂.setLoc 30 (z₂.arr 9 (z₂.loc 19).toNat)).tick :=
      ⟨_, Exec.aload 30 9 19 _ (by decide) (by decide) (by decide) (by decide)
        (by rw [z219]; positivity), rfl⟩
    have z30 : z₃.loc 30 = z.arr 9 ((scopeList Φ d)[j]).val := by
      simp [hz3, z219, hz2, hz1, hsv]
    have z324 : z₃.loc 24 = (c + 1 : ℕ) := by simp [hz3, hz2, hz1, z24]
    have z3loc : ∀ i, i ∉ [17, 19, 30] → z₃.loc i = z.loc i := by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [hz3, hz2, hz1, Function.update_apply, hi]
    have z3arr : z₃.arr = z.arr := by simp [hz3, hz2, hz1]
    have z3o : z₃.ops = z.ops + 3 := by simp [hz3, hz2, hz1]
    obtain ⟨z₄, hE4, i1, i2, i3, i4, i5, i6, i7⟩ :=
      ifNe_skip_lit (Φ := Φ) (procs := procs) 30 24 27 1 (by decide) (by decide) (by decide) hb1 z₃
    have hmj : z₃.loc 30 = z₃.loc 24 ↔ (scopeList Φ d)[j] ∈ S := by
      rw [z30, z324, q1]; exact hmark _
    refine ⟨z₄, Exec.seq _ _ _ _ _ hA (Exec.seq _ _ _ _ _ hB (Exec.seq _ _ _ _ _ hC hE4)), ?_, ?_⟩
    · by_cases he : z₃.loc 30 = z₃.loc 24
      · rw [i1 he]; simp [z3loc 23 (by decide), hz23]
      · rw [i2 he, z3loc 23 (by decide), hz23]
    · have l27 : ∀ i, i ≠ 27 → z₄.loc i = z₃.loc i := by
        intro i hi
        by_cases he : z₃.loc 30 = z₃.loc 24
        · rw [i1 he]; simp [Function.update_apply, hi]
        · rw [i2 he]
      have hloc : ∀ i, i ∉ [17, 19, 23, 27, 30] → z₄.loc i = y.loc i := by
        intro i hi
        have hi' := hi
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi'
        simp [Function.update_apply, hi'.2.2.1, l27 i hi'.2.2.2.1, z3loc i (by simp; omega),
          q2 i hi]
      have w27 : ∀ (w : St) (v : ℤ), ((w.setLoc 23 v).tick).loc 27 = w.loc 27 := fun w v => by simp
      refine ⟨by simp [i3, z3arr, q1], fun i hi => ?_, ?_, ?_, by simp [i4, hz3, hz2, hz1, q5],
        by simp [i5, hz3, hz2, hz1, q6], by simp [i6, hz3, hz2, hz1, q7], ?_⟩
      · have hi' := hi
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi'
        simp [Function.update_apply, hi'.2.2.1, hloc i hi]
      · rw [w27]
        by_cases he : z₃.loc 30 = z₃.loc 24
        · simp only [i1 he, Function.update_self, true_iff]
          exact ⟨j, hjl, Nat.lt_succ_self j, hmj.1 he⟩
        · rw [i2 he, z3loc 27 (by decide), q3]
          constructor
          · rintro ⟨j', h, hj', hm⟩; exact ⟨j', h, Nat.lt_succ_of_lt hj', hm⟩
          · rintro ⟨j', h, hj', hm⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h' | h'
            · exact ⟨j', h, h', hm⟩
            · subst h'; exact absurd (hmj.2 hm) he
      · rw [w27]
        by_cases he : z₃.loc 30 = z₃.loc 24
        · right; simp [i1 he]
        · rw [i2 he, z3loc 27 (by decide)]
          exact q4
      · simp only [St.tick, St.setLoc]; omega
  · intro z hQ _
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hQ
    refine ⟨?_, q4, q1, q2, q5, q6, q7, by simp; omega⟩
    show z.loc 27 = 1 ↔ _
    rw [q3]
    constructor
    · rintro ⟨j', h, -, hm⟩; exact ⟨_, (mem_scope_iff d _).2 ⟨j', h, rfl⟩, hm⟩
    · rintro ⟨u, hu, huS⟩
      obtain ⟨j', h, rfl⟩ := (mem_scope_iff d u).1 hu
      exact ⟨j', h, by rw [← scopeList_len']; exact h, huS⟩
theorem ifNe_S_skip (a b : ℕ) (S : Stmt) (ha : a < NL) (hb : b < NL) (z : St) (P : St → Prop)
    (hS : z.loc a ≠ z.loc b → ∃ z', Exec Φ W procs S z z' ∧ P z') :
    ∃ z', Exec Φ W procs (ifNe a b S .skip) z z' ∧
      (z.loc a = z.loc b → z'.loc = z.loc ∧ z'.arr = z.arr ∧ z'.raw = z.raw ∧
        z'.depth = z.depth ∧ z'.oracle = z.oracle ∧ z'.ops ≤ z.ops + 2) ∧
      (z.loc a ≠ z.loc b → ∃ z'', P z'' ∧ z'.loc = z''.loc ∧ z'.arr = z''.arr ∧
        z'.raw = z''.raw ∧ z'.depth = z''.depth ∧ z'.oracle = z''.oracle ∧ z'.ops ≤ z''.ops + 2) := by
  unfold ifNe
  by_cases h1 : z.loc a < z.loc b
  · obtain ⟨z', hE, hP⟩ := hS (ne_of_lt h1)
    exact ⟨_, Exec.iteT a b _ _ z _ ha hb h1 hE, fun h => absurd h (ne_of_lt h1),
      fun _ => ⟨z', hP, rfl, rfl, rfl, rfl, rfl, by simp [St.tick]⟩⟩
  by_cases h2 : z.loc b < z.loc a
  · obtain ⟨z', hE, hP⟩ := hS (ne_of_gt h2)
    exact ⟨_, Exec.iteF a b _ _ z _ ha hb h1 (Exec.iteT b a _ _ z _ hb ha h2 hE),
      fun h => absurd h (ne_of_gt h2),
      fun _ => ⟨z', hP, rfl, rfl, rfl, rfl, rfl, by simp [St.tick]⟩⟩
  · exact ⟨_, Exec.iteF a b _ _ z _ ha hb h1 (Exec.iteF b a _ _ z _ hb ha h2 (Exec.skip z)),
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl, by simp [St.tick]⟩, fun h => absurd (by omega) h⟩
open Classical in
theorem row_loop (y : St) (c : Fin Φ.m) (hL : LayS Φ y) (h18 : y.loc 18 = c.val)
    (h24 : y.loc 24 = (c.val + 1 : ℕ))
    (hmark : ∀ u : Fin Φ.n, y.arr 9 u.val = (c.val + 1 : ℕ) ↔ u ∈ Φ.scope c)
    (hbl : ∀ z : ℕ, z ≤ (Φ.m + Φ.n + 4) ^ 2 → bl (z : ℤ) ≤ W) :
    ∃ y', Exec Φ W procs
        (forUp 26 VM (seqs [.lit 27 0,
          ifNe 18 26 (seqs [.aload 28 ASOFF 26, .aload 29 ASLEN 26,
            forUp 23 29 (seqs [.add 17 28 23, .aload 19 ASV 17, .aload 30 AMARK 19,
              ifNe 30 24 .skip (.lit 27 1)])]) .skip,
          .mul 17 18 VM, .add 17 17 26, .astore AADJ 17 27])) y y' ∧
      (∀ d : Fin Φ.m, y'.arr 5 (c.val * Φ.m + d.val) = if c ≠ d ∧ Φ.Overlap c d then 1 else 0) ∧
      (∀ i, i < c.val * Φ.m → y'.arr 5 i = y.arr 5 i) ∧ (∀ x, x ≠ 5 → y'.arr x = y.arr x) ∧
      (∀ i, i ∉ [17, 19, 23, 26, 27, 28, 29, 30] → y'.loc i = y.loc i) ∧
      y'.raw = y.raw ∧ y'.depth = y.depth ∧ y'.oracle = y.oracle ∧
      y'.ops ≤ y.ops + Φ.m * (8 * Φ.kmax + 12) + 2 := by
  have h4 : y.loc 4 = Φ.m := hL.m
  have h11 : y.loc 11 = 1 := hL.o
  have hsq : Φ.m * Φ.n + Φ.n ≤ (Φ.m + Φ.n + 4) ^ 2 := by nlinarith
  have hsq2 : Φ.m * Φ.m + Φ.m ≤ (Φ.m + Φ.n + 4) ^ 2 := by nlinarith
  refine forEnd (i := 26) (n := VM) (by decide) (by decide) (by decide) Φ.m
    (fun d z => (∀ d' : Fin Φ.m, d'.val < d →
        z.arr 5 (c.val * Φ.m + d'.val) = if c ≠ d' ∧ Φ.Overlap c d' then 1 else 0) ∧
      (∀ i, i < c.val * Φ.m → z.arr 5 i = y.arr 5 i) ∧ (∀ x, x ≠ 5 → z.arr x = y.arr x) ∧
      (∀ i, i ∉ [17, 19, 23, 26, 27, 28, 29, 30] → z.loc i = y.loc i) ∧
      z.raw = y.raw ∧ z.depth = y.depth ∧ z.oracle = y.oracle ∧
      z.ops ≤ y.ops + 1 + d * (8 * Φ.kmax + 11))
    (fun k hk => hbl k (by nlinarith)) ?_ ?_ ?_ ?_
  · intro k z _ hQ _
    exact ⟨(hQ.2.2.2.1 4 (by decide)).trans h4, (hQ.2.2.2.1 11 (by decide)).trans h11⟩
  · refine ⟨fun d' h => absurd h (Nat.not_lt_zero _), fun i _ => rfl, fun x _ => rfl,
      fun i hi => ?_, rfl, rfl, rfl, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [Function.update_apply, hi]
  · intro d hd z hQ hz26
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hQ
    set dd : Fin Φ.m := ⟨d, hd⟩
    have hLz : LayS Φ z := layS_congr hL (fun i hi => q4 i (by
        simp only [VM, VN, VZ, VO, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; omega))
      (fun j hj => q3 j (by
        simp only [AQ, ASLEN, ASOFF, ASV, List.mem_cons, List.not_mem_nil, or_false] at hj; omega))
    obtain ⟨z₁, hA, hz1⟩ : ∃ z₁, Exec Φ W procs (.lit 27 0) z z₁ ∧ z₁ = (z.setLoc 27 0).tick :=
      ⟨_, Exec.lit 27 0 z (by decide) (hbl 0 (by positivity)), rfl⟩
    have hLz1 : LayS Φ z₁ := layS_congr hLz (fun i hi => by
        simp only [VM, VN, VZ, VO, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with h | h | h | h <;> subst h <;> simp [hz1]) (fun j _ => by simp [hz1])
    have z118 : z₁.loc 18 = c.val := by simp [hz1, q4 18 (by decide), h18]
    have z126 : z₁.loc 26 = d := by simp [hz1, hz26]
    obtain ⟨z₂, hB, hneq, hne⟩ := ifNe_S_skip (Φ := Φ) (W := W) (procs := procs) 18 26
      (seqs [.aload 28 ASOFF 26, .aload 29 ASLEN 26,
            forUp 23 29 (seqs [.add 17 28 23, .aload 19 ASV 17, .aload 30 AMARK 19,
              ifNe 30 24 .skip (.lit 27 1)])]) (by decide) (by decide) z₁
      (fun w => (w.loc 27 = 1 ↔ ∃ u ∈ Φ.scope dd, u ∈ Φ.scope c) ∧ (w.loc 27 = 0 ∨ w.loc 27 = 1) ∧
        w.arr = z₁.arr ∧ (∀ i, i ∉ [17, 19, 23, 27, 28, 29, 30] → w.loc i = z₁.loc i) ∧
        w.raw = z₁.raw ∧ w.depth = z₁.depth ∧ w.oracle = z₁.oracle ∧
        w.ops ≤ z₁.ops + 8 * Φ.kmax + 4)
      (by
        intro _
        obtain ⟨w₁, hw1, ew1⟩ : ∃ w₁, Exec Φ W procs (.aload 28 ASOFF 26) z₁ w₁ ∧
            w₁ = (z₁.setLoc 28 (z₁.arr 2 (z₁.loc 26).toNat)).tick :=
          ⟨_, Exec.aload 28 2 26 _ (by decide) (by decide) (by decide) (by decide)
            (by rw [z126]; positivity), rfl⟩
        obtain ⟨w₂, hw2, ew2⟩ : ∃ w₂, Exec Φ W procs (.aload 29 ASLEN 26) w₁ w₂ ∧
            w₂ = (w₁.setLoc 29 (w₁.arr 3 (w₁.loc 26).toNat)).tick :=
          ⟨_, Exec.aload 29 3 26 _ (by decide) (by decide) (by decide) (by decide)
            (by simp [ew1, z126]), rfl⟩
        have hLw2 : LayS Φ w₂ := layS_congr hLz1 (fun i hi => by
            simp only [VM, VN, VZ, VO, List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with h | h | h | h <;> subst h <;> simp [ew2, ew1])
          (fun j _ => by simp [ew2, ew1])
        obtain ⟨w₃, hw3, r1, r2, r3, r4, r5, r6, r7, r8⟩ :=
          check_loop (Φ := Φ) (W := W) (procs := procs) w₂ dd c.val (Φ.scope c) hLw2
            (by simp [ew2, ew1, z126]; rfl)
            (by simp [ew2, ew1, z126]; exact hLz1.slen dd)
            (by simp [ew2, ew1, hz1, q4 24 (by decide), h24])
            (by simp [ew2, ew1, hz1])
            (by intro u; simp [ew2, ew1, hz1, q3 9 (by decide)]; exact hmark u)
            (fun z hz => hbl z (by omega))
        refine ⟨w₃, Exec.seq _ _ _ _ _ hw1 (Exec.seq _ _ _ _ _ hw2 hw3), r1, r2,
          by simp [r3, ew2, ew1], fun i hi => ?_, by simp [r5, ew2, ew1], by simp [r6, ew2, ew1],
          by simp [r7, ew2, ew1], ?_⟩
        · have hi' := hi
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi'
          rw [r4 i (by simp; omega)]
          simp [ew2, ew1, Function.update_apply, hi'.2.2.2.2.1, hi'.2.2.2.2.2.1]
        · have hk : (Φ.scope dd).card ≤ Φ.kmax :=
            Finset.le_sup (f := fun c => (Φ.scope c).card) (Finset.mem_univ dd)
          have : w₂.ops = z₁.ops + 2 := by simp [ew2, ew1]
          omega)
    have F : z₂.arr = z.arr ∧ z₂.raw = z.raw ∧ z₂.depth = z.depth ∧ z₂.oracle = z.oracle ∧
        z₂.ops ≤ z.ops + 8 * Φ.kmax + 7 ∧
        (∀ i, i ∉ [17, 19, 23, 27, 28, 29, 30] → z₂.loc i = z.loc i) ∧
        z₂.loc 27 = (if c ≠ dd ∧ Φ.Overlap c dd then 1 else 0) := by
      have z1loc : ∀ i, i ≠ 27 → z₁.loc i = z.loc i := fun i hi => by
        simp [hz1, Function.update_apply, hi]
      by_cases hcd : c.val = d
      · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hneq (by rw [z118, z126, hcd])
        have hc : c = dd := Fin.ext hcd
        refine ⟨by simp [e2, hz1], by simp [e3, hz1], by simp [e4, hz1], by simp [e5, hz1],
          by simp [hz1] at e6; omega, fun i hi => ?_, ?_⟩
        · rw [e1]; exact z1loc i (by simp at hi; omega)
        · rw [e1]; simp [hz1, hc]
      · obtain ⟨w, ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩, f1, f2, f3, f4, f5, f6⟩ :=
          hne (by rw [z118, z126]; exact_mod_cast hcd)
        have hc : c ≠ dd := fun h => hcd (by rw [h])
        refine ⟨by rw [f2, p3]; simp [hz1], by rw [f3, p5]; simp [hz1], by rw [f4, p6]; simp [hz1],
          by rw [f5, p7]; simp [hz1], by simp [hz1] at p8; omega, fun i hi => ?_, ?_⟩
        · rw [f1, p4 i hi]; exact z1loc i (by simp at hi; omega)
        · rw [f1]
          have hov : Φ.Overlap c dd ↔ ∃ u ∈ Φ.scope dd, u ∈ Φ.scope c := by
            unfold CSP.Overlap
            rw [Finset.not_disjoint_iff]
            exact ⟨fun ⟨a, h1, h2⟩ => ⟨a, h2, h1⟩, fun ⟨a, h1, h2⟩ => ⟨a, h2, h1⟩⟩
          by_cases ho : Φ.Overlap c dd
          · simp only [hc, ne_eq, not_false_eq_true, ho, and_self, if_true]
            exact p1.2 (hov.1 ho)
          · simp only [ho, and_false, if_false]
            rcases p2 with h | h
            · exact h
            · exact absurd (hov.2 (p1.1 h)) ho
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := F
    have z218 : z₂.loc 18 = c.val := by rw [g6 18 (by decide), q4 18 (by decide), h18]
    have z24' : z₂.loc 4 = Φ.m := by rw [g6 4 (by decide), q4 4 (by decide), h4]
    have z226 : z₂.loc 26 = d := by rw [g6 26 (by decide), hz26]
    have hidx : c.val * Φ.m + d ≤ Φ.m * Φ.m + Φ.m := by
      have := Nat.mul_le_mul_right Φ.m c.isLt.le; omega
    obtain ⟨z₃, hC, hz3⟩ : ∃ z₃, Exec Φ W procs (.mul 17 18 VM) z₂ z₃ ∧
        z₃ = (z₂.setLoc 17 (z₂.loc 18 * z₂.loc 4)).tick :=
      ⟨_, Exec.mul 17 18 4 _ (by decide) (by decide) (by decide) (by
        rw [z218, z24']; exact_mod_cast hbl _ (by nlinarith)), rfl⟩
    obtain ⟨z₄, hD, hz4⟩ : ∃ z₄, Exec Φ W procs (.add 17 17 26) z₃ z₄ ∧
        z₄ = (z₃.setLoc 17 (z₃.loc 17 + z₃.loc 26)).tick :=
      ⟨_, Exec.add 17 17 26 _ (by decide) (by decide) (by decide) (by
        simp [hz3, z218, z24', z226]; exact_mod_cast hbl _ (by omega)), rfl⟩
    have z417 : z₄.loc 17 = ((c.val * Φ.m + d : ℕ) : ℤ) := by
      simp [hz4, hz3, z218, z24', z226]
    obtain ⟨z₅, hF, hz5⟩ : ∃ z₅, Exec Φ W procs (.astore AADJ 17 27) z₄ z₅ ∧
        z₅ = (z₄.setArr 5 (z₄.loc 17).toNat (z₄.loc 27)).tick :=
      ⟨_, Exec.astore 5 17 27 _ (by decide) (by decide) (by decide) (by decide)
        (by rw [z417]; positivity), rfl⟩
    have z427 : z₄.loc 27 = z₂.loc 27 := by simp [hz4, hz3]
    have z4arr : z₄.arr = z₂.arr := by simp [hz4, hz3]
    have z4loc : ∀ i, i ≠ 17 → z₄.loc i = z₂.loc i := fun i hi => by
      simp [hz4, hz3, Function.update_apply, hi]
    refine ⟨z₅, Exec.seq _ _ _ _ _ hA (Exec.seq _ _ _ _ _ hB (Exec.seq _ _ _ _ _ hC
      (Exec.seq _ _ _ _ _ hD hF))), by simp [hz5, z4loc 26 (by decide), z226], ?_⟩
    have hz5a : ∀ i, z₅.arr 5 i = if i = c.val * Φ.m + d then z₂.loc 27 else z.arr 5 i := by
      intro i
      have ht : ((c.val : ℤ) * (Φ.m : ℤ) + (d : ℤ)).toNat = c.val * Φ.m + d := by
        rw [show ((c.val : ℤ) * (Φ.m : ℤ) + (d : ℤ)) = ((c.val * Φ.m + d : ℕ) : ℤ) by push_cast; ring]
        exact Int.toNat_natCast _
      simp [hz5, z417, z427, z4arr, g1, Function.update_apply, ht]
    refine ⟨fun d' hd' => ?_, fun i hi => ?_, fun x hx => ?_, fun i hi => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [St.tick, St.setLoc]
      rw [hz5a]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hd' with h | h
      · rw [if_neg (by omega)]; exact q1 d' h
      · rw [if_pos (by omega), g7]
        have : d' = dd := Fin.ext h
        rw [this]
    · simp only [St.tick, St.setLoc]
      rw [hz5a, if_neg (by omega)]; exact q2 i hi
    · simp [hz5, z4arr, g1, Function.update_apply, hx, q3 x hx]
    · have hi' := hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi'
      simp [hz5, Function.update_apply, hi'.2.2.2.1, z4loc i hi'.1, g6 i (by simp; omega),
        q4 i hi]
    · simp [hz5, hz4, hz3, g2, q5]
    · simp [hz5, hz4, hz3, g3, q6]
    · simp [hz5, hz4, hz3, g4, q7]
    · simp [hz5, hz4, hz3]
      have e : (d + 1) * (8 * Φ.kmax + 11) = d * (8 * Φ.kmax + 11) + (8 * Φ.kmax + 11) := by ring
      omega
  · intro z hQ _
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hQ
    refine ⟨fun d => q1 d d.isLt, q2, q3, q4, q5, q6, q7, ?_⟩
    show z.ops + (Φ.m + 1) ≤ _
    have e : Φ.m * (8 * Φ.kmax + 12) = Φ.m * (8 * Φ.kmax + 11) + Φ.m := by ring
    omega
end CountingLLL.DetCount.HL.MainAux
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP MainAux
variable (Φ : CSP)
open Classical in
theorem adj_spec (W : ℕ) : AdjSpec Φ W := by
  intro s hL hmark0 hW
  have hB : (Φ.m + Φ.n + 4) ^ 2 ≤ idxB Φ 0 := by
    rw [idxB]
    calc (Φ.m + Φ.n + 4) ^ 2 ≤ (Φ.m + Φ.n + 4) ^ 4 :=
          Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have hbl : ∀ z : ℕ, z ≤ (Φ.m + Φ.n + 4) ^ 2 → bl (z : ℤ) ≤ W := fun z hz =>
    bl_le hW (by simpa using hz.trans hB)
  have hsq : Φ.m * Φ.n + Φ.n ≤ (Φ.m + Φ.n + 4) ^ 2 := by nlinarith
  have h4 : s.loc 4 = Φ.m := hL.m
  have h11 : s.loc 11 = 1 := hL.o
  refine forEnd (i := 18) (n := VM) (by decide) (by decide) (by decide) Φ.m
    (fun c y => (∀ i, (i < 17 ∨ 31 ≤ i) → y.loc i = s.loc i) ∧
      (∀ x, x ≠ 5 → x ≠ 9 → y.arr x = s.arr x) ∧ (∀ v, y.arr 9 v ≤ c) ∧
      (∀ c' : Fin Φ.m, c'.val < c → ∀ d : Fin Φ.m,
        y.arr 5 (c'.val * Φ.m + d.val) = if c' ≠ d ∧ Φ.Overlap c' d then 1 else 0) ∧
      y.raw = s.raw ∧ y.depth = s.depth ∧ y.oracle = s.oracle ∧
      y.ops ≤ s.ops + 1 + c * (5 * Φ.kmax + 8 + Φ.m * (8 * Φ.kmax + 12)))
    (fun k hk => hbl k (by nlinarith)) ?_ ?_ ?_ ?_
  · intro k y _ hQ _
    exact ⟨(hQ.1 4 (by decide)).trans h4, (hQ.1 11 (by decide)).trans h11⟩
  · refine ⟨fun i hi => ?_, fun x _ _ => rfl, fun v => by have := hmark0 v; simp only [AMARK] at this; simpa using this,
      fun c' h => absurd h (Nat.not_lt_zero _), rfl, rfl, rfl, by simp⟩
    simp [Function.update_apply, show i ≠ 18 by omega]
  · intro c hc y hQ hy18
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hQ
    set cc : Fin Φ.m := ⟨c, hc⟩
    have hLy : LayS Φ y := layS_congr hL (fun i hi => q1 i (by
        simp only [VM, VN, VZ, VO, List.mem_cons, List.not_mem_nil, or_false] at hi; omega))
      (fun j hj => q2 j (by
        simp only [AQ, ASLEN, ASOFF, ASV, List.mem_cons, List.not_mem_nil, or_false] at hj; omega)
        (by simp only [AQ, ASLEN, ASOFF, ASV, List.mem_cons, List.not_mem_nil, or_false] at hj;
            omega))
    have y11 : y.loc 11 = 1 := hLy.o
    obtain ⟨z₁, hA, hz1⟩ : ∃ z₁, Exec Φ W procsHL (.add 24 18 VO) y z₁ ∧
        z₁ = (y.setLoc 24 (y.loc 18 + y.loc 11)).tick :=
      ⟨_, Exec.add 24 18 11 y (by decide) (by decide) (by decide) (by
        rw [hy18, y11]; exact_mod_cast hbl (c + 1) (by nlinarith)), rfl⟩
    obtain ⟨z₂, hB, hz2⟩ : ∃ z₂, Exec Φ W procsHL (.aload 25 ASOFF 18) z₁ z₂ ∧
        z₂ = (z₁.setLoc 25 (z₁.arr 2 (z₁.loc 18).toNat)).tick :=
      ⟨_, Exec.aload 25 2 18 _ (by decide) (by decide) (by decide) (by decide)
        (by simp [hz1, hy18]), rfl⟩
    obtain ⟨z₃, hC, hz3⟩ : ∃ z₃, Exec Φ W procsHL (.aload 22 ASLEN 18) z₂ z₃ ∧
        z₃ = (z₂.setLoc 22 (z₂.arr 3 (z₂.loc 18).toNat)).tick :=
      ⟨_, Exec.aload 22 3 18 _ (by decide) (by decide) (by decide) (by decide)
        (by simp [hz2, hz1, hy18]), rfl⟩
    have z3loc : ∀ i, i ∉ [22, 24, 25] → z₃.loc i = y.loc i := by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [hz3, hz2, hz1, Function.update_apply, hi]
    have z3arr : z₃.arr = y.arr := by simp [hz3, hz2, hz1]
    have hLz3 : LayS Φ z₃ := layS_congr hLy (fun i hi => z3loc i (by
        simp only [VM, VN, VZ, VO, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; omega))
      (fun j _ => by rw [z3arr])
    obtain ⟨z₄, hD, m1, m2, m3, m4, m5, m6, m7, m8⟩ :=
      mark_loop (Φ := Φ) (W := W) (procs := procsHL) z₃ cc hLz3
        (by simp [hz3, hz2, hz1, hy18, y11]; rfl)
        (by simp [hz3, hz2, hz1, hy18]; rfl)
        (by simp [hz3, hz2, hz1, hy18]; exact hLy.slen cc)
        (fun z hz => hbl z (by omega))
    have hLz4 : LayS Φ z₄ := layS_congr hLz3 (fun i hi => m4 i (by
        simp only [VM, VN, VZ, VO, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; omega))
      (fun j hj => m3 j (by
        simp only [AQ, ASLEN, ASOFF, ASV, List.mem_cons, List.not_mem_nil, or_false] at hj; omega))
    have hmark : ∀ u : Fin Φ.n, z₄.arr 9 u.val = (cc.val + 1 : ℕ) ↔ u ∈ Φ.scope cc := by
      intro u
      constructor
      · intro h
        rcases m2 u.val with ⟨u', hu', he⟩ | h'
        · rwa [Fin.ext he] at hu'
        · rw [h', z3arr] at h
          have := q3 u.val
          push_cast at h; simp [cc] at h; omega
      · intro hu; exact m1 u hu
    obtain ⟨z₅, hE, w1, w2, w3, w4, w5, w6, w7, w8⟩ :=
      row_loop (Φ := Φ) (W := W) (procs := procsHL) z₄ cc hLz4
        (by rw [m4 18 (by decide), z3loc 18 (by decide), hy18])
        (by rw [m4 24 (by decide)]; simp [hz3, hz2, hz1, hy18, y11]; rfl) hmark hbl
    refine ⟨z₅, Exec.seq _ _ _ _ _ hA (Exec.seq _ _ _ _ _ hB (Exec.seq _ _ _ _ _ hC
      (Exec.seq _ _ _ _ _ hD hE))), ?_, ?_⟩
    · rw [w4 18 (by decide), m4 18 (by decide), z3loc 18 (by decide), hy18]
    have hloc : ∀ i, (i < 17 ∨ 31 ≤ i) → z₅.loc i = s.loc i := by
      intro i hi
      rw [w4 i (by simp; omega), m4 i (by simp; omega), z3loc i (by simp; omega), q1 i hi]
    refine ⟨fun i hi => ?_, fun x h5 h9 => ?_, fun v => ?_, fun c' hc' d => ?_, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, show i ≠ 18 by omega, hloc i hi]
    · simp [w3 x h5, m3 x h9, z3arr, q2 x h5 h9]
    · simp only [St.tick, St.setLoc]
      rw [w3 9 (by decide)]
      rcases m2 v with ⟨u', hu', he⟩ | h'
      · rw [← he, m1 u' hu']
      · rw [h', z3arr]; have := q3 v; push_cast; omega
    · simp only [St.tick, St.setLoc]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | h
      · have hlt : c'.val * Φ.m + d.val < c * Φ.m := by
          have := Nat.mul_le_mul_right Φ.m (show c'.val + 1 ≤ c by omega)
          rw [Nat.add_mul, one_mul] at this; omega
        rw [w2 _ hlt, m3 5 (by decide), z3arr, q4 c' h d]
      · have : c' = cc := Fin.ext h
        subst this
        exact w1 d
    · simp [w5, m5, hz3, hz2, hz1, q5]
    · simp [w6, m6, hz3, hz2, hz1, q6]
    · simp [w7, m7, hz3, hz2, hz1, q7]
    · have hk : (Φ.scope cc).card ≤ Φ.kmax :=
        Finset.le_sup (f := fun c => (Φ.scope c).card) (Finset.mem_univ cc)
      have e3 : z₃.ops = y.ops + 3 := by simp [hz3, hz2, hz1]
      have e : (c + 1) * (5 * Φ.kmax + 8 + Φ.m * (8 * Φ.kmax + 12)) =
          c * (5 * Φ.kmax + 8 + Φ.m * (8 * Φ.kmax + 12)) +
            (5 * Φ.kmax + 8 + Φ.m * (8 * Φ.kmax + 12)) := by ring
      simp only [St.tick, St.setLoc]
      omega
  · intro y hQ _
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hQ
    refine ⟨⟨layS_congr hL (fun i hi => q1 i (by
        simp only [VM, VN, VZ, VO, List.mem_cons, List.not_mem_nil, or_false] at hi; omega))
      (fun j hj => q2 j (by
        simp only [AQ, ASLEN, ASOFF, ASV, List.mem_cons, List.not_mem_nil, or_false] at hj; omega)
        (by simp only [AQ, ASLEN, ASOFF, ASV, List.mem_cons, List.not_mem_nil, or_false] at hj;
            omega)), fun c d => q4 c c.isLt d⟩, q5, q6, q7, q1, ?_⟩
    show y.ops + (Φ.m + 1) ≤ _
    set X := Φ.m + Φ.n + 2 with hX
    set k := Φ.kmax
    have hmX : Φ.m ≤ X := by omega
    have hX2 : 2 ≤ X := by omega
    have h1 : 5 * k + 8 + Φ.m * (8 * k + 12) ≤ 16 * X * (k + 1) := by nlinarith
    have h2 : Φ.m * (5 * k + 8 + Φ.m * (8 * k + 12)) ≤ X * (16 * X * (k + 1)) :=
      Nat.mul_le_mul hmX h1
    have e1 : X * (16 * X * (k + 1)) = 16 * (X * X * (k + 1)) := by ring
    have e2 : 64 * X ^ 3 * (k + 1) = 64 * (X * (X * X * (k + 1))) := by ring
    have h4 : 2 * (X * X * (k + 1)) ≤ X * (X * X * (k + 1)) := Nat.mul_le_mul_right _ hX2
    have h5 : X ≤ X * X * (k + 1) :=
      le_trans (Nat.le_mul_of_pos_left X (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
    rw [e2]
    omega
end CountingLLL.DetCount.HL
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP MainAux
theorem parse_spec (Φ : CSP) (W s₀ : ℕ) : ParseSpec Φ W s₀ := by
  intro hW
  obtain ⟨s', hE, hL, hraw, hdep, hor, hops, hz⟩ := parse_spec' Φ W s₀ hW
  exact ⟨s', hE, hL, fun i => hz AMARK (by simp [AQ, ASOFF, ASLEN, ASV, AMARK]) i, hraw, hdep, hor,
    hops⟩
end CountingLLL.DetCount.HL
end


