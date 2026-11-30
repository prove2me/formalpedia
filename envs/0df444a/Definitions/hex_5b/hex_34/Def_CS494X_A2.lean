-- Prove2me | Definitions.hex_5b.hex_34.Def_CS494X_A2
-- name    : CS494X_A2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:28:16.942334+00:00
-- url     : https://prove2.me/theorems/5b34a11f-0298-560a-a842-03edab053002
-- title:
--   Catalytic sorting machine library, part A2
-- statement:
--   Part of the machine-checked library behind the fast catalytic sorting algorithm (Corollary 1.3 / Corollary 3.3 of the source).
--
--   The library builds the algorithm on the source's three-index-tape catalytic machine model in layers:
--
--   1. a structured-code compiler with exact step counts;
--   2. a word machine with $112$ words of $W$ bits, whose word operations cost $O(W+S)$ machine steps, together with block moves of $W$ bits between the input or catalytic tape and a word;
--   3. a generic SIMD evaluator for layered vector circuits of symmetric gates, based on Cook's register recursion;
--   4. a sorting vector circuit made of a recursive columnsort network and a constant-depth comparator;
--   5. a clean-memory sorting routine for very long keys.
--
--   This unit contains definitions and supporting lemmas only. The final theorem imports the last unit of the chain.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.3 (Corollary 1.3 / 3.3, fast catalytic sorting)

import Definitions.hex_da.hex_5a.Def_CS494X_A1

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
def φz : ColFn := fun _ ib db _ => (false, ib, db, false)
def ψshr : ColFn := fun bs ib db c => (c, ib, db, bs.headD false)
def shrC (dd a : Wd) : Code := sweepOp kF [] none φz [16 + a.val] (some (16 + dd.val)) ψshr none id
theorem fC_z (a₁ : Abs) (h : a₁.T 2 0 = false) : ∀ i, fC [] φz a₁ i = false := by
  intro i; cases i with
  | zero => exact h
  | succ i => rfl
theorem op_shr_ok (x : List Bool) (W S : ℕ) (st : St) (dd a : Wd) :
    OpOK x W S st ((Op.shr dd a).apply x W st) (shrC dd a) := by
  intro d hr
  obtain ⟨m, hm1, hmM, hd⟩ := rel_repr hr
  have hW := hr.W_pos
  have hwa := hr.ok_w a
  set a₀ := absOf W st m with ha₀
  have hsp := sweepOp_spec x (pB W S) W (mBound W S) kF [] none φz [16 + a.val]
    (some (16 + dd.val)) ψshr none id (by simp) (by simp) (by simp) (by simp)
    (by simp; omega) (by simp; omega) (by simp; omega) (by simp)
    (fun j hj m hm hjm => mBound_inc W S j m (by omega) hm hjm) (by have := peak_ge W S; omega)
    a₀ rfl rfl hm1 hmM (fun i => by simp [a₀, absOf, trackBit])
    (fun i => by simp [a₀, absOf, trackBit]) false (fun _ _ => rfl)
  obtain ⟨d', n, he, hq, hn⟩ := hsp d hd
  have hj1 : (swA1 a₀ false).j = 0 := by simp [swA1, a₀, absOf]
  have HF := fwd_closed [] none φz (swA1 a₀ false) W (by simp) (by simp) hj1 rfl rfl
    (by simp [swA1, a₀, absOf]) (by simp [swA1, a₀, absOf]) W le_rfl
  change FwdAt [] none φz (swA1 a₀ false) W (swA W [] none φz a₀ false) at HF
  have hfC := fC_z (swA1 a₀ false) (by simp [swA1, setT, a₀, absOf])
  have hAT : ∀ k i, k ≠ 2 → (swA W [] none φz a₀ false).T k i = trackBit W st k i := by
    intro k i hk; rw [HF.T]; simp only [fT]; split_ifs <;> simp_all [swA1, setT, a₀, absOf]
  have hAT2 : ∀ i, (swA W [] none φz a₀ false).T 2 i = false := by
    intro i; rw [HF.T]; simp only [fT]; split_ifs <;> simp_all [swA1, setT, a₀, absOf, trackBit]
  have hAic : ∀ i, (swA W [] none φz a₀ false).it.cells.getD i false = (natBits (W + 1) st.ia).getD i false := by
    intro i; rw [HF.ic]; split_ifs <;> simp [fRes, φz, fIb, swA1, a₀, absOf]
  have hAdc : ∀ i, (swA W [] none φz a₀ false).dt.cells.getD i false = (natBits (W + 1) st.da).getD i false := by
    intro i; rw [HF.dc]; split_ifs <;> simp [fRes, φz, fDb, swA1, a₀, absOf]
  set b₀ : Abs := { swA W [] none φz a₀ false with k := 1 } with hb₀
  have HB := bwd_closed [16 + a.val] (some (16 + dd.val)) ψshr b₀ W (by simp; omega) (by simp; omega) HF.j HF.ih HF.dh
    (by simp [b₀]; rw [HF.il]; simp [swA1, a₀, absOf]) (by simp [b₀]; rw [HF.dl]; simp [swA1, a₀, absOf])
    W le_rfl
  change BwdAt [16 + a.val] (some (16 + dd.val)) ψshr b₀ W W (swB W [] none φz [16 + a.val] (some (16 + dd.val)) ψshr a₀ false) at HB
  set Bf := swB W [] none φz [16 + a.val] (some (16 + dd.val)) ψshr a₀ false with hBf
  have hgC : ∀ s, s ≤ W → gC [16 + a.val] ψshr b₀ W s = if s = 0 then false else (st.w a).testBit (W - s) := by
    intro s
    induction s with
    | zero => intro _; simp only [gC, if_true, b₀]; exact hAT2 W
    | succ s ih =>
      intro hs
      simp only [gC, ψshr, List.map_cons, List.map_nil, List.headD_cons]
      simp only [b₀]; rw [hAT _ _ (by omega), trackBit_word]
      simp only [Nat.add_one_ne_zero, if_false]
      rw [show W - (s + 1) = W - s - 1 by omega]; simp; omega
  have hBj : Bf.j = 0 := by rw [HB.j]; simp
  have hFm : 1 ≤ Bf.m ∧ Bf.m ≤ mBound W S := by
    rw [HB.m]
    have hFG : FG W (mBound W S) (swA1 a₀ false) := by
      refine ⟨rfl, hm1, hmM, by simp [swA1, a₀, absOf], by simp [swA1, a₀, absOf], fun i => ?_⟩
      simp [swA1, setT, a₀, absOf, trackBit]
    obtain ⟨h1, _⟩ := fwd_iter W (mBound W S) [] none φz (by simp)
      (fun j hj m hm hjm => mBound_inc W S j m (by omega) hm hjm) (swA1 a₀ false) hFG W
      (by simp [swA1, a₀, absOf])
    exact ⟨h1.m1, h1.mM⟩
  set st' := (Op.shr dd a).apply x W st
  have hv : st.w a / 2 < 2 ^ W := by
    have := Nat.div_le_self (st.w a) 2; omega
  have hB2 : ∀ i, i ≠ 0 → Bf.T 2 i = false := by
    intro i hi; rw [HB.T]; simp only [bT, if_true, Nat.sub_self, if_neg hi]
    split_ifs
    · rfl
    · simp only [b₀]; exact hAT2 i
  have hBk : ∀ k i, k ≠ 2 → Bf.T k i =
      if 16 + dd.val = k ∧ i < W then (st.w a).testBit (i + 1) else trackBit W st k i := by
    intro k i hk; rw [HB.T]; simp only [bT, hk, if_false, Nat.sub_self, Nat.zero_le, true_and, Option.some.injEq]
    split_ifs with h
    · simp only [gRes, ψshr]
      rw [hgC _ (by omega)]
      by_cases hi1 : W - 1 - i = 0
      · rw [if_pos hi1, Nat.testBit_lt_two_pow (lt_of_lt_of_le hwa (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      · rw [if_neg hi1, show W - (W - 1 - i) = i + 1 by omega]
    · simp only [b₀]; exact hAT k i hk
  have hFeq : swF W [] none φz [16 + a.val] (some (16 + dd.val)) ψshr none id a₀ false = absOf W st' Bf.m := by
    refine abs_eq (fun k i => ?_) rfl hBj ?_ ?_ ?_
    · show setT Bf.T 2 Bf.j false k i = trackBit W st' k i
      rw [hBj]; simp only [setT, st', Op.apply]; rw [trackBit_set]
      by_cases hk : k = 2
      · subst hk; simp only [true_and]
        by_cases hi : i = 0
        · simp [hi, trackBit]; intro h; omega
        · rw [if_neg hi, hB2 i hi, if_neg (by omega)]; simp [trackBit]
      · simp only [hk, false_and, if_false]
        rw [hBk k i hk]
        by_cases hkd : k = 16 + dd.val
        · subst hkd; simp only [true_and, if_true]
          by_cases hi : i < W
          · simp [hi, Nat.testBit_div_two]
          · rw [if_neg hi, trackBit_word]; simp [hi]
        · rw [if_neg (fun h => hkd h.1.symm), if_neg hkd]
    · refine tape_eq ?_ (by simp only [swF]; rw [HB.ih]; simp)
      refine natBits_ext (by simp only [swF]; rw [HB.il]; simp [b₀]; rw [HF.il]; simp [swA1, a₀, absOf])
        (fun i hi => ?_)
      simp only [swF]; rw [HB.ic]
      have e : (if W - W ≤ i ∧ i < W then (gRes [16 + a.val] ψshr b₀ W (W - 1 - i)).2.1 else gIb b₀ i) =
          gIb b₀ i := by
        split_ifs with h
        · simp only [gRes, ψshr]; rw [show W - (W - 1 - i) - 1 = i by omega]
        · rfl
      rw [e]; simp only [gIb, b₀]; rw [hAic, natBits_getD]; simp [hi, st', Op.apply, St.set]
    · refine tape_eq ?_ (by simp only [swF]; rw [HB.dh]; simp)
      refine natBits_ext (by simp only [swF]; rw [HB.dl]; simp [b₀]; rw [HF.dl]; simp [swA1, a₀, absOf])
        (fun i hi => ?_)
      simp only [swF]; rw [HB.dc]
      have e : (if W - W ≤ i ∧ i < W then (gRes [16 + a.val] ψshr b₀ W (W - 1 - i)).2.2.1 else gDb b₀ i) =
          gDb b₀ i := by
        split_ifs with h
        · simp only [gRes, ψshr]; rw [show W - (W - 1 - i) - 1 = i by omega]
        · rfl
      rw [e]; simp only [gDb, b₀]; rw [hAdc, natBits_getD]; simp [hi, st', Op.apply, St.set]
    · simp only [swF]; rw [HB.dy]; simp only [b₀]; rw [HF.dy]; rfl
  refine ⟨d', n, he, ?_, le_trans hn (by simpa using opCost_ge W S 1 (by norm_num))⟩
  rw [hFeq] at hq
  refine repr_rel hW (fun i => ?_) hr.ok_ia hr.ok_da hr.ok_stk hr.ok_frames hFm.1 hFm.2 hq
  simp only [st', Op.apply, St.set]
  by_cases hi : i = dd
  · subst hi; simp [hv]
  · rw [Function.update_of_ne hi]; exact hr.ok_w i
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
def mAt (m j : ℕ) : ℕ → ℕ
  | 0 => m
  | t + 1 => incM (mAt m j t) (j + t)
theorem mAt_spec (m j : ℕ) (hjm : j < 2 ^ m) (hm : 1 ≤ m) : ∀ t, j + t < 2 ^ (mAt m j t) ∧ 1 ≤ mAt m j t := by
  intro t
  induction t with
  | zero => exact ⟨by show j + 0 < 2 ^ m; omega, hm⟩
  | succ t ih =>
    refine ⟨?_, ?_⟩
    · have := (incL_natBits' (mAt m j t) (j + t) ih.1).2
      simp only [mAt]; omega
    · simp only [mAt]; have := (incM_le (mAt m j t) (j + t)).1; omega
theorem mAt_le (W S m j : ℕ) (hm : m ≤ mBound W S) (hm1 : 1 ≤ m) (hjm : j < 2 ^ m) :
    ∀ t, j + t ≤ W + S + 1 → mAt m j t ≤ mBound W S := by
  intro t
  induction t with
  | zero => intro _; exact hm
  | succ t ih =>
    intro ht
    exact mBound_inc W S (j + t) _ (by omega) (ih (by omega)) (mAt_spec m j hjm hm1 t).1
def walkF : Code := .loop (fun v => v.cleanBit) keepF incJC
theorem walkF_spec (x : List Bool) (B : ℕ) (a : Abs) (L : ℕ) (hk : a.k < 128) (hjL : a.j ≤ L)
    (hT : ∀ i, a.j ≤ i → a.T a.k i = decide (i < L)) (hm1 : 1 ≤ a.m) (hjm : a.j < 2 ^ a.m)
    (hB : 512 * (L + 2) ≤ B) :
    Hoare x walkF (Repr B a) (Repr B { a with j := L, m := mAt a.m a.j (L - a.j) })
      (4 * (P L - P a.j) + (L - a.j) * 21 + 1) := by
  set n := L - a.j
  let s : ℕ → Abs := fun t => { a with j := a.j + t, m := mAt a.m a.j t }
  have hps : ∀ t, t ≤ n → Pos B (s t) := fun t ht =>
    ⟨hk, (mAt_spec a.m a.j hjm hm1 t).1, by simp [s]; omega⟩
  have := Hoare.loopB (x := x) (t := fun v => v.cleanBit) (f := keepF) (p := incJC)
    (fun i d => i ≤ n ∧ Repr B (s (n - i)) d) (Repr B (s n))
    (fun i => 4 * tO (a.j + n - (i + 1)) + 20)
    (fun i => 4 * (P (a.j + n) - P (a.j + n - i)) + i * 21 + 1) n
    (fun d ⟨_, hd⟩ => by
      simp only [Nat.sub_zero] at hd
      refine ⟨?_, keep_repr x B _ (hps n le_rfl) d hd⟩
      rw [view_cleanBit x hd (hps n le_rfl)]; simp only [s]; rw [hT _ (by omega)]; simp; omega)
    (fun i hi => by
      intro d' ⟨d, ⟨hi', hd⟩, hd'⟩
      subst hd'
      have hk' := keep_repr x B _ (hps _ (by omega)) d hd
      have hb := incJ_abs x B _ (hps (n - (i + 1)) (by omega)) (mAt_spec a.m a.j hjm hm1 _).2 _ hk'
      obtain ⟨d₂, t, e, q, l⟩ := hb
      refine ⟨d₂, t, e, ⟨by omega, ?_⟩, ?_⟩
      · have e2 : n - i = n - (i + 1) + 1 := by omega
        rw [e2]; convert q using 2 <;> first | rfl | (simp [s]; omega)
      · simp only [s] at l; rw [show a.j + (n - (i + 1)) = a.j + n - (i + 1) by omega] at l; exact l)
    (fun i d hi ⟨hi', hd⟩ => by
      rw [view_cleanBit x hd (hps _ (by omega))]; simp only [s]; rw [hT _ (by omega)]; simp; omega)
    (by simp)
    (fun i hi => by
      have h1 := P_succ (a.j + n - (i + 1))
      rw [show a.j + n - (i + 1) + 1 = a.j + n - i by omega] at h1
      have h3 := P_mono (show a.j + n - i ≤ a.j + n by omega)
      omega) n le_rfl
  refine this.mono (fun d hd => ⟨le_rfl, ?_⟩) (fun d hd => ?_) ?_
  · simp only [Nat.sub_self, s]; convert hd using 2 <;> simp [mAt]
  · convert hd using 2; simp [s, n]; omega
  · rw [show a.j + n = L by omega, show L - n = a.j by omega]
def walkB : Code := .loop (fun v => !v.cleanBit) keepF decJC
theorem walkB_spec (x : List Bool) (B : ℕ) (a : Abs) (hk : a.k = 1) (hT : ∀ i, a.T 1 i = decide (i = 0))
    (hjm : a.j < 2 ^ a.m) (hB : 512 * (a.j + 2) ≤ B) :
    Hoare x walkB (Repr B a) (Repr B { a with j := 0 }) (4 * P a.j + a.j * 23 + 1) := by
  set n := a.j with hn
  let s : ℕ → Abs := fun t => { a with j := a.j - t }
  have hps : ∀ t, Pos B (s t) := fun t => ⟨by simp [s]; omega, by simp [s]; omega, by simp [s]; omega⟩
  have := Hoare.loopB (x := x) (t := fun v => !v.cleanBit) (f := keepF) (p := decJC)
    (fun i d => i ≤ n ∧ Repr B (s (n - i)) d) (Repr B (s n))
    (fun i => 4 * tO i + 22) (fun i => 4 * P i + i * 23 + 1) n
    (fun d ⟨_, hd⟩ => by
      simp only [Nat.sub_zero] at hd
      refine ⟨?_, keep_repr x B _ (hps n) d hd⟩
      rw [view_cleanBit x hd (hps n)]; simp only [s, hk]; rw [hT]; simp; omega)
    (fun i hi => by
      intro d' ⟨d, ⟨hi', hd⟩, hd'⟩
      subst hd'
      have hk' := keep_repr x B _ (hps _) d hd
      have hb := decJ_abs x B _ (hps (n - (i + 1))) (by simp [s]; omega) _ hk'
      obtain ⟨d₂, t, e, q, l⟩ := hb
      refine ⟨d₂, t, e, ⟨by omega, ?_⟩, ?_⟩
      · convert q using 2; simp [s]; omega
      · simp only [s] at l; rw [show a.j - (n - (i + 1)) - 1 = i by omega] at l; exact l)
    (fun i d hi ⟨hi', hd⟩ => by
      rw [view_cleanBit x hd (hps _)]; simp only [s, hk]; rw [hT]; simp; omega)
    (by simp)
    (fun i hi => by have h1 := P_succ i; omega) n le_rfl
  refine this.mono (fun d hd => ⟨le_rfl, ?_⟩) (fun d hd => ?_) le_rfl
  · simp only [Nat.sub_self, s]; convert hd using 2; simp
  · convert hd using 2; simp [s, n]
def wrCol : List (ℕ × Bool) → Code
  | [] => stepC nS nS none none
  | (k, b) :: r => .seq (setKC k) (.seq (stepC nS nS (some b) none) (wrCol r))
def setCol (T : ℕ → ℕ → Bool) (j : ℕ) : List (ℕ × Bool) → ℕ → ℕ → Bool
  | [] => T
  | (k, b) :: r => setCol (setT T k j b) j r
def lastK : List (ℕ × Bool) → ℕ → ℕ
  | [], k => k
  | (k, _) :: r, _ => lastK r k
theorem wrCol_spec (x : List Bool) (B : ℕ) (r : List (ℕ × Bool)) (hr : ∀ p ∈ r, p.1 < 128) :
    ∀ a : Abs, Pos B a →
    Hoare x (wrCol r) (Repr B a) (Repr B { a with T := setCol a.T a.j r, k := lastK r a.k })
      (16 * r.length + 1) := by
  induction r with
  | nil =>
    intro a hp
    have := step_spec x B a hp nS nS none none
    rw [absStep_keep] at this
    simpa [setCol, lastK, wrCol] using this
  | cons p r ih =>
    intro a hp
    obtain ⟨k, b⟩ := p
    have hk : k < 128 := hr (k, b) (by simp)
    have h1 := setK_abs x B a hp k
    have hp1 : Pos B { a with k := k } := ⟨hk, hp.hj, hp.hB⟩
    have h2 := step_spec x B _ hp1 nS nS (some b) none
    have hp2 : Pos B (absStep { a with k := k } nS nS (some b) none) := ⟨by simp [absStep]; omega, hp.hj, hp.hB⟩
    have h3 := ih (fun q hq => hr q (by simp [hq])) _ hp2
    refine (Hoare.seq h1 (Hoare.seq h2 h3)).mono (fun _ h => h) (fun d hd => ?_) (by simp; omega)
    convert hd using 2 <;> simp [absStep, setCol, lastK]
theorem setCol_other (T : ℕ → ℕ → Bool) (j : ℕ) (r : List (ℕ × Bool)) (k i : ℕ)
    (h : ∀ p ∈ r, p.1 ≠ k ∨ i ≠ j) : setCol T j r k i = T k i := by
  induction r generalizing T with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨k', b⟩ := p
    simp only [setCol]
    rw [ih _ (fun q hq => h q (by simp [hq]))]
    have := h (k', b) (by simp)
    simp only [setT]
    rw [if_neg]; rintro ⟨h1, h2⟩; rcases this with h3 | h3 <;> simp_all
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
theorem getD_append_single (l : List ℕ) (c i : ℕ) :
    (l ++ [c]).getD i 0 = if i < l.length then l.getD i 0 else if i = l.length then c else 0 := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_append_right (by omega)]
    have : i - l.length ≠ 0 := by omega
    simp [List.getElem?_cons, this]
theorem trackBit_push (W : ℕ) (st : St) (c k i : ℕ) :
    trackBit W { st with stk := st.stk ++ [c] } k i =
      if i = st.stk.length ∧ 3 ≤ k ∧ k < 8 then (if k = 3 then true else c.testBit (k - 4))
      else trackBit W st k i := by
  unfold trackBit
  simp only [List.length_append, List.length_singleton, getD_append_single]
  by_cases hi : i = st.stk.length
  · subst hi
    split_ifs <;> simp_all <;> omega
  · by_cases hl : i < st.stk.length
    · split_ifs <;> simp_all <;> omega
    · split_ifs <;> simp_all <;> omega
def pushCol (c : ℕ) : List (ℕ × Bool) :=
  [(3, true), (4, c.testBit 0), (5, c.testBit 1), (6, c.testBit 2), (7, c.testBit 3)]
def pushC (c : ℕ) : Code :=
  .seq (setKC 3) (.seq walkF (.seq (wrCol (pushCol c)) (.seq (setKC 1) (.seq walkB (setKC 0)))))
theorem setCol_push (T : ℕ → ℕ → Bool) (L c k i : ℕ) :
    setCol T L (pushCol c) k i =
      if i = L ∧ 3 ≤ k ∧ k < 8 then (if k = 3 then true else c.testBit (k - 4)) else T k i := by
  simp only [pushCol, setCol, setT]
  by_cases hi : i = L
  · subst hi
    by_cases h3 : k = 3; · subst h3; simp
    by_cases h4 : k = 4; · subst h4; simp
    by_cases h5 : k = 5; · subst h5; simp
    by_cases h6 : k = 6; · subst h6; simp
    by_cases h7 : k = 7; · subst h7; simp
    simp [h3, h4, h5, h6, h7]; intro h; omega
  · simp [hi]
theorem op_push_ok (x : List Bool) (W S : ℕ) (st : St) (c : ℕ) (hc : c < 16) (hL : st.stk.length < S)
    (hr0 : ∀ i, st.w i < 2 ^ W) (hia : st.ia < 2 ^ W) (hda : st.da < 2 ^ W) (hf : ∀ f ∈ st.stk, f < 16) :
    OpOK x W S st ((Op.push c).apply x W st) (pushC c) := by
  refine hoare_ok x W S st _ _ (60 * st.stk.length + 130) ?_ hr0 hia hda (by simp [Op.apply]; omega)
    (by simp [Op.apply]; intro f hf'; rcases hf' with h | h; exact hf f h; omega) (fun hW m hm1 hmM => ?_)
  · unfold opCost; omega
  set L := st.stk.length with hLdef
  set M := mBound W S
  set B := pB W S
  have hPB := peak_ge W S
  set a₀ := absOf W st m
  have hp0 : Pos B a₀ := ⟨by simp [a₀, absOf], by simp [a₀, absOf], by simp [a₀, absOf]; omega⟩
  have h1 := setK_abs x B a₀ hp0 3
  set a₁ : Abs := { a₀ with k := 3 }
  have h2 := walkF_spec x B a₁ L (by simp [a₁]) (by simp [a₁, a₀, absOf]) (fun i _ => by
      simp [a₁, a₀, absOf, trackBit, L]) hm1 (by simp [a₁, a₀, absOf])
    (by omega)
  have ej : a₁.j = 0 := rfl
  have em : a₁.m = m := rfl
  rw [ej, em, Nat.sub_zero] at h2
  set m₂ := mAt m 0 L
  have hm₂ := mAt_spec m 0 Nat.one_le_two_pow hm1 L
  have hm₂M : m₂ ≤ M := mAt_le W S m 0 hmM hm1 Nat.one_le_two_pow L (by omega)
  set a₂ : Abs := { a₁ with j := L, m := m₂ }
  have hp2 : Pos B a₂ := ⟨by simp [a₂, a₁], by simpa [a₂] using hm₂.1, by simp [a₂]; omega⟩
  have h3 := wrCol_spec x B (pushCol c) (by simp [pushCol]) a₂ hp2
  set a₃ : Abs := { a₂ with T := setCol a₂.T a₂.j (pushCol c), k := lastK (pushCol c) a₂.k }
  have hp3 : Pos B a₃ := ⟨by simp [a₃, pushCol, lastK], hp2.hj, hp2.hB⟩
  have h4 := setK_abs x B a₃ hp3 1
  set a₄ : Abs := { a₃ with k := 1 }
  have h5 := walkB_spec x B a₄ rfl (fun i => by
      simp only [a₄, a₃, a₂, a₁, a₀]; rw [setCol_push]; simp [absOf, trackBit]) hp2.hj (by simp [a₄, a₃, a₂]; omega)
  set a₅ : Abs := { a₄ with j := 0 }
  have hp5 : Pos B a₅ := ⟨by simp [a₅, a₄], by simp [a₅, a₄, a₃, a₂], by simp [a₅]; omega⟩
  have h6 := setK_abs x B a₅ hp5 0
  refine (Hoare.seq h1 (Hoare.seq h2 (Hoare.seq h3 (Hoare.seq h4 (Hoare.seq h5 h6))))).mono (fun _ h => h)
    (fun d hd => ⟨m₂, hm₂.2, hm₂M, ?_⟩) ?_
  · convert hd using 2
    · simp only [a₅, a₄, a₃, a₂, a₁, a₀, absOf, Op.apply]
      funext k i
      rw [trackBit_push, setCol_push]
    all_goals simp [a₅, a₄, a₃, a₂, a₁, a₀, absOf, Op.apply]
  · have hP := P_le L
    have e4 : a₄.j = L := rfl
    rw [e4]
    simp only [pushCol, List.length_cons, List.length_nil, P, Finset.range_zero, Finset.sum_empty] at hP ⊢
    omega
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
def popCol : List (ℕ × Bool) := [(3, false), (4, false), (5, false), (6, false), (7, false)]
def stB (b : Bool) : Code := stepC nS nS (some b) none
def wrBits (b0 b1 b2 b3 : Bool) : Code :=
  .seq (stB b0) (.seq incJC (.seq (stB b1) (.seq incJC (.seq (stB b2) (.seq incJC (.seq (stB b3)
    (.seq decJC (.seq decJC (.seq decJC (setKC 0))))))))))
def set4 (T : ℕ → ℕ → Bool) (k : ℕ) (b0 b1 b2 b3 : Bool) : ℕ → ℕ → Bool :=
  setT (setT (setT (setT T k 0 b0) k 1 b1) k 2 b2) k 3 b3
theorem mAt_mono (m j : ℕ) : ∀ t t', t ≤ t' → mAt m j t ≤ mAt m j t' := by
  intro t t' h
  induction t' with
  | zero => have : t = 0 := by omega
            subst this; exact le_rfl
  | succ t' ih =>
    rcases Nat.lt_or_ge t (t' + 1) with h1 | h1
    · have := ih (by omega); have := (incM_le (mAt m j t') (j + t')).1; simp only [mAt]; omega
    · have : t = t' + 1 := by omega
      subst this; exact le_rfl
theorem tO_le_of_lt (m : ℕ) : ∀ j, j < 2 ^ m → tO j ≤ m := by
  induction m with
  | zero => intro j hj; have : j = 0 := by simpa using hj
            subst this; rw [tO_even 0 rfl]
  | succ m ih =>
    intro j hj
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · rw [tO_even j h]; omega
    · rw [tO_odd j h]; have := ih (j / 2) (by rw [pow_succ] at hj; omega); omega
theorem tO_zero : tO 0 = 0 := tO_even 0 rfl
theorem tO_one : tO 1 = 1 := by rw [tO_odd 1 rfl]; simp [tO_zero]
theorem tO_two : tO 2 = 0 := tO_even 2 rfl
theorem tO_small (t : ℕ) (ht : t ≤ 2) : tO t ≤ 1 := by
  interval_cases t <;> simp [tO_zero, tO_one, tO_two]
theorem wrBits_spec (x : List Bool) (B M : ℕ) (a : Abs) (b0 b1 b2 b3 : Bool) (hk : a.k < 128) (hj : a.j = 0)
    (hm1 : 1 ≤ a.m) (hM : mAt a.m 0 3 ≤ M) (hB : 512 * 5 ≤ B) :
    Hoare x (wrBits b0 b1 b2 b3) (Repr B a)
      (Repr B { a with T := set4 a.T a.k b0 b1 b2 b3, k := 0, m := mAt a.m 0 3 }) (24 * M + 144) := by
  have hs := mAt_spec a.m 0 (Nat.two_pow_pos _) hm1
  have hmono : ∀ t, t ≤ 3 → mAt a.m 0 t ≤ M := fun t ht => le_trans (mAt_mono _ _ t 3 ht) hM
  let s : ℕ → (ℕ → ℕ → Bool) → Abs := fun t T => { a with T := T, j := t, m := mAt a.m 0 t }
  have hp : ∀ t T, t ≤ 3 → Pos B (s t T) := fun t T ht => ⟨hk, by simpa [s] using (hs t).1, by simp [s]; omega⟩
  have hstep : ∀ t T b, t ≤ 3 → Hoare x (stB b) (Repr B (s t T)) (Repr B (s t (setT T a.k t b))) 1 := by
    intro t T b ht
    have := step_spec x B (s t T) (hp t T ht) nS nS (some b) none
    refine this.mono (fun _ h => h) (fun d hd => ?_) le_rfl
    convert hd using 2; simp [absStep, s]
  have hinc : ∀ t T, t < 3 → Hoare x incJC (Repr B (s t T)) (Repr B (s (t + 1) T)) (4 * M + 20) := by
    intro t T ht
    have := incJ_abs x B (s t T) (hp t T (by omega)) (hs t).2
    refine this.mono (fun _ h => h) (fun d hd => ?_) (by
      have h1 := tO_small t (by omega); have h2 := hmono 0 (by omega); simp only [mAt] at h2
      simp only [s]; omega)
    convert hd using 2 <;> simp [s, mAt]
  have hdec : ∀ t T, 1 ≤ t → t ≤ 3 → Hoare x decJC (Repr B (s t T)) (Repr B { s t T with j := t - 1 }) (4 * M + 22) := by
    intro t T h1 h3
    have := decJ_abs x B (s t T) (hp t T h3) (by simp [s]; omega)
    exact this.mono (fun _ h => h) (fun _ h => h) (by
      have h1 := tO_small (t - 1) (by omega); have h2 := hmono 0 (by omega); simp only [mAt] at h2
      simp only [s]; omega)
  have e0 : s 0 a.T = a := by
    simp only [s, mAt]; obtain ⟨⟩ := a; simp only at hj; subst hj; rfl
  have hp3 : ∀ T j, j ≤ 3 → Pos B { s 3 T with j := j } := fun T j hj3 =>
    ⟨hk, show j < 2 ^ mAt a.m 0 3 from by have := (hs 3).1; omega, show 512 * (j + 2) ≤ B by omega⟩
  set T1 := setT a.T a.k 0 b0
  set T2 := setT T1 a.k 1 b1
  set T3 := setT T2 a.k 2 b2
  set T4 := setT T3 a.k 3 b3
  have q1 := hstep 0 a.T b0 (by omega)
  have q2 := hinc 0 T1 (by omega)
  have q3 := hstep 1 T1 b1 (by omega)
  have q4 := hinc 1 T2 (by omega)
  have q5 := hstep 2 T2 b2 (by omega)
  have q6 := hinc 2 T3 (by omega)
  have q7 := hstep 3 T3 b3 (by omega)
  have q8 := hdec 3 T4 (by omega) (by omega)
  have q9 : Hoare x decJC (Repr B { s 3 T4 with j := 2 }) (Repr B { s 3 T4 with j := 1 }) (4 * M + 22) := by
    have := decJ_abs x B { s 3 T4 with j := 2 } (hp3 T4 2 (by omega)) (by simp)
    exact this.mono (fun _ h => h) (fun _ h => h) (by
      have h2 := hmono 0 (by omega); simp only [mAt] at h2
      change 4 * tO (2 - 1) + 22 ≤ 4 * M + 22
      rw [show 2 - 1 = 1 from rfl, tO_one]; omega)
  have q10 : Hoare x decJC (Repr B { s 3 T4 with j := 1 }) (Repr B { s 3 T4 with j := 0 }) (4 * M + 22) := by
    have := decJ_abs x B { s 3 T4 with j := 1 } (hp3 T4 1 (by omega)) (by simp)
    exact this.mono (fun _ h => h) (fun _ h => h) (by
      change 4 * tO (1 - 1) + 22 ≤ 4 * M + 22
      rw [show 1 - 1 = 0 from rfl, tO_zero]; omega)
  have q11 := setK_abs x B { s 3 T4 with j := 0 } (hp3 T4 0 (by omega)) 0
  have := Hoare.seq q1 (Hoare.seq q2 (Hoare.seq q3 (Hoare.seq q4 (Hoare.seq q5 (Hoare.seq q6 (Hoare.seq q7
    (Hoare.seq q8 (Hoare.seq q9 (Hoare.seq q10 q11)))))))))
  refine this.mono (fun d h => by rw [e0]; exact h) (fun d hd => ?_) (by omega)
  convert hd using 2 <;> simp [s, set4, T4, T3, T2, T1]
theorem getD_dropLast (l : List ℕ) (i : ℕ) (hi : i < l.length - 1) : l.dropLast.getD i 0 = l.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_dropLast]; simp [hi]
theorem getD_last (l : List ℕ) (h : l ≠ []) : l.getD (l.length - 1) 0 = l.getLastD 0 := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]; simp [List.getD_eq_getElem?_getD]
theorem trackBit_pop (W : ℕ) (s : St) (k i : ℕ) :
    trackBit W { s with stk := s.stk.dropLast } k i =
      if i = s.stk.length - 1 ∧ 3 ≤ k ∧ k < 8 then false else trackBit W s k i := by
  unfold trackBit
  simp only [List.length_dropLast]
  by_cases hi : i < s.stk.length - 1
  · rw [getD_dropLast _ _ hi]; split_ifs <;> simp_all <;> omega
  · split_ifs <;> simp_all <;> omega
theorem setCol_pop (T : ℕ → ℕ → Bool) (j k i : ℕ) :
    setCol T j popCol k i = if i = j ∧ 3 ≤ k ∧ k < 8 then false else T k i := by
  simp only [popCol, setCol, setT]
  by_cases hi : i = j
  · subst hi
    by_cases h3 : k = 3; · subst h3; simp
    by_cases h4 : k = 4; · subst h4; simp
    by_cases h5 : k = 5; · subst h5; simp
    by_cases h6 : k = 6; · subst h6; simp
    by_cases h7 : k = 7; · subst h7; simp
    simp [h3, h4, h5, h6, h7]; intro h; omega
  · simp [hi]
def popK (d : Wd) (bs : List Bool) : Code :=
  .seq (wrCol popCol) (.seq (setKC 1) (.seq walkB (.seq (setKC (16 + d.val))
    (wrBits (bs.getD 0 false) (bs.getD 1 false) (bs.getD 2 false) (bs.getD 3 false)))))
def popS (d : Wd) : Code := .seq (setKC 3) (.seq walkF (.seq decJC (readTree [4, 5, 6, 7] (popK d))))
theorem set4_pop (W : ℕ) (st : St) (d : Wd) (f : ℕ) (hW : 4 ≤ W) (hf : f < 16) (hne : st.stk ≠ [])
    (hl : st.stk.getLastD 0 = f) (h0 : st.w d = 0) (k i : ℕ) :
    set4 (setCol (trackBit W st) (st.stk.length - 1) popCol) (16 + d.val)
      (trackBit W st 4 (st.stk.length - 1)) (trackBit W st 5 (st.stk.length - 1))
      (trackBit W st 6 (st.stk.length - 1)) (trackBit W st 7 (st.stk.length - 1)) k i =
    trackBit W { st.set d f with stk := st.stk.dropLast } k i := by
  have hb : ∀ q, 4 ≤ q → q < 8 → trackBit W st q (st.stk.length - 1) = f.testBit (q - 4) := by
    intro q h1 h2
    have hlen : 0 < st.stk.length := List.length_pos_of_ne_nil hne
    unfold trackBit
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [getD_last _ hne, hl]; simp; omega
  rw [hb 4 (by omega) (by omega), hb 5 (by omega) (by omega), hb 6 (by omega) (by omega),
    hb 7 (by omega) (by omega)]
  rw [show ({ st.set d f with stk := st.stk.dropLast } : St) =
    { (st.set d f) with stk := (st.set d f).stk.dropLast } from rfl, trackBit_pop, trackBit_set]
  simp only [set4, setT, setCol_pop]
  have hst : (st.set d f).stk = st.stk := rfl
  rw [hst]
  by_cases hk : k = 16 + d.val
  · subst hk
    have e1 : ¬ (i = st.stk.length - 1 ∧ 3 ≤ 16 + d.val ∧ 16 + d.val < 8) := by omega
    rw [if_neg e1, if_pos rfl]
    have : trackBit W st (16 + d.val) i = false := by rw [trackBit_word, h0]; simp
    have hk8 : ¬ (16 + d.val < 8) := by omega
    by_cases hi0 : i = 0; · subst hi0; simp [hk8]; omega
    by_cases hi1 : i = 1; · subst hi1; simp [hk8]; omega
    by_cases hi2 : i = 2; · subst hi2; simp [hk8]; omega
    by_cases hi3 : i = 3; · subst hi3; simp [hk8]; omega
    simp [hi0, hi1, hi2, hi3, this, hk8]
    intro _
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hf (by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)))
  · simp [hk]
theorem getLastD_mem (l : List ℕ) (h : l ≠ []) : l.getLastD 0 ∈ l := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast h]; exact List.getLast_mem h
theorem popS_spec (x : List Bool) (W S : ℕ) (st : St) (d : Wd) (hW : 4 ≤ W) (hne : st.stk ≠ [])
    (hL : st.stk.length ≤ S) (hf : ∀ f ∈ st.stk, f < 16) (h0 : st.w d = 0) (m : ℕ) (hm1 : 1 ≤ m)
    (hmM : m ≤ mBound W S) :
    Hoare x (popS d) (Repr (pB W S) (absOf W st m))
      (fun d' => ∃ m', 1 ≤ m' ∧ m' ≤ mBound W S ∧
        Repr (pB W S) (absOf W { st.set d (st.stk.getLastD 0) with stk := st.stk.dropLast } m') d')
      (14 + (4 * P st.stk.length + st.stk.length * 21 + 1) + (4 * mBound W S + 22) +
        (81 + 14 + (4 * P st.stk.length + st.stk.length * 23 + 1) + 14 + (24 * mBound W S + 144) + 15 * 4)) := by
  set L := st.stk.length with hLdef
  have hL1 : 1 ≤ L := List.length_pos_of_ne_nil hne
  set M := mBound W S
  set B := pB W S
  have hPB := peak_ge W S
  set a₀ := absOf W st m
  have hp0 : Pos B a₀ := ⟨by simp [a₀, absOf], by simp [a₀, absOf], by simp [a₀, absOf]; omega⟩
  have h1 := setK_abs x B a₀ hp0 3
  set a₁ : Abs := { a₀ with k := 3 }
  have h2 := walkF_spec x B a₁ L (by simp [a₁]) (by simp [a₁, a₀, absOf]) (fun i _ => by
      simp [a₁, a₀, absOf, trackBit, L]) hm1 (by simp [a₁, a₀, absOf])
    (by omega)
  have ej : a₁.j = 0 := rfl
  have em : a₁.m = m := rfl
  rw [ej, em, Nat.sub_zero] at h2
  set m₂ := mAt m 0 L
  have hm₂ := mAt_spec m 0 Nat.one_le_two_pow hm1 L
  have hm₂M : m₂ ≤ M := mAt_le W S m 0 hmM hm1 Nat.one_le_two_pow L (by omega)
  set a₂ : Abs := { a₁ with j := L, m := m₂ }
  have hp2 : Pos B a₂ := ⟨by simp [a₂, a₁], by simpa [a₂] using hm₂.1, by simp [a₂]; omega⟩
  have h3 := decJ_abs x B a₂ hp2 (by simp [a₂]; omega)
  set a₃ : Abs := { a₂ with j := a₂.j - 1 }
  have hp3 : ∀ k', k' < 128 → Pos B { a₃ with k := k' } := fun k' hk' =>
    ⟨hk', show L - 1 < 2 ^ mAt m 0 L from by have := hm₂.1; omega, show 512 * (L - 1 + 2) ≤ B from by omega⟩
  have hT3 : ∀ k i, a₃.T k i = trackBit W st k i := fun _ _ => rfl
  have hj3 : a₃.j = L - 1 := rfl
  set Q := fun d' => ∃ m', 1 ≤ m' ∧ m' ≤ M ∧
    Repr B (absOf W { st.set d (st.stk.getLastD 0) with stk := st.stk.dropLast } m') d'
  have h4 : Hoare x (readTree [4, 5, 6, 7] (popK d)) (Repr B a₃) Q
      (81 + 14 + (4 * P L + L * 23 + 1) + 14 + (24 * M + 144) + 15 * 4) := by
    refine readTree_spec x B Q _ [4, 5, 6, 7] (popK d) a₃ (hp3 a₃.k (by simp [a₃, a₂, a₁]))
      (by simp) (fun k' hk' => ?_)
    simp only [List.map_cons, List.map_nil, hT3, hj3, List.getD_cons_zero, List.getD_cons_succ]
    have g1 := wrCol_spec x B popCol (by simp [popCol]) _ (hp3 k' hk')
    set a₄ : Abs := { ({ a₃ with k := k' } : Abs) with
      T := setCol ({ a₃ with k := k' } : Abs).T ({ a₃ with k := k' } : Abs).j popCol,
      k := lastK popCol ({ a₃ with k := k' } : Abs).k }
    have hp4 : Pos B a₄ := ⟨by simp [a₄, popCol, lastK], (hp3 k' hk').hj, (hp3 k' hk').hB⟩
    have g2 := setK_abs x B a₄ hp4 1
    set a₅ : Abs := { a₄ with k := 1 }
    have g3 := walkB_spec x B a₅ rfl (fun i => by
        simp only [a₅, a₄]; rw [setCol_pop]; simp [a₃, a₂, a₁, a₀, absOf, trackBit])
      hp4.hj (by simp [a₅, a₄, a₃, a₂]; omega)
    set a₆ : Abs := { a₅ with j := 0 }
    have hp6 : Pos B a₆ := ⟨by simp [a₆, a₅], by simp [a₆], by simp [a₆]; omega⟩
    have g4 := setK_abs x B a₆ hp6 (16 + d.val)
    set a₇ : Abs := { a₆ with k := 16 + d.val }
    have hm7 : a₇.m = m₂ := rfl
    have g5 := wrBits_spec x B M a₇ (trackBit W st 4 (L - 1)) (trackBit W st 5 (L - 1))
      (trackBit W st 6 (L - 1)) (trackBit W st 7 (L - 1)) (by simp [a₇]; omega) rfl (by rw [hm7]; exact hm₂.2)
      (by rw [hm7]; exact mAt_le W S m₂ 0 hm₂M hm₂.2 (Nat.one_le_two_pow) 3 (by omega)) (by omega)
    refine (Hoare.seq g1 (Hoare.seq g2 (Hoare.seq g3 (Hoare.seq g4 g5)))).mono (fun _ h => h)
      (fun dd hd => ⟨mAt m₂ 0 3, (mAt_spec m₂ 0 Nat.one_le_two_pow hm₂.2 3).2,
        mAt_le W S m₂ 0 hm₂M hm₂.2 Nat.one_le_two_pow 3 (by omega), ?_⟩) ?_
    · convert hd using 2
      · simp only [a₇, a₆, a₅, a₄, a₃, a₂, a₁, a₀, absOf]
        funext k i
        rw [← set4_pop W st d _ hW (hf _ (getLastD_mem _ hne)) hne rfl h0 k i]
      all_goals simp [a₇, a₆, a₅, a₄, a₃, a₂, a₁, a₀, absOf, St.set]
    · have e5 : a₅.j = L - 1 := rfl
      have := P_mono (show L - 1 ≤ L by omega)
      rw [e5]
      simp only [popCol, List.length_cons, List.length_nil]
      have : (L - 1) * 23 ≤ L * 23 := Nat.mul_le_mul_right _ (by omega)
      omega
  have hdj : tO (a₂.j - 1) ≤ M := by
    have := tO_le_of_lt m₂ (L - 1) (lt_of_le_of_lt (Nat.sub_le L 1) (by simpa using hm₂.1))
    simp only [a₂]; omega
  refine (Hoare.seq h1 (Hoare.seq h2 (Hoare.seq h3 h4))).mono (fun _ h => h) (fun _ h => h) ?_
  simp only [a₂, P, Finset.range_zero, Finset.sum_empty] at hdj ⊢; omega
def popC (d : Wd) : Code :=
  .seq (wOp kF [] d (φcol (fun _ _ _ _ => false) (fun _ _ _ c => c)) false id) (popS d)
theorem op_pop_ok (x : List Bool) (W S : ℕ) (st : St) (d : Wd) (hne : st.stk ≠ []) :
    OpOK x W S st ((Op.pop d).apply x W st) (popC d) := by
  intro dc hr
  have hW := hr.W_pos
  obtain ⟨d1, n1, e1, r1, c1⟩ := wordop_relc x W S st kF [] (φcol (fun _ _ _ _ => false) (fun _ _ _ c => c)) d false id 0 (by positivity) (by simp) (by simp)
    false (fun _ _ _ => rfl) (fun _ => false) rfl (fun i hi => rfl) (fun i hi _ => by simp [φcol])
    (fun h => by cases h) (fun _ _ => rfl) (fun _ _ => rfl) dc hr
  obtain ⟨m, hm1, hmM, hd1⟩ := rel_repr r1
  have hne' : (st.set d 0).stk ≠ [] := hne
  have hL : (st.set d 0).stk.length ≤ S := hr.ok_stk
  have hf : ∀ f ∈ (st.set d 0).stk, f < 16 := hr.ok_frames
  have h0 : (st.set d 0).w d = 0 := by simp [St.set]
  obtain ⟨d2, n2, e2, ⟨m', h1, h2, q⟩, c2⟩ :=
    popS_spec x W S (st.set d 0) d hW hne' hL hf h0 m hm1 hmM d1 hd1
  have heq : ({ (st.set d 0).set d ((st.set d 0).stk.getLastD 0) with stk := (st.set d 0).stk.dropLast } : St) =
      (Op.pop d).apply x W st := by
    simp [St.set, Op.apply]
  rw [heq] at q
  have hfl : st.stk.getLastD 0 < 16 := hr.ok_frames _ (getLastD_mem _ hne)
  have h16 : 16 ≤ 2 ^ W := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  refine ⟨d2, n1 + n2, Exec.seq e1 e2, repr_rel hW (fun i => ?_) hr.ok_ia hr.ok_da ?_ ?_ h1 h2 q, ?_⟩
  · simp only [Op.apply, St.set]
    by_cases hi : i = d
    · subst hi; simp only [Function.update_self]; omega
    · rw [Function.update_of_ne hi]; exact hr.ok_w i
  · simp only [Op.apply, List.length_dropLast]; have := hr.ok_stk; omega
  · intro f hfm; simp only [Op.apply] at hfm; exact hr.ok_frames f (List.mem_of_mem_dropLast hfm)
  · have hS := hr.ok_stk
    simp only [swCost, List.length_nil] at c1
    unfold opCost
    set M := mBound W S
    have e3 : (st.set d 0).stk.length = st.stk.length := rfl
    rw [e3] at c2
    have hP := P_le st.stk.length
    have hM : M ≤ W + S + 3 := by
      simp only [M, mBound]
      have := Nat.log_lt_self 2 (show W + S + 2 ≠ 0 by omega)
      omega
    have h4 : 4 * P st.stk.length ≤ 4 * S := by omega
    omega
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
def mT (s : Bool) (a : Abs) : IndexTape := if s then a.it else a.dt
def cT (s : Bool) (a : Abs) : IndexTape := if s then a.dt else a.it
def setMC (s : Bool) (a : Abs) (m c : IndexTape) : Abs :=
  if s then { a with it := m, dt := c } else { a with it := c, dt := m }
@[simp] theorem mT_setMC (s : Bool) (a : Abs) (m c : IndexTape) : mT s (setMC s a m c) = m := by
  cases s <;> rfl
@[simp] theorem cT_setMC (s : Bool) (a : Abs) (m c : IndexTape) : cT s (setMC s a m c) = c := by
  cases s <;> rfl
@[simp] theorem setMC_setMC (s : Bool) (a : Abs) (m c m' c' : IndexTape) :
    setMC s (setMC s a m c) m' c' = setMC s a m' c' := by cases s <;> rfl
@[simp] theorem setMC_k (s : Bool) (a : Abs) (m c : IndexTape) : (setMC s a m c).k = a.k := by
  cases s <;> rfl
@[simp] theorem setMC_j (s : Bool) (a : Abs) (m c : IndexTape) : (setMC s a m c).j = a.j := by
  cases s <;> rfl
@[simp] theorem setMC_m (s : Bool) (a : Abs) (m c : IndexTape) : (setMC s a m c).m = a.m := by
  cases s <;> rfl
@[simp] theorem setMC_T (s : Bool) (a : Abs) (m c : IndexTape) : (setMC s a m c).T = a.T := by
  cases s <;> rfl
@[simp] theorem setMC_dirty (s : Bool) (a : Abs) (m c : IndexTape) : (setMC s a m c).dirty = a.dirty := by
  cases s <;> rfl
theorem setMC_pos {B : ℕ} {a : Abs} (s : Bool) (m c : IndexTape) (h : Pos B a) : Pos B (setMC s a m c) :=
  ⟨by simpa using h.hk, by simpa using h.hj, by simpa using h.hB⟩
def mBit (s : Bool) (v : View) : Bool := if s then v.inputIndexBit else v.dirtyIndexBit
def cBit (s : Bool) (v : View) : Bool := if s then v.dirtyIndexBit else v.inputIndexBit
theorem view_mBit (x : List Bool) {B : ℕ} {a : Abs} {d : DC} (hd : Repr B a d) (s : Bool) :
    mBit s (d.view x) = (mT s a).read := by
  cases s
  · simp [mBit, mT, view_dirtyIndexBit x hd]
  · simp [mBit, mT, view_inputIndexBit x hd]
theorem view_cBit (x : List Bool) {B : ℕ} {a : Abs} {d : DC} (hd : Repr B a d) (s : Bool) :
    cBit s (d.view x) = (cT s a).read := by
  cases s
  · simp [cBit, cT, view_inputIndexBit x hd]
  · simp [cBit, cT, view_dirtyIndexBit x hd]
def ixF (s : Bool) (om : Option Bool) (mv : Move) : View → Action := fun v =>
  if s then mkAct v (om, mv) nS (none, mv) none none else mkAct v (none, mv) nS (om, mv) none none
theorem ix_repr (x : List Bool) (B : ℕ) (a : Abs) (hp : Pos B a) (s : Bool) (om : Option Bool)
    (mv : Move) (d : DC) (hd : Repr B a d) :
    Repr B (setMC s a (tupd (mT s a) om mv) (tupd (cT s a) none mv)) (d.act (ixF s om mv (d.view x))) := by
  cases s
  · obtain ⟨d', t', e, q', _⟩ := step_spec x B a hp (none, mv) (om, mv) none none d hd
    cases e
    simpa [ixF, setMC, mT, cT, absStep] using q'
  · obtain ⟨d', t', e, q', _⟩ := step_spec x B a hp (om, mv) (none, mv) none none d hd
    cases e
    simpa [ixF, setMC, mT, cT, absStep] using q'
def kpC : Code := stepC nS nS none none
theorem kp_spec (x : List Bool) (B : ℕ) (a : Abs) (hp : Pos B a) :
    Hoare x kpC (Repr B a) (Repr B a) 1 := by
  have := step_spec x B a hp nS nS none none
  rwa [absStep_keep] at this
theorem tape_mk (t : IndexTape) : t = ⟨t.cells, t.head⟩ := rfl
def carryX (s : Bool) : Code :=
  .loop (fun v => mBit s v)
    (fun v => if mBit s v then ixF s (some false) .right v else ixF s (some true) .stay v) kpC
theorem carryX_spec (x : List Bool) (B : ℕ) (s : Bool) (C : List Bool) :
    ∀ (l pre : List Bool) (a : Abs), Pos B a → lead l < l.length →
    mT s a = ⟨pre ++ l, pre.length⟩ → cT s a = ⟨C, pre.length⟩ → pre.length + lead l < C.length →
    Hoare x (carryX s) (Repr B a)
      (Repr B (setMC s a ⟨pre ++ incL l, pre.length + lead l⟩ ⟨C, pre.length + lead l⟩))
      (2 * lead l + 1) := by
  intro l
  induction l with
  | nil => intro _ _ _ h; simp [lead] at h
  | cons b r ih =>
    intro pre a hp hl hm hc hC
    cases b with
    | false =>
      refine Hoare.loop_exit fun d hd => ?_
      have hv : mBit s (d.view x) = false := by
        rw [view_mBit x hd, hm]; simp [IndexTape.read, getD_mid]
      refine ⟨hv, ?_⟩
      simp only [hv]
      have := ix_repr x B a hp s (some true) .stay d hd
      rw [hm, hc, tupd_stay, tupd_stay, set_mid, set_getD_self' _ _ _ rfl] at this
      simpa [incL, lead] using this
    | true =>
      have hr : r ≠ [] := by rintro rfl; simp [lead] at hl
      have hl' : lead r < r.length := by simp [lead] at hl; omega
      have hv : ∀ d, Repr B a d → mBit s (d.view x) = true := fun d hd => by
        rw [view_mBit x hd, hm]; simp [IndexTape.read, getD_mid]
      have hlen : pre.length + 1 < (pre ++ true :: r).length := by
        have : r.length ≠ 0 := by simpa using hr
        simp; omega
      set a' := setMC s a ⟨(pre ++ [false]) ++ r, (pre ++ [false]).length⟩ ⟨C, (pre ++ [false]).length⟩
      have hp' : Pos B a' := setMC_pos s _ _ hp
      have step : Hoare x kpC (fun d' => ∃ d, Repr B a d ∧
          d' = d.act ((fun v => if mBit s v then ixF s (some false) .right v else ixF s (some true) .stay v)
            (d.view x))) (Repr B a') 1 := by
        refine (kp_spec x B a' hp').mono (fun d' ⟨d, hd, hd'⟩ => ?_) (fun _ h => h) le_rfl
        subst hd'
        simp only [hv d hd, if_true]
        have := ix_repr x B a hp s (some false) .right d hd
        rw [hm, hc, tupd_right _ _ _ hlen, tupd_right _ _ _ (by simp [lead] at hC; omega),
          set_getD_self' _ _ _ rfl] at this
        convert this using 3 <;> simp
      have rest := ih (pre ++ [false]) a' hp' hl' (by simp [a']) (by simp [a'])
        (by simp [lead] at hC ⊢; omega)
      have := Hoare.loop_step (fun d hd => hv d hd) step rest
      refine this.mono (fun _ h => h) (fun d hd => ?_) (by simp [lead]; omega)
      simp only [a', setMC_setMC] at hd
      convert hd using 3 <;> simp [incL, lead] <;> omega
def returnX (s : Bool) : Code :=
  .loop (fun v => !cBit s v)
    (fun v => if cBit s v then ixF s none .stay v else ixF s none .left v) kpC
theorem returnX_spec (x : List Bool) (B : ℕ) (s : Bool) (Mc C : List Bool)
    (h0 : C.getD 0 false = true) :
    ∀ (p : ℕ) (a : Abs), Pos B a → (∀ i, 0 < i → i ≤ p → C.getD i false = false) →
    mT s a = ⟨Mc, p⟩ → cT s a = ⟨C, p⟩ →
    Hoare x (returnX s) (Repr B a) (Repr B (setMC s a ⟨Mc, 0⟩ ⟨C, 0⟩)) (2 * p + 1) := by
  intro p
  induction p with
  | zero =>
    intro a hp _ hm hc
    refine Hoare.loop_exit fun d hd => ?_
    have hv : cBit s (d.view x) = true := by rw [view_cBit x hd, hc]; simpa [IndexTape.read] using h0
    refine ⟨by simp [hv], ?_⟩
    simp only [hv, if_true]
    have := ix_repr x B a hp s none .stay d hd
    rwa [hm, hc, tupd_stay, tupd_stay, set_getD_self' _ _ _ rfl, set_getD_self' _ _ _ rfl] at this
  | succ p ih =>
    intro a hp hz hm hc
    have hv : ∀ d, Repr B a d → cBit s (d.view x) = false := fun d hd => by
      rw [view_cBit x hd, hc]; simpa [IndexTape.read] using hz (p + 1) (by omega) le_rfl
    set a' := setMC s a ⟨Mc, p⟩ ⟨C, p⟩
    have hp' : Pos B a' := setMC_pos s _ _ hp
    have step : Hoare x kpC (fun d' => ∃ d, Repr B a d ∧
        d' = d.act ((fun v => if cBit s v then ixF s none .stay v else ixF s none .left v) (d.view x)))
        (Repr B a') 1 := by
      refine (kp_spec x B a' hp').mono (fun d' ⟨d, hd, hd'⟩ => ?_) (fun _ h => h) le_rfl
      subst hd'
      simp only [hv d hd]
      have := ix_repr x B a hp s none .left d hd
      rwa [hm, hc, tupd_left, tupd_left, set_getD_self' _ _ _ rfl, set_getD_self' _ _ _ rfl,
        show p + 1 - 1 = p by omega] at this
    have rest := ih a' hp' (fun i h1 h2 => hz i h1 (by omega)) (by simp [a']) (by simp [a'])
    have := Hoare.loop_step (fun d hd => by simp [hv d hd]) step rest
    refine this.mono (fun _ h => h) (fun d hd => ?_) (by omega)
    simpa [a'] using hd
def decWalkX (s : Bool) : Code :=
  .loop (fun v => !mBit s v)
    (fun v => if mBit s v then ixF s (some false) .stay v else ixF s (some true) .right v) kpC
theorem decWalkX_spec (x : List Bool) (B : ℕ) (s : Bool) (C r : List Bool) :
    ∀ (q : ℕ) (pre : List Bool) (a : Abs), Pos B a →
    mT s a = ⟨pre ++ List.replicate q false ++ true :: r, pre.length⟩ → cT s a = ⟨C, pre.length⟩ →
    pre.length + q < C.length →
    Hoare x (decWalkX s) (Repr B a)
      (Repr B (setMC s a ⟨pre ++ List.replicate q true ++ false :: r, pre.length + q⟩
        ⟨C, pre.length + q⟩)) (2 * q + 1) := by
  intro q
  induction q with
  | zero =>
    intro pre a hp hm hc _
    simp only [List.replicate_zero, List.append_nil, Nat.add_zero] at hm ⊢
    refine Hoare.loop_exit fun d hd => ?_
    have hv : mBit s (d.view x) = true := by rw [view_mBit x hd, hm]; simp [IndexTape.read, getD_mid]
    refine ⟨by simp [hv], ?_⟩
    simp only [hv, if_true]
    have := ix_repr x B a hp s (some false) .stay d hd
    rwa [hm, hc, tupd_stay, tupd_stay, set_mid, set_getD_self' _ _ _ rfl] at this
  | succ q ih =>
    intro pre a hp hm hc hC
    have eq1 : pre ++ List.replicate (q + 1) false ++ true :: r =
        (pre ++ [false]) ++ List.replicate q false ++ true :: r := by simp [List.replicate_succ]
    have eq2 : pre ++ List.replicate (q + 1) true ++ false :: r =
        (pre ++ [true]) ++ List.replicate q true ++ false :: r := by simp [List.replicate_succ]
    rw [eq1] at hm; rw [eq2]
    have hv : ∀ d, Repr B a d → mBit s (d.view x) = false := fun d hd => by
      rw [view_mBit x hd, hm]; simp [IndexTape.read, List.getD_append_right]
    have hlen : pre.length + 1 < ((pre ++ [false]) ++ List.replicate q false ++ true :: r).length := by
      simp
    set a' := setMC s a ⟨(pre ++ [true]) ++ List.replicate q false ++ true :: r, (pre ++ [true]).length⟩
      ⟨C, (pre ++ [true]).length⟩
    have hp' : Pos B a' := setMC_pos s _ _ hp
    have step : Hoare x kpC (fun d' => ∃ d, Repr B a d ∧
        d' = d.act ((fun v => if mBit s v then ixF s (some false) .stay v else ixF s (some true) .right v)
          (d.view x))) (Repr B a') 1 := by
      refine (kp_spec x B a' hp').mono (fun d' ⟨d, hd, hd'⟩ => ?_) (fun _ h => h) le_rfl
      subst hd'
      simp only [hv d hd, Bool.false_eq_true, if_false]
      have := ix_repr x B a hp s (some true) .right d hd
      rw [hm, hc, tupd_right _ _ _ hlen, tupd_right _ _ _ (by omega), set_getD_self' _ _ _ rfl] at this
      convert this using 3
      · simp [List.set_append]
      · simp
      · simp
    have rest := ih (pre ++ [true]) a' hp' (by simp [a']) (by simp [a']) (by simp; omega)
    have := Hoare.loop_step (fun d hd => by simp [hv d hd]) step rest
    refine this.mono (fun _ h => h) (fun d hd => ?_) (by omega)
    simp only [a', setMC_setMC] at hd
    convert hd using 3 <;> simp <;> omega
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
def pc (j : ℕ) : ℕ := if j = 0 then 0 else j % 2 + pc (j / 2)
decreasing_by omega
theorem pc_double (n : ℕ) : pc (2 * n) = pc n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pc]
  · rw [pc]; simp only [show 2 * n ≠ 0 by omega, if_false]
    rw [show 2 * n / 2 = n by omega]; omega
theorem pc_double1 (n : ℕ) : pc (2 * n + 1) = pc n + 1 := by
  rw [pc]; simp only [show 2 * n + 1 ≠ 0 by omega, if_false]
  rw [show (2 * n + 1) / 2 = n by omega]; omega
theorem P_add_pc (j : ℕ) : P j + pc j = j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.even_or_odd' j with ⟨n, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [P, pc]
      · rw [P_double, pc_double]; have := ih n (by omega); omega
    · rw [P_succ, P_double, tO_even (2 * n) (by omega), pc_double1]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [P, pc]
      · have := ih n (by omega); omega
theorem pc_le (K : ℕ) : ∀ j, j < 2 ^ K → pc j ≤ K := by
  induction K with
  | zero => intro j hj; have : j = 0 := by simpa using hj
            subst this; simp [pc]
  | succ K ih =>
    intro j hj
    rcases Nat.even_or_odd' j with ⟨n, rfl | rfl⟩
    · rw [pc_double]; have := ih n (by rw [pow_succ] at hj; omega); omega
    · rw [pc_double1]; have := ih n (by rw [pow_succ] at hj; omega); omega
theorem P_diff (a n K : ℕ) (ha : a < 2 ^ K) : P (a + n) ≤ P a + n + K := by
  have h1 := P_add_pc (a + n)
  have h2 := P_add_pc a
  have h3 := pc_le K a ha
  omega
def incX (s : Bool) : Code := .seq (carryX s) (returnX s)
def decX (s : Bool) : Code := .seq (decWalkX s) (returnX s)
theorem lead_lt_of_len (l : List Bool) (h : (incL l).length = l.length) : lead l < l.length := by
  induction l with
  | nil => simp [incL] at h
  | cons b r ih =>
    cases b with
    | false => simp [lead]
    | true => simp [incL] at h; have := ih h; simp [lead]; omega
theorem sent0 (K : ℕ) (hK : 2 ≤ K) : (natBits K 1).getD 0 false = true := by
  rw [natBits_getD]; simp; omega
theorem sentI (K i : ℕ) (hi : 0 < i) : (natBits K 1).getD i false = false := by
  rw [natBits_getD]
  have : (1 : ℕ).testBit i = false := by
    rw [Nat.testBit_eq_false_of_lt]; exact Nat.one_lt_two_pow (by omega)
  simp [this]
theorem incX_spec (x : List Bool) (B : ℕ) (s : Bool) (K v : ℕ) (a : Abs) (hp : Pos B a)
    (hK : 2 ≤ K) (hv : v + 1 < 2 ^ K) (hm : mT s a = ⟨natBits K v, 0⟩) (hc : cT s a = ⟨natBits K 1, 0⟩) :
    Hoare x (incX s) (Repr B a) (Repr B (setMC s a ⟨natBits K (v + 1), 0⟩ ⟨natBits K 1, 0⟩))
      (4 * tO v + 2) := by
  have hinc := incL_natBits' K v (by omega)
  have hiK : incM K v = K := by unfold incM; rw [if_pos hv]
  rw [hiK] at hinc
  have hlt : lead (natBits K v) < K := by
    have := lead_lt_of_len (natBits K v) (by rw [hinc.1]; simp)
    simpa using this
  have h1 := carryX_spec x B s (natBits K 1) (natBits K v) [] a hp (by simpa using hlt)
    (by simpa using hm) (by simpa using hc) (by simpa using hlt)
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at h1
  rw [hinc.1] at h1
  have hp1 : Pos B (setMC s a ⟨natBits K (v + 1), lead (natBits K v)⟩ ⟨natBits K 1, lead (natBits K v)⟩) :=
    setMC_pos s _ _ hp
  have h2 := returnX_spec x B s (natBits K (v + 1)) (natBits K 1) (sent0 K hK) (lead (natBits K v)) _ hp1
    (fun i h _ => sentI K i h) (by simp) (by simp)
  have hle := lead_natBits_le K v
  refine (Hoare.seq h1 h2).mono (fun _ h => h) (fun d hd => by simpa using hd) (by omega)
theorem decX_spec (x : List Bool) (B : ℕ) (s : Bool) (K v : ℕ) (a : Abs) (hp : Pos B a)
    (hK : 2 ≤ K) (hv1 : 1 ≤ v) (hv : v < 2 ^ K) (hm : mT s a = ⟨natBits K v, 0⟩)
    (hc : cT s a = ⟨natBits K 1, 0⟩) :
    Hoare x (decX s) (Repr B a) (Repr B (setMC s a ⟨natBits K (v - 1), 0⟩ ⟨natBits K 1, 0⟩))
      (4 * tO (v - 1) + 2) := by
  have hvm : v % 2 ^ K = v := Nat.mod_eq_of_lt hv
  obtain ⟨q, r, hl⟩ := exists_first_true (natBits K v) (by rw [addrL_natBits, hvm]; omega)
  have hlen : q + 1 + r.length = K := by
    have := congrArg List.length hl; simp at this; omega
  have hdec : List.replicate q true ++ false :: r = natBits K (v - 1) := by
    rw [← decL_rep, ← hl, decL_natBits K v hv (by omega)]
  have hq : q ≤ tO (v - 1) := by
    have := lead_natBits_le K (v - 1); rw [← hdec, lead_rep] at this; exact this
  have h1 := decWalkX_spec x B s (natBits K 1) r q [] a hp (by simpa [hl] using hm)
    (by simpa using hc) (by simp; omega)
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at h1
  rw [hdec] at h1
  have hp1 : Pos B (setMC s a ⟨natBits K (v - 1), q⟩ ⟨natBits K 1, q⟩) := setMC_pos s _ _ hp
  have h2 := returnX_spec x B s (natBits K (v - 1)) (natBits K 1) (sent0 K hK) q _ hp1
    (fun i h _ => sentI K i h) (by simp) (by simp)
  refine (Hoare.seq h1 h2).mono (fun _ h => h) (fun d hd => by simpa using hd) (by omega)
def blkBody (s : Bool) (kw : ℕ) (wc : Code) : Code :=
  .seq (setKC kw) (.seq wc (.seq (incX s) (.seq incJC (setKC 0))))
def blkLoop (s : Bool) (kw : ℕ) (wc : Code) : Code :=
  .loop (fun v => v.cleanBit) keepF (blkBody s kw wc)
theorem blkLoop_spec (x : List Bool) (B W v0 kw : ℕ) (s : Bool) (wc : Code) (A U : ℕ → Abs)
    (hW : 1 ≤ W) (hkw : kw < 128) (hB : 512 * (W + 2) ≤ B) (hv0 : v0 < 2 ^ W)
    (hk : ∀ t, (A t).k = 0) (hj : ∀ t, (A t).j = t) (hjm : ∀ t, t ≤ W → t < 2 ^ (A t).m)
    (hm1 : ∀ t, 1 ≤ (A t).m) (hrul : ∀ t i, (A t).T 0 i = decide (i < W))
    (hM : ∀ t, mT s (A t) = ⟨natBits (W + 1) (v0 + t), 0⟩)
    (hC : ∀ t, cT s (A t) = ⟨natBits (W + 1) 1, 0⟩)
    (hwc : ∀ t, t < W → Hoare x wc (Repr B { A t with k := kw }) (Repr B (U t)) 2)
    (hUk : ∀ t, (U t).k = kw) (hUj : ∀ t, (U t).j = t) (hUm : ∀ t, (U t).m = (A t).m)
    (hUM : ∀ t, mT s (U t) = mT s (A t)) (hUC : ∀ t, cT s (U t) = cT s (A t))
    (hnext : ∀ t, t < W → A (t + 1) =
      { setMC s (U t) ⟨natBits (W + 1) (v0 + t + 1), 0⟩ ⟨natBits (W + 1) 1, 0⟩ with
        j := t + 1, m := incM (A t).m t, k := 0 }) :
    Hoare x (blkLoop s kw wc) (Repr B (A 0)) (Repr B (A W)) (70 * W + 5) := by
  have hpos : ∀ t, t ≤ W → Pos B (A t) := fun t ht =>
    ⟨by rw [hk]; omega, by rw [hj]; exact hjm t ht, by rw [hj]; omega⟩
  have hv0W : v0 + W < 2 ^ (W + 1) := by
    have : W < 2 ^ W := Nat.lt_two_pow_self
    rw [pow_succ]; omega
  have := Hoare.loopB (x := x) (t := fun v => v.cleanBit) (f := keepF) (p := blkBody s kw wc)
    (fun i d => i ≤ W ∧ Repr B (A (W - i)) d) (Repr B (A W))
    (fun i => 52 + 4 * tO (v0 + (W - (i + 1))) + 4 * tO (W - (i + 1)))
    (fun i => 4 * (P (v0 + W) - P (v0 + W - i)) + 4 * (P W - P (W - i)) + i * 53 + 1) W
    (fun d ⟨_, hd⟩ => by
      simp only [Nat.sub_zero] at hd
      refine ⟨?_, keep_repr x B _ (hpos W le_rfl) d hd⟩
      rw [view_cleanBit x hd (hpos W le_rfl), hk, hrul, hj]; simp)
    (fun i hi => by
      intro d' ⟨d, ⟨_, hd⟩, hd'⟩
      subst hd'
      have hd1 := keep_repr x B _ (hpos _ (by omega)) d hd
      set t := W - (i + 1) with ht
      have htW : t < W := by omega
      have e1 := setK_abs x B (A t) (hpos t (by omega)) kw
      have e2 := hwc t htW
      have hpU : Pos B (U t) := ⟨by rw [hUk]; exact hkw, by rw [hUj, hUm]; exact hjm t (by omega),
        by rw [hUj]; omega⟩
      have e3 := incX_spec x B s (W + 1) (v0 + t) (U t) hpU (by omega) (by omega)
        (by rw [hUM, hM]) (by rw [hUC, hC])
      set Y := setMC s (U t) ⟨natBits (W + 1) (v0 + t + 1), 0⟩ ⟨natBits (W + 1) 1, 0⟩
      have hpY : Pos B Y := setMC_pos s _ _ hpU
      have e4 := incJ_abs x B Y hpY (by simp [Y, hUm, hm1])
      have hpY' : Pos B { Y with j := Y.j + 1, m := incM Y.m Y.j } :=
        ⟨by simp [Y, hUk, hkw], by
          simp only [Y, setMC_j, setMC_m, hUj, hUm]
          exact (incL_natBits' _ _ (hjm t (by omega))).2, by simp [Y, hUj]; omega⟩
      have e5 := setK_abs x B _ hpY' 0
      have := Hoare.seq e1 (Hoare.seq e2 (Hoare.seq e3 (Hoare.seq e4 e5)))
      obtain ⟨d₂, n, ex, q, l⟩ := this _ hd1
      refine ⟨d₂, n, ex, ⟨by omega, ?_⟩, ?_⟩
      · rw [show W - i = t + 1 by omega, hnext t htW]
        convert q using 2 <;> simp [Y, hUj, hUm]
      · simp only [Y, setMC_j, hUj] at l
        rw [show v0 + (W - (i + 1)) = v0 + t from rfl]
        omega)
    (fun i d hi ⟨_, hd⟩ => by
      rw [view_cleanBit x hd (hpos _ (by omega)), hk, hrul, hj]; simp; omega)
    (by simp)
    (fun i hi => by
      have h1 := P_succ (v0 + W - (i + 1))
      rw [show v0 + W - (i + 1) + 1 = v0 + W - i by omega] at h1
      have h2 := P_succ (W - (i + 1))
      rw [show W - (i + 1) + 1 = W - i by omega] at h2
      have h3 := P_mono (show v0 + W - i ≤ v0 + W by omega)
      have h4 := P_mono (show W - i ≤ W by omega)
      rw [show v0 + (W - (i + 1)) = v0 + W - (i + 1) by omega]
      have e5 : (i + 1) * 53 = i * 53 + 53 := by ring
      rw [e5]
      omega) W le_rfl
  refine this.mono (fun d hd => ⟨le_rfl, by simpa using hd⟩) (fun _ h => h) ?_
  have h1 := P_diff v0 W W hv0
  have h2 := P_le W
  rw [show v0 + W - W = v0 by omega, Nat.sub_self]
  simp only [P, Finset.range_zero, Finset.sum_empty] at h1 h2 ⊢
  omega
def rstLoop (s : Bool) : Code := .loop (fun v => !v.cleanBit) keepF (.seq decJC (decX s))
theorem rstLoop_spec (x : List Bool) (B W v0 : ℕ) (s : Bool) (b : Abs) (hW : 1 ≤ W)
    (hB : 512 * (W + 2) ≤ B) (hv0 : v0 < 2 ^ W) (hk : b.k = 1) (horig : ∀ i, b.T 1 i = decide (i = 0))
    (hjm : W < 2 ^ b.m) :
    Hoare x (rstLoop s)
      (Repr B (setMC s { b with j := W } ⟨natBits (W + 1) (v0 + W), 0⟩ ⟨natBits (W + 1) 1, 0⟩))
      (Repr B (setMC s { b with j := 0 } ⟨natBits (W + 1) v0, 0⟩ ⟨natBits (W + 1) 1, 0⟩))
      (40 * W + 5) := by
  let R : ℕ → Abs := fun j =>
    setMC s { b with j := j } ⟨natBits (W + 1) (v0 + j), 0⟩ ⟨natBits (W + 1) 1, 0⟩
  have hpos : ∀ j, j ≤ W → Pos B (R j) := fun j hj =>
    ⟨by simp [R, hk], by simp [R]; omega, by simp [R]; omega⟩
  have hv0W : v0 + W < 2 ^ (W + 1) := by
    have : W < 2 ^ W := Nat.lt_two_pow_self
    rw [pow_succ]; omega
  have := Hoare.loopB (x := x) (t := fun v => !v.cleanBit) (f := keepF) (p := .seq decJC (decX s))
    (fun i d => i ≤ W ∧ Repr B (R i) d) (Repr B (R 0))
    (fun i => 4 * tO i + 22 + (4 * tO (v0 + i) + 2))
    (fun i => 4 * P i + 4 * (P (v0 + i) - P v0) + i * 25 + 1) W
    (fun d ⟨_, hd⟩ => by
      refine ⟨?_, keep_repr x B _ (hpos 0 (by omega)) d hd⟩
      rw [view_cleanBit x hd (hpos 0 (by omega))]; simp [R, hk, horig])
    (fun i hi => by
      intro d' ⟨d, ⟨_, hd⟩, hd'⟩
      subst hd'
      have hd1 := keep_repr x B _ (hpos _ (by omega)) d hd
      have e1 := decJ_abs x B (R (i + 1)) (hpos _ (by omega)) (by simp [R])
      have hpZ : Pos B { R (i + 1) with j := (R (i + 1)).j - 1 } :=
        ⟨by simp [R, hk], by simp [R]; omega, by simp [R]; omega⟩
      have e2 := decX_spec x B s (W + 1) (v0 + (i + 1)) { R (i + 1) with j := (R (i + 1)).j - 1 } hpZ
        (by omega) (by omega) (by omega) (by cases s <;> simp [R, setMC, mT]) (by cases s <;> simp [R, setMC, cT])
      obtain ⟨d₂, n, ex, q, l⟩ := (Hoare.seq e1 e2) _ hd1
      refine ⟨d₂, n, ex, ⟨by omega, ?_⟩, ?_⟩
      · have e : setMC s { R (i + 1) with j := (R (i + 1)).j - 1 }
            ⟨natBits (W + 1) (v0 + (i + 1) - 1), 0⟩ ⟨natBits (W + 1) 1, 0⟩ = R i := by
          rw [show v0 + (i + 1) - 1 = v0 + i by omega]
          cases s <;> simp [R, setMC]
        rw [← e]; exact q
      · simp [R] at l; omega)
    (fun i d hi ⟨_, hd⟩ => by
      rw [view_cleanBit x hd (hpos _ (by omega))]; simp [R, hk, horig])
    (by simp)
    (fun i hi => by
      have h1 := P_succ i
      have h2 := P_succ (v0 + i)
      have h3 := P_mono (show v0 ≤ v0 + i by omega)
      rw [show v0 + (i + 1) = v0 + i + 1 by omega]
      have e5 : (i + 1) * 25 = i * 25 + 25 := by ring
      rw [e5]
      omega) W le_rfl
  refine this.mono (fun d hd => ⟨le_rfl, hd⟩) (fun d hd => by simpa [R] using hd) ?_
  have h1 := P_diff v0 W W hv0
  have h2 := P_le W
  omega
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
theorem blist_ext {l₁ l₂ : List Bool} (hl : l₁.length = l₂.length)
    (h : ∀ i, l₁.getD i false = l₂.getD i false) : l₁ = l₂ := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some] at this
  exact this
theorem sweep_abs (x : List Bool) (W M B : ℕ) (rs : List ℕ) (wo : Option ℕ) (φ : ColFn)
    (hrs : ∀ k ∈ rs, k < 128 ∧ k ≠ 2) (hwo : ∀ k, wo = some k → 3 ≤ k ∧ k < 128)
    (hM : ∀ j, j < W → ∀ m, m ≤ M → j < 2 ^ m → incM m j ≤ M) (hB : 512 * (W + 2) ≤ B)
    (a₀ : Abs) (hk : a₀.k = 0) (hj : a₀.j = 0) (hm1 : 1 ≤ a₀.m) (hmM : a₀.m ≤ M)
    (hruler : ∀ i, a₀.T 0 i = decide (i < W)) (horig : ∀ i, a₀.T 1 i = decide (i = 0))
    (hT2 : ∀ i, a₀.T 2 i = false) (hih : a₀.it.head = 0) (hdh : a₀.dt.head = 0)
    (hil : W < a₀.it.cells.length) (hdl : W < a₀.dt.cells.length) :
    Hoare x (sweepOp kF rs wo φ [] none trB none id) (Repr B a₀)
      (fun d => ∃ F, SwRes W rs wo φ none id a₀ false F ∧ 1 ≤ F.m ∧ F.m ≤ M ∧ Repr B F d)
      (W * (189 + 15 * (rs.length + 1)) + 100) := by
  have hsp := sweepOp_spec x B W M kF rs wo φ [] none trB none id
    (fun k hk => (hrs k hk).1) (fun k hk => (hwo k hk).2)
    (fun h => by have := hwo 0 h; omega) (fun h => by have := hwo 1 h; omega)
    (by simp) (by simp) (by simp) (by simp) hM hB a₀ hk hj hm1 hmM hruler horig false
    (fun _ _ => rfl)
  have hC := swF_closed W rs wo φ none id (fun h => (hrs 2 h).2 rfl)
    (fun h => by have := hwo 2 h; omega) (by simp) a₀ false hj hih hdh hil hdl hT2
  have hFG : FG W M (swA1 a₀ false) := by
    refine ⟨rfl, hm1, hmM, by simp [swA1, hj], by simp [swA1, hj], fun i => ?_⟩
    simp [swA1, setT, hruler]
  obtain ⟨h1, _⟩ := fwd_iter W M rs wo φ (fun h => by have := hwo 0 h; omega) hM (swA1 a₀ false) hFG W
    (by simp [swA1, hj])
  refine hsp.mono (fun _ h => h) (fun d hd => ⟨_, hC, by rw [hC.m]; exact h1.m1,
    by rw [hC.m]; exact h1.mM, hd⟩) (by simp)
def φA (s : Bool) : ColFn := fun bs ib db c =>
  if s then (db, ib, bs.headD false, c) else (ib, bs.headD false, db, c)
def φD (s : Bool) : ColFn := fun bs ib db c =>
  if s then (false, ib, bs.headD false, c) else (false, bs.headD false, db, c)
def saveC (s : Bool) : Code := sweepOp kF [1] (some 9) (φA s) [] none trB none id
def restC (s : Bool) : Code := sweepOp kF [9] (some 9) (φD s) [] none trB none id
theorem natBits_top (W v : ℕ) (hv : v < 2 ^ W) : (natBits (W + 1) v).getD W false = false := by
  rw [natBits_getD]; simp [Nat.testBit_lt_two_pow hv]
theorem one_testBit (i : ℕ) : (1 : ℕ).testBit i = decide (i = 0) := by
  by_cases h : i = 0
  · subst h; simp
  · simp [h, Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow h)]
theorem nb_lt (W v i : ℕ) (hi : i < W) : (natBits (W + 1) v).getD i false = v.testBit i := by
  rw [natBits_getD]; simp [show i < W + 1 by omega]
theorem abs_ext' (F G : Abs) (h1 : F.T = G.T) (h2 : F.k = G.k) (h3 : F.j = G.j) (h4 : F.m = G.m)
    (h5 : F.it = G.it) (h6 : F.dt = G.dt) (h7 : F.dirty = G.dirty) : F = G := by
  cases F; cases G; simp only at *; subst_vars; rfl
theorem swres_eq (W : ℕ) (rs : List ℕ) (φ : ColFn) (a₀ F G : Abs)
    (hC : SwRes W rs (some 9) φ none id a₀ false F) (hT2 : ∀ i, a₀.T 2 i = false)
    (hk : a₀.k = 0) (hj : a₀.j = 0) (p0 q0 p q : ℕ) (hp0 : p0 < 2 ^ W) (hq0 : q0 < 2 ^ W)
    (hp : p < 2 ^ W) (hq : q < 2 ^ W)
    (hit : a₀.it = ⟨natBits (W + 1) p0, 0⟩) (hdt : a₀.dt = ⟨natBits (W + 1) q0, 0⟩)
    (hGT : ∀ k i, G.T k i = if k = 9 ∧ i < W then (fRes rs φ (swA1 a₀ false) i).1 else a₀.T k i)
    (hGk : G.k = 0) (hGj : G.j = 0) (hGm : G.m = F.m) (hGd : G.dirty = a₀.dirty)
    (hGi : G.it = ⟨natBits (W + 1) p, 0⟩) (hGt : G.dt = ⟨natBits (W + 1) q, 0⟩)
    (hI : ∀ i, i < W → (fRes rs φ (swA1 a₀ false) i).2.1 = p.testBit i)
    (hD : ∀ i, i < W → (fRes rs φ (swA1 a₀ false) i).2.2.1 = q.testBit i) : F = G := by
  refine abs_ext' F G ?_ (by rw [hC.k, hGk]) (by rw [hC.j, hGj]) hGm.symm ?_ ?_ (by rw [hC.dy, hGd])
  · funext k i
    rw [hC.T k i, hGT k i]
    by_cases hk2 : k = 2
    · subst hk2; simp [hT2]
    · rw [if_neg hk2]
      by_cases h9 : k = 9
      · subst h9; simp
      · simp [h9, Ne.symm h9]
  · rw [hGi]
    refine tape_eq (natBits_ext (by rw [hC.il, hit]; simp) (fun i hi => ?_)) hC.ih
    rw [hC.ic]
    by_cases hiW : i < W
    · rw [if_pos hiW, hI i hiW]
    · rw [if_neg hiW]
      have : i = W := by omega
      subst this
      rw [hit]
      simp only [natBits_top _ _ hp0, Nat.testBit_lt_two_pow hp]
  · rw [hGt]
    refine tape_eq (natBits_ext (by rw [hC.dl, hdt]; simp) (fun i hi => ?_)) hC.dh
    rw [hC.dc]
    by_cases hiW : i < W
    · rw [if_pos hiW, hD i hiW]
    · rw [if_neg hiW]
      have : i = W := by omega
      subst this
      rw [hdt]
      simp only [natBits_top _ _ hq0, Nat.testBit_lt_two_pow hq]
theorem save_spec (x : List Bool) (W M B : ℕ) (s : Bool) (hW : 1 ≤ W)
    (hM : ∀ j, j < W → ∀ m, m ≤ M → j < 2 ^ m → incM m j ≤ M) (hB : 512 * (W + 2) ≤ B)
    (a₀ : Abs) (u v : ℕ) (hu : u < 2 ^ W) (hv : v < 2 ^ W) (hk : a₀.k = 0) (hj : a₀.j = 0)
    (hm1 : 1 ≤ a₀.m) (hmM : a₀.m ≤ M) (hruler : ∀ i, a₀.T 0 i = decide (i < W))
    (horig : ∀ i, a₀.T 1 i = decide (i = 0))
    (hT2 : ∀ i, a₀.T 2 i = false) (hm : mT s a₀ = ⟨natBits (W + 1) u, 0⟩)
    (hc : cT s a₀ = ⟨natBits (W + 1) v, 0⟩) :
    Hoare x (saveC s) (Repr B a₀)
      (fun d => ∃ m', 1 ≤ m' ∧ m' ≤ M ∧ Repr B (setMC s
        { a₀ with T := fun k i => if k = 9 ∧ i < W then v.testBit i else a₀.T k i, m := m' }
        ⟨natBits (W + 1) u, 0⟩ ⟨natBits (W + 1) 1, 0⟩) d)
      (W * 219 + 100) := by
  have h1W : (1 : ℕ) < 2 ^ W := Nat.one_lt_two_pow (by omega)
  have hT1 : ∀ i, (swA1 a₀ false).T 1 i = decide (i = 0) := fun i => by simp [swA1, setT, horig]
  have hres : ∀ i, fRes [1] (φA s) (swA1 a₀ false) i =
      φA s [decide (i = 0)] (a₀.it.cells.getD i false) (a₀.dt.cells.getD i false)
        (fC [1] (φA s) (swA1 a₀ false) i) := fun i => by
    simp only [fRes, List.map_cons, List.map_nil, hT1]; rfl
  cases s
  · have hit : a₀.it = ⟨natBits (W + 1) v, 0⟩ := by simpa [cT] using hc
    have hdt : a₀.dt = ⟨natBits (W + 1) u, 0⟩ := by simpa [mT] using hm
    have h := sweep_abs x W M B [1] (some 9) (φA false) (by simp) (by simp) hM hB a₀ hk hj hm1 hmM
      hruler horig hT2 (by rw [hit]) (by rw [hdt]) (by rw [hit]; simp) (by rw [hdt]; simp)
    refine h.mono (fun _ h => h) (fun d ⟨F, hC, hF1, hFM, hd⟩ => ⟨F.m, hF1, hFM, ?_⟩) (by simp)
    rwa [swres_eq W [1] (φA false) a₀ F (setMC false { a₀ with T := fun k i => if k = 9 ∧ i < W then v.testBit i else a₀.T k i, m := F.m } ⟨natBits (W + 1) u, 0⟩ ⟨natBits (W + 1) 1, 0⟩) hC hT2 hk hj v u 1 u hv hu h1W hu hit hdt
      (fun k i => by
        simp only [setMC, Bool.false_eq_true, if_false]
        by_cases h9 : k = 9 ∧ i < W
        · rw [if_pos h9, if_pos h9, hres, hit]; simp only [φA, Bool.false_eq_true, if_false]
          rw [nb_lt _ _ _ h9.2]
        · rw [if_neg h9, if_neg h9])
      (by simp [setMC, hk]) (by simp [setMC, hj]) (by simp [setMC]) (by simp [setMC])
      (by simp [setMC]) (by simp [setMC])
      (fun i hi => by rw [hres]; simp only [φA, Bool.false_eq_true, if_false, List.headD_cons, one_testBit])
      (fun i hi => by rw [hres, hdt]; simp only [φA, Bool.false_eq_true, if_false]; rw [nb_lt _ _ _ hi])] at hd
  · have hit : a₀.it = ⟨natBits (W + 1) u, 0⟩ := by simpa [mT] using hm
    have hdt : a₀.dt = ⟨natBits (W + 1) v, 0⟩ := by simpa [cT] using hc
    have h := sweep_abs x W M B [1] (some 9) (φA true) (by simp) (by simp) hM hB a₀ hk hj hm1 hmM
      hruler horig hT2 (by rw [hit]) (by rw [hdt]) (by rw [hit]; simp) (by rw [hdt]; simp)
    refine h.mono (fun _ h => h) (fun d ⟨F, hC, hF1, hFM, hd⟩ => ⟨F.m, hF1, hFM, ?_⟩) (by simp)
    rwa [swres_eq W [1] (φA true) a₀ F (setMC true { a₀ with T := fun k i => if k = 9 ∧ i < W then v.testBit i else a₀.T k i, m := F.m } ⟨natBits (W + 1) u, 0⟩ ⟨natBits (W + 1) 1, 0⟩) hC hT2 hk hj u v u 1 hu hv hu h1W hit hdt
      (fun k i => by
        simp only [setMC, if_true]
        by_cases h9 : k = 9 ∧ i < W
        · rw [if_pos h9, if_pos h9, hres, hdt]; simp only [φA, if_true]
          rw [nb_lt _ _ _ h9.2]
        · rw [if_neg h9, if_neg h9])
      (by simp [setMC, hk]) (by simp [setMC, hj]) (by simp [setMC]) (by simp [setMC])
      (by simp [setMC]) (by simp [setMC])
      (fun i hi => by rw [hres, hit]; simp only [φA, if_true]; rw [nb_lt _ _ _ hi])
      (fun i hi => by rw [hres]; simp only [φA, if_true, List.headD_cons, one_testBit])] at hd
theorem rest_spec (x : List Bool) (W M B : ℕ) (s : Bool) (hW : 1 ≤ W)
    (hM : ∀ j, j < W → ∀ m, m ≤ M → j < 2 ^ m → incM m j ≤ M) (hB : 512 * (W + 2) ≤ B)
    (a₀ : Abs) (u v : ℕ) (hu : u < 2 ^ W) (hv : v < 2 ^ W) (hk : a₀.k = 0) (hj : a₀.j = 0)
    (hm1 : 1 ≤ a₀.m) (hmM : a₀.m ≤ M) (hruler : ∀ i, a₀.T 0 i = decide (i < W))
    (horig : ∀ i, a₀.T 1 i = decide (i = 0))
    (hT2 : ∀ i, a₀.T 2 i = false) (hT9 : ∀ i, i < W → a₀.T 9 i = v.testBit i)
    (hm : mT s a₀ = ⟨natBits (W + 1) u, 0⟩) (hc : cT s a₀ = ⟨natBits (W + 1) 1, 0⟩) :
    Hoare x (restC s) (Repr B a₀)
      (fun d => ∃ m', 1 ≤ m' ∧ m' ≤ M ∧ Repr B (setMC s
        { a₀ with T := fun k i => if k = 9 ∧ i < W then false else a₀.T k i, m := m' }
        ⟨natBits (W + 1) u, 0⟩ ⟨natBits (W + 1) v, 0⟩) d)
      (W * 219 + 100) := by
  have h1W : (1 : ℕ) < 2 ^ W := Nat.one_lt_two_pow (by omega)
  have hT9' : ∀ i, (swA1 a₀ false).T 9 i = a₀.T 9 i := fun i => by simp [swA1, setT]
  have hres : ∀ i, fRes [9] (φD s) (swA1 a₀ false) i =
      φD s [a₀.T 9 i] (a₀.it.cells.getD i false) (a₀.dt.cells.getD i false)
        (fC [9] (φD s) (swA1 a₀ false) i) := fun i => by
    simp only [fRes, List.map_cons, List.map_nil, hT9']; rfl
  cases s
  · have hit : a₀.it = ⟨natBits (W + 1) 1, 0⟩ := by simpa [cT] using hc
    have hdt : a₀.dt = ⟨natBits (W + 1) u, 0⟩ := by simpa [mT] using hm
    have h := sweep_abs x W M B [9] (some 9) (φD false) (by simp) (by simp) hM hB a₀ hk hj hm1 hmM
      hruler horig hT2 (by rw [hit]) (by rw [hdt]) (by rw [hit]; simp) (by rw [hdt]; simp)
    refine h.mono (fun _ h => h) (fun d ⟨F, hC, hF1, hFM, hd⟩ => ⟨F.m, hF1, hFM, ?_⟩) (by simp)
    rwa [swres_eq W [9] (φD false) a₀ F (setMC false { a₀ with T := fun k i => if k = 9 ∧ i < W then false else a₀.T k i, m := F.m } ⟨natBits (W + 1) u, 0⟩ ⟨natBits (W + 1) v, 0⟩) hC hT2 hk hj 1 u v u h1W hu hv hu hit hdt
      (fun k i => by
        simp only [setMC, Bool.false_eq_true, if_false]
        by_cases h9 : k = 9 ∧ i < W
        · rw [if_pos h9, if_pos h9, hres]; rfl
        · rw [if_neg h9, if_neg h9])
      (by simp [setMC, hk]) (by simp [setMC, hj]) (by simp [setMC]) (by simp [setMC])
      (by simp [setMC]) (by simp [setMC])
      (fun i hi => by rw [hres]; simp only [φD, Bool.false_eq_true, if_false, List.headD_cons, hT9 i hi])
      (fun i hi => by rw [hres, hdt]; simp only [φD, Bool.false_eq_true, if_false]; rw [nb_lt _ _ _ hi])] at hd
  · have hit : a₀.it = ⟨natBits (W + 1) u, 0⟩ := by simpa [mT] using hm
    have hdt : a₀.dt = ⟨natBits (W + 1) 1, 0⟩ := by simpa [cT] using hc
    have h := sweep_abs x W M B [9] (some 9) (φD true) (by simp) (by simp) hM hB a₀ hk hj hm1 hmM
      hruler horig hT2 (by rw [hit]) (by rw [hdt]) (by rw [hit]; simp) (by rw [hdt]; simp)
    refine h.mono (fun _ h => h) (fun d ⟨F, hC, hF1, hFM, hd⟩ => ⟨F.m, hF1, hFM, ?_⟩) (by simp)
    rwa [swres_eq W [9] (φD true) a₀ F (setMC true { a₀ with T := fun k i => if k = 9 ∧ i < W then false else a₀.T k i, m := F.m } ⟨natBits (W + 1) u, 0⟩ ⟨natBits (W + 1) v, 0⟩) hC hT2 hk hj u 1 u v hu h1W hu hv hit hdt
      (fun k i => by
        simp only [setMC, if_true]
        by_cases h9 : k = 9 ∧ i < W
        · rw [if_pos h9, if_pos h9, hres]; rfl
        · rw [if_neg h9, if_neg h9])
      (by simp [setMC, hk]) (by simp [setMC, hj]) (by simp [setMC]) (by simp [setMC])
      (by simp [setMC]) (by simp [setMC])
      (fun i hi => by rw [hres, hit]; simp only [φD, if_true]; rw [nb_lt _ _ _ hi])
      (fun i hi => by rw [hres]; simp only [φD, if_true, List.headD_cons, hT9 i hi])] at hd
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
def blkOp (s : Bool) (kw : ℕ) (wc : Code) : Code :=
  .seq (saveC s) (.seq (blkLoop s kw wc) (.seq (setKC 1) (.seq (rstLoop s) (.seq (setKC 0) (restC s)))))
def blkA (W : ℕ) (s : Bool) (a₀ : Abs) (TT : ℕ → ℕ → ℕ → Bool) (DD : ℕ → List Bool) (u mm t : ℕ) :
    Abs :=
  setMC s { a₀ with T := TT t, dirty := DD t, j := t, m := mAt mm 0 t }
    ⟨natBits (W + 1) (u + t), 0⟩ ⟨natBits (W + 1) 1, 0⟩
theorem mT_with_k (s : Bool) (a : Abs) (k : ℕ) : mT s { a with k := k } = mT s a := rfl
theorem blkOp_spec (x : List Bool) (W S B : ℕ) (s : Bool) (kw : ℕ) (wc : Code) (hW : 1 ≤ W)
    (hkw : kw < 128) (hB : 512 * (W + 2) ≤ B)
    (a₀ : Abs) (u v : ℕ) (hu : u < 2 ^ W) (hv : v < 2 ^ W) (hk : a₀.k = 0) (hj : a₀.j = 0)
    (hm1 : 1 ≤ a₀.m) (hmM : a₀.m ≤ mBound W S) (hruler : ∀ i, a₀.T 0 i = decide (i < W))
    (horig : ∀ i, a₀.T 1 i = decide (i = 0)) (hT2 : ∀ i, a₀.T 2 i = false)
    (hm : mT s a₀ = ⟨natBits (W + 1) u, 0⟩) (hc : cT s a₀ = ⟨natBits (W + 1) v, 0⟩)
    (TT : ℕ → ℕ → ℕ → Bool) (DD : ℕ → List Bool)
    (hT0 : TT 0 = fun k i => if k = 9 ∧ i < W then v.testBit i else a₀.T k i) (hD0 : DD 0 = a₀.dirty)
    (hTr : ∀ t i, TT t 0 i = decide (i < W)) (hTo : ∀ t i, TT t 1 i = decide (i = 0))
    (hT2' : ∀ t i, TT t 2 i = false) (hT9 : ∀ t i, i < W → TT t 9 i = v.testBit i)
    (hwc : ∀ mm t, 1 ≤ mm → t < W → Hoare x wc (Repr B { blkA W s a₀ TT DD u mm t with k := kw })
      (Repr B { blkA W s a₀ TT DD u mm t with k := kw, T := TT (t + 1), dirty := DD (t + 1) }) 2) :
    Hoare x (blkOp s kw wc) (Repr B a₀)
      (fun d => ∃ m', 1 ≤ m' ∧ m' ≤ mBound W S ∧ Repr B { a₀ with
        T := fun k i => if k = 9 ∧ i < W then false else TT W k i, dirty := DD W, m := m' } d)
      (548 * W + 238) := by
  have hM : ∀ j, j < W → ∀ m, m ≤ mBound W S → j < 2 ^ m → incM m j ≤ mBound W S :=
    fun j hj m hm hjm => mBound_inc W S j m (by omega) hm hjm
  have h1 := save_spec x W (mBound W S) B s hW hM hB a₀ u v hu hv hk hj hm1 hmM hruler horig hT2 hm hc
  have rest : ∀ m', 1 ≤ m' → m' ≤ mBound W S →
      Hoare x (.seq (blkLoop s kw wc) (.seq (setKC 1) (.seq (rstLoop s) (.seq (setKC 0) (restC s)))))
        (Repr B (setMC s { a₀ with m := m', T := fun k i => if k = 9 ∧ i < W then v.testBit i else a₀.T k i } ⟨natBits (W + 1) u, 0⟩ ⟨natBits (W + 1) 1, 0⟩))
        (fun d => ∃ m', 1 ≤ m' ∧ m' ≤ mBound W S ∧ Repr B { a₀ with
          T := fun k i => if k = 9 ∧ i < W then false else TT W k i, dirty := DD W, m := m' } d)
        ((70 * W + 5) + (14 + ((40 * W + 5) + (14 + (W * 219 + 100))))) := by
    intro m' hm'1 hm'M
    have hmAt := mAt_spec m' 0 (Nat.two_pow_pos _) hm'1
    have hmAtM := mAt_le W S m' 0 hm'M hm'1 (Nat.two_pow_pos _)
    have e0 : setMC s { a₀ with m := m', T := fun k i => if k = 9 ∧ i < W then v.testBit i else a₀.T k i } ⟨natBits (W + 1) u, 0⟩ ⟨natBits (W + 1) 1, 0⟩ = blkA W s a₀ TT DD u m' 0 := by
      cases s <;> (apply abs_ext' <;> simp [blkA, setMC, hT0, hD0, mAt, hj])
    have hblk := blkLoop_spec x B W u kw s wc (blkA W s a₀ TT DD u m')
      (fun t => { blkA W s a₀ TT DD u m' t with k := kw, T := TT (t + 1), dirty := DD (t + 1) })
      hW hkw hB hu (fun t => by simp [blkA, hk]) (fun t => by simp [blkA])
      (fun t _ => by simpa [blkA] using (hmAt t).1) (fun t => by simpa [blkA] using (hmAt t).2)
      (fun t i => by simp [blkA, hTr]) (fun t => by simp [blkA]) (fun t => by simp [blkA])
      (fun t ht => hwc m' t hm'1 ht) (fun t => rfl) (fun t => by simp [blkA]) (fun t => rfl)
      (fun t => rfl) (fun t => rfl)
      (fun t _ => by cases s <;> (apply abs_ext' <;> simp [blkA, setMC, mAt, Nat.add_assoc, hk]))
    rw [← e0] at hblk
    have hpW : Pos B (blkA W s a₀ TT DD u m' W) :=
      ⟨by simp [blkA, hk], by simpa [blkA] using (hmAt W).1, by simp [blkA]; omega⟩
    have h3 := setK_abs x B _ hpW 1
    let b : Abs := { a₀ with T := TT W, dirty := DD W, j := W, m := mAt m' 0 W, k := 1 }
    have h4 := rstLoop_spec x B W u s b hW hB hu rfl (fun i => hTo W i) (by simpa using (hmAt W).1)
    have e1 : { blkA W s a₀ TT DD u m' W with k := 1 } =
        setMC s { b with j := W } ⟨natBits (W + 1) (u + W), 0⟩ ⟨natBits (W + 1) 1, 0⟩ := by
      cases s <;> rfl
    rw [← e1] at h4
    have hp0 : Pos B (setMC s { b with j := 0 } ⟨natBits (W + 1) u, 0⟩ ⟨natBits (W + 1) 1, 0⟩) :=
      setMC_pos s _ _ ⟨by simp [b], Nat.two_pow_pos _, by simp; omega⟩
    have h5 := setK_abs x B _ hp0 0
    have h6 := rest_spec x W (mBound W S) B s hW hM hB
      { setMC s { b with j := 0 } ⟨natBits (W + 1) u, 0⟩ ⟨natBits (W + 1) 1, 0⟩ with k := 0 } u v hu hv
      rfl (by cases s <;> rfl) (by cases s <;> simpa [b] using (hmAt W).2)
      (by cases s <;> simpa [b] using hmAtM W (by omega))
      (fun i => by cases s <;> simp [b, setMC, hTr]) (fun i => by cases s <;> simp [b, setMC, hTo])
      (fun i => by cases s <;> simp [b, setMC, hT2']) (fun i hi => by cases s <;> simp [b, setMC, hT9 W i hi])
      (by cases s <;> rfl) (by cases s <;> rfl)
    refine (Hoare.seq hblk (Hoare.seq h3 (Hoare.seq h4 (Hoare.seq h5 h6)))).mono (fun _ h => h)
      (fun d ⟨m'', hh1, hh2, hd⟩ => ⟨m'', hh1, hh2, ?_⟩) le_rfl
    refine (congrArg (fun A => Repr B A d) ?_).mp hd
    cases s <;>
    · obtain ⟨T0, k0, j0, m0, it0, dt0, dy0⟩ := a₀
      simp only [mT, cT, if_true, Bool.false_eq_true, if_false] at hm hc hk hj
      subst hm hc hk hj
      rfl
  refine (Hoare.seq h1 (fun d ⟨m', a, b, hd⟩ => rest m' a b d hd)).mono (fun _ h => h) (fun _ h => h)
    (by omega)
theorem absStep_T (a : Abs) (b : Bool) : absStep a nS nS (some b) none = { a with T := setT a.T a.k a.j b } := by
  cases a; simp [absStep]
theorem absStep_D (a : Abs) (b : Bool) :
    absStep a nS nS none (some b) = { a with dirty := a.dirty.set a.dt.address b } := by
  cases a; simp [absStep]
def colTC (t : View → Bool) : Code := brC t (stepC nS nS (some true) none) (stepC nS nS (some false) none)
def colDC (t : View → Bool) : Code := brC t (stepC nS nS none (some true)) (stepC nS nS none (some false))
theorem colT_spec (x : List Bool) (B : ℕ) (a : Abs) (hp : Pos B a) (t : View → Bool) (b : Bool)
    (ht : ∀ d, Repr B a d → t (d.view x) = b) :
    Hoare x (colTC t) (Repr B a) (Repr B { a with T := setT a.T a.k a.j b }) 2 := by
  have h := step_spec x B a hp nS nS (some b) none
  rw [absStep_T] at h
  exact brC_spec x B a hp t b ht (by cases b <;> exact h)
theorem colD_spec (x : List Bool) (B : ℕ) (a : Abs) (hp : Pos B a) (t : View → Bool) (b : Bool)
    (ht : ∀ d, Repr B a d → t (d.view x) = b) :
    Hoare x (colDC t) (Repr B a) (Repr B { a with dirty := a.dirty.set a.dt.address b }) 2 := by
  have h := step_spec x B a hp nS nS none (some b)
  rw [absStep_D] at h
  exact brC_spec x B a hp t b ht (by cases b <;> exact h)
theorem rdBits_succ (l : List Bool) (a K : ℕ) :
    rdBits l a (K + 1) = (l.getD a false).toNat + 2 * rdBits l (a + 1) K := by
  unfold rdBits
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  simp only [pow_zero, mul_one, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show a + (i + 1) = a + 1 + i by omega, pow_succ]
  ring
theorem rdBits_lt (l : List Bool) : ∀ K a, rdBits l a K < 2 ^ K := by
  intro K
  induction K with
  | zero => intro a; simp [rdBits]
  | succ K ih =>
    intro a
    rw [rdBits_succ, pow_succ]
    have := ih (a + 1)
    have : (l.getD a false).toNat ≤ 1 := Bool.toNat_le _
    omega
theorem rdBits_testBit (l : List Bool) : ∀ K a i, i < K → (rdBits l a K).testBit i = l.getD (a + i) false := by
  intro K
  induction K with
  | zero => intro a i hi; omega
  | succ K ih =>
    intro a i hi
    rw [rdBits_succ]
    rcases i with _ | i
    · rw [Nat.testBit_zero]
      cases l.getD a false <;> simp <;> omega
    · rw [Nat.testBit_succ]
      have e : ((l.getD a false).toNat + 2 * rdBits l (a + 1) K) / 2 = rdBits l (a + 1) K := by
        cases l.getD a false <;> simp <;> omega
      rw [e, ih (a + 1) i (by omega)]
      congr 1; omega
theorem wrBits_zero (l : List Bool) (a v : ℕ) : CS494S.wrBits l a 0 v = l := by
  apply List.ext_getElem (by simp [CS494S.wrBits])
  intro p h1 h2
  simp only [CS494S.wrBits, List.getElem_mapIdx]
  rw [if_neg (by omega)]
theorem wrBits_succ (l : List Bool) (a t v : ℕ) :
    CS494S.wrBits l a (t + 1) v = (CS494S.wrBits l a t v).set (a + t) (v.testBit t) := by
  apply List.ext_getElem (by simp [CS494S.wrBits])
  intro p h1 h2
  simp only [CS494S.wrBits, List.getElem_set, List.getElem_mapIdx]
  by_cases hp : a + t = p
  · subst hp; simp
  · rw [if_neg hp]
    by_cases h : a ≤ p ∧ p < a + t <;> by_cases h' : a ≤ p ∧ p < a + (t + 1) <;>
      simp only [h, h', if_true, if_false] <;> omega
theorem nb_address (W n : ℕ) (hn : n < 2 ^ (W + 1)) : (⟨natBits (W + 1) n, 0⟩ : IndexTape).address = n := by
  rw [address_eq, addrL_natBits, Nat.mod_eq_of_lt hn]
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
def ldT (W : ℕ) (st : St) (kw v : ℕ) (f : ℕ → Bool) (t k i : ℕ) : Bool :=
  if k = 9 ∧ i < W then v.testBit i else if k = kw ∧ i < t then f i else trackBit W st k i
def loadC (s : Bool) (tv : View → Bool) (d : Wd) : Code := blkOp s (16 + d.val) (colTC tv)
def loadInC (d : Wd) : Code := loadC true (fun v => v.inputBit) d
def loadDC (d : Wd) : Code := loadC false (fun v => v.dirtyBit) d
def storeDC (a : Wd) : Code := blkOp false (16 + a.val) (colDC (fun v => v.cleanBit))
theorem ldT_succ (W : ℕ) (st : St) (kw v : ℕ) (f : ℕ → Bool) (t : ℕ) (hkw : kw ≠ 9) :
    setT (ldT W st kw v f t) kw t (f t) = ldT W st kw v f (t + 1) := by
  funext k i
  simp only [setT]
  by_cases h : k = kw ∧ i = t
  · obtain ⟨rfl, rfl⟩ := h
    simp [ldT, hkw]
  · rw [if_neg h]
    simp only [ldT]
    split_ifs <;> first | rfl | (exfalso; omega)
theorem load_ok (x : List Bool) (W S : ℕ) (st : St) (s : Bool) (tv : View → Bool) (d : Wd)
    (L : List Bool) (u v : ℕ) (hu : u < 2 ^ W) (hv : v < 2 ^ W)
    (hm : ∀ m, mT s (absOf W st m) = ⟨natBits (W + 1) u, 0⟩)
    (hc : ∀ m, cT s (absOf W st m) = ⟨natBits (W + 1) v, 0⟩)
    (htv : ∀ (a : Abs) (dc : DC) (n : ℕ), Repr (pB W S) a dc → (mT s a).address = n →
      a.dirty = st.dirty → tv (dc.view x) = L.getD n false)
    (hok : ∀ i, st.w i < 2 ^ W) (hia : st.ia < 2 ^ W) (hda : st.da < 2 ^ W)
    (hs : st.stk.length ≤ S) (hf : ∀ f ∈ st.stk, f < 16) :
    OpOK x W S st (st.set d (rdBits L u W)) (loadC s tv d) := by
  refine hoare_ok x W S st _ _ (548 * W + 238) (by unfold opCost; omega) ?_ hia hda hs hf
    (fun hW m hm1 hmM => ?_)
  · intro i
    simp only [St.set]
    by_cases h : i = d
    · subst h; simpa using rdBits_lt L W u
    · rw [Function.update_of_ne h]; exact hok i
  have hB := peak_ge W S
  have hu1 : ∀ t, t ≤ W → u + t < 2 ^ (W + 1) := fun t ht => by
    rw [pow_succ]; have : W < 2 ^ W := Nat.lt_two_pow_self; omega
  have hd9 : 16 + d.val ≠ 9 := by omega
  have h := blkOp_spec x W S (pB W S) s (16 + d.val) (colTC tv) (by omega) (by omega) (by omega)
    (absOf W st m) u v hu hv rfl rfl hm1 hmM (fun i => by simp [absOf, trackBit])
    (fun i => by simp [absOf, trackBit]) (fun i => by simp [absOf, trackBit]) (hm m) (hc m)
    (ldT W st (16 + d.val) v (fun i => L.getD (u + i) false)) (fun _ => st.dirty)
    (by funext k i; simp [ldT, absOf]) rfl
    (fun t i => by simp [ldT, trackBit, show ¬ (0 = 16 + d.val) by omega])
    (fun t i => by simp [ldT, trackBit, show ¬ (1 = 16 + d.val) by omega])
    (fun t i => by simp [ldT, trackBit, show ¬ (2 = 16 + d.val) by omega]) (fun t i hi => by simp [ldT, hi])
    (fun mm t hmm ht => by
      have hmAt := mAt_spec mm 0 (Nat.two_pow_pos _) hmm t
      have hp : Pos (pB W S) { blkA W s (absOf W st m) (ldT W st (16 + d.val) v (fun i => L.getD (u + i) false))
          (fun _ => st.dirty) u mm t with k := 16 + d.val } :=
        ⟨by simp; omega, by simpa [blkA] using hmAt.1, by simp [blkA]; omega⟩
      have h1 := colT_spec x (pB W S) _ hp tv (L.getD (u + t) false) (fun dc hdc => htv _ dc (u + t) hdc
        (by rw [mT_with_k]; simp only [blkA, mT_setMC]; exact nb_address W (u + t) (hu1 t ht.le))
        (by simp [blkA]))
      refine h1.mono (fun _ h => h) (fun dc hd => ?_) le_rfl
      refine (congrArg (fun A => Repr (pB W S) A dc) ?_).mp hd
      apply abs_ext' <;> simp [blkA]
      exact ldT_succ W st (16 + d.val) v (fun i => L.getD (u + i) false) t hd9)
  refine h.mono (fun _ h => h) (fun dc ⟨m', h1, h2, hd⟩ => ⟨m', h1, h2, ?_⟩) le_rfl
  refine (congrArg (fun A => Repr (pB W S) A dc) ?_).mp hd
  simp only [absOf]
  congr 1
  funext k i
  rw [trackBit_set]
  simp only [ldT]
  by_cases h9 : k = 9
  · subst h9; by_cases hi : i < W <;> simp [trackBit, hi, Ne.symm hd9]
  · by_cases hkd : k = 16 + d.val
    · subst hkd
      by_cases hi : i < W
      · simp [hi, rdBits_testBit L W u i hi, hd9]
      · simp [hi, trackBit_word]
    · simp [h9, hkd]
theorem op_loadIn_ok (x : List Bool) (W S : ℕ) (st : St) (d : Wd) :
    OpOK x W S st ((Op.loadIn d).apply x W st) (loadInC d) := by
  intro dc hr
  exact load_ok x W S st true (fun v => v.inputBit) d x st.ia st.da hr.ok_ia hr.ok_da (fun _ => rfl)
    (fun _ => rfl) (fun a dc' n hd ha _ => by
      simp only [mT, if_true] at ha; rw [view_inputBit x hd, ha])
    hr.ok_w hr.ok_ia hr.ok_da hr.ok_stk hr.ok_frames dc hr
theorem op_loadD_ok (x : List Bool) (W S : ℕ) (st : St) (d : Wd) :
    OpOK x W S st ((Op.loadD d).apply x W st) (loadDC d) := by
  intro dc hr
  exact load_ok x W S st false (fun v => v.dirtyBit) d st.dirty st.da st.ia hr.ok_da hr.ok_ia
    (fun _ => rfl) (fun _ => rfl) (fun a dc' n hd ha hdy => by
      simp only [mT, Bool.false_eq_true, if_false] at ha; rw [view_dirtyBit x hd, ha, hdy])
    hr.ok_w hr.ok_ia hr.ok_da hr.ok_stk hr.ok_frames dc hr
theorem op_storeD_ok (x : List Bool) (W S : ℕ) (st : St) (a : Wd) :
    OpOK x W S st ((Op.storeD a).apply x W st) (storeDC a) := by
  intro dc hr
  refine hoare_ok x W S st ((Op.storeD a).apply x W st) _ (548 * W + 238)
    (by have := hr.W_pos; unfold opCost; omega) hr.ok_w
    hr.ok_ia hr.ok_da hr.ok_stk hr.ok_frames (fun hW m hm1 hmM => ?_) dc hr
  have hB := peak_ge W S
  have hu1 : ∀ t, t ≤ W → st.da + t < 2 ^ (W + 1) := fun t ht => by
    have := hr.ok_da
    rw [pow_succ]; have : W < 2 ^ W := Nat.lt_two_pow_self; omega
  let TT : ℕ → ℕ → ℕ → Bool := fun _ k i => if k = 9 ∧ i < W then st.ia.testBit i else trackBit W st k i
  let DD : ℕ → List Bool := fun t => CS494S.wrBits st.dirty st.da t (st.w a)
  have h := blkOp_spec x W S (pB W S) false (16 + a.val) (colDC (fun v => v.cleanBit)) (by omega)
    (by omega) (by omega) (absOf W st m) st.da st.ia hr.ok_da hr.ok_ia rfl rfl hm1 hmM
    (fun i => by simp [absOf, trackBit]) (fun i => by simp [absOf, trackBit])
    (fun i => by simp [absOf, trackBit]) rfl rfl TT DD rfl (by simp [DD, wrBits_zero, absOf])
    (fun t i => by simp [TT, trackBit]) (fun t i => by simp [TT, trackBit])
    (fun t i => by simp [TT, trackBit]) (fun t i hi => by simp [TT, hi])
    (fun mm t hmm ht => by
      have hmAt := mAt_spec mm 0 (Nat.two_pow_pos _) hmm t
      have hp : Pos (pB W S) { blkA W false (absOf W st m) TT DD st.da mm t with k := 16 + a.val } :=
        ⟨by simp; omega, by simpa [blkA] using hmAt.1, by simp [blkA]; omega⟩
      have h1 := colD_spec x (pB W S) _ hp (fun v => v.cleanBit) ((st.w a).testBit t) (fun dc hdc => by
        rw [view_cleanBit x hdc hp]
        simp [blkA, setMC, TT, trackBit_word, ht, show ¬ (16 + a.val = 9) by omega])
      refine h1.mono (fun _ h => h) (fun dc hd => ?_) le_rfl
      refine (congrArg (fun A => Repr (pB W S) A dc) ?_).mp hd
      apply abs_ext' <;> simp [blkA, setMC]
      all_goals first | rfl | (rw [nb_address W (st.da + t) (hu1 t ht.le)]; simp [DD, wrBits_succ]))
  refine h.mono (fun _ h => h) (fun dc ⟨m', h1, h2, hd⟩ => ⟨m', h1, h2, ?_⟩) le_rfl
  refine (congrArg (fun A => Repr (pB W S) A dc) ?_).mp hd
  simp only [absOf, Op.apply]
  congr 1
  funext k i
  by_cases h9 : k = 9 ∧ i < W
  · rw [if_pos h9]; obtain ⟨rfl, _⟩ := h9; simp [trackBit]
  · rw [if_neg h9]; simp only [TT]; rw [if_neg h9]; rfl
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
def opCode : Op → Code
  | .zero d => wOp kF [] d (φcol (fun _ _ _ _ => false) (fun _ _ _ c => c)) false id
  | .inc d => wOp (fun _ => true) [16 + d.val] d (φar (fun bs => bs.headD false) (fun _ => false) true) false id
  | .dec d => wOp (fun _ => false) [16 + d.val] d (φar (fun bs => bs.headD false) (fun _ => true) true) false id
  | .add d a b => wOp (fun _ => false) [16 + a.val, 16 + b.val] d
      (φar (fun bs => bs.headD false) (fun bs => bs.tail.headD false) true) false id
  | .sub d a b => wOp (fun _ => true) [16 + a.val, 16 + b.val] d
      (φar (fun bs => bs.headD false) (fun bs => !bs.tail.headD false) true) false id
  | .copy d a => wOp kF [16 + a.val] d (φcol (fun bs _ _ _ => bs.headD false) (fun _ _ _ c => c)) false id
  | .shl d a => wOp kF [16 + a.val] d (φcol (fun _ _ _ c => c) (fun bs _ _ _ => bs.headD false)) false id
  | .shr d a => shrC d a
  | .band d a b => wOp kF [16 + a.val, 16 + b.val] d
      (φcol (fun bs _ _ _ => (bs.headD false) && (bs.tail.headD false)) (fun _ _ _ c => c)) false id
  | .bor d a b => wOp kF [16 + a.val, 16 + b.val] d
      (φcol (fun bs _ _ _ => (bs.headD false) || (bs.tail.headD false)) (fun _ _ _ c => c)) false id
  | .bxor d a b => wOp kF [16 + a.val, 16 + b.val] d
      (φcol (fun bs _ _ _ => xor (bs.headD false) (bs.tail.headD false)) (fun _ _ _ c => c)) false id
  | .lt d a b => wOp kT [16 + a.val, 16 + b.val] d
      (φar (fun bs => bs.headD false) (fun bs => !bs.tail.headD false) false) true (fun c => !c)
  | .eqz d a => wOp kF [16 + a.val] d (φcol (fun _ _ _ _ => false) (fun bs _ _ c => c || bs.headD false)) true
      (fun c => if true then !c else c)
  | .nez d a => wOp kF [16 + a.val] d (φcol (fun _ _ _ _ => false) (fun bs _ _ c => c || bs.headD false)) true
      (fun c => if false then !c else c)
  | .setIA a => sweepOp kF [16 + a.val] none (fun bs _ db c => (false, bs.headD false, db, c)) [] none trB none id
  | .getIA d => wOp kF [] d (φcol (fun _ ib _ _ => ib) (fun _ _ _ c => c)) false id
  | .incIA => sweepOp kT [] none (fun _ ib db c => (false, xor ib c, db, ib && c)) [] none trB none id
  | .setDA a => sweepOp kF [16 + a.val] none (fun bs ib _ c => (false, ib, bs.headD false, c)) [] none trB none id
  | .getDA d => wOp kF [] d (φcol (fun _ _ db _ => db) (fun _ _ _ c => c)) false id
  | .incDA => sweepOp kT [] none (fun _ ib db c => (false, ib, xor db c, db && c)) [] none trB none id
  | .readIn d => wOp (fun v => v.inputBit) [] d (φcol (fun _ _ _ c => c) (fun _ _ _ _ => false)) false id
  | .readD d => wOp (fun v => v.dirtyBit) [] d (φcol (fun _ _ _ c => c) (fun _ _ _ _ => false)) false id
  | .writeD a => wrDC a
  | .push c => pushC c
  | .pop d => popC d
  | .loadIn d => loadInC d
  | .loadD d => loadDC d
  | .storeD a => storeDC a
theorem opCode_ok (x : List Bool) (W S : ℕ) (st : St) (o : Op) (hv : o.Valid S st) :
    OpOK x W S st (o.apply x W st) (opCode o) := by
  intro d hr
  have hW : 1 ≤ W := by have := hr.W_pos; omega
  have hr0 := hr.ok_w
  cases o with
  | zero dd => exact op_zero_ok x W S st dd d hr
  | inc dd => exact op_inc_ok x W S st dd d hr
  | dec dd => exact op_dec_ok x W S st dd d hr
  | add dd a b => exact op_add_ok x W S st dd a b d hr
  | sub dd a b => exact op_sub_ok x W S st dd a b (hr0 b) d hr
  | copy dd a => exact op_copy_ok x W S st dd a d hr
  | shl dd a => exact op_shl_ok x W S st dd a d hr
  | shr dd a => exact op_shr_ok x W S st dd a d hr
  | band dd a b => exact op_band_ok x W S st dd a b hr0 d hr
  | bor dd a b => exact op_bor_ok x W S st dd a b hr0 d hr
  | bxor dd a b => exact op_bxor_ok x W S st dd a b hr0 d hr
  | lt dd a b => exact op_lt_ok x W S st dd a b hW hr0 d hr
  | eqz dd a =>
    have := op_eqz_ok x W S st dd a hW hr0 true d hr
    have e : (if (st.w a = 0) = (true = true) then 1 else 0 : ℕ) = if st.w a = 0 then 1 else 0 := by
      by_cases h : st.w a = 0 <;> simp [h]
    rw [e] at this
    exact this
  | nez dd a =>
    have := op_eqz_ok x W S st dd a hW hr0 false d hr
    have e : (if (st.w a = 0) = (false = true) then 1 else 0 : ℕ) = if st.w a = 0 then 0 else 1 := by
      by_cases h : st.w a = 0 <;> simp [h]
    rw [e] at this
    exact this
  | setIA a => exact op_setIA_ok x W S st a hr0 hr.ok_da d hr
  | getIA dd => exact op_getIA_ok x W S st dd d hr
  | incIA => exact op_incIA_ok x W S st hr.ok_da d hr
  | setDA a => exact op_setDA_ok x W S st a hr0 hr.ok_ia d hr
  | getDA dd => exact op_getDA_ok x W S st dd d hr
  | incDA => exact op_incDA_ok x W S st hr.ok_ia d hr
  | readIn dd => exact op_readIn_ok x W S st dd hW hr.ok_ia d hr
  | readD dd => exact op_readD_ok x W S st dd hW hr.ok_da d hr
  | writeD a => exact op_writeD_ok x W S st a hr0 hr.ok_ia hr.ok_da hr.ok_stk hr.ok_frames d hr
  | push c => exact op_push_ok x W S st c hv.1 hv.2 hr0 hr.ok_ia hr.ok_da hr.ok_frames d hr
  | pop dd => exact op_pop_ok x W S st dd hv d hr
  | loadIn dd => exact op_loadIn_ok x W S st dd d hr
  | loadD dd => exact op_loadD_ok x W S st dd d hr
  | storeD a => exact op_storeD_ok x W S st a d hr
def StOK (W S : ℕ) (st : St) : Prop :=
  4 ≤ W ∧ (∀ i, st.w i < 2 ^ W) ∧ st.ia < 2 ^ W ∧ st.da < 2 ^ W ∧ st.stk.length ≤ S ∧ ∀ f ∈ st.stk, f < 16
def RelK (W S : ℕ) (kk : Wd) (st : St) (d : DC) : Prop :=
  StOK W S st ∧ ∃ m, 1 ≤ m ∧ m ≤ mBound W S ∧ Repr (pB W S) { absOf W st m with k := 16 + kk.val } d
theorem toK (x : List Bool) (W S : ℕ) (st : St) (kk : Wd) :
    Hoare x (setKC (16 + kk.val)) (Rel W S st) (RelK W S kk st) 14 := by
  intro d hr
  obtain ⟨m, hm1, hmM, hd⟩ := rel_repr hr
  have hp : Pos (pB W S) (absOf W st m) :=
    ⟨by simp [absOf], by simp [absOf], by have := peak_ge W S; simp [absOf]; omega⟩
  obtain ⟨d', t, e, q, l⟩ := setK_abs x _ _ hp (16 + kk.val) d hd
  exact ⟨d', t, e, ⟨⟨hr.W_pos, hr.ok_w, hr.ok_ia, hr.ok_da, hr.ok_stk, hr.ok_frames⟩, m, hm1, hmM, q⟩, l⟩
theorem fromK (x : List Bool) (W S : ℕ) (st : St) (kk : Wd) :
    Hoare x (setKC 0) (RelK W S kk st) (Rel W S st) 14 := by
  intro d ⟨ok, m, hm1, hmM, hd⟩
  obtain ⟨d', t, e, q, l⟩ := setK_abs x _ _ (pos_absOf W S st m _ (by omega)) 0 d hd
  refine ⟨d', t, e, repr_rel ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2.1 ok.2.2.2.2.2 hm1 hmM ?_, l⟩
  convert q using 2 <;> simp [absOf]
theorem testK (x : List Bool) (W S : ℕ) (st : St) (kk : Wd) (d : DC) (h : RelK W S kk st d) :
    (d.view x).cleanBit = decide (st.w kk % 2 = 1) := by
  obtain ⟨ok, m, _, _, hd⟩ := h
  rw [view_cleanBit x hd (pos_absOf W S st m _ (by omega))]
  simp only [absOf]; rw [trackBit_word]
  have : 0 < W := by have := ok.1; omega
  simp [this, Nat.testBit_zero]
theorem keepK (x : List Bool) (W S : ℕ) (st : St) (kk : Wd) (d : DC) (h : RelK W S kk st d) :
    RelK W S kk st (d.act (keepF (d.view x))) := by
  obtain ⟨ok, m, h1, h2, hd⟩ := h
  exact ⟨ok, m, h1, h2, keep_repr x _ _ (pos_absOf W S st m _ (by omega)) d hd⟩
def loopC (kk : Wd) (body : Code) : Code :=
  .loop (fun v => v.cleanBit) keepF (.seq (setKC 0) (.seq body (setKC (16 + kk.val))))
def compile : Prog → Code
  | .op o => opCode o
  | .seq p q => .seq (compile p) (compile q)
  | .ite k p q => .seq (setKC (16 + k.val))
      (brC (fun v => v.cleanBit) (.seq (setKC 0) (compile p)) (.seq (setKC 0) (compile q)))
  | .loop k p => .seq (setKC (16 + k.val)) (.seq (loopC k (compile p)) (setKC 0))
theorem compile_aux {x : List Bool} {W S : ℕ} {P : Prog} {st st' : St} {c : ℕ}
    (h : Run x W S P st st' c) :
    (∀ d, Rel W S st d → ∃ d' t, Exec x (compile P) d d' t ∧ Rel W S st' d' ∧ t ≤ c) ∧
    (∀ k p, P = .loop k p → ∀ d, RelK W S k st d →
      ∃ d' t, Exec x (loopC k (compile p)) d d' t ∧ RelK W S k st' d' ∧ t + 28 ≤ c) := by
  induction h with
  | op hv =>
    exact ⟨fun d hr => opCode_ok x W S _ _ hv d hr, fun k p e => by cases e⟩
  | seq _ _ ih1 ih2 =>
    refine ⟨fun d hr => ?_, fun k p e => by cases e⟩
    obtain ⟨d1, t1, e1, r1, c1⟩ := ih1.1 d hr
    obtain ⟨d2, t2, e2, r2, c2⟩ := ih2.1 d1 r1
    exact ⟨d2, t1 + t2, Exec.seq e1 e2, r2, by omega⟩
  | @iteT k p q st st' c hk _ ih =>
    refine ⟨fun d hr => ?_, fun k p e => by cases e⟩
    obtain ⟨d1, t1, e1, r1, c1⟩ := toK x W S st k d hr
    have ht := testK x W S st k d1 r1
    rw [hk] at ht
    obtain ⟨d2, t2, e2, r2, c2⟩ := fromK x W S st k _ (keepK x W S st k d1 r1)
    obtain ⟨d3, t3, e3, r3, c3⟩ := ih.1 d2 r2
    exact ⟨d3, t1 + (t2 + t3 + 1), Exec.seq e1 (Exec.brT (by simpa using ht) (Exec.seq e2 e3)), r3,
      by unfold ctlCost; omega⟩
  | @iteF k p q st st' c hk _ ih =>
    refine ⟨fun d hr => ?_, fun k p e => by cases e⟩
    obtain ⟨d1, t1, e1, r1, c1⟩ := toK x W S st k d hr
    have ht := testK x W S st k d1 r1
    rw [hk] at ht
    obtain ⟨d2, t2, e2, r2, c2⟩ := fromK x W S st k _ (keepK x W S st k d1 r1)
    obtain ⟨d3, t3, e3, r3, c3⟩ := ih.1 d2 r2
    exact ⟨d3, t1 + (t2 + t3 + 1), Exec.seq e1 (Exec.brF (by simpa using ht) (Exec.seq e2 e3)), r3,
      by unfold ctlCost; omega⟩
  | @loopF k p st hk =>
    have L : ∀ d, RelK W S k st d →
        ∃ d' t, Exec x (loopC k (compile p)) d d' t ∧ RelK W S k st d' ∧ t + 28 ≤ ctlCost := by
      intro d hd
      have ht := testK x W S st k d hd
      rw [hk] at ht
      exact ⟨_, 1, Exec.loopF (by simpa using ht), keepK x W S st k d hd, by unfold ctlCost; omega⟩
    refine ⟨fun d hr => ?_, fun k' p' e => by cases e; exact L⟩
    obtain ⟨d1, t1, e1, r1, c1⟩ := toK x W S st k d hr
    obtain ⟨d2, t2, e2, r2, c2⟩ := L d1 r1
    obtain ⟨d3, t3, e3, r3, c3⟩ := fromK x W S st k d2 r2
    exact ⟨d3, t1 + (t2 + t3), Exec.seq e1 (Exec.seq e2 e3), r3, by unfold ctlCost at c2 ⊢; omega⟩
  | @loopT k p st st₁ st₂ c c' hk _ _ ih1 ih2 =>
    have L : ∀ d, RelK W S k st d →
        ∃ d' t, Exec x (loopC k (compile p)) d d' t ∧ RelK W S k st₂ d' ∧ t + 28 ≤ c + c' + ctlCost := by
      intro d hd
      have ht := testK x W S st k d hd
      rw [hk] at ht
      obtain ⟨d2, t2, e2, r2, c2⟩ := fromK x W S st k _ (keepK x W S st k d hd)
      obtain ⟨d3, t3, e3, r3, c3⟩ := ih1.1 d2 r2
      obtain ⟨d4, t4, e4, r4, c4⟩ := toK x W S st₁ k d3 r3
      obtain ⟨d5, t5, e5, r5, c5⟩ := ih2.2 k p rfl d4 r4
      exact ⟨d5, (t2 + (t3 + t4)) + 1 + t5, Exec.loopT (by simpa using ht) (Exec.seq e2 (Exec.seq e3 e4)) e5,
        r5, by unfold ctlCost; omega⟩
    refine ⟨fun d hr => ?_, fun k' p' e => by cases e; exact L⟩
    obtain ⟨d1, t1, e1, r1, c1⟩ := toK x W S st k d hr
    obtain ⟨d2, t2, e2, r2, c2⟩ := L d1 r1
    obtain ⟨d3, t3, e3, r3, c3⟩ := fromK x W S st₂ k d2 r2
    exact ⟨d3, t1 + (t2 + t3), Exec.seq e1 (Exec.seq e2 e3), r3, by omega⟩
theorem compile_correct' {x : List Bool} {W S : ℕ} {P : Prog} {st st' : St} {c : ℕ}
    (h : Run x W S P st st' c) {d : DC} (hr : Rel W S st d) :
    ∃ d' t, Exec x (compile P) d d' t ∧ Rel W S st' d' ∧ t ≤ c :=
  (compile_aux h).1 d hr
end CS494S.XC
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
theorem Rel.space_le' {W S : ℕ} {st : St} {d : DC} (h : Rel W S st d) :
    d.space ≤ peakBound W S + 2 * W + 10 + mBound W S := by
  obtain ⟨m, _, hm, hc⟩ := h.ca
  unfold DC.space
  rw [hc, h.ia, h.da]
  simp only [natBits_length, caCells_length]
  have := h.peak
  omega
end CS494S.XC
end


