-- Prove2me | solution 1 for Mendonca2026.array_stable
-- status  : ACCEPTED   (prove)
-- author  : @frknbls
-- created : 2026-12-17T20:47:47.260717+00:00
-- url     : https://prove2.me/submissions/178e5010-432a-424f-97ff-865c200d5647

import Definitions.hex_81.hex_21.Def_Mendonca2026_Defs

namespace Mendonca2026

/-- Weight (normalized defect): leaf 0, plus = sum, min = q^n + max. -/
def wt (q : ℕ) : (n : ℕ) → Cls q n → ℕ
  | 0, _ => 0
  | n + 1, (Op.plus, s) => (s.1.map (wt q n)).sum
  | n + 1, (Op.min, s) => q ^ n + (s.1.map (wt q n)).sup

theorem val_wt (q : ℕ) (hq : 2 ≤ q) : ∀ (n : ℕ) (c : Cls q n), val q n c + (q - 1) * wt q n c = q ^ n := by
  intro n
  induction n with
  | zero => intro c; simp [val, wt]
  | succ n ih =>
    rintro ⟨op, s⟩
    cases op with
    | plus =>
      have h : s.1.map (fun c => val q n c + (q - 1) * wt q n c) = s.1.map (fun _ => q ^ n) :=
        Multiset.map_congr rfl (fun c _ => ih c)
      rw [Multiset.map_const'] at h
      have h2 := congrArg Multiset.sum h
      rw [Multiset.sum_map_add, Multiset.sum_map_mul_left, Multiset.sum_replicate, s.2] at h2
      simp only [val, wt]
      rw [h2]; simp [pow_succ, mul_comm]
    | min =>
      have hne : s.1.toFinset.Nonempty := by
        rw [Multiset.toFinset_nonempty]
        intro h0
        have := s.2
        rw [h0] at this
        simp at this
        omega
      obtain ⟨c0, hc0, hmin⟩ := s.1.toFinset.exists_min_image (val q n) hne
      rw [Multiset.mem_toFinset] at hc0
      have hinf : (s.1.map (fun c => ((val q n c : ℕ) : WithTop ℕ))).inf = ((val q n c0 : ℕ) : WithTop ℕ) := by
        apply le_antisymm
        · exact Multiset.inf_le (Multiset.mem_map_of_mem _ hc0)
        · refine Multiset.le_inf.2 ?_
          intro b hb
          obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
          exact WithTop.coe_le_coe.2 (hmin c (Multiset.mem_toFinset.2 hc))
      have hsup : (s.1.map (wt q n)).sup = wt q n c0 := by
        apply le_antisymm
        · apply Multiset.sup_le.2
          intro b hb
          obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
          have h1 := ih c
          have h2 := ih c0
          have h3 := hmin c (Multiset.mem_toFinset.2 hc)
          have h4 : (q - 1) * wt q n c ≤ (q - 1) * wt q n c0 := by omega
          exact Nat.le_of_mul_le_mul_left h4 (by omega)
        · exact Multiset.le_sup (Multiset.mem_map_of_mem _ hc0)
      simp only [val, wt]
      rw [hinf, hsup]
      have hu : WithTop.untopD 0 ((val q n c0 : ℕ) : WithTop ℕ) = val q n c0 := rfl
      rw [hu]
      have h0 := ih c0
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h0 ⊢
      rw [pow_succ]
      nlinarith [h0]

theorem wt_plus (q n : ℕ) (s : Sym (Cls q n) q) :
    wt q (n + 1) (Op.plus, s) = (s.1.map (wt q n)).sum := rfl

theorem wt_min (q n : ℕ) (s : Sym (Cls q n) q) :
    wt q (n + 1) (Op.min, s) = q ^ n + (s.1.map (wt q n)).sup := rfl

theorem cons_val {α : Type*} {k : ℕ} (a : α) (s : Sym α k) : (Sym.cons a s).1 = a ::ₘ s.1 :=
  Sym.coe_cons s a

theorem map_val {α β : Type*} {k : ℕ} (f : α → β) (s : Sym α k) : (s.map f).1 = s.1.map f :=
  Sym.coe_map s f

theorem rep_val {α : Type*} (k : ℕ) (a : α) : (Sym.replicate k a).1 = Multiset.replicate k a :=
  Sym.coe_replicate

theorem sup0 {α : Type*} (m : Multiset α) (f : α → ℕ) (h : ∀ x ∈ m, f x = 0) :
    (m.map f).sup = 0 := by
  have : (m.map f).sup ≤ 0 := by
    apply Multiset.sup_le.2
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hb
    exact (h x hx).le
  omega

/-- The unique class of weight zero. -/
def zc (q : ℕ) : (n : ℕ) → Cls q n
  | 0 => ()
  | n + 1 => (Op.plus, Sym.replicate q (zc q n))

theorem zc_succ (q n : ℕ) : zc q (n + 1) = (Op.plus, Sym.replicate q (zc q n)) := rfl

theorem wt_zc (q n : ℕ) : wt q n (zc q n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zc_succ, wt_plus, rep_val, Multiset.map_replicate, ih]
    simp

theorem zc_unique (q : ℕ) (hq : 1 ≤ q) : ∀ (n : ℕ) (c : Cls q n), wt q n c = 0 → c = zc q n := by
  intro n
  induction n with
  | zero => intro c _; rfl
  | succ n ih =>
    rintro ⟨op, s⟩ h
    cases op with
    | plus =>
      rw [wt_plus] at h
      have h1 := Multiset.sum_eq_zero_iff.1 h
      have h2 : ∀ b ∈ s.1, b = zc q n := by
        intro b hb
        exact ih b (h1 _ (Multiset.mem_map_of_mem _ hb))
      have h3 := Multiset.eq_replicate_of_mem h2
      rw [s.2] at h3
      rw [zc_succ]
      congr 1
      exact Sym.ext (by rw [Sym.coe_replicate]; exact h3)
    | min =>
      rw [wt_min] at h
      have : 0 < q ^ n := pow_pos (by omega) n
      omega

/-- Add a zero-weight child, in arity `q + 1`. -/
def io (q : ℕ) : (n : ℕ) → Cls q n → Cls (q + 1) n
  | 0, _ => ()
  | n + 1, (op, s) => (op, Sym.cons (zc (q + 1) n) (s.map (io q n)))

theorem io_succ (q n : ℕ) (op : Op) (s : Sym (Cls q n) q) :
    io q (n + 1) (op, s) = (op, Sym.cons (zc (q + 1) n) (s.map (io q n))) := rfl

theorem io_inj (q : ℕ) : ∀ n, Function.Injective (io q n) := by
  intro n
  induction n with
  | zero => intro a b _; rfl
  | succ n ih =>
    rintro ⟨a, s⟩ ⟨b, t⟩ h
    rw [io_succ, io_succ] at h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h
    have h3 := (Sym.cons_inj_right _ _ _).1 h2
    have h4 := Sym.map_injective ih _ h3
    rw [h4]

theorem wt_io (q : ℕ) (hq : 2 ≤ q) : ∀ (n : ℕ) (c : Cls q n), wt q n c < q →
    wt (q + 1) n (io q n c) = wt q n c := by
  intro n
  induction n with
  | zero => intro c _; rfl
  | succ n ih =>
    rintro ⟨op, s⟩ h
    cases op with
    | plus =>
      rw [wt_plus] at h
      rw [io_succ, wt_plus, wt_plus, cons_val, map_val, Multiset.map_cons, Multiset.sum_cons,
        wt_zc, zero_add, Multiset.map_map]
      have : s.1.map (wt (q + 1) n ∘ io q n) = s.1.map (wt q n) := by
        apply Multiset.map_congr rfl
        intro c hc
        apply ih c
        exact lt_of_le_of_lt (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hc)) h
      rw [this]
    | min =>
      rw [wt_min] at h
      have hn : n = 0 := by
        by_contra hn
        have : q ≤ q ^ n := Nat.le_self_pow hn q
        omega
      subst hn
      rw [io_succ, wt_min, wt_min, sup0 _ (wt (q + 1) 0) (fun _ _ => rfl),
        sup0 _ (wt q 0) (fun _ _ => rfl)]
      simp

theorem lift_ms {α β : Type*} (f : α → β) (u : α → ℕ) (v : β → ℕ) (m : Multiset β)
    (h : ∀ b ∈ m, ∃ a, f a = b ∧ u a = v b) :
    ∃ m0 : Multiset α, m0.map f = m ∧ m0.map u = m.map v := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons b m ih =>
    obtain ⟨a, ha1, ha2⟩ := h b (Multiset.mem_cons_self b m)
    obtain ⟨m0, h1, h2⟩ := ih (fun c hc => h c (Multiset.mem_cons_of_mem hc))
    exact ⟨a ::ₘ m0, by simp [h1, ha1], by simp [h2, ha2]⟩

theorem io_surj (q : ℕ) (hq : 2 ≤ q) : ∀ (n : ℕ) (c' : Cls (q + 1) n), wt (q + 1) n c' ≤ q →
    ∃ c : Cls q n, io q n c = c' ∧ wt q n c = wt (q + 1) n c' := by
  intro n
  induction n with
  | zero => intro c' _; exact ⟨(), rfl, rfl⟩
  | succ n ih =>
    rintro ⟨op, s'⟩ h
    cases op with
    | plus =>
      rw [wt_plus] at h
      have hz : ∃ b ∈ s'.1, wt (q + 1) n b = 0 := by
        by_contra hne
        push Not at hne
        have h1 : ∀ x ∈ s'.1.map (wt (q + 1) n), 1 ≤ x := by
          intro x hx
          obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
          have := hne b hb
          omega
        have h2 := Multiset.card_nsmul_le_sum h1
        rw [Multiset.card_map, s'.2] at h2
        simp only [smul_eq_mul, mul_one] at h2
        have h3 : q + 1 ≤ (s'.1.map (wt (q + 1) n)).sum := h2
        exact absurd (lt_of_lt_of_le (Nat.lt_succ_of_le h) h3) (lt_irrefl _)
      obtain ⟨b, hb, hb0⟩ := hz
      have hbz : b = zc (q + 1) n := zc_unique (q + 1) (by omega) n b hb0
      subst hbz
      set m := s'.1.erase (zc (q + 1) n) with hm
      have hcons : s'.1 = zc (q + 1) n ::ₘ m := (Multiset.cons_erase hb).symm
      have hcard : Multiset.card m = q := by
        have := s'.2
        rw [hcons, Multiset.card_cons] at this
        omega
      have hsum : (s'.1.map (wt (q + 1) n)).sum = (m.map (wt (q + 1) n)).sum := by
        rw [hcons, Multiset.map_cons, Multiset.sum_cons, wt_zc, zero_add]
      have hchild : ∀ b ∈ m, ∃ a : Cls q n, io q n a = b ∧ wt q n a = wt (q + 1) n b := by
        intro b hb
        apply ih b
        have hb' : b ∈ m := hb
        refine le_trans (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hb')) ?_
        rw [← hsum]; exact h
      obtain ⟨m0, hm0, hm0w⟩ := lift_ms (io q n) (wt q n) (wt (q + 1) n) m hchild
      have hc0 : Multiset.card m0 = q := by
        rw [← Multiset.card_map (io q n) m0, hm0]; exact hcard
      obtain ⟨s0, hs0⟩ : ∃ s0 : Sym (Cls q n) q, s0.1 = m0 := ⟨⟨m0, hc0⟩, rfl⟩
      refine ⟨(Op.plus, s0), ?_, ?_⟩
      · rw [io_succ]
        congr 1
        apply Sym.ext
        rw [Sym.coe_cons, Sym.coe_map]
        show zc (q + 1) n ::ₘ s0.1.map (io q n) = s'.1
        rw [hs0, hm0, hcons]
      · rw [wt_plus, wt_plus, hs0, hm0w, hsum]
    | min =>
      rw [wt_min] at h
      have hn : n = 0 := by
        by_contra hn
        have : q + 1 ≤ (q + 1) ^ n := Nat.le_self_pow hn (q + 1)
        omega
      subst hn
      refine ⟨(Op.min, Sym.replicate q (zc q 0)), ?_, ?_⟩
      · rw [io_succ]
        congr 1
        apply Sym.ext
        have hX := (Sym.cons (zc (q + 1) 0) (Sym.map (io q 0) (Sym.replicate q (zc q 0)))).2
        have e1 : (Sym.cons (zc (q + 1) 0) (Sym.map (io q 0) (Sym.replicate q (zc q 0)))).1 =
            Multiset.replicate (q + 1) (zc (q + 1) 0) :=
          Multiset.eq_replicate.2 ⟨hX, fun _ _ => rfl⟩
        have e2 : s'.1 = Multiset.replicate (q + 1) (zc (q + 1) 0) :=
          Multiset.eq_replicate.2 ⟨s'.2, fun _ _ => rfl⟩
        exact e1.trans e2.symm
      · rw [wt_min, wt_min, sup0 _ (wt (q + 1) 0) (fun _ _ => rfl),
          sup0 _ (wt q 0) (fun _ _ => rfl)]
        simp

theorem A_eq_card (q N j : ℕ) (hq : 2 ≤ q) :
    A q N j = (Finset.univ.filter (fun c : Cls q N => wt q N c = j)).card := by
  unfold A
  congr 1
  apply Finset.filter_congr
  intro c _
  have h := val_wt q hq N c
  have hq1 : 0 < q - 1 := by omega
  constructor
  · intro h2
    have : (q - 1) * wt q N c = (q - 1) * j := by omega
    exact Nat.eq_of_mul_eq_mul_left hq1 this
  · intro h2
    rw [← h2]
    exact h

theorem A_step (q N j : ℕ) (hq : 2 ≤ q) (hj : j < q) : A q N j = A (q + 1) N j := by
  rw [A_eq_card q N j hq, A_eq_card (q + 1) N j (by omega)]
  apply Finset.card_bij (fun c _ => io q N c)
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [wt_io q hq N c (by rw [hc.2]; exact hj), hc.2]
  · intro a _ b _ h
    exact io_inj q N h
  · intro c' hc'
    rw [Finset.mem_filter] at hc'
    obtain ⟨c, h1, h2⟩ := io_surj q hq N c' (by rw [hc'.2]; omega)
    refine ⟨c, ?_, h1⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [h2, hc'.2]⟩

theorem A_stable_aux (q N j : ℕ) (hq : 2 ≤ q) (hj : j < q) :
    ∀ q' : ℕ, q ≤ q' → A q N j = A q' N j := by
  intro q' hq'
  induction q', hq' using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [ih]
    exact A_step k N j (by omega) (by omega)

theorem array_stable (q q' j N : ℕ) (hj : 1 ≤ j) (hq : j < q) (hq' : j < q') (hN : 1 ≤ N) :
    A q N j = A q' N j := by
  rcases le_total q q' with h | h
  · exact A_stable_aux q N j (by omega) hq q' h
  · exact (A_stable_aux q' N j (by omega) hq' q h).symm

theorem _root_.solution (q q' j N : ℕ) (hj : 1 ≤ j) (hq : j < q) (hq' : j < q') (hN : 1 ≤ N) :
    A q N j = A q' N j :=
  array_stable q q' j N hj hq hq' hN

end Mendonca2026
