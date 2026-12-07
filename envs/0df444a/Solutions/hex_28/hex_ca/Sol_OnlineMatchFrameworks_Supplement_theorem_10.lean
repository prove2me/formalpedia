-- Prove2me | solution 1 for OnlineMatchFrameworks.Supplement.theorem_10
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:37:31.652275+00:00
-- url     : https://prove2.me/submissions/b7200376-8cb2-4084-b5bc-e2030551bdf2

import Definitions.hex_c0.hex_bb.Def_OnlineMatchFrameworks_Supplement_ClairvoyantStar
import Definitions.hex_16.hex_cf.Def_OnlineMatchFrameworks_PatienceModels

open OnlineMatchFrameworks
open OnlineMatchFrameworks.Supplement

/-- **Theorem 10.** arXiv:1907.03963v6, Theorem 10, p.32: "For the star graph probing problem with
patience θ drawn from an arbitrary distribution, the reward of an online algorithm relative to a
clairvoyant who sees the realization of θ in advance must be 0, even if there are infinite copies of
every offline vertex."

**Formalization Note.** A ratio of `0` means: below every `ε > 0` on some instance. The first conjunct
is the star with finitely many items, the second the variant in which every item has infinitely many
copies. The online side is the optimum over all lists (lists are all the non-clairvoyant strategies
on a star, p.16), so it bounds every online algorithm. Both laws have finite support. -/
theorem solution :
    ∀ ε : ℝ, 0 < ε →
      (∃ (m : ℕ) (G : OnlineMatchFrameworks.Instance (Fin m) Unit) (μ : ℕ →₀ ℝ),
        IsPatienceLaw μ ∧
        (∀ l, G.surv () l = OnlineMatchFrameworks.tailSurvival (fun _ => lawTail μ) () l) ∧
        0 < clairvoyantStarValue G μ ∧
        G.starOpt Finset.univ () ≤ ε * clairvoyantStarValue G μ) ∧
      (∃ (m : ℕ) (G : OnlineMatchFrameworks.Instance (Fin m) Unit) (μ : ℕ →₀ ℝ),
        IsPatienceLaw μ ∧
        (∀ l, G.surv () l = OnlineMatchFrameworks.tailSurvival (fun _ => lawTail μ) () l) ∧
        0 < clairvoyantCopiesValue G μ ∧
        copiesOpt G ≤ ε * clairvoyantCopiesValue G μ) := by
          intro ε hε
          obtain ⟨n, hn1, hnε⟩ : ∃ n : ℕ, 1 ≤ n ∧ 6 / ε ≤ n :=
            ⟨⌈6 / ε⌉₊ + 1, by omega, by
              have := Nat.le_ceil (6 / ε); push_cast; linarith⟩
          obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * n := ⟨_, rfl⟩
          have hN2 : 2 ≤ N := by omega
          have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
          obtain ⟨T, hT⟩ : ∃ T : ℕ, T = N ^ n := ⟨_, rfl⟩
          have hTpos : 0 < T := by rw [hT]; positivity
          have hNkT : ∀ k, k < n → N ^ k < T := fun k hk => by
            rw [hT]; exact Nat.pow_lt_pow_right (by omega) hk
          obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ∑ k ∈ Finset.range n, (1/2 : ℝ) ^ k := ⟨_, rfl⟩
          have hZ1 : 1 ≤ Z := by
            rw [hZ]
            calc (1:ℝ) = ∑ k ∈ Finset.range 1, (1/2 : ℝ) ^ k := by simp
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by intro x; simp; omega)
                    (fun _ _ _ => by positivity)
          obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / Z := ⟨_, rfl⟩
          have hcpos : 0 < c := by rw [hc]; positivity
          obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun k => c * (1/2 : ℝ) ^ k := ⟨_, rfl⟩
          have ha0 : ∀ k, 0 ≤ a k := fun k => by rw [ha]; positivity
          have hasum : ∑ k ∈ Finset.range n, a k = 1 := by
            rw [ha, ← Finset.mul_sum, ← hZ, hc]; field_simp
          -- the law
          obtain ⟨μ, hμapp, hμsupp⟩ : ∃ μ : ℕ →₀ ℝ,
              (∀ θ, μ θ = ∑ k ∈ Finset.range n, if θ = N ^ k then a k else 0) ∧
              μ.support ⊆ Finset.range T := by
            refine ⟨Finsupp.onFinset (Finset.range T)
              (fun θ => ∑ k ∈ Finset.range n, if θ = N ^ k then a k else 0) ?_, fun θ => rfl,
              Finsupp.support_onFinset_subset⟩
            intro θ hθ
            obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hθ
            have : θ = N ^ k := by by_contra h; simp [h] at hne
            simp only [Finset.mem_range] at hk ⊢
            rw [this]; exact hNkT k hk
          have hμsum : ∀ g : ℕ → ℝ, ∑ θ ∈ μ.support, μ θ * g θ = ∑ k ∈ Finset.range n, a k * g (N ^ k) := by
            intro g
            rw [Finset.sum_subset hμsupp (fun θ _ hθ => by
              rw [Finsupp.notMem_support_iff.mp hθ, zero_mul])]
            simp_rw [hμapp, Finset.sum_mul, ite_mul, zero_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun k hk => ?_)
            rw [Finset.sum_ite_eq']
            rw [if_pos (Finset.mem_range.mpr (hNkT k (Finset.mem_range.mp hk)))]
          have hμnn : ∀ θ, 0 ≤ μ θ := fun θ => by
            rw [hμapp]; exact Finset.sum_nonneg (fun k _ => by split_ifs <;> simp [ha0])
          have hμ : IsPatienceLaw μ := by
            refine ⟨hμnn, ?_, ?_⟩
            · rw [hμapp]; refine Finset.sum_eq_zero (fun k _ => ?_)
              rw [if_neg]; exact (pow_pos (by omega : 0 < N) k).ne
            · have := hμsum (fun _ => 1); simp only [mul_one] at this; rw [this, hasum]
          have htail : ∀ j, lawTail μ j = ∑ k ∈ Finset.range n, a k * (if j ≤ N ^ k then 1 else 0) := by
            intro j
            rw [lawTail, ← hμsum (fun θ => if j ≤ θ then 1 else 0)]
            refine Finset.sum_congr rfl (fun θ _ => ?_)
            split_ifs <;> simp

          have hsurv_nn : ∀ j, 0 ≤ lawTail μ j := fun j => by
            rw [htail]; exact Finset.sum_nonneg (fun k _ => mul_nonneg (ha0 k) (by split_ifs <;> norm_num))
          have hsurv_le : ∀ j, lawTail μ j ≤ 1 := fun j => by
            rw [htail]
            calc _ ≤ ∑ k ∈ Finset.range n, a k :=
                  Finset.sum_le_sum (fun k _ => by split_ifs <;> simp [ha0])
              _ = 1 := hasum
          have hsurv_anti : ∀ j j', j ≤ j' → lawTail μ j' ≤ lawTail μ j := fun j j' h => by
            rw [htail, htail]
            exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
              (by split_ifs <;> first | (exfalso; omega) | norm_num) (ha0 k))
          have hN1 : (1:ℝ) / N ≤ 1 := by
            rw [div_le_one hNpos]; exact_mod_cast (by omega : 1 ≤ N)
          obtain ⟨G, hGp, hGw, hGs⟩ : ∃ G : OnlineMatchFrameworks.Instance (Fin (n*T)) Unit,
              (∀ u v, G.p u v = (1/(N:ℝ)) ^ (u.val / T)) ∧ (∀ u, G.w u = (2:ℝ) ^ (u.val / T)) ∧
              (∀ v l, G.surv v l = lawTail μ (l.length + 1)) :=
            ⟨{ p := fun u _ => (1/(N:ℝ)) ^ (u.val / T), w := fun u => (2:ℝ)^(u.val/T),
               surv := fun _ l => lawTail μ (l.length + 1),
               p_nonneg := fun _ _ => by positivity,
               p_le_one := fun _ _ => pow_le_one₀ (by positivity) hN1,
               w_nonneg := fun _ => by positivity,
               surv_nonneg := fun _ _ => hsurv_nn _,
               surv_le_one := fun _ _ => hsurv_le _,
               surv_mono := fun _ l l' h => hsurv_anti _ _ (by have := h.length_le; omega) },
             fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
          have key : ∀ (p w : Fin (n*T) → ℝ) (Q e : ℕ → ℝ) (C : ℝ), 0 ≤ C → (∀ u, 0 ≤ p u) →
              (∀ u, p u ≤ 1) → (∀ s, 0 ≤ e s) → (∀ s u, Q (s+1) * p u * w u ≤ C * p u + e s) →
              ∀ (l : List (Fin (n*T))) (s : ℕ), ∑ i : Fin l.length, Q (s + i + 1) *
                ((l.take i).map fun u => 1 - p u).prod * p (l.get i) * w (l.get i) ≤
                C + ∑ i ∈ Finset.range l.length, e (s + i) := by
            intro p w Q e C hC hp0 hp1 he hQ l
            induction l with
            | nil => intro s; simp [hC]
            | cons u l ih =>
              intro s
              refine (Fin.sum_univ_succ (n := l.length) _).trans_le ?_
              have hr : ∑ i ∈ Finset.range (u :: l).length, e (s + i) =
                  ∑ i ∈ Finset.range l.length, e (s + (i+1)) + e (s+0) := Finset.sum_range_succ' _ _
              rw [hr]
              have h1 : ∀ i : Fin l.length, Q (s + ((Fin.succ i : Fin (l.length+1)) : ℕ) + 1) *
                  (((u :: l).take (Fin.succ i : ℕ)).map fun u => 1 - p u).prod *
                  p ((u::l).get (Fin.succ i)) * w ((u::l).get (Fin.succ i)) =
                  (1 - p u) * (Q ((s+1) + i + 1) * ((l.take i).map fun u => 1 - p u).prod *
                    p (l.get i) * w (l.get i)) := by
                intro i
                simp only [Fin.val_succ, List.take_succ_cons, List.map_cons, List.prod_cons,
                  List.get_eq_getElem, List.getElem_cons_succ]
                rw [show s + (i + 1) + 1 = s + 1 + i + 1 by ring]; ring
              rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.mul_sum]
              have ih' := ih (s+1)
              have hS : 0 ≤ ∑ i ∈ Finset.range l.length, e (s + 1 + i) :=
                Finset.sum_nonneg (fun i _ => he _)
              have h0 := hQ s u
              simp only [Fin.val_zero, List.take_zero, List.map_nil, List.prod_nil, List.get_cons_zero,
                add_zero, mul_one]
              rw [show (∑ i ∈ Finset.range l.length, e (s + (i+1))) =
                  ∑ i ∈ Finset.range l.length, e (s+1+i) from
                  Finset.sum_congr rfl (fun i _ => by rw [show s + (i+1) = s+1+i by omega])]
              nlinarith [hp0 u, hp1 u]

          have hsv : ∀ (H : OnlineMatchFrameworks.Instance (Fin (n*T)) Unit) (Q : ℕ → ℝ),
              (∀ l, H.surv () l = Q (l.length+1)) → ∀ l, H.starValue () l =
                ∑ i : Fin l.length, Q (0 + i + 1) * ((l.take i).map fun u => 1 - H.p u ()).prod *
                  H.p (l.get i) () * H.w (l.get i) := by
            intro H Q hQ l
            unfold OnlineMatchFrameworks.Instance.starValue OnlineMatchFrameworks.Instance.matchProb
              OnlineMatchFrameworks.Instance.reach
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [hQ, List.length_take, min_eq_left i.isLt.le, zero_add]
          -- the error terms
          obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun s => ∑ k ∈ Finset.range n,
              a k * (if s + 1 ≤ N ^ k then (2 / (N:ℝ)) ^ (k+1) else 0) := ⟨_, rfl⟩
          have he0 : ∀ s, 0 ≤ e s := fun s => by
            rw [he]; exact Finset.sum_nonneg (fun k _ => mul_nonneg (ha0 k) (by split_ifs <;> positivity))
          have hcount : ∀ (L M : ℕ) (x : ℝ), 0 ≤ x →
              ∑ i ∈ Finset.range L, (if i + 1 ≤ M then x else 0) ≤ M * x := by
            intro L M x hx
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ hx
            have : ((Finset.range L).filter (fun i => i + 1 ≤ M)).card ≤ (Finset.range M).card :=
              Finset.card_le_card (fun i hi => by simp at hi ⊢; omega)
            simp only [Finset.card_range] at this
            exact_mod_cast this
          have hesum : ∀ L, ∑ i ∈ Finset.range L, e (0 + i) ≤ c := by
            intro L
            rw [he]
            simp only [zero_add]
            rw [Finset.sum_comm]
            calc _ ≤ ∑ k ∈ Finset.range n, a k * ((N:ℝ) ^ k * (2 / (N:ℝ)) ^ (k+1)) := by
                  refine Finset.sum_le_sum (fun k _ => ?_)
                  rw [← Finset.mul_sum]
                  refine mul_le_mul_of_nonneg_left ?_ (ha0 k)
                  have := hcount L (N ^ k) ((2 / (N:ℝ)) ^ (k+1)) (by positivity)
                  push_cast at this
                  exact this
              _ = ∑ k ∈ Finset.range n, c * (2 / N) := by
                  refine Finset.sum_congr rfl (fun k _ => ?_)
                  rw [ha]
                  simp only []
                  rw [pow_succ, div_pow, div_pow, one_pow]
                  field_simp
              _ = c := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hN]
                  push_cast
                  field_simp
          have hgeo : ∀ j, ∑ k ∈ Finset.range n, (if j ≤ k then (1/2 : ℝ) ^ k else 0) ≤ 2 * (1/2) ^ j := by
            intro j
            rw [← Finset.sum_filter]
            have : (Finset.range n).filter (fun k => j ≤ k) = Finset.Ico j n := by
              ext k; simp; omega
            rw [this]
            calc _ ≤ (1/2 : ℝ) ^ j / (1 - 1/2) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
              _ = _ := by ring
          have hpt : ∀ s j, lawTail μ (s + 1) * (1 / (N:ℝ)) ^ j * 2 ^ j ≤ 2 * c * (1/(N:ℝ)) ^ j + e s := by
            intro s j
            rw [htail, he, Finset.sum_mul, Finset.sum_mul]
            have hpw : (1 / (N:ℝ)) ^ j * 2 ^ j = (2 / N) ^ j := by rw [← mul_pow]; ring
            calc _ ≤ ∑ k ∈ Finset.range n, ((if j ≤ k then c * (1/2 : ℝ) ^ k else 0) * (2 / N) ^ j +
                    a k * (if s + 1 ≤ N ^ k then (2 / (N:ℝ)) ^ (k+1) else 0)) := by
                  refine Finset.sum_le_sum (fun k _ => ?_)
                  rw [mul_assoc, mul_assoc, hpw]
                  have hak : a k = c * (1/2:ℝ)^k := by rw [ha]
                  have h2N : (2 / (N:ℝ)) ≤ 1 := by
                    rw [div_le_one hNpos]; exact_mod_cast hN2
                  have hk0 : 0 ≤ (2 / (N:ℝ)) ^ j := by positivity
                  by_cases hjk : j ≤ k
                  · rw [if_pos hjk, ← hak]
                    have := ha0 k
                    split_ifs <;> nlinarith [pow_nonneg (show (0:ℝ) ≤ 2 / N by positivity) (k+1)]
                  · rw [if_neg hjk, zero_mul, zero_add]
                    split_ifs
                    · rw [one_mul]
                      refine mul_le_mul_of_nonneg_left ?_ (ha0 k)
                      exact pow_le_pow_of_le_one (by positivity) h2N (by omega)
                    · simp
              _ = (2 / N) ^ j * (c * ∑ k ∈ Finset.range n, (if j ≤ k then (1/2 : ℝ) ^ k else 0)) +
                    ∑ k ∈ Finset.range n, a k * (if s + 1 ≤ N ^ k then (2 / (N:ℝ)) ^ (k+1) else 0) := by
                  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
                  congr 1
                  refine Finset.sum_congr rfl (fun k _ => ?_)
                  split_ifs <;> ring
              _ ≤ (2 / N) ^ j * (c * (2 * (1/2) ^ j)) + _ := by
                  gcongr
                  exact hgeo j
              _ = _ := by
                  rw [← hpw]
                  congr 1
                  rw [show (1/(N:ℝ))^j * 2^j * (c * (2 * (1/2)^j)) =
                    2 * c * (1/(N:ℝ))^j * (2 * (1/2))^j by rw [mul_pow]; ring]
                  norm_num
          have honline : ∀ l, G.starValue () l ≤ 3 * c := by
            intro l
            rw [hsv G (lawTail μ) (fun l => hGs () l)]
            have := key (fun u => G.p u ()) G.w (lawTail μ) e (2 * c) (by positivity)
              (fun u => G.p_nonneg u ()) (fun u => G.p_le_one u ()) he0
              (fun s u => by rw [hGp, hGw]; exact hpt s _) l 0
            linarith [hesum l.length]

          have hty : ∀ u : Fin (n*T), u.val / T < n := fun u => by
            rw [Nat.div_lt_iff_lt_mul hTpos]; exact u.isLt
          have hgen : ∀ θ l, (withPatience G θ).starValue () l ≤ 2 ^ n := by
            intro θ l
            rw [hsv (withPatience G θ) (fun j => if j ≤ θ then 1 else 0) (fun l => rfl)]
            have := key (fun u => (withPatience G θ).p u ()) (withPatience G θ).w
              (fun j => if j ≤ θ then 1 else 0) (fun _ => 0) (2 ^ n) (by positivity)
              (fun u => (withPatience G θ).p_nonneg u ()) (fun u => (withPatience G θ).p_le_one u ())
              (fun _ => le_rfl) (fun s u => by
                have hp := (withPatience G θ).p_nonneg u ()
                have hw : (withPatience G θ).w u ≤ 2 ^ n := by
                  show G.w u ≤ _
                  rw [hGw]; exact pow_le_pow_right₀ (by norm_num) (hty u).le
                have hw0 := (withPatience G θ).w_nonneg u
                split_ifs <;> nlinarith) l 0
            simpa using this
          have hbdd : ∀ θ, BddAbove (Set.range fun l : List (Fin (n*T)) =>
              (withPatience G θ).starValue () l) := fun θ => ⟨2 ^ n, by
            rintro _ ⟨l, rfl⟩; exact hgen θ l⟩
          have hbdd' : ∀ θ, BddAbove (Set.range fun l : {l : OnlineMatchFrameworks.Policy (Fin (n*T)) //
              ∀ u ∈ l.1, u ∈ Finset.univ} => (withPatience G θ).starValue () l.1.1) := fun θ => ⟨2 ^ n, by
            rintro _ ⟨l, rfl⟩; exact hgen θ l.1.1⟩
          -- the clairvoyant lists
          have hlist : ∀ k, k < n → ∃ L : List (Fin (n*T)), L.Nodup ∧
              (2:ℝ) ^ k / 2 ≤ (withPatience G (N ^ k)).starValue () L := by
            intro k hk
            have hfin : ∀ r : Fin (N ^ k), T * k + r.val < n * T := fun r => by
              have h1 := hNkT k hk
              have h2 : T * k + T ≤ n * T := by rw [mul_comm n T]; nlinarith
              omega
            refine ⟨List.ofFn (fun r : Fin (N ^ k) => (⟨T * k + r.val, hfin r⟩ : Fin (n*T))), ?_, ?_⟩
            · rw [List.nodup_ofFn]
              intro r r' h
              simp only [Fin.mk.injEq] at h
              exact Fin.ext (by omega)
            · set L := List.ofFn (fun r : Fin (N ^ k) => (⟨T * k + r.val, hfin r⟩ : Fin (n*T))) with hL
              have htyL : ∀ y ∈ L, y.val / T = k := by
                intro y hy
                rw [hL, List.mem_ofFn] at hy
                obtain ⟨r, rfl⟩ := hy
                simp only
                rw [Nat.mul_add_div hTpos, Nat.div_eq_of_lt (lt_of_lt_of_le r.isLt (hNkT k hk).le)]
                simp
              have hlen : L.length = N ^ k := by rw [hL, List.length_ofFn]
              set x : ℝ := 1 - (1 / (N:ℝ)) ^ k with hx
              rw [hsv (withPatience G (N ^ k)) (fun j => if j ≤ N ^ k then 1 else 0) (fun l => rfl)]
              have hterm : ∀ i : Fin L.length, (fun j => if j ≤ N ^ k then (1:ℝ) else 0) (0 + i + 1) *
                  ((L.take i).map fun u => 1 - (withPatience G (N ^ k)).p u ()).prod *
                  (withPatience G (N ^ k)).p (L.get i) () * (withPatience G (N ^ k)).w (L.get i) =
                  x ^ (i : ℕ) * ((1 / (N:ℝ)) ^ k * 2 ^ k) := by
                intro i
                have hi : (i : ℕ) < N ^ k := by have := i.isLt; omega
                have hmem := htyL _ (List.get_mem L i)
                simp only [withPatience, hGp, hGw, hmem]
                rw [if_pos (by omega), List.prod_eq_pow_card _ x, List.length_map, List.length_take,
                  min_eq_left (by omega)]
                · ring
                · intro z hz
                  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
                  simp only [withPatience, hGp, htyL y (List.mem_of_mem_take hy), hx]
              rw [Finset.sum_congr rfl (fun i _ => hterm i),
                Fin.sum_univ_eq_sum_range (fun i => x ^ i * ((1 / (N:ℝ)) ^ k * 2 ^ k)) L.length,
                ← Finset.sum_mul, hlen]
              have hgs := geom_sum_mul x (N ^ k)
              have hxpow : x ^ (N ^ k) ≤ 1 / 2 := by
                have h1 : x ≤ Real.exp (-((1 / (N:ℝ)) ^ k)) := by
                  rw [hx]; exact Real.one_sub_le_exp_neg _
                have hx0 : 0 ≤ x := by
                  rw [hx, sub_nonneg]; exact pow_le_one₀ (by positivity) hN1
                calc x ^ (N ^ k) ≤ (Real.exp (-((1 / (N:ℝ)) ^ k))) ^ (N ^ k) := pow_le_pow_left₀ hx0 h1 _
                  _ = Real.exp (-1) := by
                    rw [← Real.exp_nat_mul]
                    congr 1
                    push_cast
                    rw [one_div_pow]
                    field_simp
                  _ ≤ 1 / 2 := by
                    rw [Real.exp_neg, one_div]
                    apply inv_anti₀ (by norm_num)
                    linarith [Real.add_one_le_exp (1:ℝ)]
              have hp1 : (1 / (N:ℝ)) ^ k * 2 ^ k = (1 / (N:ℝ)) ^ k * 2 ^ k := rfl
              have hsum_eq : (∑ i ∈ Finset.range (N ^ k), x ^ i) * (1 / (N:ℝ)) ^ k = 1 - x ^ (N ^ k) := by
                have : x - 1 = -((1 / (N:ℝ)) ^ k) := by rw [hx]; ring
                rw [this] at hgs
                linarith
              calc (2:ℝ) ^ k / 2 ≤ (1 - x ^ (N ^ k)) * 2 ^ k := by
                    nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) k]
                _ = _ := by rw [← hsum_eq]; ring

          have hbase : (n:ℝ) * c / 2 = ∑ k ∈ Finset.range n, a k * (2 ^ k / 2) := by
            rw [ha]; simp only []
            rw [Finset.sum_congr rfl (fun k _ => show c * (1/2:ℝ)^k * (2^k/2) = c/2 by
              rw [div_pow, one_pow]; field_simp)]
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          have hclair1 : (n:ℝ) * c / 2 ≤ clairvoyantStarValue G μ := by
            unfold clairvoyantStarValue
            rw [hμsum (fun θ => (withPatience G θ).starOpt Finset.univ ()), hbase]
            refine Finset.sum_le_sum (fun k hk => ?_)
            obtain ⟨L, hL, hv⟩ := hlist k (Finset.mem_range.mp hk)
            refine mul_le_mul_of_nonneg_left (hv.trans ?_) (ha0 k)
            unfold OnlineMatchFrameworks.Instance.starOpt
            exact le_ciSup (f := fun l : {l : OnlineMatchFrameworks.Policy (Fin (n*T)) //
              ∀ u ∈ l.1, u ∈ Finset.univ} => (withPatience G (N^k)).starValue () l.1.1) (hbdd' _)
              ⟨⟨L, hL⟩, fun _ _ => Finset.mem_univ _⟩
          have hclair2 : (n:ℝ) * c / 2 ≤ clairvoyantCopiesValue G μ := by
            unfold clairvoyantCopiesValue
            rw [hμsum (fun θ => copiesOpt (withPatience G θ)), hbase]
            refine Finset.sum_le_sum (fun k hk => ?_)
            obtain ⟨L, hL, hv⟩ := hlist k (Finset.mem_range.mp hk)
            refine mul_le_mul_of_nonneg_left (hv.trans ?_) (ha0 k)
            unfold copiesOpt
            exact le_ciSup (f := fun l : List (Fin (n*T)) => (withPatience G (N^k)).starValue () l)
              (hbdd _) L
          have hso : G.starOpt Finset.univ () ≤ 3 * c := by
            unfold OnlineMatchFrameworks.Instance.starOpt
            haveI : Nonempty {l : OnlineMatchFrameworks.Policy (Fin (n*T)) //
              ∀ u ∈ l.1, u ∈ Finset.univ} := ⟨⟨⟨[], List.nodup_nil⟩, by simp⟩⟩
            exact ciSup_le (fun l => honline l.1.1)
          have hco : copiesOpt G ≤ 3 * c := ciSup_le (fun l => honline l)
          have hfin : 3 * c ≤ ε * ((n:ℝ) * c / 2) := by
            have : 6 ≤ ε * n := by rw [div_le_iff₀ hε] at hnε; linarith
            nlinarith
          have hpos : 0 < (n:ℝ) * c / 2 := by
            have : (1:ℝ) ≤ n := by exact_mod_cast hn1
            positivity
          refine ⟨⟨n*T, G, μ, hμ, fun l => hGs () l, by linarith, ?_⟩,
            ⟨n*T, G, μ, hμ, fun l => hGs () l, by linarith, ?_⟩⟩
          · calc _ ≤ 3 * c := hso
              _ ≤ ε * ((n:ℝ) * c / 2) := hfin
              _ ≤ _ := mul_le_mul_of_nonneg_left hclair1 hε.le
          · calc _ ≤ 3 * c := hco
              _ ≤ ε * ((n:ℝ) * c / 2) := hfin
              _ ≤ _ := mul_le_mul_of_nonneg_left hclair2 hε.le
