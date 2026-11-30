-- Prove2me | Definitions.hex_09.hex_79.Def_RSLDCap8
-- name    : RSLDCap8
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T05:39:40.167416+00:00
-- url     : https://prove2.me/theorems/0979f0a8-e152-4903-a6b6-4e1b158de62a
-- title:
--   RS list decoding library, part 8
-- statement:
--   Part 8 of a library formalizing the capacity-achieving list decoder for Reed–Solomon codes: completeness of the candidate list and polynomial running time.
--
--   1. **Completeness.** With multiplicity $m=d^3$, threshold $A$, dimension $K\ge2$, $mA<q$ and $K+d+1\le q$, the candidate list contains, for every polynomial $P$ of degree $<K$ that agrees with $y$ on at least $A$ points, a coefficient vector of $P$. It has at most $q^{2d+5}$ entries.
--   2. **Running time.** The decoder, as a function of the input word and the padding list, is computable in polynomial time in the sense of the platform's `Automatic.Poly` calculus (polynomial-time list programs). So is the extraction of the bit length of $q$ from the input.
--   3. **Glue.** Auxiliary facts used in the final assembly: monotonicity of the step bound, the formula $\lceil a/b\rceil=\lfloor (a+b-1)/b\rfloor$, unfolding of the decoder on a well-formed input, and the arithmetic of the time bound.
-- source:
--   Brakensiek–Chen–Putterman–Zhang–Zheng, Algorithmic list decoding of Reed–Solomon codes up to capacity (STOC 2027 submission #565), Section 3 (Lemmas 3.1–3.12, Proposition 3.13), pp. 13–26

import Definitions.hex_71.hex_2b.Def_RSLDCap7

section
namespace RSLDAlg
open Polynomial RSListDecoding

theorem lg_mem_rng {pad : List Unit} {s i : ℕ} : i ∈ rng pad s ↔ i < pad.length ∧ i < s := by
  simp [rng]

theorem lg_length_rng_le (pad : List Unit) (s : ℕ) : (rng pad s).length ≤ s := by
  have hnd : (rng pad s).Nodup := (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  calc (rng pad s).toFinset.card ≤ (Finset.range s).card := by
        apply Finset.card_le_card
        intro i hi
        rw [List.mem_toFinset, lg_mem_rng] at hi
        exact Finset.mem_range.mpr hi.2
    _ = s := Finset.card_range s

theorem lg_mem_vecs {xs : List ℕ} : ∀ {t : ℕ} {v : List ℕ},
    v ∈ vecs xs t ↔ v.length = t ∧ ∀ x ∈ v, x ∈ xs
  | 0, v => by cases v <;> simp [vecs]
  | t + 1, v => by
    cases v with
    | nil => simp [vecs]
    | cons a v =>
      simp only [vecs, List.mem_flatMap, List.mem_map, List.cons.injEq, List.length_cons,
        List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨b, hb, w, hw, rfl, rfl⟩
        have := (lg_mem_vecs.mp hw)
        exact ⟨by omega, hb, this.2⟩
      · rintro ⟨hl, ha, hv⟩
        exact ⟨a, ha, v, lg_mem_vecs.mpr ⟨by omega, hv⟩, rfl, rfl⟩

theorem lg_length_flatMap_le {β γ : Type} (l : List β) (f : β → List γ) (C : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ C) : (l.flatMap f).length ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    rw [Nat.succ_mul]; omega

theorem lg_length_vecs (xs : List ℕ) : ∀ t, (vecs xs t).length = xs.length ^ t
  | 0 => by simp [vecs]
  | t + 1 => by
    simp only [vecs, List.length_flatMap, List.length_map, lg_length_vecs xs t]
    rw [List.map_const', List.sum_replicate, smul_eq_mul, pow_succ, mul_comm]

theorem lg_md_pos (q : ℕ) : 0 < md q := by unfold md; split_ifs <;> omega

theorem lg_sumM_lt (q : ℕ) (xs : List ℕ) : sumM q xs < md q := by
  unfold sumM
  have : ∀ (l : List ℕ) (i : ℕ), i < md q → l.foldl (fun s x => (s + x) % md q) i < md q := by
    intro l
    induction l with
    | nil => intro i hi; simpa using hi
    | cons a l ih => intro i _; exact ih _ (Nat.mod_lt _ (lg_md_pos q))
  exact this xs 0 (lg_md_pos q)

theorem lg_md_eq {q : ℕ} (hq : q ≠ 0) : md q = q := by simp [md, hq]

theorem lg_expF_none (d : ℕ) (u : List ℕ) : expF d u none = u[0]?.getD 0 := by
  simp [expF]

theorem lg_expF_some (d : ℕ) (u : List ℕ) (j : Fin (d + 1)) :
    expF d u (some j) = u[j.val + 1]?.getD 0 := by
  simp [expF]

theorem lg_expF_inj {d : ℕ} {u u' : List ℕ} (hu : u.length = d + 2) (hu' : u'.length = d + 2)
    (h : expF d u = expF d u') : u = u' := by
  apply List.ext_getElem (by omega)
  intro i h1 h2
  have key : u[i]?.getD 0 = u'[i]?.getD 0 := by
    cases i with
    | zero => have := congrArg (fun f => f none) h; simpa [lg_expF_none] using this
    | succ j =>
      have := congrArg (fun f => f (some ⟨j, by omega⟩)) h
      simpa [lg_expF_some] using this
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at key
  simpa using key

theorem lg_coeff_termsPoly (q d : ℕ) (s : Option (Fin (d + 1)) →₀ ℕ) (G : List (List ℕ × ℕ)) :
    MvPolynomial.coeff s (termsPoly q d G) =
      (G.map (fun t => if expF d t.1 = s then (t.2 : ZMod q) else 0)).sum := by
  induction G with
  | nil => simp [termsPoly]
  | cons t G ih =>
    simp only [termsPoly, List.map_cons, List.sum_cons, MvPolynomial.coeff_add,
      MvPolynomial.coeff_monomial] at ih ⊢
    rw [ih]

theorem lg_coeff_termsPoly_zero (q d : ℕ) (s : Option (Fin (d + 1)) →₀ ℕ) (G : List (List ℕ × ℕ))
    (h : ∀ t ∈ G, expF d t.1 ≠ s) : MvPolynomial.coeff s (termsPoly q d G) = 0 := by
  rw [lg_coeff_termsPoly]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  simp [h t ht]

theorem lg_coeff_termsPoly_zip (q d : ℕ) : ∀ (ms : List (List ℕ)) (w : List ℕ),
    ms.Nodup → (∀ u ∈ ms, u.length = d + 2) → ms.length = w.length →
    ∀ (i : ℕ) (hi : i < ms.length) (hi' : i < w.length),
      MvPolynomial.coeff (expF d ms[i]) (termsPoly q d (ms.zip w)) = (w[i] : ZMod q)
  | [], _, _, _, _, i, hi, _ => by simp at hi
  | _ :: _, [], _, _, h, _, _, _ => by simp at h
  | u :: ms, c :: w, hnd, hlen, hl, i, hi, hi' => by
    have hnd' := List.nodup_cons.mp hnd
    have hsplit : termsPoly q d ((u :: ms).zip (c :: w)) =
        MvPolynomial.monomial (expF d u) (c : ZMod q) + termsPoly q d (ms.zip w) := by
      simp [termsPoly]
    rw [hsplit, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, if_true]
      rw [lg_coeff_termsPoly_zero]
      · simp
      · intro t ht heq
        have ht1 : t.1 ∈ ms := (List.of_mem_zip ht).1
        have := lg_expF_inj (hlen _ (by simp [ht1])) (hlen u (by simp)) heq
        exact hnd'.1 (this ▸ ht1)
    | succ j =>
      simp only [List.getElem_cons_succ]
      have hj : j < ms.length := by simpa using hi
      have hne : expF d u ≠ expF d ms[j] := by
        intro heq
        have := lg_expF_inj (hlen u (by simp)) (hlen _ (by simp)) heq
        exact hnd'.1 (this ▸ List.getElem_mem _)
      rw [if_neg hne, zero_add]
      exact lg_coeff_termsPoly_zip q d ms w hnd'.2 (fun v hv => hlen v (by simp [hv]))
        (by simpa using hl) j (by simpa using hi) (by simpa using hi')

theorem lg_dot (P : Params) {q : ℕ} [Fact q.Prime] (pad : List Unit) (α y : ZMod q)
    (e : List ℕ) (he : e ∈ keysOf P.d (mOf P) P.W) (hm : mOf P ≤ pad.length) :
    ∀ (ms : List (List ℕ)) (w : List ℕ), ms.length = w.length →
    (∀ u ∈ ms, u.length = P.d + 2 ∧ u[0]?.getD 0 ≤ pad.length ∧ u[1]?.getD 0 ≤ pad.length) →
    dotZ q (ms.map (fun u => entry P pad q α.val y.val e u)) w =
      MvPolynomial.coeff (keyFinsupp P.d e)
        (contactTranslate (d := P.d) α y (termsPoly q P.d (ms.zip w)))
  | [], w, _, _ => by simp [dotZ, termsPoly]
  | _ :: _, [], h, _ => by simp at h
  | u :: ms, c :: w, hl, hu => by
    have hsplit : termsPoly q P.d ((u :: ms).zip (c :: w)) =
        MvPolynomial.monomial (expF P.d u) (c : ZMod q) + termsPoly q P.d (ms.zip w) := by
      simp [termsPoly]
    have hdot : dotZ q ((u :: ms).map (fun u => entry P pad q α.val y.val e u)) (c :: w) =
        (entry P pad q α.val y.val e u : ZMod q) * (c : ZMod q) +
          dotZ q (ms.map (fun u => entry P pad q α.val y.val e u)) w := by
      simp [dotZ]
    have hu0 := hu u (by simp)
    rw [hdot, hsplit, map_add, MvPolynomial.coeff_add,
      lg_dot P pad α y e he hm ms w (by simpa using hl) (fun v hv => hu v (by simp [hv])),
      entry_spec P pad α y e u he hu0.1 hm hu0.2.1 hu0.2.2]
    congr 1
    have hmon : MvPolynomial.monomial (expF P.d u) (c : ZMod q) =
        (c : ZMod q) • MvPolynomial.monomial (expF P.d u) (1 : ZMod q) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, map_smul, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]

theorem lg_expand {q d : ℕ} [NeZero q] {m A K B W C : ℕ} (ms : List (List ℕ)) (hnd : ms.Nodup)
    (hlen : ∀ u ∈ ms, u.length = d + 2)
    (hiff : ∀ s, s ∈ globalEligibleExponents d m A K B W C ↔ ∃ u ∈ ms, expF d u = s)
    {Q : DifferentialPolynomial q d} (hQ : Q ∈ interpolationSpace q d m A K B W C) :
    Q = termsPoly q d (ms.zip (ms.map (fun u => (Q.coeff (expF d u)).val))) := by
  ext s
  by_cases hs : ∃ u ∈ ms, expF d u = s
  · obtain ⟨u, hu, rfl⟩ := hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    rw [lg_coeff_termsPoly_zip q d ms _ hnd hlen (by simp) i hi (by simpa using hi)]
    simp
  · push Not at hs
    rw [lg_coeff_termsPoly_zero]
    · by_contra hc
      have hsupp : s ∈ Q.support := MvPolynomial.mem_support_iff.mpr hc
      have helig := mem_interpolationSpace_iff.mp hQ s hsupp
      obtain ⟨u, hu, hus⟩ := (hiff s).mp (mem_globalEligibleExponents.mpr helig)
      exact hs u hu hus
    · intro t ht
      exact hs t.1 (List.of_mem_zip ht).1

theorem lg_termsPoly_mem {q d : ℕ} {m A K B W C : ℕ} (G : List (List ℕ × ℕ))
    (hG : ∀ t ∈ G, expF d t.1 ∈ globalEligibleExponents d m A K B W C) :
    termsPoly q d G ∈ interpolationSpace q d m A K B W C := by
  induction G with
  | nil => simp [termsPoly]
  | cons t G ih =>
    have hsplit : termsPoly q d (t :: G) =
        MvPolynomial.monomial (expF d t.1) (t.2 : ZMod q) + termsPoly q d G := by
      simp [termsPoly]
    rw [hsplit]
    refine Submodule.add_mem _ ?_ (ih (fun x hx => hG x (by simp [hx])))
    exact monomial_mem_interpolationSpace.mpr
      (Or.inl (mem_globalEligibleExponents.mp (hG t (by simp))))

theorem lg_mem_zip_res {q n : ℕ} (α y : Fin n → ZMod q) {a b : ℕ}
    (h : (a, b) ∈ (resList α).zip (resList y)) : ∃ i : Fin n, a = (α i).val ∧ b = (y i).val := by
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp h
  have hk' : k < n := by simpa [resList] using hk
  refine ⟨⟨k, hk'⟩, ?_, ?_⟩
  · have := congrArg Prod.fst hkeq
    simp [resList] at this
    exact this.symm
  · have := congrArg Prod.snd hkeq
    simp [resList] at this
    exact this.symm

theorem lg_mem_zip_res' {q n : ℕ} (α y : Fin n → ZMod q) (i : Fin n) :
    ((α i).val, (y i).val) ∈ (resList α).zip (resList y) := by
  rw [List.mem_iff_getElem]
  refine ⟨i.val, by simp [resList], ?_⟩
  simp [resList]

theorem lg_liftC_lt (pad : List Unit) (q d K : ℕ) (G : List (List ℕ × ℕ)) (j a : ℕ) (β : List ℕ) :
    ∀ x ∈ liftC pad q d K G j a β, x < md q := by
  simp only [liftC, List.mem_map]
  rintro x ⟨s, _, rfl⟩
  exact lg_sumM_lt _ _

theorem lg_entry_lt (P : Params) (pad : List Unit) (q α y : ℕ) (e u : List ℕ) :
    entry P pad q α y e u < md q := by
  unfold entry
  split_ifs
  · exact lg_sumM_lt _ _
  · exact lg_md_pos q

theorem lg_Bof_le (P : Params) (n : ℕ) (hK : 2 ≤ Kof P n) (hx : 1 ≤ mOf P * Aof P n) :
    Bof P n ≤ mOf P * Aof P n := by
  unfold Bof
  have hk : 1 ≤ Kof P n - 1 := by omega
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have h1 : mOf P * Aof P n ≤ mOf P * Aof P n * (Kof P n - 1) := Nat.le_mul_of_pos_right _ hk
  have h2 : (mOf P * Aof P n).succ * (Kof P n - 1) =
      mOf P * Aof P n * (Kof P n - 1) + (Kof P n - 1) := by rw [Nat.succ_mul]
  rw [h2]; omega

theorem candLarge_complete (P : Params) {n q : ℕ} [Fact q.Prime] (pad : List Unit)
    (hd : 1 ≤ P.d) (hK : 2 ≤ Kof P n) (hA : 1 ≤ Aof P n)
    (hmAq : mOf P * Aof P n < q) (hKq : Kof P n + P.d + 1 ≤ q) (hpad : q < pad.length)
    (α y : Fin n → ZMod q) (hα : Function.Injective α)
    (hex : ∃ Q : DifferentialPolynomial q P.d, Q ≠ 0 ∧
      Q ∈ interpolationSpace q P.d (mOf P) (Aof P n) (Kof P n) (Bof P n) P.W P.Cc ∧
      ∀ i : Fin n, SatisfiesLocalConstraints (mOf P) (α i) (y i) Q) :
    (∀ cv ∈ candLarge P pad q n (resList α) (resList y), ∀ a ∈ cv, a < q) ∧
    (∀ Pp : (ZMod q)[X], Pp.degree < Kof P n →
      Aof P n ≤ RSListDecodingCapacity.AllRates.agreement α y Pp →
      ∃ cv ∈ candLarge P pad q n (resList α) (resList y), polyOf q cv = Pp) ∧
    (candLarge P pad q n (resList α) (resList y)).length ≤ q ^ (2 * P.d + 5) := by
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  have hmd : md q = q := lg_md_eq hq.ne_zero
  have hm1 : 1 ≤ mOf P := by unfold mOf; exact Nat.one_le_pow _ _ (by omega)
  have hmA1 : 1 ≤ mOf P * Aof P n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hmmA : mOf P ≤ mOf P * Aof P n := Nat.le_mul_of_pos_right _ hA
  have hB := lg_Bof_le P n hK hmA1
  have hpadmA : mOf P * Aof P n ≤ pad.length := by omega
  have hpadB : Bof P n + 1 ≤ pad.length := by omega
  obtain ⟨hnd, hms, hiff⟩ := mons_spec P pad n hpadmA hpadB
  obtain ⟨Q, hQ0, hQsp, hQc⟩ := hex
  have hlenms : ∀ u ∈ mons P pad n, u.length = P.d + 2 := fun u hu => (hms u hu).1
  have hpre : ∀ u ∈ mons P pad n, u.length = P.d + 2 ∧ u[0]?.getD 0 ≤ pad.length ∧
      u[1]?.getD 0 ≤ pad.length := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := hms u hu
    exact ⟨h1, by omega, by have := h3 0; simp only [zero_add] at this; omega⟩
  have hrow : ∀ r ∈ rows P pad q (resList α) (resList y) (mons P pad n), ∃ i : Fin n,
      ∃ e ∈ keysOf P.d (mOf P) P.W,
        r = (mons P pad n).map (fun u => entry P pad q (α i).val (y i).val e u) := by
    intro r hr
    simp only [rows, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨⟨a, b⟩, hab, e, he, rfl⟩ := hr
    obtain ⟨i, rfl, rfl⟩ := lg_mem_zip_res α y hab
    exact ⟨i, e, he, rfl⟩
  have hMrow : ∀ r ∈ rows P pad q (resList α) (resList y) (mons P pad n),
      r.length = (mons P pad n).length ∧ ∀ a ∈ r, a < q := by
    intro r hr
    obtain ⟨i, e, he, rfl⟩ := hrow r hr
    refine ⟨by simp, ?_⟩
    intro a ha
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    exact lt_of_lt_of_eq (lg_entry_lt _ _ _ _ _ _ _) hmd
  have hQexp := lg_expand (mons P pad n) hnd hlenms hiff hQsp
  have hkex : ∃ v : List ℕ, v.length = (mons P pad n).length ∧ (∀ a ∈ v, a < q) ∧
      (∃ a ∈ v, a ≠ 0) ∧
      ∀ r ∈ rows P pad q (resList α) (resList y) (mons P pad n), dotZ q r v = 0 := by
    refine ⟨(mons P pad n).map (fun u => (Q.coeff (expF P.d u)).val), by simp, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
      exact ZMod.val_lt _
    · obtain ⟨s, hs⟩ := (MvPolynomial.ne_zero_iff).mp hQ0
      have helig := mem_interpolationSpace_iff.mp hQsp s (MvPolynomial.mem_support_iff.mpr hs)
      obtain ⟨u, hu, rfl⟩ := (hiff s).mp (mem_globalEligibleExponents.mpr helig)
      refine ⟨_, List.mem_map_of_mem hu, ?_⟩
      rwa [Ne, ZMod.val_eq_zero]
    · intro r hr
      obtain ⟨i, e, he, rfl⟩ := hrow r hr
      rw [lg_dot P pad (α i) (y i) e he (by omega) _ _ (by simp) hpre, ← hQexp]
      exact (constraints_iff_keys (by omega) hQsp (α i) (y i)).mp (hQc i) e he
  obtain ⟨hw1, hw2, hw3, hw4⟩ := gauss_kernel pad hpad.le (mons P pad n).length _ hMrow hkex
  have hint : interpQ P pad q n (resList α) (resList y) = (mons P pad n).zip
      (kernelVec q (mons P pad n).length
        (gauss pad q (rows P pad q (resList α) (resList y) (mons P pad n)))) := rfl
  generalize hw : kernelVec q (mons P pad n).length
    (gauss pad q (rows P pad q (resList α) (resList y) (mons P pad n))) = w at hw1 hw2 hw3 hw4 hint
  have hQ'sp : termsPoly q P.d ((mons P pad n).zip w) ∈
      interpolationSpace q P.d (mOf P) (Aof P n) (Kof P n) (Bof P n) P.W P.Cc := by
    apply lg_termsPoly_mem
    intro t ht
    exact (hiff _).mpr ⟨t.1, (List.of_mem_zip ht).1, rfl⟩
  have hQ'0 : termsPoly q P.d ((mons P pad n).zip w) ≠ 0 := by
    obtain ⟨a, ha, ha0⟩ := hw3
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    intro h0
    have := lg_coeff_termsPoly_zip q P.d (mons P pad n) w hnd hlenms hw1.symm i (by omega) hi
    rw [h0, MvPolynomial.coeff_zero] at this
    have h2 : (w[i] : ZMod q).val = 0 := by rw [← this]; simp
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hw2 _ (List.getElem_mem _))] at h2
    exact ha0 h2
  have hQ'c : ∀ i : Fin n, SatisfiesLocalConstraints (mOf P) (α i) (y i)
      (termsPoly q P.d ((mons P pad n).zip w)) := by
    intro i
    rw [constraints_iff_keys (by omega) hQ'sp]
    intro e he
    have hr : (mons P pad n).map (fun u => entry P pad q (α i).val (y i).val e u) ∈
        rows P pad q (resList α) (resList y) (mons P pad n) := by
      simp only [rows, List.mem_flatMap, List.mem_map]
      exact ⟨_, lg_mem_zip_res' α y i, e, he, rfl⟩
    have := hw4 _ hr
    rwa [lg_dot P pad (α i) (y i) e he (by omega) _ _ hw1.symm hpre] at this

  have hcl : candLarge P pad q n (resList α) (resList y) =
      (vecs (rng pad (Bof P n + 1)) (P.d + 1)).flatMap (fun e =>
        (List.range (P.d + 1)).flatMap (fun j =>
          (rng pad (mOf P * Aof P n)).flatMap (fun a =>
            (vecs (rng pad q) (P.d + 1)).map (fun β =>
              liftC pad q P.d (Kof P n) (derivE pad q e ((mons P pad n).zip w)) j a β)))) := by
    rw [← hint]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro cv hcv a ha
    rw [hcl] at hcv
    simp only [List.mem_flatMap, List.mem_map] at hcv
    obtain ⟨e, _, j, _, b, _, β, _, rfl⟩ := hcv
    exact lt_of_lt_of_eq (lg_liftC_lt _ _ _ _ _ _ _ _ a ha) hmd
  · intro Pp hdeg hagr
    have hPnat : Pp.natDegree < Kof P n := by
      by_cases h0 : Pp = 0
      · subst h0; simp; omega
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hdeg
    have hPnat' : Pp.natDegree ≤ Kof P n - 1 := by omega
    have hmA0 : 0 < mOf P * Aof P n := by omega
    have hsol : differentialSpecialization (termsPoly q P.d ((mons P pad n).zip w)) Pp = 0 := by
      unfold RSListDecodingCapacity.AllRates.agreement at hagr
      refine eq_zero_of_natDegree_lt_agreement_mul_of_pow_X_sub_C_dvd (m := mOf P) α hα _ _ hagr ?_ ?_
      · intro i hi
        exact pow_X_sub_C_dvd_differentialSpecialization_of_contact _ Pp (α i) (y i)
          (by simpa using hi) (hQ'c i)
      · exact natDegree_differentialSpecialization_lt_of_mem_interpolationSpace hmA0 hQ'sp Pp hPnat'
    have hdegQ : ∀ j : Fin (P.d + 1),
        (termsPoly q P.d ((mons P pad n).zip w)).degreeOf (some j) ≤ Bof P n :=
      fun j => degreeOf_jet_le_of_mem_interpolationSpace hQ'sp j
    obtain ⟨e, helen, hele, j, a, haD, hsolE, hvars, hb⟩ :=
      rf_certificate (K := Kof P n) (D := mOf P * Aof P n) _ hQ'0
        (fun j => by have := hdegQ j; omega)
        (weightedTotalDegree_lt_of_mem_interpolationSpace hmA0 hQ'sp) hmAq.le Pp hPnat' hsol
    have heB : ∀ l ∈ e, l ≤ Bof P n := by
      intro l hl
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hl
      have h1 := hele ⟨k, by omega⟩
      have h2 := hdegQ ⟨k, by omega⟩
      simp only [List.getElem?_eq_getElem hk, Option.getD_some] at h1
      omega
    have hGterms : ∀ t ∈ (mons P pad n).zip w, t.1.length = P.d + 2 ∧ t.2 < q := by
      intro t ht
      exact ⟨hlenms _ (List.of_mem_zip ht).1, hw2 _ (List.of_mem_zip ht).2⟩
    obtain ⟨hGe, hGt⟩ := derivE_spec pad e helen _ hGterms (fun l hl => by have := heB l hl; omega)
    have hG : ∀ t ∈ derivE pad q e ((mons P pad n).zip w), t.1.length = P.d + 2 ∧ t.2 < q ∧
        ∀ i : ℕ, t.1[i]?.getD 0 ≤ pad.length := by
      intro t ht
      obtain ⟨h1, h2, s, hs, hle⟩ := hGt t ht
      refine ⟨h1, h2, fun i => ?_⟩
      have hs1 := hms s.1 (List.of_mem_zip hs).1
      refine (hle i).trans ?_
      cases i with
      | zero => omega
      | succ i => have := hs1.2.2 i; omega
    obtain ⟨_, hlift⟩ := lift_correct pad (by omega) (by omega) hpad.le (by omega) _ hG j a
      (by omega) Pp hPnat (by rw [hGe]; exact hvars) (by rw [hGe]; exact hb)
      (by rw [hGe]; exact hsolE)
    refine ⟨_, ?_, hlift⟩
    rw [hcl]
    simp only [List.mem_flatMap, List.mem_map]
    refine ⟨e, ?_, j.val, List.mem_range.mpr j.isLt, a, ?_, jetList P.d Pp (a : ZMod q), ?_, rfl⟩
    · rw [lg_mem_vecs]
      refine ⟨helen, fun l hl => ?_⟩
      have := heB l hl
      rw [lg_mem_rng]; omega
    · rw [lg_mem_rng]; omega
    · rw [lg_mem_vecs]
      refine ⟨by simp [jetList], fun l hl => ?_⟩
      simp only [jetList, List.mem_map] at hl
      obtain ⟨i, _, rfl⟩ := hl
      rw [lg_mem_rng]
      have := ZMod.val_lt ((Polynomial.hasseDeriv i Pp).eval (a : ZMod q))
      omega
  · rw [hcl]
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hv1 : (vecs (rng pad (Bof P n + 1)) (P.d + 1)).length ≤ q ^ (P.d + 1) := by
      rw [lg_length_vecs]
      exact Nat.pow_le_pow_left ((lg_length_rng_le _ _).trans (by omega)) _
    have hv2 : (vecs (rng pad q) (P.d + 1)).length ≤ q ^ (P.d + 1) := by
      rw [lg_length_vecs]
      exact Nat.pow_le_pow_left (lg_length_rng_le _ _) _
    have hr1 : (rng pad (mOf P * Aof P n)).length ≤ q := (lg_length_rng_le _ _).trans hmAq.le
    have hd1 : (List.range (P.d + 1)).length ≤ q := by simp; omega
    calc _ ≤ (vecs (rng pad (Bof P n + 1)) (P.d + 1)).length * (q * (q * q ^ (P.d + 1))) := by
          apply lg_length_flatMap_le
          intro e _
          calc _ ≤ (List.range (P.d + 1)).length * (q * q ^ (P.d + 1)) := by
                apply lg_length_flatMap_le
                intro j _
                calc _ ≤ (rng pad (mOf P * Aof P n)).length * q ^ (P.d + 1) := by
                      apply lg_length_flatMap_le
                      intro a _
                      rw [List.length_map]; exact hv2
                  _ ≤ q * q ^ (P.d + 1) := Nat.mul_le_mul_right _ hr1
            _ ≤ q * (q * q ^ (P.d + 1)) := Nat.mul_le_mul_right _ hd1
      _ ≤ q ^ (P.d + 1) * (q * (q * q ^ (P.d + 1))) := Nat.mul_le_mul_right _ hv1
      _ = q ^ (2 * P.d + 4) := by ring
      _ ≤ q ^ (2 * P.d + 5) := Nat.pow_le_pow_right hq1 (by omega)

end RSLDAlg
end

section
namespace RSLDAlg
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

theorem pa_enc_nat (n : ℕ) : (enc n).length = Nat.size n := Nat.size_eq_bits_len n

theorem pa_enc_pair {α β : Type} [Coding α] [Coding β] (a : α × β) :
    (enc a).length = 2 * (enc a.1).length + 1 + (enc a.2).length := encodePair_length _ _ _

theorem pa_size_succ (q : ℕ) : Nat.size (q + 1) ≤ Nat.size q + 1 := by
  rw [Nat.size_le]
  have := Nat.lt_size_self q
  rw [pow_succ]; omega

theorem pa_size_lt_md {r q : ℕ} (h : r < md q) : Nat.size r ≤ Nat.size q + 1 := by
  have h1 : r ≤ q + 1 := by unfold md at h; split_ifs at h <;> omega
  exact (Nat.size_le_size h1).trans (pa_size_succ q)

theorem pa_size_mul (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

theorem pa_md_pos (q : ℕ) : 0 < md q := by unfold md; split_ifs <;> omega

theorem pa_foldl_lt {β : Type} (l : List β) (f : ℕ → β → ℕ) (M acc : ℕ) (hacc : acc < M)
    (hf : ∀ s b, f s b < M) : l.foldl f acc < M := by
  induction l generalizing acc with
  | nil => simpa using hacc
  | cons b l ih => exact ih _ (hf _ _)

theorem pa_mod_lt (a q : ℕ) : a % md q < md q := Nat.mod_lt _ (pa_md_pos q)

theorem pa_div_base : Poly (fun x : ℕ × ℕ => x.1 / x.2) := Poly.of_program PolyProgram.natDiv
theorem pa_mod_base : Poly (fun x : ℕ × ℕ => x.1 % x.2) := Poly.of_program PolyProgram.natMod

@[fun_prop] theorem poly_nat_div {α : Type} [Coding α] {a b : α → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x / b x) := Poly.comp pa_div_base (Poly.pair ha hb)
@[fun_prop] theorem poly_nat_mod {α : Type} [Coding α] {a b : α → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x % b x) := Poly.comp pa_mod_base (Poly.pair ha hb)

theorem pa_range_len {α β : Type} [Coding α] [Coding β] [Inhabited β] {l : α → List β}
    (h : Poly l) : Poly (fun x => List.range (l x).length) :=
  Poly.comp (f := fun xs : List β => List.range xs.length) Poly.list_indices h

theorem pa_rng_base : Poly (fun x : List Unit × ℕ => rng x.1 x.2) := by
  unfold rng
  exact Poly.list_filter (f := fun (x : List Unit × ℕ) (i : ℕ) => decide (i < x.2)) (by fun_prop)
    (pa_range_len Poly.fst)

@[fun_prop] theorem poly_rng {α : Type} [Coding α] {pad : α → List Unit} {s : α → ℕ} (h1 : Poly pad) (h2 : Poly s) :
    Poly (fun x => rng (pad x) (s x)) := Poly.comp (f := fun p : List Unit × ℕ => rng p.1 p.2) pa_rng_base (Poly.pair h1 h2)

theorem pa_md_base : Poly md := by
  unfold md; fun_prop

@[fun_prop] theorem poly_md {α : Type} [Coding α] {q : α → ℕ} (h : Poly q) : Poly (fun x => md (q x)) :=
  Poly.comp pa_md_base h

@[fun_prop] theorem poly_mm {α : Type} [Coding α] {q a b : α → ℕ} (h1 : Poly q) (h2 : Poly a) (h3 : Poly b) :
    Poly (fun x => mm (q x) (a x) (b x)) := by
  unfold mm; fun_prop
@[fun_prop] theorem poly_am {α : Type} [Coding α] {q a b : α → ℕ} (h1 : Poly q) (h2 : Poly a) (h3 : Poly b) :
    Poly (fun x => am (q x) (a x) (b x)) := by
  unfold am; fun_prop
@[fun_prop] theorem poly_nm {α : Type} [Coding α] {q a : α → ℕ} (h1 : Poly q) (h2 : Poly a) :
    Poly (fun x => nm (q x) (a x)) := by
  unfold nm; fun_prop

theorem pa_sumM_base : Poly (fun p : ℕ × List ℕ => sumM p.1 p.2) := by
  unfold sumM
  refine FptBridge.poly_foldl (op := fun (p : ℕ × List ℕ) s x => (s + x) % md p.1)
    (xs := fun p => p.2) (g0 := fun _ => 0) (by fun_prop) (by fun_prop) (by fun_prop)
    (Polynomial.X + 1) ?_
  intro a pre suf _
  have h := pa_foldl_lt pre (fun s x => (s + x) % md a.1) (md a.1) 0 (pa_md_pos _)
    (fun _ _ => pa_mod_lt _ _)
  have h1 := pa_size_lt_md h
  rw [pa_enc_nat]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, pa_enc_pair, pa_enc_nat]
  omega

theorem pa_prodM_base : Poly (fun p : ℕ × List ℕ => prodM p.1 p.2) := by
  unfold prodM
  refine FptBridge.poly_foldl (op := fun (p : ℕ × List ℕ) s x => s * x % md p.1)
    (xs := fun p => p.2) (g0 := fun p => 1 % md p.1) (by fun_prop) (by fun_prop) (by fun_prop)
    (Polynomial.X + 1) ?_
  intro a pre suf _
  have h := pa_foldl_lt pre (fun s x => s * x % md a.1) (md a.1) _ (pa_mod_lt 1 a.1)
    (fun _ _ => pa_mod_lt _ _)
  have h1 := pa_size_lt_md h
  rw [pa_enc_nat]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, pa_enc_pair, pa_enc_nat]
  omega

@[fun_prop] theorem poly_sumM {α : Type} [Coding α] {q : α → ℕ} {xs : α → List ℕ} (h1 : Poly q) (h2 : Poly xs) :
    Poly (fun x => sumM (q x) (xs x)) := Poly.comp (f := fun p : ℕ × List ℕ => sumM p.1 p.2) pa_sumM_base (Poly.pair h1 h2)
@[fun_prop] theorem poly_prodM {α : Type} [Coding α] {q : α → ℕ} {xs : α → List ℕ} (h1 : Poly q) (h2 : Poly xs) :
    Poly (fun x => prodM (q x) (xs x)) := Poly.comp (f := fun p : ℕ × List ℕ => prodM p.1 p.2) pa_prodM_base (Poly.pair h1 h2)

theorem pa_pw_base : Poly (fun p : List Unit × ℕ × ℕ × ℕ => pw p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold pw
  refine FptBridge.poly_foldl (op := fun (p : List Unit × ℕ × ℕ × ℕ) acc (_ : ℕ) => acc * p.2.2.1 % md p.2.1)
    (xs := fun p => rng p.1 p.2.2.2) (g0 := fun p => 1 % md p.2.1) (by fun_prop) (by fun_prop)
    (by fun_prop) (Polynomial.X + 1) ?_
  intro a pre suf _
  have h := pa_foldl_lt pre (fun acc (_ : ℕ) => acc * a.2.2.1 % md a.2.1) (md a.2.1) _ (pa_mod_lt 1 a.2.1)
    (fun _ _ => pa_mod_lt _ _)
  have h1 := pa_size_lt_md h
  rw [pa_enc_nat]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, pa_enc_pair, pa_enc_nat]
  omega

@[fun_prop] theorem poly_pw {α : Type} [Coding α] {pad : α → List Unit} {q a e : α → ℕ} (h0 : Poly pad) (h1 : Poly q)
    (h2 : Poly a) (h3 : Poly e) : Poly (fun x => pw (pad x) (q x) (a x) (e x)) :=
  Poly.comp (f := fun p : List Unit × ℕ × ℕ × ℕ => pw p.1 p.2.1 p.2.2.1 p.2.2.2) pa_pw_base (Poly.pair h0 (Poly.pair h1 (Poly.pair h2 h3)))

theorem pa_inv_base : Poly (fun p : List Unit × ℕ × ℕ => inv p.1 p.2.1 p.2.2) := by
  unfold inv
  exact Poly.list_head_comp 0 (Poly.list_filter
    (f := fun (p : List Unit × ℕ × ℕ) (x : ℕ) => decide (x * p.2.2 % md p.2.1 = 1 % md p.2.1))
    (by fun_prop) (by fun_prop))

@[fun_prop] theorem poly_inv {α : Type} [Coding α] {pad : α → List Unit} {q a : α → ℕ} (h0 : Poly pad) (h1 : Poly q)
    (h2 : Poly a) : Poly (fun x => inv (pad x) (q x) (a x)) :=
  Poly.comp (f := fun p : List Unit × ℕ × ℕ => inv p.1 p.2.1 p.2.2) pa_inv_base (Poly.pair h0 (Poly.pair h1 h2))

theorem pa_dfac_base : Poly (fun p : List Unit × ℕ × ℕ => dfac p.1 p.2.1 p.2.2) := by
  unfold dfac
  refine FptBridge.poly_foldl_grow (op := fun (p : List Unit × ℕ × ℕ) acc t => acc * (p.2.1 - t))
    (xs := fun p => rng p.1 p.2.2) (g0 := fun _ => 1) (by fun_prop) (by fun_prop) (by fun_prop)
    0 Polynomial.X ?_
  intro a g b
  have h1 := pa_size_mul g (a.2.1 - b)
  have h2 : Nat.size (a.2.1 - b) ≤ Nat.size a.2.1 := Nat.size_le_size (Nat.sub_le _ _)
  simp only [Polynomial.eval_X, pa_enc_pair, pa_enc_nat]
  omega

theorem pa_fac_base : Poly (fun p : List Unit × ℕ => fac p.1 p.2) := by
  unfold fac
  refine FptBridge.poly_foldl_grow (op := fun (_ : List Unit × ℕ) acc t => acc * (t + 1))
    (xs := fun p => rng p.1 p.2) (g0 := fun _ => 1) (by fun_prop) (by fun_prop) (by fun_prop)
    1 0 ?_
  intro a g b
  have h1 := pa_size_mul g (b + 1)
  have h2 := pa_size_succ b
  simp only [Polynomial.eval_zero, pa_enc_nat]
  omega

@[fun_prop] theorem poly_dfac {α : Type} [Coding α] {pad : α → List Unit} {u s : α → ℕ} (h0 : Poly pad) (h1 : Poly u)
    (h2 : Poly s) : Poly (fun x => dfac (pad x) (u x) (s x)) :=
  Poly.comp (f := fun p : List Unit × ℕ × ℕ => dfac p.1 p.2.1 p.2.2) pa_dfac_base (Poly.pair h0 (Poly.pair h1 h2))
@[fun_prop] theorem poly_fac {α : Type} [Coding α] {pad : α → List Unit} {s : α → ℕ} (h0 : Poly pad) (h1 : Poly s) :
    Poly (fun x => fac (pad x) (s x)) :=
  Poly.comp (f := fun p : List Unit × ℕ => fac p.1 p.2) pa_fac_base (Poly.pair h0 h1)
@[fun_prop] theorem poly_chs {α : Type} [Coding α] {pad : α → List Unit} {q u s : α → ℕ} (h0 : Poly pad) (h1 : Poly q)
    (h2 : Poly u) (h3 : Poly s) : Poly (fun x => chs (pad x) (q x) (u x) (s x)) := by
  unfold chs; fun_prop

theorem pa_sign : Poly (fun z : ℤ => decide (z < 0)) := Poly.of_program PolyProgram.intSign
theorem pa_natAbs : Poly (fun z : ℤ => z.natAbs) := Poly.of_program PolyProgram.intAbs

theorem pa_zres_base : Poly (fun p : ℕ × ℤ => zres p.1 p.2) := by
  unfold zres
  exact Poly.ite_prop (p := fun p : ℕ × ℤ => p.2 < 0) (Poly.comp pa_sign Poly.snd)
    (poly_nm Poly.fst (Poly.comp pa_natAbs Poly.snd))
    (poly_nat_mod (Poly.comp pa_natAbs Poly.snd) (poly_md Poly.fst))

@[fun_prop] theorem poly_zres {α : Type} [Coding α] {q : α → ℕ} {z : α → ℤ} (h1 : Poly q) (h2 : Poly z) :
    Poly (fun x => zres (q x) (z x)) := Poly.comp (f := fun p : ℕ × ℤ => zres p.1 p.2) pa_zres_base (Poly.pair h1 h2)

@[fun_prop] theorem poly_vecs {α : Type} [Coding α] (t : ℕ) {xs : α → List ℕ} (h : Poly xs) :
    Poly (fun x => vecs (xs x) t) := by
  induction t with
  | zero => simp only [vecs]; exact Automatic.Poly.const _
  | succ t ih =>
    simp only [vecs]
    exact Poly.list_flatMap (f := fun x a => (vecs (xs x) t).map (fun v => a :: v))
      (Poly.list_map (f := fun (p : α × ℕ) v => p.2 :: v) (as := fun p => vecs (xs p.1) t)
        (Poly.comp Poly.list_cons (Poly.pair (Poly.comp Poly.snd Poly.fst) Poly.snd))
        (Poly.comp (f := fun x => vecs (xs x) t) ih Poly.fst)) h

theorem pa_ne_eq (a b : ℕ) : decide (a ≠ b) = !decide (a = b) := by simp

theorem pa_leq_eq (a b : List ℕ) : leq a b =
    (decide (a.length = b.length) && ((a.zip b).filter (fun p => !decide (p.1 = p.2))).isEmpty) := by
  unfold leq; simp only [pa_ne_eq]

theorem pa_leq_base : Poly (fun p : List ℕ × List ℕ => leq p.1 p.2) := by
  simp only [pa_leq_eq]
  refine Poly.comp Poly.bool_and (Poly.pair
    (Poly.nat_eq_comp (Poly.comp Poly.list_length Poly.fst) (Poly.comp Poly.list_length Poly.snd)) ?_)
  exact Poly.comp Poly.list_empty (Poly.list_filter
    (f := fun (_ : List ℕ × List ℕ) (q : ℕ × ℕ) => !decide (q.1 = q.2)) (by fun_prop) (by fun_prop))

@[fun_prop] theorem poly_leq {α : Type} [Coding α] {a b : α → List ℕ} (h1 : Poly a) (h2 : Poly b) :
    Poly (fun x => leq (a x) (b x)) := Poly.comp (f := fun p : List ℕ × List ℕ => leq p.1 p.2) pa_leq_base (Poly.pair h1 h2)

theorem pa_lookup_base : Poly (fun p : List (List ℕ × ℤ) × List ℕ => lookup p.1 p.2) := by
  unfold lookup
  have h : Poly (fun p : List (List ℕ × ℤ) × List ℕ =>
      ((p.1.filter (fun e => leq e.1 p.2)).head?.getD ([], 0))) :=
    Poly.list_head_comp ([], 0) (Poly.list_filter
      (f := fun (p : List (List ℕ × ℤ) × List ℕ) (e : List ℕ × ℤ) => leq e.1 p.2)
      (poly_leq (Poly.comp Poly.fst Poly.snd) (Poly.comp Poly.snd Poly.fst)) Poly.fst)
  exact Poly.comp (f := Prod.snd) Poly.snd h

@[fun_prop] theorem poly_lookup {α : Type} [Coding α] {tab : α → List (List ℕ × ℤ)} {key : α → List ℕ} (h1 : Poly tab)
    (h2 : Poly key) : Poly (fun x => lookup (tab x) (key x)) := Poly.comp (f := fun p : List (List ℕ × ℤ) × List ℕ => lookup p.1 p.2) pa_lookup_base (Poly.pair h1 h2)

end RSLDAlg
end

section
namespace RSLDAlg
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

theorem pb_foldl_inv {α β γ : Type} [Coding α] [Coding β] [Coding γ]
    {op : α → γ → β → γ} {xs : α → List β} {g0 : α → γ}
    (hop : Poly (fun p : α × (γ × β) => op p.1 p.2.1 p.2.2))
    (hxs : Poly xs) (hg : Poly g0)
    (I : α → ℕ → γ → Prop) (h0 : ∀ a, I a 0 (g0 a))
    (hstep : ∀ a k g b, I a k g → b ∈ xs a → I a (k + 1) (op a g b))
    (B : Polynomial ℕ)
    (hB : ∀ a k g, I a k g → k ≤ (xs a).length → (enc g).length ≤ B.eval (enc a).length) :
    Poly (fun a => (xs a).foldl (op a) (g0 a)) := by
  apply FptBridge.poly_foldl hop hxs hg B
  intro a pre suf hps
  have key : ∀ (l : List β) (g : γ) (k : ℕ), (∀ b ∈ l, b ∈ xs a) → I a k g →
      I a (k + l.length) (l.foldl (op a) g) := by
    intro l
    induction l with
    | nil => intro g k _ h; simpa using h
    | cons b l ih =>
      intro g k hl h
      simp only [List.foldl_cons, List.length_cons]
      have := ih (op a g b) (k + 1) (fun b' hb' => hl b' (by simp [hb']))
        (hstep a k g b h (hl b (by simp)))
      rwa [show k + 1 + l.length = k + (l.length + 1) by omega] at this
  apply hB a pre.length
  · simpa using key pre (g0 a) 0 (fun b hb => by rw [hps]; exact List.mem_append_left _ hb) (h0 a)
  · rw [hps]; simp

theorem pb_enc_nat (x : ℕ) : (enc x).length = x.size := Nat.size_eq_bits_len x

theorem pb_enc_pair {β γ : Type} [Coding β] [Coding γ] (x : β × γ) :
    (enc x).length = 2 * (enc x.1).length + 1 + (enc x.2).length :=
  encodePair_length _ _ x

theorem pb_enc_fst {β γ : Type} [Coding β] [Coding γ] (x : β × γ) :
    (enc x.1).length ≤ (enc x).length := by rw [pb_enc_pair]; omega

theorem pb_enc_snd {β γ : Type} [Coding β] [Coding γ] (x : β × γ) :
    (enc x.2).length ≤ (enc x).length := by rw [pb_enc_pair]; omega

theorem pb_enc_list_le {β : Type} [Coding β] (l : List β) (S : ℕ)
    (h : ∀ v ∈ l, (enc v).length ≤ S) : (enc l).length ≤ l.length * (2 * S + 1) :=
  EncodedList.length_bound enc l S h

theorem pb_enc_list_length {β : Type} [Coding β] (l : List β) : l.length ≤ (enc l).length :=
  EncodedList.length_le enc l

theorem pb_enc_list_mem {β : Type} [Coding β] (l : List β) (v : β) (h : v ∈ l) :
    (enc v).length ≤ (enc l).length :=
  EncodedList.member_length enc l v h

theorem pb_size_le_self (x : ℕ) : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self

theorem pb_size_md (q : ℕ) : (md q).size ≤ q.size + 1 := by
  unfold md; split_ifs
  · simp [Nat.size_one]
  · omega

theorem pb_size_lt_md {q v : ℕ} (h : v < md q) : v.size ≤ q.size + 1 :=
  (Nat.size_le_size h.le).trans (pb_size_md q)

theorem pb_size_add (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  rw [pow_succ, pow_add]
  have h1 : 1 ≤ 2 ^ a.size := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ b.size := Nat.one_le_two_pow
  nlinarith

theorem pb_sum_closed : Poly (fun l : List ℕ => l.foldl (· + ·) 0) := by
  have := FptBridge.poly_foldl_grow (α := List ℕ) (β := ℕ) (γ := ℕ) (op := fun _ g b => g + b)
    (xs := fun l => l) (g0 := fun _ => 0) (by fun_prop) (by fun_prop) (by fun_prop) 1 0
    (by intro a g b; simp only [pb_enc_nat, Polynomial.eval_zero]; have := pb_size_add g b; omega)
  exact this

@[fun_prop] theorem pb_sum {α : Type} [Coding α] {l : α → List ℕ} (h : Poly l) :
    Poly (fun x => (l x).foldl (· + ·) 0) := Poly.comp pb_sum_closed h

end RSLDAlg

namespace RSLDAlg
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem pb_range_len {α β : Type} [Coding α] [Coding β] [Inhabited β] {l : α → List β}
    (h : Poly l) : Poly (fun x => List.range (l x).length) := Poly.comp (f := fun xs : List β => List.range xs.length) Poly.list_indices h

@[fun_prop] theorem pb_Kof (P : Params) {α : Type} [Coding α] [Inhabited α] {n : α → ℕ} (h : Poly n) :
    Poly (fun x => Kof P (n x)) := by unfold Kof; fun_prop

@[fun_prop] theorem pb_Aof (P : Params) {α : Type} [Coding α] [Inhabited α] {n : α → ℕ} (h : Poly n) :
    Poly (fun x => Aof P (n x)) := by unfold Aof; fun_prop

@[fun_prop] theorem pb_Bof (P : Params) {α : Type} [Coding α] [Inhabited α] {n : α → ℕ} (h : Poly n) :
    Poly (fun x => Bof P (n x)) := by unfold Bof; fun_prop

@[fun_prop] theorem pb_wsum {α : Type} [Coding α] [Inhabited α] {l : α → List ℕ} {w : ℕ → ℕ} (hw : Poly w)
    (hl : Poly l) : Poly (fun x => wsum (l x) w) := by unfold wsum; fun_prop

@[fun_prop] theorem pb_eligible (P : Params) {α : Type} [Coding α] [Inhabited α] {K A B : α → ℕ}
    {u : α → List ℕ} (hK : Poly K) (hA : Poly A) (hB : Poly B) (hu : Poly u) :
    Poly (fun x => eligible P (K x) (A x) (B x) (u x)) := by
  unfold eligible
  have h1 : Poly (fun j : ℕ => j - 1) := by fun_prop
  have h2 : Poly (fun j : ℕ => if 2 ≤ j then 1 else 0) := by fun_prop
  fun_prop

@[fun_prop] theorem pb_mons (P : Params) {α : Type} [Coding α] [Inhabited α] {pad : α → List Unit}
    {n : α → ℕ} (hp : Poly pad) (hn : Poly n) : Poly (fun x => mons P (pad x) (n x)) := by
  unfold mons; fun_prop

end RSLDAlg

namespace RSLDAlg
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem pb_axpy {α : Type} [Coding α] [Inhabited α] {q a : α → ℕ} {u v : α → List ℕ}
    (hq : Poly q) (ha : Poly a) (hu : Poly u) (hv : Poly v) :
    Poly (fun x => axpy (q x) (a x) (u x) (v x)) := by
  unfold axpy; fun_prop

@[fun_prop] theorem pb_scaleV {α : Type} [Coding α] [Inhabited α] {q a : α → ℕ} {u : α → List ℕ}
    (hq : Poly q) (ha : Poly a) (hu : Poly u) :
    Poly (fun x => scaleV (q x) (a x) (u x)) := by
  unfold scaleV; fun_prop

end RSLDAlg

namespace RSLDAlg
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

theorem pb_drop_closed (k : ℕ) : Poly (fun l : List ℕ => l.drop k) := by
  induction k with
  | zero => exact (Poly.identity : Poly (id : List ℕ → List ℕ))
  | succ k ih =>
    have : (fun l : List ℕ => l.drop (k + 1)) = fun l => (l.drop k).tail := by
      funext l; rw [List.tail_drop]
    rw [this]; exact Poly.comp Poly.list_tail ih

@[fun_prop] theorem pb_drop {α : Type} [Coding α] (k : ℕ) {l : α → List ℕ} (h : Poly l) :
    Poly (fun x => (l x).drop k) := Poly.comp (pb_drop_closed k) h

theorem pb_range_filter (k n : ℕ) :
    (List.range n).filter (fun i => decide (i < k)) = List.range (min k n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : n < k
    · rw [show min k (n + 1) = min k n + 1 by omega, List.range_succ, show min k n = n by omega]
      simp [h]
    · rw [show min k (n + 1) = min k n by omega]
      simp [h]

theorem pb_take_eq (k : ℕ) (l : List ℕ) :
    l.take k = ((List.range l.length).filter (fun i => decide (i < k))).map (fun i => l[i]?.getD 0) := by
  have hr := pb_range_filter k l.length
  rw [hr]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]
    simp only [List.length_take] at h1
    rw [List.getElem?_eq_getElem (by omega)]
    rfl

@[fun_prop] theorem pb_take {α : Type} [Coding α] [Inhabited α] (k : ℕ) {l : α → List ℕ} (h : Poly l) :
    Poly (fun x => (l x).take k) := by
  simp only [pb_take_eq]
  fun_prop

@[fun_prop] theorem pb_entry (P : Params) {α : Type} [Coding α] [Inhabited α] {pad : α → List Unit}
    {q a y : α → ℕ} {e u : α → List ℕ} (hp : Poly pad) (hq : Poly q) (ha : Poly a) (hy : Poly y)
    (he : Poly e) (hu : Poly u) : Poly (fun x => entry P (pad x) (q x) (a x) (y x) (e x) (u x)) := by
  unfold entry; fun_prop

end RSLDAlg

namespace RSLDAlg
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem pb_rows (P : Params) {α : Type} [Coding α] [Inhabited α] {pad : α → List Unit}
    {q : α → ℕ} {as ys : α → List ℕ} {ms : α → List (List ℕ)} (hp : Poly pad) (hq : Poly q)
    (ha : Poly as) (hy : Poly ys) (hm : Poly ms) :
    Poly (fun x => rows P (pad x) (q x) (as x) (ys x) (ms x)) := by
  unfold rows
  apply Poly.list_flatMap _ (by fun_prop)
  apply Poly.list_map _ (Automatic.Poly.const _)
  apply Poly.list_map _ (by fun_prop)
  fun_prop

end RSLDAlg

namespace RSLDAlg
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem pb_succ_closed : Poly Nat.succ := by
  have : Poly (fun n : ℕ => n + 1) := by fun_prop
  exact this

@[fun_prop] theorem pb_ne {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x ≠ g x)) := by
  have : Poly (fun x => !decide (f x = g x)) := by fun_prop
  simpa only [decide_not] using this

theorem pb_enc_natlist (l : List ℕ) (L S : ℕ) (hl : l.length ≤ L) (hS : ∀ v ∈ l, v.size ≤ S) :
    (enc l).length ≤ L * (2 * S + 1) :=
  (pb_enc_list_le l S (fun v hv => by rw [pb_enc_nat]; exact hS v hv)).trans
    (Nat.mul_le_mul_right _ hl)

theorem pb_axpy_length (q a : ℕ) (u v : List ℕ) : (axpy q a u v).length ≤ v.length := by
  unfold axpy; simp

theorem pb_axpy_lt (q a : ℕ) (u v : List ℕ) : ∀ w ∈ axpy q a u v, w < md q := by
  unfold axpy; intro w hw
  simp only [List.mem_map] at hw
  obtain ⟨p, -, rfl⟩ := hw
  exact Nat.mod_lt _ (by unfold md; split_ifs <;> omega)

theorem pb_reduceRow_inv (q : ℕ) (piv : List (ℕ × List ℕ)) (r : List ℕ) :
    ∀ (pre : List (ℕ × List ℕ)) (g : List ℕ), g.length ≤ r.length → (∀ v ∈ g, v ∈ r ∨ v < md q) →
      (pre.foldl (fun r pr => axpy q (r[pr.1]?.getD 0) pr.2 r) g).length ≤ r.length ∧
      ∀ v ∈ pre.foldl (fun r pr => axpy q (r[pr.1]?.getD 0) pr.2 r) g, v ∈ r ∨ v < md q := by
  intro pre
  induction pre with
  | nil => intro g h1 h2; exact ⟨h1, h2⟩
  | cons pr pre ih =>
    intro g h1 h2
    simp only [List.foldl_cons]
    exact ih _ ((pb_axpy_length _ _ _ _).trans h1) (fun v hv => Or.inr (pb_axpy_lt _ _ _ _ v hv))

theorem pb_reduceRow_length (q : ℕ) (piv : List (ℕ × List ℕ)) (r : List ℕ) :
    (reduceRow q piv r).length ≤ r.length :=
  (pb_reduceRow_inv q piv r piv r le_rfl (fun v hv => Or.inl hv)).1

theorem pb_reduceRow_closed :
    Poly (fun x : ℕ × (List (ℕ × List ℕ) × List ℕ) => reduceRow x.1 x.2.1 x.2.2) := by
  unfold reduceRow
  apply pb_foldl_inv (α := ℕ × (List (ℕ × List ℕ) × List ℕ)) (γ := List ℕ) (β := ℕ × List ℕ)
    (op := fun a g pr => axpy a.1 (g[pr.1]?.getD 0) pr.2 g)
    (xs := fun a => a.2.1) (g0 := fun a => a.2.2) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun a _ g => g.length ≤ a.2.2.length ∧ ∀ v ∈ g, v ∈ a.2.2 ∨ v < md a.1)
    (fun a => ⟨le_rfl, fun v hv => Or.inl hv⟩)
    (fun a k g b h _ => ⟨(pb_axpy_length _ _ _ _).trans h.1,
      fun v hv => Or.inr (pb_axpy_lt _ _ _ _ v hv)⟩)
    (Polynomial.X * (2 * Polynomial.X + 3))
  intro a k g h _
  have hq : (enc a.1).length ≤ (enc a).length := pb_enc_fst a
  have hr : (enc a.2.2).length ≤ (enc a).length :=
    (pb_enc_snd a.2).trans (pb_enc_snd a)
  rw [pb_enc_nat] at hq
  have hlen : g.length ≤ (enc a).length :=
    h.1.trans ((pb_enc_list_length a.2.2).trans hr)
  have := pb_enc_natlist g (enc a).length ((enc a).length + 1) hlen (fun v hv => by
    rcases h.2 v hv with hv | hv
    · have := pb_enc_list_mem a.2.2 v hv
      rw [pb_enc_nat] at this; omega
    · have := pb_size_lt_md hv; omega)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_ofNat]
  nlinarith

@[fun_prop] theorem pb_reduceRow {α : Type} [Coding α] {q : α → ℕ} {piv : α → List (ℕ × List ℕ)}
    {r : α → List ℕ} (hq : Poly q) (hp : Poly piv) (hr : Poly r) :
    Poly (fun x => reduceRow (q x) (piv x) (r x)) :=
  Poly.comp pb_reduceRow_closed (Poly.pair hq (Poly.pair hp hr))

@[fun_prop] theorem pb_inv {α : Type} [Coding α] {pad : α → List Unit} {q a : α → ℕ}
    (h0 : Poly pad) (h1 : Poly q) (h2 : Poly a) : Poly (fun x => inv (pad x) (q x) (a x)) :=
  poly_inv h0 h1 h2

@[fun_prop] theorem pb_gaussStep {α : Type} [Coding α] [Inhabited α] {pad : α → List Unit}
    {q : α → ℕ} {piv : α → List (ℕ × List ℕ)} {r : α → List ℕ} (h0 : Poly pad) (hq : Poly q)
    (hp : Poly piv) (hr : Poly r) :
    Poly (fun x => gaussStep (pad x) (q x) (piv x) (r x)) := by
  unfold gaussStep
  dsimp only
  fun_prop

end RSLDAlg

namespace RSLDAlg
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

theorem pb_md_pos (q : ℕ) : 0 < md q := by unfold md; split_ifs <;> omega

theorem pb_gaussStep_inv (pad : List Unit) (q : ℕ) (piv : List (ℕ × List ℕ)) (r : List ℕ) (W : ℕ)
    (hr : r.length ≤ W)
    (h : ∀ pr ∈ piv, pr.1 < W ∧ pr.2.length ≤ W ∧ ∀ v ∈ pr.2, v < md q) :
    (gaussStep pad q piv r).length ≤ piv.length + 1 ∧
    ∀ pr ∈ gaussStep pad q piv r, pr.1 < W ∧ pr.2.length ≤ W ∧ ∀ v ∈ pr.2, v < md q := by
  have hlen := pb_reduceRow_length q piv r
  unfold gaussStep
  dsimp only
  split_ifs with hp
  · refine ⟨by simp, ?_⟩
    intro pr hpr
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hpr
    rcases hpr with ⟨pr0, hpr0, rfl⟩ | rfl
    · obtain ⟨h1, h2, -⟩ := h pr0 hpr0
      exact ⟨h1, (pb_axpy_length _ _ _ _).trans h2, pb_axpy_lt _ _ _ _⟩
    · refine ⟨by omega, by unfold scaleV; simp; omega, ?_⟩
      intro v hv
      unfold scaleV at hv
      simp only [List.mem_map] at hv
      obtain ⟨b, -, rfl⟩ := hv
      exact Nat.mod_lt _ (pb_md_pos q)
  · exact ⟨by omega, h⟩

theorem pb_gauss_closed :
    Poly (fun x : List Unit × (ℕ × List (List ℕ)) => gauss x.1 x.2.1 x.2.2) := by
  unfold gauss
  apply pb_foldl_inv (α := List Unit × (ℕ × List (List ℕ))) (γ := List (ℕ × List ℕ))
    (β := List ℕ) (op := fun a piv r => gaussStep a.1 a.2.1 piv r)
    (xs := fun a => a.2.2) (g0 := fun _ => []) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun a k piv => piv.length ≤ k ∧ ∀ pr ∈ piv, pr.1 < (enc a.2.2).length ∧
      pr.2.length ≤ (enc a.2.2).length ∧ ∀ v ∈ pr.2, v < md a.2.1)
    (fun a => ⟨by simp, by simp⟩)
    (fun a k g b h hb => by
      have hb' : b.length ≤ (enc a.2.2).length :=
        (pb_enc_list_length b).trans (pb_enc_list_mem _ _ hb)
      obtain ⟨h1, h2⟩ := pb_gaussStep_inv a.1 a.2.1 g b _ hb' h.2
      exact ⟨by omega, h2⟩)
    (Polynomial.X * (2 * (2 * Polynomial.X + 1 + Polynomial.X * (2 * Polynomial.X + 3)) + 1))
  intro a k g h hk
  set N := (enc a).length
  have hq : (enc a.2.1).length ≤ N := (pb_enc_fst a.2).trans (pb_enc_snd a)
  have hM : (enc a.2.2).length ≤ N := (pb_enc_snd a.2).trans (pb_enc_snd a)
  rw [pb_enc_nat] at hq
  have hg : g.length ≤ N := h.1.trans (hk.trans ((pb_enc_list_length _).trans hM))
  have hS : ∀ pr ∈ g, (enc pr).length ≤ 2 * N + 1 + N * (2 * N + 3) := by
    intro pr hpr
    obtain ⟨h1, h2, h3⟩ := h.2 pr hpr
    rw [pb_enc_pair, pb_enc_nat]
    have e1 : pr.1.size ≤ N := (pb_size_le_self _).trans (by omega)
    have e2 := pb_enc_natlist pr.2 N (N + 1) (h2.trans hM) (fun v hv => by
      have := pb_size_lt_md (h3 v hv); omega)
    have e3 : N * (2 * (N + 1) + 1) = N * (2 * N + 3) := by ring
    omega
  have := (pb_enc_list_le g _ hS).trans (Nat.mul_le_mul_right _ hg)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_ofNat,
    Polynomial.eval_one]
  exact this

@[fun_prop] theorem pb_gauss {α : Type} [Coding α] {pad : α → List Unit} {q : α → ℕ}
    {M : α → List (List ℕ)} (h0 : Poly pad) (hq : Poly q) (hM : Poly M) :
    Poly (fun x => gauss (pad x) (q x) (M x)) :=
  Poly.comp (f := fun y : List Unit × (ℕ × List (List ℕ)) => gauss y.1 y.2.1 y.2.2)
    (g := fun x => (pad x, (q x, M x))) pb_gauss_closed (Poly.pair h0 (Poly.pair hq hM))

@[fun_prop] theorem pb_kernelVec {α : Type} [Coding α] [Inhabited α] {q : α → ℕ}
    {ms : α → List (List ℕ)} {piv : α → List (ℕ × List ℕ)} (hq : Poly q) (hm : Poly ms)
    (hp : Poly piv) : Poly (fun x => kernelVec (q x) (ms x).length (piv x)) := by
  unfold kernelVec
  dsimp only
  fun_prop

theorem poly_interpQ (P : Params) :
    Poly (fun x : List Unit × ℕ × ℕ × List ℕ × List ℕ =>
      interpQ P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold interpQ
  dsimp only
  fun_prop

end RSLDAlg
end

section
namespace RSLDAlg
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

@[fun_prop] theorem pb_derivE {α : Type} [Coding α] [Inhabited α] {pad : α → List Unit} {q : α → ℕ}
    {e : α → List ℕ} {G : α → List (List ℕ × ℕ)} (h0 : Poly pad) (hq : Poly q) (he : Poly e)
    (hG : Poly G) : Poly (fun x => derivE (pad x) (q x) (e x) (G x)) := by
  unfold derivE; fun_prop

@[fun_prop] theorem pb_unitV {α : Type} [Coding α] [Inhabited α] (d : ℕ) {j : α → ℕ} (hj : Poly j) :
    Poly (fun x => unitV d (j x)) := by
  unfold unitV; fun_prop

@[fun_prop] theorem pb_evalAt {α : Type} [Coding α] [Inhabited α] {pad : α → List Unit} {q : α → ℕ}
    {G : α → List (List ℕ × ℕ)} {a : α → ℕ} {zs : α → List ℕ} (h0 : Poly pad) (hq : Poly q)
    (hG : Poly G) (ha : Poly a) (hz : Poly zs) : Poly (fun x => evalAt (pad x) (q x) (G x) (a x) (zs x)) := by
  unfold evalAt; fun_prop

@[fun_prop] theorem pb_tmul {α : Type} [Coding α] [Inhabited α] {pad : α → List Unit} {q L : α → ℕ}
    {a b : α → List ℕ} (h0 : Poly pad) (hq : Poly q) (hL : Poly L) (ha : Poly a) (hb : Poly b) :
    Poly (fun x => tmul (pad x) (q x) (L x) (a x) (b x)) := by
  unfold tmul; fun_prop

@[fun_prop] theorem pb_tone {α : Type} [Coding α] [Inhabited α] {pad : α → List Unit} {q L : α → ℕ}
    (h0 : Poly pad) (hq : Poly q) (hL : Poly L) : Poly (fun x => tone (pad x) (q x) (L x)) := by
  unfold tone; fun_prop

@[fun_prop] theorem pb_thasse {α : Type} [Coding α] [Inhabited α] {pad : α → List Unit} {q L l : α → ℕ}
    {f : α → List ℕ} (h0 : Poly pad) (hq : Poly q) (hL : Poly L) (hl : Poly l) (hf : Poly f) :
    Poly (fun x => thasse (pad x) (q x) (L x) (l x) (f x)) := by
  unfold thasse; fun_prop

@[fun_prop] theorem pb_tshift {α : Type} [Coding α] [Inhabited α] {pad : α → List Unit}
    {q L a u : α → ℕ} (h0 : Poly pad) (hq : Poly q) (hL : Poly L) (ha : Poly a) (hu : Poly u) :
    Poly (fun x => tshift (pad x) (q x) (L x) (a x) (u x)) := by
  unfold tshift; fun_prop

@[fun_prop] theorem pb_tadd {α : Type} [Coding α] [Inhabited α] {q : α → ℕ} {a b : α → List ℕ}
    (hq : Poly q) (ha : Poly a) (hb : Poly b) : Poly (fun x => tadd (q x) (a x) (b x)) := by
  unfold tadd; fun_prop

def pbRes (pad : List Unit) (q : ℕ) (l : List ℕ) : Prop := l.length ≤ pad.length ∧ ∀ v ∈ l, v < md q

theorem pb_rng_length (pad : List Unit) (s : ℕ) : (rng pad s).length ≤ pad.length := by
  unfold rng; exact (List.length_filter_le _ _).trans (by simp)

theorem pb_sumM_lt (q : ℕ) (xs : List ℕ) : sumM q xs < md q := by
  unfold sumM
  have : ∀ (l : List ℕ) (s : ℕ), s < md q → l.foldl (fun s x => (s + x) % md q) s < md q := by
    intro l; induction l with
    | nil => intro s h; exact h
    | cons a l ih => intro s _; exact ih _ (Nat.mod_lt _ (pb_md_pos q))
  exact this xs 0 (pb_md_pos q)

theorem pb_tmul_res (pad : List Unit) (q L : ℕ) (a b : List ℕ) : pbRes pad q (tmul pad q L a b) := by
  unfold tmul pbRes
  refine ⟨by simpa using pb_rng_length pad L, ?_⟩
  intro v hv; simp only [List.mem_map] at hv; obtain ⟨s, -, rfl⟩ := hv; exact pb_sumM_lt _ _

theorem pb_tone_res (pad : List Unit) (q L : ℕ) : pbRes pad q (tone pad q L) := by
  unfold tone pbRes
  refine ⟨by simpa using pb_rng_length pad L, ?_⟩
  intro v hv; simp only [List.mem_map] at hv; obtain ⟨s, -, rfl⟩ := hv
  split_ifs
  · exact Nat.mod_lt _ (pb_md_pos q)
  · exact pb_md_pos q

theorem pb_tshift_res (pad : List Unit) (q L a u : ℕ) : pbRes pad q (tshift pad q L a u) := by
  unfold tshift pbRes
  refine ⟨by simpa using pb_rng_length pad L, ?_⟩
  intro v hv; simp only [List.mem_map] at hv; obtain ⟨s, -, rfl⟩ := hv
  exact Nat.mod_lt _ (pb_md_pos q)

theorem pb_tadd_res (pad : List Unit) (q : ℕ) (a b : List ℕ) (ha : pbRes pad q a) :
    pbRes pad q (tadd q a b) := by
  unfold tadd pbRes
  refine ⟨by have := ha.1; simp; omega, ?_⟩
  intro v hv; simp only [List.mem_map] at hv; obtain ⟨s, -, rfl⟩ := hv
  exact Nat.mod_lt _ (pb_md_pos q)

theorem pb_res_enc (pad : List Unit) (q N : ℕ) (l : List ℕ) (h : pbRes pad q l)
    (hp : (enc pad).length ≤ N) (hq : (enc q).length ≤ N) : (enc l).length ≤ N * (2 * N + 3) := by
  rw [pb_enc_nat] at hq
  have := pb_enc_natlist l N (N + 1) (h.1.trans ((pb_enc_list_length pad).trans hp))
    (fun v hv => by have := pb_size_lt_md (h.2 v hv); omega)
  have e : N * (2 * (N + 1) + 1) = N * (2 * N + 3) := by ring
  omega

end RSLDAlg

namespace RSLDAlg
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

theorem pb_tpow_closed :
    Poly (fun c : List Unit × (ℕ × (ℕ × (List ℕ × ℕ))) => tpow c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2) := by
  unfold tpow
  apply pb_foldl_inv (α := List Unit × (ℕ × (ℕ × (List ℕ × ℕ)))) (γ := List ℕ) (β := ℕ)
    (op := fun c acc _ => tmul c.1 c.2.1 c.2.2.1 acc c.2.2.2.1)
    (xs := fun c => rng c.1 c.2.2.2.2) (g0 := fun c => tone c.1 c.2.1 c.2.2.1)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun c _ acc => pbRes c.1 c.2.1 acc) (fun c => pb_tone_res _ _ _)
    (fun c k g b _ _ => pb_tmul_res _ _ _ _ _) (Polynomial.X * (2 * Polynomial.X + 3))
  intro c k g h _
  have := pb_res_enc c.1 c.2.1 (enc c).length g h (pb_enc_fst c)
    ((pb_enc_fst c.2).trans (pb_enc_snd c))
  simpa only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_ofNat]
    using this

@[fun_prop] theorem pb_tpow {α : Type} [Coding α] {pad : α → List Unit} {q L : α → ℕ}
    {a : α → List ℕ} {e : α → ℕ} (h0 : Poly pad) (hq : Poly q) (hL : Poly L) (ha : Poly a)
    (he : Poly e) : Poly (fun x => tpow (pad x) (q x) (L x) (a x) (e x)) :=
  Poly.comp (f := fun c : List Unit × (ℕ × (ℕ × (List ℕ × ℕ))) => tpow c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2)
    (g := fun x => (pad x, (q x, (L x, (a x, e x))))) pb_tpow_closed (by fun_prop)

def pbInner (pad : List Unit) (q d L a : ℕ) (f : List ℕ) (t : List ℕ × ℕ) : List ℕ :=
  ((List.range (d + 1)).zip t.1.tail).foldl
    (fun pr p => tmul pad q L pr (tpow pad q L (thasse pad q L p.1 f) p.2))
    (tshift pad q L a (t.1.head?.getD 0))

theorem pb_inner_closed (d : ℕ) :
    Poly (fun c : List Unit × (ℕ × (ℕ × (ℕ × (List ℕ × (List ℕ × ℕ))))) =>
      pbInner c.1 c.2.1 d c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) := by
  unfold pbInner
  apply pb_foldl_inv (α := List Unit × (ℕ × (ℕ × (ℕ × (List ℕ × (List ℕ × ℕ)))))) (γ := List ℕ)
    (β := ℕ × ℕ)
    (op := fun c pr p => tmul c.1 c.2.1 c.2.2.1 pr (tpow c.1 c.2.1 c.2.2.1
      (thasse c.1 c.2.1 c.2.2.1 p.1 c.2.2.2.2.1) p.2))
    (xs := fun c => (List.range (d + 1)).zip c.2.2.2.2.2.1.tail)
    (g0 := fun c => tshift c.1 c.2.1 c.2.2.1 c.2.2.2.1 (c.2.2.2.2.2.1.head?.getD 0))
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun c _ acc => pbRes c.1 c.2.1 acc) (fun c => pb_tshift_res _ _ _ _ _)
    (fun c k g b _ _ => pb_tmul_res _ _ _ _ _) (Polynomial.X * (2 * Polynomial.X + 3))
  intro c k g h _
  have := pb_res_enc c.1 c.2.1 (enc c).length g h (pb_enc_fst c)
    ((pb_enc_fst c.2).trans (pb_enc_snd c))
  simpa only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_ofNat]
    using this

@[fun_prop] theorem pb_inner {α : Type} [Coding α] (d : ℕ) {pad : α → List Unit} {q L a : α → ℕ}
    {f : α → List ℕ} {t : α → List ℕ × ℕ} (h0 : Poly pad) (hq : Poly q) (hL : Poly L)
    (ha : Poly a) (hf : Poly f) (ht : Poly t) :
    Poly (fun x => pbInner (pad x) (q x) d (L x) (a x) (f x) (t x)) :=
  Poly.comp (f := fun c : List Unit × (ℕ × (ℕ × (ℕ × (List ℕ × (List ℕ × ℕ))))) =>
      pbInner c.1 c.2.1 d c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2)
    (g := fun x => (pad x, (q x, (L x, (a x, (f x, t x)))))) (pb_inner_closed d) (by fun_prop)

theorem pb_evalTrunc_eq (pad : List Unit) (q d L a : ℕ) (f : List ℕ) (G : List (List ℕ × ℕ)) :
    evalTrunc pad q d L a f G = G.foldl (fun acc t => tadd q acc
      ((pbInner pad q d L a f t).map (fun z => t.2 * z % md q))) ((rng pad L).map (fun _ => 0)) := rfl

theorem pb_evalTrunc_closed (d : ℕ) :
    Poly (fun c : List Unit × (ℕ × (ℕ × (ℕ × (List ℕ × List (List ℕ × ℕ))))) =>
      evalTrunc c.1 c.2.1 d c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) := by
  simp only [pb_evalTrunc_eq]
  apply pb_foldl_inv (α := List Unit × (ℕ × (ℕ × (ℕ × (List ℕ × List (List ℕ × ℕ)))))) (γ := List ℕ)
    (β := List ℕ × ℕ)
    (op := fun c acc t => tadd c.2.1 acc
      ((pbInner c.1 c.2.1 d c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 t).map (fun z => t.2 * z % md c.2.1)))
    (xs := fun c => c.2.2.2.2.2)
    (g0 := fun c => (rng c.1 c.2.2.1).map (fun _ => 0))
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun c _ acc => pbRes c.1 c.2.1 acc)
    (fun c => ⟨by simpa using pb_rng_length _ _, fun v hv => by
      simp only [List.mem_map] at hv; obtain ⟨_, -, rfl⟩ := hv; exact pb_md_pos _⟩)
    (fun c k g b h _ => pb_tadd_res _ _ _ _ h) (Polynomial.X * (2 * Polynomial.X + 3))
  intro c k g h _
  have := pb_res_enc c.1 c.2.1 (enc c).length g h (pb_enc_fst c)
    ((pb_enc_fst c.2).trans (pb_enc_snd c))
  simpa only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_ofNat]
    using this

@[fun_prop] theorem pb_evalTrunc {α : Type} [Coding α] (d : ℕ) {pad : α → List Unit} {q L a : α → ℕ}
    {f : α → List ℕ} {G : α → List (List ℕ × ℕ)} (h0 : Poly pad) (hq : Poly q) (hL : Poly L)
    (ha : Poly a) (hf : Poly f) (hG : Poly G) :
    Poly (fun x => evalTrunc (pad x) (q x) d (L x) (a x) (f x) (G x)) :=
  Poly.comp (f := fun c : List Unit × (ℕ × (ℕ × (ℕ × (List ℕ × List (List ℕ × ℕ))))) =>
      evalTrunc c.1 c.2.1 d c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2)
    (g := fun x => (pad x, (q x, (L x, (a x, (f x, G x)))))) (pb_evalTrunc_closed d) (by fun_prop)

end RSLDAlg

namespace RSLDAlg
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

def pbLiftF (pad : List Unit) (q d K : ℕ) (G : List (List ℕ × ℕ)) (j a : ℕ) (β : List ℕ) (b : ℕ) :
    List ℕ :=
  ((rng pad K).filter (fun i => decide (j < i))).foldl (fun f i =>
      f ++ [mm q (nm q ((evalTrunc pad q d (i - j + 1) a f G)[i - j]?.getD 0))
        (inv pad q (mm q b (chs pad q i j)))]) (β.take (j + 1))

theorem pb_liftC_eq (pad : List Unit) (q d K : ℕ) (G : List (List ℕ × ℕ)) (j a : ℕ) (β : List ℕ) :
    liftC pad q d K G j a β = (rng pad K).map (fun s => sumM q ((rng pad K).map (fun i =>
      mm q (mm q ((pbLiftF pad q d K G j a β (evalAt pad q (derivE pad q (unitV d j) G) a β))[i]?.getD 0)
        (chs pad q i s)) (pw pad q (nm q a) (i - s))))) := rfl

theorem pb_enc_snoc {β : Type} [Coding β] (l : List β) (v : β) :
    (enc (l ++ [v])).length = (enc l).length + 2 * (enc v).length + 1 := by
  show (encodeList enc (l ++ [v])).length = (encodeList enc l).length + 2 * (enc v).length + 1
  rw [EncodedList.append]
  simp [encodeList, quote_length]
  omega

@[fun_prop] theorem pb_take_var {α : Type} [Coding α] [Inhabited α] {k : α → ℕ} {l : α → List ℕ}
    (hk : Poly k) (h : Poly l) : Poly (fun x => (l x).take (k x)) := by
  simp only [pb_take_eq]
  fun_prop

theorem pb_mm_lt (q a b : ℕ) : mm q a b < md q := Nat.mod_lt _ (pb_md_pos q)

theorem pb_liftF_closed (d : ℕ) :
    Poly (fun c : List Unit × (ℕ × (ℕ × (List (List ℕ × ℕ) × (ℕ × (ℕ × (List ℕ × ℕ)))))) =>
      pbLiftF c.1 c.2.1 d c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2.1
        c.2.2.2.2.2.2.2) := by
  unfold pbLiftF
  apply FptBridge.poly_foldl_grow
    (α := List Unit × (ℕ × (ℕ × (List (List ℕ × ℕ) × (ℕ × (ℕ × (List ℕ × ℕ))))))) (γ := List ℕ)
    (β := ℕ)
    (op := fun c f i => f ++ [mm c.2.1 (nm c.2.1 ((evalTrunc c.1 c.2.1 d (i - c.2.2.2.2.1 + 1)
        c.2.2.2.2.2.1 f c.2.2.2.1)[i - c.2.2.2.2.1]?.getD 0))
        (inv c.1 c.2.1 (mm c.2.1 c.2.2.2.2.2.2.2 (chs c.1 c.2.1 i c.2.2.2.2.1)))])
    (xs := fun c => (rng c.1 c.2.2.1).filter (fun i => decide (c.2.2.2.2.1 < i)))
    (g0 := fun c => c.2.2.2.2.2.2.1.take (c.2.2.2.2.1 + 1))
    (by fun_prop) (by fun_prop) (by fun_prop) 0 (2 * Polynomial.X + 3)
  intro c g b
  rw [pb_enc_snoc, pb_enc_nat]
  have h1 := pb_size_lt_md (pb_mm_lt c.2.1 (nm c.2.1 ((evalTrunc c.1 c.2.1 d (b - c.2.2.2.2.1 + 1)
        c.2.2.2.2.2.1 g c.2.2.2.1)[b - c.2.2.2.2.1]?.getD 0))
        (inv c.1 c.2.1 (mm c.2.1 c.2.2.2.2.2.2.2 (chs c.1 c.2.1 b c.2.2.2.2.1))))
  have h2 : (enc c.2.1).length ≤ (enc c).length := (pb_enc_fst c.2).trans (pb_enc_snd c)
  rw [pb_enc_nat] at h2
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_ofNat]
  omega

@[fun_prop] theorem pb_liftF {α : Type} [Coding α] (d : ℕ) {pad : α → List Unit} {q K j a b : α → ℕ}
    {G : α → List (List ℕ × ℕ)} {β : α → List ℕ} (h0 : Poly pad) (hq : Poly q) (hK : Poly K)
    (hG : Poly G) (hj : Poly j) (ha : Poly a) (hβ : Poly β) (hb : Poly b) :
    Poly (fun x => pbLiftF (pad x) (q x) d (K x) (G x) (j x) (a x) (β x) (b x)) :=
  Poly.comp (f := fun c : List Unit × (ℕ × (ℕ × (List (List ℕ × ℕ) × (ℕ × (ℕ × (List ℕ × ℕ)))))) =>
      pbLiftF c.1 c.2.1 d c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2.1
        c.2.2.2.2.2.2.2)
    (g := fun x => (pad x, (q x, (K x, (G x, (j x, (a x, (β x, b x))))))))
    (pb_liftF_closed d) (by fun_prop)

@[fun_prop] theorem pb_liftC {α : Type} [Coding α] [Inhabited α] (d : ℕ) {pad : α → List Unit}
    {q K j a : α → ℕ} {G : α → List (List ℕ × ℕ)} {β : α → List ℕ} (h0 : Poly pad) (hq : Poly q)
    (hK : Poly K) (hG : Poly G) (hj : Poly j) (ha : Poly a) (hβ : Poly β) :
    Poly (fun x => liftC (pad x) (q x) d (K x) (G x) (j x) (a x) (β x)) := by
  simp only [pb_liftC_eq]
  fun_prop

@[fun_prop] theorem pb_interpQ (P : Params) {α : Type} [Coding α] {pad : α → List Unit}
    {q n : α → ℕ} {as ys : α → List ℕ} (h0 : Poly pad) (hq : Poly q) (hn : Poly n) (ha : Poly as)
    (hy : Poly ys) : Poly (fun x => interpQ P (pad x) (q x) (n x) (as x) (ys x)) :=
  Poly.comp (f := fun x : List Unit × ℕ × ℕ × List ℕ × List ℕ =>
      interpQ P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (g := fun x => (pad x, q x, n x, as x, ys x)) (poly_interpQ P) (by fun_prop)

theorem poly_candLarge (P : Params) :
    Poly (fun x : List Unit × ℕ × ℕ × List ℕ × List ℕ =>
      candLarge P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold candLarge
  dsimp only
  fun_prop

end RSLDAlg
end

section
namespace RSLDAlg
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

theorem pa2_enc_nat (n : ℕ) : (enc n).length = Nat.size n := Nat.size_eq_bits_len n

theorem pa2_enc_pair {α β : Type} [Coding α] [Coding β] (a : α × β) :
    (enc a).length = 2 * (enc a.1).length + 1 + (enc a.2).length := encodePair_length _ _ _

theorem pa2_enc_list_append {α : Type} [Coding α] (l m : List α) :
    (enc (l ++ m)).length = (enc l).length + (enc m).length := by
  show (encodeList enc (l ++ m)).length = (encodeList enc l).length + (encodeList enc m).length
  rw [EncodedList.append, List.length_append]

theorem pa2_enc_list_single {α : Type} [Coding α] (a : α) :
    (enc [a]).length = 2 * (enc a).length + 1 := by
  show (encodeList enc [a]).length = _
  rw [EncodedList.cons_length]; rfl

theorem pa2_enc_bools (l : List Bool) : (enc l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show (encodeList enc (b :: l)).length = _
    rw [EncodedList.cons_length]
    show 2 * 1 + 1 + (enc l).length = _
    rw [ih, List.length_cons]; ring

theorem pa2_md_pos (q : ℕ) : 0 < md q := by unfold md; split_ifs <;> omega

theorem pa2_size_lt_md {r q : ℕ} (h : r < md q) : Nat.size r ≤ Nat.size q + 1 := by
  have h1 : r ≤ q + 1 := by unfold md at h; split_ifs at h <;> omega
  refine (Nat.size_le_size h1).trans ?_
  rw [Nat.size_le]
  have := Nat.lt_size_self q
  rw [pow_succ]; omega

theorem pa2_foldl_lt {β : Type} (l : List β) (f : ℕ → β → ℕ) (M acc : ℕ) (hacc : acc < M)
    (hf : ∀ s b, f s b < M) : l.foldl f acc < M := by
  induction l generalizing acc with
  | nil => simpa using hacc
  | cons b l ih => exact ih _ (hf _ _)

theorem pa2_range_filter (n m : ℕ) (h : m ≤ n) :
    (List.range n).filter (fun i => decide (i < m)) = List.range m := by
  induction n with
  | zero => simp at h; subst h; rfl
  | succ n ih =>
    rcases Nat.lt_or_ge n m with hnm | hnm
    · have : m = n + 1 := by omega
      subst this
      rw [List.filter_eq_self.mpr]
      intro a ha; simp at ha; simp; omega
    · rw [List.range_succ, List.filter_append, ih hnm]
      simp; omega

theorem pa2_range_len {α β : Type} [Coding α] [Coding β] [Inhabited β] {l : α → List β}
    (h : Poly l) : Poly (fun x => List.range (l x).length) :=
  Poly.comp (f := fun xs : List β => List.range xs.length) Poly.list_indices h

theorem pa2_pairsOf_eq (w : List Bool) : pairsOf w =
    ((List.range w.length).filter (fun i => decide (i < w.length / 2))).map
      (fun i => (w[2 * i]?.getD false, w[2 * i + 1]?.getD false)) := by
  unfold pairsOf
  rw [pa2_range_filter _ _ (Nat.div_le_self _ _)]

theorem pa2_pairsOf_poly : Poly pairsOf := by
  have h : pairsOf = fun w => ((List.range w.length).filter (fun i => decide (i < w.length / 2))).map
      (fun i => (w[2 * i]?.getD false, w[2 * i + 1]?.getD false)) := funext pa2_pairsOf_eq
  rw [h]
  refine Poly.list_map (f := fun (w : List Bool) (i : ℕ) => (w[2 * i]?.getD false, w[2 * i + 1]?.getD false))
    (by fun_prop) ?_
  exact Poly.list_filter (f := fun (w : List Bool) (i : ℕ) => decide (i < w.length / 2)) (by fun_prop)
    (pa2_range_len Poly.identity)

theorem pa2_pairsOf_length (w : List Bool) : (pairsOf w).length = w.length / 2 := by
  simp [pairsOf]

theorem pa2_bitsVal_aux (bs : List Bool) (acc : ℕ) :
    bs.reverse.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) acc =
      acc * 2 ^ bs.length + QMCNumericRuntime.bitValue bs := by
  induction bs generalizing acc with
  | nil => simp [QMCNumericRuntime.bitValue]
  | cons b bs ih =>
    rw [List.reverse_cons, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, QMCNumericRuntime.bitValue, List.length_cons]
    cases b <;> simp [pow_succ] <;> ring

theorem pa2_bitsVal_eq (bs : List Bool) : bitsVal bs = QMCNumericRuntime.bitValue bs := by
  unfold bitsVal; rw [pa2_bitsVal_aux]; simp

theorem pa2_bitValue_lt (bs : List Bool) : QMCNumericRuntime.bitValue bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [QMCNumericRuntime.bitValue]
  | cons b bs ih =>
    simp only [QMCNumericRuntime.bitValue, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem pa2_size_bitsVal (bs : List Bool) : Nat.size (bitsVal bs) ≤ bs.length := by
  rw [Nat.size_le, pa2_bitsVal_eq]; exact pa2_bitValue_lt bs

theorem pa2_bitsVal_poly : Poly bitsVal := by
  have h : bitsVal = QMCNumericRuntime.bitValue := funext pa2_bitsVal_eq
  rw [h]; exact QMCNumericRuntime.bitValue_poly

theorem pa2_decStep_poly :
    Poly (fun p : List Bool × ((List Bool × List ℕ) × (Bool × Bool)) => decStep p.2.1 p.2.2) := by
  unfold decStep
  refine Poly.ite (Poly.comp Poly.fst (Poly.comp Poly.snd Poly.snd)) ?_ ?_
  · refine Poly.pair (Automatic.Poly.const _) ?_
    exact Poly.comp Poly.list_append (Poly.pair (by fun_prop)
      (Poly.comp Poly.list_cons (Poly.pair (Poly.comp pa2_bitsVal_poly (by fun_prop))
        (Automatic.Poly.const _))))
  · refine Poly.pair ?_ (by fun_prop)
    exact Poly.comp Poly.list_append (Poly.pair (by fun_prop)
      (Poly.comp Poly.list_cons (Poly.pair (by fun_prop) (Automatic.Poly.const _))))

theorem pa2_decStep_size (st : List Bool × List ℕ) (p : Bool × Bool) :
    (enc (decStep st p)).length ≤ (enc st).length + 6 := by
  unfold decStep
  split_ifs
  · have h := pa2_size_bitsVal st.1
    simp only [pa2_enc_pair, pa2_enc_bools, pa2_enc_list_append, pa2_enc_list_single, pa2_enc_nat,
      List.length_nil]
    omega
  · simp only [pa2_enc_pair, pa2_enc_bools, pa2_enc_list_append, List.length_append, List.length_cons,
      List.length_nil]
    omega

theorem pa2_decFold_size (l : List (Bool × Bool)) (st : List Bool × List ℕ) :
    (enc (l.foldl decStep st)).length ≤ (enc st).length + 6 * l.length := by
  induction l generalizing st with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, List.length_cons]
    have := ih (decStep st p)
    have := pa2_decStep_size st p
    omega

theorem pa2_decodeNats_poly : Poly decodeNats := by
  unfold decodeNats
  have h : Poly (fun w : List Bool => (pairsOf w).foldl decStep ([], [])) := by
    refine FptBridge.poly_foldl (op := fun (_ : List Bool) st p => decStep st p) (xs := pairsOf)
      (g0 := fun _ => ([], [])) pa2_decStep_poly pa2_pairsOf_poly (Automatic.Poly.const _)
      (6 * Polynomial.X + 1) ?_
    intro w pre suf hw
    have h1 : (enc (pre.foldl (fun st p => decStep st p) ([], []))).length ≤ _ :=
      pa2_decFold_size pre ([], [])
    have h2 : pre.length ≤ w.length / 2 := by
      rw [← pa2_pairsOf_length, hw, List.length_append]; omega
    have h3 : (enc (([], []) : List Bool × List ℕ)).length = 1 := rfl
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat, pa2_enc_bools]
    have h4 : w.length / 2 ≤ w.length := Nat.div_le_self _ _
    omega
  exact Poly.comp Poly.snd h

theorem pa2_size_poly : Poly Nat.size := Poly.of_program PolyProgram.natSize

theorem poly_kf : Poly kf := by
  unfold kf
  exact Poly.comp pa2_size_poly (Poly.list_getD_comp 0 pa2_decodeNats_poly (Automatic.Poly.const 2))

theorem pa2_bits_poly : Poly (Nat.bits : ℕ → List Bool) := Poly.of_program PolyProgram.natAsList

theorem pa2_encBitsL_poly : Poly encBitsL := by
  unfold encBitsL
  refine Poly.comp Poly.list_append (Poly.pair ?_ (Automatic.Poly.const _))
  exact Poly.list_flatMap (f := fun (_ : List Bool) (b : Bool) => [false, b])
    (Poly.comp (f := fun x : Bool × List Bool => x.1 :: x.2) Poly.list_cons
      (Poly.pair (Automatic.Poly.const false)
      (Poly.comp (f := fun x : Bool × List Bool => x.1 :: x.2) Poly.list_cons
        (Poly.pair Poly.snd (Automatic.Poly.const [])))) ) Poly.identity

theorem pa2_encNatL_poly : Poly encNatL := by
  unfold encNatL; exact Poly.comp pa2_encBitsL_poly pa2_bits_poly

theorem pa2_encVecL_poly : Poly (fun p : ℕ × List ℕ => encVecL p.1 p.2) := by
  unfold encVecL
  exact Poly.comp Poly.list_append (Poly.pair (Poly.comp pa2_encNatL_poly Poly.fst)
    (Poly.list_flatMap (f := fun (_ : ℕ × List ℕ) (x : ℕ) => encNatL x)
      (Poly.comp pa2_encNatL_poly Poly.snd) Poly.snd))

theorem pa2_encOut_poly : Poly (fun p : ℕ × List (List ℕ) => encOut p.1 p.2) := by
  unfold encOut
  exact Poly.comp Poly.list_append (Poly.pair
    (Poly.comp pa2_encNatL_poly (Poly.comp Poly.list_length Poly.snd))
    (Poly.list_flatMap (f := fun (p : ℕ × List (List ℕ)) (v : List ℕ) => encVecL p.1 v)
      (Poly.comp (f := fun p : ℕ × List ℕ => encVecL p.1 p.2) pa2_encVecL_poly
        (Poly.pair (Poly.comp Poly.fst Poly.fst) Poly.snd)) Poly.snd))

theorem pa2_memL_poly : Poly (fun p : List (List ℕ) × List ℕ => memL p.1 p.2) := by
  unfold memL
  exact Poly.comp Poly.bool_not (Poly.comp Poly.list_empty (Poly.list_filter
    (f := fun (p : List (List ℕ) × List ℕ) (x : List ℕ) => leq x p.2)
    (poly_leq Poly.snd (Poly.comp Poly.snd Poly.fst)) Poly.fst))

theorem pa2_dedupStep_poly :
    Poly (fun p : List (List ℕ) × (List (List ℕ) × List ℕ) => dedupStep p.2.1 p.2.2) := by
  unfold dedupStep
  exact Poly.ite (Poly.comp (f := fun p : List (List ℕ) × List ℕ => memL p.1 p.2) pa2_memL_poly Poly.snd)
    (by fun_prop)
    (Poly.comp Poly.list_append (Poly.pair (by fun_prop)
      (Poly.comp Poly.list_cons (Poly.pair (by fun_prop) (Automatic.Poly.const _)))))

theorem pa2_dedupFold_size (l : List (List ℕ)) (acc : List (List ℕ)) :
    (enc (l.foldl dedupStep acc)).length ≤ (enc acc).length + (enc l).length := by
  induction l generalizing acc with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldl_cons]
    have h1 := ih (dedupStep acc c)
    have h2 : (enc (dedupStep acc c)).length ≤ (enc acc).length + (2 * (enc c).length + 1) := by
      unfold dedupStep; split_ifs
      · omega
      · rw [pa2_enc_list_append, pa2_enc_list_single]
    have h3 : (enc (c :: l)).length = 2 * (enc c).length + 1 + (enc l).length :=
      EncodedList.cons_length _ _ _
    omega

theorem pa2_dedupL_poly : Poly dedupL := by
  unfold dedupL
  refine FptBridge.poly_foldl (op := fun (_ : List (List ℕ)) acc c => dedupStep acc c) (xs := id)
    (g0 := fun _ => []) pa2_dedupStep_poly Poly.identity (Automatic.Poly.const _) Polynomial.X ?_
  intro L pre suf hL
  have h1 : (enc (pre.foldl (fun acc c => dedupStep acc c) [])).length ≤ _ :=
    pa2_dedupFold_size pre []
  have h2 : (enc L).length = (enc pre).length + (enc suf).length := by
    simp only [id] at hL; rw [hL, pa2_enc_list_append]
  simp only [Polynomial.eval_X]
  have h3 : (enc ([] : List (List ℕ))).length = 0 := rfl
  omega

theorem pa2_evalP_poly : Poly (fun p : ℕ × List ℕ × ℕ => evalP p.1 p.2.1 p.2.2) := by
  unfold evalP
  refine FptBridge.poly_foldl (op := fun (p : ℕ × List ℕ × ℕ) acc a => (acc * p.2.2 + a) % md p.1)
    (xs := fun p => p.2.1.reverse) (g0 := fun _ => 0) (by fun_prop)
    (Poly.comp QMCNumericRuntime.parser_reverse_poly (by fun_prop)) (by fun_prop) (Polynomial.X + 1) ?_
  intro a pre suf _
  have h := pa2_foldl_lt pre (fun acc x => (acc * a.2.2 + x) % md a.1) (md a.1) 0 (pa2_md_pos _)
    (fun _ _ => Nat.mod_lt _ (pa2_md_pos _))
  have h1 := pa2_size_lt_md h
  rw [pa2_enc_nat]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, pa2_enc_pair, pa2_enc_nat]
  omega

theorem pa2_ne_eq (a b : ℕ) : decide (a ≠ b) = !decide (a = b) := by simp

theorem pa2_keep_eq (q k A : ℕ) (αs ys cv : List ℕ) : keep q k A αs ys cv =
    (((cv.drop k).filter (fun a => !decide (a = 0))).isEmpty &&
      decide (A ≤ ((αs.zip ys).filter (fun p => decide (evalP q cv p.1 = p.2))).length)) := by
  unfold keep agreeCount; simp only [pa2_ne_eq]

theorem pa2_keep_poly :
    Poly (fun p : (ℕ × ℕ × ℕ × List ℕ × List ℕ) × List ℕ =>
      keep p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2) := by
  simp only [pa2_keep_eq]
  refine Poly.comp Poly.bool_and (Poly.pair ?_ ?_)
  · refine Poly.comp Poly.list_empty (Poly.list_filter
      (f := fun (_ : (ℕ × ℕ × ℕ × List ℕ × List ℕ) × List ℕ) (a : ℕ) => !decide (a = 0)) (by fun_prop) ?_)
    exact Poly.comp (f := fun x : List ℕ × ℕ => x.1.drop x.2)
      (g := fun p : (ℕ × ℕ × ℕ × List ℕ × List ℕ) × List ℕ => (p.2, p.1.2.1))
      QMCNumericRuntime.parser_drop_poly (by fun_prop)
  · refine Poly.nat_le_comp (by fun_prop) (Poly.comp Poly.list_length (Poly.list_filter
      (f := fun (x : (ℕ × ℕ × ℕ × List ℕ × List ℕ) × List ℕ) (p : ℕ × ℕ) => decide (evalP x.1.1 x.2 p.1 = p.2))
      ?_ (Poly.comp (f := fun x : List ℕ × List ℕ => x.1.zip x.2)
        (g := fun x : (ℕ × ℕ × ℕ × List ℕ × List ℕ) × List ℕ => (x.1.2.2.2.1, x.1.2.2.2.2))
        Poly.list_zip (by fun_prop))))
    refine Poly.nat_eq_comp ?_ (by fun_prop)
    exact Poly.comp (f := fun p : ℕ × List ℕ × ℕ => evalP p.1 p.2.1 p.2.2)
      (g := fun y : ((ℕ × ℕ × ℕ × List ℕ × List ℕ) × List ℕ) × (ℕ × ℕ) => (y.1.1.1, y.1.2, y.2.1))
      pa2_evalP_poly (by fun_prop)

theorem pa2_fixLen_poly : Poly (fun p : List Unit × ℕ × List ℕ => fixLen p.1 p.2.1 p.2.2) := by
  unfold fixLen
  exact Poly.list_map (f := fun (p : List Unit × ℕ × List ℕ) (s : ℕ) => p.2.2[s]?.getD 0)
    (by fun_prop) (by fun_prop)

theorem pa2_candSmall_poly (n0 : ℕ) : Poly (fun p : List Unit × ℕ × ℕ => candSmall p.1 p.2.1 p.2.2 n0) := by
  unfold candSmall
  exact Poly.list_map (f := fun (p : List Unit × ℕ × ℕ) (v : List ℕ) => v.take p.2.2)
    (Poly.comp (f := fun x : List ℕ × ℕ => x.1.take x.2)
      (g := fun y : (List Unit × ℕ × ℕ) × List ℕ => (y.2, y.1.2.2))
      QMCNumericRuntime.parser_take_poly (by fun_prop)) (poly_vecs n0 (by fun_prop))

theorem pa2_take_c {α β : Type} [Coding α] [Coding β] [Inhabited β] {l : α → List β} {n : α → ℕ}
    (hl : Poly l) (hn : Poly n) : Poly (fun x => (l x).take (n x)) :=
  Poly.comp (f := fun x : List β × ℕ => x.1.take x.2) QMCNumericRuntime.parser_take_poly (Poly.pair hl hn)

theorem pa2_drop_c {α β : Type} [Coding α] [Coding β] [Inhabited β] {l : α → List β} {n : α → ℕ}
    (hl : Poly l) (hn : Poly n) : Poly (fun x => (l x).drop (n x)) :=
  Poly.comp (f := fun x : List β × ℕ => x.1.drop x.2) QMCNumericRuntime.parser_drop_poly (Poly.pair hl hn)

theorem pa2_keep_c {α : Type} [Coding α] {q k A : α → ℕ} {αs ys cv : α → List ℕ}
    (h1 : Poly q) (h2 : Poly k) (h3 : Poly A) (h4 : Poly αs) (h5 : Poly ys) (h6 : Poly cv) :
    Poly (fun x => keep (q x) (k x) (A x) (αs x) (ys x) (cv x)) :=
  Poly.comp (f := fun p : (ℕ × ℕ × ℕ × List ℕ × List ℕ) × List ℕ =>
      keep p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2)
    (g := fun x => ((q x, k x, A x, αs x, ys x), cv x)) pa2_keep_poly
    (Poly.pair (Poly.pair h1 (Poly.pair h2 (Poly.pair h3 (Poly.pair h4 h5)))) h6)

theorem pa2_fixLen_c {α : Type} [Coding α] {pad : α → List Unit} {k : α → ℕ} {cv : α → List ℕ}
    (h1 : Poly pad) (h2 : Poly k) (h3 : Poly cv) : Poly (fun x => fixLen (pad x) (k x) (cv x)) :=
  Poly.comp (f := fun p : List Unit × ℕ × List ℕ => fixLen p.1 p.2.1 p.2.2) pa2_fixLen_poly
    (Poly.pair h1 (Poly.pair h2 h3))

theorem pa2_candSmall_c {α : Type} [Coding α] (n0 : ℕ) {pad : α → List Unit} {q k : α → ℕ}
    (h1 : Poly pad) (h2 : Poly q) (h3 : Poly k) : Poly (fun x => candSmall (pad x) (q x) (k x) n0) :=
  Poly.comp (f := fun p : List Unit × ℕ × ℕ => candSmall p.1 p.2.1 p.2.2 n0) (pa2_candSmall_poly n0)
    (Poly.pair h1 (Poly.pair h2 h3))

theorem pa2_candLarge_c {α : Type} [Coding α] (P : Params) {pad : α → List Unit} {q n : α → ℕ}
    {αs ys : α → List ℕ} (h1 : Poly pad) (h2 : Poly q) (h3 : Poly n) (h4 : Poly αs) (h5 : Poly ys) :
    Poly (fun x => candLarge P (pad x) (q x) (n x) (αs x) (ys x)) :=
  Poly.comp (f := fun x : List Unit × ℕ × ℕ × List ℕ × List ℕ =>
      candLarge P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (g := fun x => (pad x, q x, n x, αs x, ys x)) (poly_candLarge P)
    (Poly.pair h1 (Poly.pair h2 (Poly.pair h3 (Poly.pair h4 h5))))

noncomputable def pa2_G (P : Params) (y : List ℕ × List Unit) : List Bool :=
  encOut (y.1[1]?.getD 0) (dedupL
    (((if y.1[0]?.getD 0 < P.n0 then candSmall y.2 (y.1[2]?.getD 0) (y.1[1]?.getD 0) P.n0
        else candLarge P y.2 (y.1[2]?.getD 0) (y.1[0]?.getD 0)
          ((y.1.drop 5).take (y.1[0]?.getD 0)) ((y.1.drop (6 + y.1[0]?.getD 0)).take (y.1[0]?.getD 0))).filter
      (keep (y.1[2]?.getD 0) (y.1[1]?.getD 0) (y.1[3]?.getD 0) ((y.1.drop 5).take (y.1[0]?.getD 0))
        ((y.1.drop (6 + y.1[0]?.getD 0)).take (y.1[0]?.getD 0)))).map (fixLen y.2 (y.1[1]?.getD 0))))

theorem pa2_G_poly (P : Params) : Poly (pa2_G P) := by
  unfold pa2_G
  have hn : Poly (fun y : List ℕ × List Unit => y.1[0]?.getD 0) := Poly.list_getD_comp 0 Poly.fst (Automatic.Poly.const 0)
  have hk : Poly (fun y : List ℕ × List Unit => y.1[1]?.getD 0) := Poly.list_getD_comp 0 Poly.fst (Automatic.Poly.const 1)
  have hq : Poly (fun y : List ℕ × List Unit => y.1[2]?.getD 0) := Poly.list_getD_comp 0 Poly.fst (Automatic.Poly.const 2)
  have hA : Poly (fun y : List ℕ × List Unit => y.1[3]?.getD 0) := Poly.list_getD_comp 0 Poly.fst (Automatic.Poly.const 3)
  have hαs : Poly (fun y : List ℕ × List Unit => (y.1.drop 5).take (y.1[0]?.getD 0)) :=
    pa2_take_c (pa2_drop_c Poly.fst (Automatic.Poly.const 5)) hn
  have hys : Poly (fun y : List ℕ × List Unit => (y.1.drop (6 + y.1[0]?.getD 0)).take (y.1[0]?.getD 0)) :=
    pa2_take_c (pa2_drop_c Poly.fst (Poly.comp (f := fun x : ℕ × ℕ => x.1 + x.2) Poly.nat_add (Poly.pair (Automatic.Poly.const 6) hn))) hn
  have hc : Poly (fun y : List ℕ × List Unit =>
      if y.1[0]?.getD 0 < P.n0 then candSmall y.2 (y.1[2]?.getD 0) (y.1[1]?.getD 0) P.n0
        else candLarge P y.2 (y.1[2]?.getD 0) (y.1[0]?.getD 0)
          ((y.1.drop 5).take (y.1[0]?.getD 0)) ((y.1.drop (6 + y.1[0]?.getD 0)).take (y.1[0]?.getD 0))) :=
    Poly.ite_prop (Poly.nat_lt_comp hn (Automatic.Poly.const _)) (pa2_candSmall_c P.n0 Poly.snd hq hk)
      (pa2_candLarge_c P Poly.snd hq hn hαs hys)
  have hf := Poly.list_filter
    (f := fun (y : List ℕ × List Unit) (cv : List ℕ) => keep (y.1[2]?.getD 0) (y.1[1]?.getD 0) (y.1[3]?.getD 0)
      ((y.1.drop 5).take (y.1[0]?.getD 0)) ((y.1.drop (6 + y.1[0]?.getD 0)).take (y.1[0]?.getD 0)) cv)
    (pa2_keep_c (Poly.comp hq Poly.fst) (Poly.comp hk Poly.fst) (Poly.comp hA Poly.fst)
      (Poly.comp hαs Poly.fst) (Poly.comp hys Poly.fst) Poly.snd) hc
  have hm := Poly.list_map (f := fun (y : List ℕ × List Unit) (cv : List ℕ) => fixLen y.2 (y.1[1]?.getD 0) cv)
    (pa2_fixLen_c (Poly.comp Poly.snd Poly.fst) (Poly.comp hk Poly.fst) Poly.snd) hf
  have hd := Poly.comp (f := dedupL) pa2_dedupL_poly hm
  have hfin := Poly.comp (f := fun p : ℕ × List (List ℕ) => encOut p.1 p.2) pa2_encOut_poly
    (Poly.pair hk hd)
  exact hfin

theorem poly_decode (P : Params) : Poly (decode P) := by
  have h : decode P = fun inp => pa2_G P (decodeNats inp.1, inp.2) := rfl
  rw [h]
  exact Poly.comp (pa2_G_poly P) (Poly.pair (Poly.comp pa2_decodeNats_poly Poly.fst) Poly.snd)

end RSLDAlg
end

section
namespace RSLDAlg
open Polynomial RSListDecoding RSListDecodingCapacity.AllRates

theorem outputsWithin_mono {M : Turing.TM2ComputableAux Bool Bool} {w o : List Bool} {t t' : ℕ}
    (h : HMBinPacking.OutputsWithin M w o t) (ht : t ≤ t') : HMBinPacking.OutputsWithin M w o t' := by
  obtain ⟨h⟩ := h
  exact ⟨{ toEvalsTo := h.toEvalsTo, steps_le_m := h.steps_le_m.trans ht }⟩

theorem ceil_div_nat (a b : ℕ) (hb : 0 < b) : ⌈(a : ℝ) / b⌉₊ = (a + b - 1) / b := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hbR]
    have h1 : a + b - 1 < b * ((a + b - 1) / b + 1) := Nat.lt_mul_div_succ _ hb
    have h2 : a ≤ (a + b - 1) / b * b := by
      have := h1; rw [Nat.mul_add, mul_one] at this
      have : a + b - 1 < (a + b - 1) / b * b + b := by linarith [Nat.mul_comm b ((a + b - 1) / b)]
      omega
    exact_mod_cast h2
  · have h3 : (a : ℝ) ≤ ⌈(a : ℝ) / b⌉₊ * b := by
      rw [← div_le_iff₀ hbR]; exact Nat.le_ceil _
    have h4 : a ≤ ⌈(a : ℝ) / b⌉₊ * b := by exact_mod_cast h3
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hb]
    rw [Nat.succ_mul]; omega

theorem decode_eq (P : Params) {q n : ℕ} (k A : ℕ) (α y : Fin n → ZMod q) (pad : List Unit) :
    decode P (encDecodingInput k A α y, pad) =
      encOut k (dedupL (((if n < P.n0 then candSmall pad q k P.n0
        else candLarge P pad q n (resList α) (resList y)).filter
          (keep q k A (resList α) (resList y))).map (fixLen pad k))) := by
  have hα : (resList α).length = n := by simp [resList]
  have hy : (resList y).length = n := by simp [resList]
  have e1 : (([n, k, q, A, n] ++ resList α ++ [n] ++ resList y).drop 5).take n = resList α := by
    simp [List.drop_append, hα]
  have e2 : (([n, k, q, A, n] ++ resList α ++ [n] ++ resList y).drop (6 + n)).take n
      = resList y := by
    rw [List.drop_left' (by simp [hα]; omega)]
    exact List.take_of_length_le (by omega)
  have g0 : ([n, k, q, A, n] ++ resList α ++ [n] ++ resList y)[0]?.getD 0 = n := by simp
  have g1 : ([n, k, q, A, n] ++ resList α ++ [n] ++ resList y)[1]?.getD 0 = k := by simp
  have g2 : ([n, k, q, A, n] ++ resList α ++ [n] ++ resList y)[2]?.getD 0 = q := by simp
  have g3 : ([n, k, q, A, n] ++ resList α ++ [n] ++ resList y)[3]?.getD 0 = A := by simp
  simp only [decode, decodeNats_input]
  rw [g0, g1, g2, g3, e1, e2]

theorem time_bound (C0 q len : ℕ) (hq : 2 ≤ q) (hlen : len + 1 ≤ q ^ 8) :
    C0 * 2 ^ (C0 * Nat.size q) * (len + 1) ^ C0 ≤ q ^ (11 * C0) := by
  have hs : 2 ^ Nat.size q ≤ q ^ 2 := by
    have hq0 : q ≠ 0 := by omega
    have hsz : 1 ≤ Nat.size q := Nat.size_pos.mpr (by omega)
    have : 2 ^ (Nat.size q - 1) ≤ q := by
      by_contra h
      push Not at h
      have := Nat.size_le.mpr h
      omega
    calc 2 ^ Nat.size q = 2 * 2 ^ (Nat.size q - 1) := by
            rw [← pow_succ']; congr 1; omega
      _ ≤ 2 * q := by omega
      _ ≤ q ^ 2 := by nlinarith
  have hC : C0 ≤ q ^ C0 := by
    calc C0 ≤ 2 ^ C0 := Nat.lt_two_pow_self.le
      _ ≤ q ^ C0 := Nat.pow_le_pow_left hq _
  calc C0 * 2 ^ (C0 * Nat.size q) * (len + 1) ^ C0
      ≤ q ^ C0 * (q ^ 2) ^ C0 * (q ^ 8) ^ C0 := by
        have h2 : 2 ^ (C0 * Nat.size q) ≤ (q ^ 2) ^ C0 := by
          rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hs _
        exact Nat.mul_le_mul (Nat.mul_le_mul hC h2) (Nat.pow_le_pow_left hlen _)
    _ = q ^ (11 * C0) := by ring

end RSLDAlg
end


