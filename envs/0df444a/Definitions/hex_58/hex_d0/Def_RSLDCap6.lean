-- Prove2me | Definitions.hex_58.hex_d0.Def_RSLDCap6
-- name    : RSLDCap6
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T05:01:31.145884+00:00
-- url     : https://prove2.me/theorems/58d00589-b742-5d55-8bf3-2730521abe0c
-- title:
--   RS list decoding library, part 6
-- statement:
--   Part 6 of a library formalizing the capacity-achieving list decoder for Reed–Solomon codes: correctness of the interpolation linear system.
--
--   For a received point $(\alpha,y)$, a differential polynomial $Q$ in the interpolation space satisfies the local constraints of multiplicity $m$ at $(\alpha,y)$ if and only if the coefficient of every constraint key (local exponent of contact order $<m$ inside the contact envelope) in its contact translate vanishes. The part shows that the algorithm's monomial list enumerates exactly the exponents of the interpolation space, each once, and that each matrix entry equals, modulo $q$, the coefficient of the corresponding key in the contact translate of the corresponding monomial. Consequently the kernel of the algorithm's matrix is exactly the set of coefficient vectors of interpolants satisfying all local constraints.
-- source:
--   Brakensiek–Chen–Putterman–Zhang–Zheng, Algorithmic list decoding of Reed–Solomon codes up to capacity (STOC 2027 submission #565), Section 3 (Lemmas 3.1–3.12, Proposition 3.13), pp. 13–26

import Definitions.hex_ad.hex_03.Def_RSLDCap5

section
namespace RSLDAlg

theorem ip_range_filter_lt (N s : ℕ) :
    (List.range N).filter (fun i => decide (i < s)) = List.range (min N s) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases hN : N < s
    · rw [show min (N + 1) s = min N s + 1 by omega, List.range_succ, show min N s = N by omega]
      simp [hN]
    · rw [show min (N + 1) s = min N s by omega]
      simp [hN]

theorem ip_rng_eq {pad : List Unit} {s : ℕ} (h : s ≤ pad.length) : rng pad s = List.range s := by
  unfold rng
  rw [ip_range_filter_lt, show min pad.length s = s by omega]

theorem ip_mem_vecs (xs : List ℕ) (t : ℕ) (l : List ℕ) :
    l ∈ vecs xs t ↔ l.length = t ∧ ∀ a ∈ l, a ∈ xs := by
  induction t generalizing l with
  | zero => simp only [vecs, List.mem_singleton]; constructor <;> [rintro rfl; rintro ⟨h, -⟩] <;> simp_all
  | succ t ih =>
    cases l with
    | nil => simp [vecs]
    | cons a l => simp [vecs, ih]; tauto

theorem ip_nodup_vecs {xs : List ℕ} (hxs : xs.Nodup) (t : ℕ) : (vecs xs t).Nodup := by
  induction t with
  | zero => simp [vecs]
  | succ t ih =>
    simp only [vecs]
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => ih.map (fun v w h => by simpa using h), ?_⟩
    refine hxs.imp ?_
    intro a b hab
    simp only [List.disjoint_iff_ne, List.mem_map]
    rintro _ ⟨v, _, rfl⟩ _ ⟨w, _, rfl⟩ h
    exact hab (List.cons.inj h).1

theorem ip_leq_iff (a b : List ℕ) : leq a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [leq]
  | cons x a ih =>
    cases b with
    | nil => simp [leq]
    | cons z b =>
      have := ih b
      simp only [leq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
        List.filter_eq_nil_iff, ne_eq, Decidable.not_not] at this ⊢
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.mem_cons,
        forall_eq_or_imp, ne_eq, Decidable.not_not, List.cons.injEq]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, this.mp ⟨h1, h3⟩⟩
      · rintro ⟨h2, h3⟩; exact ⟨(this.mpr h3).1, h2, (this.mpr h3).2⟩

theorem ip_foldl_add (l : List ℕ) : l.foldl (· + ·) 0 = l.sum := by
  rw [List.foldl_eq_foldr, List.sum_eq_foldr]

end RSLDAlg
end

section
namespace RSLDAlg
open RSListDecoding

theorem ip_keyFinsupp_none (d : ℕ) (l : List ℕ) : keyFinsupp d l none = l[0]?.getD 0 := rfl
theorem ip_keyFinsupp_E (d : ℕ) (l : List ℕ) : keyFinsupp d l (some none) = l[1]?.getD 0 := rfl
theorem ip_keyFinsupp_Y (d : ℕ) (l : List ℕ) (j : Fin d) :
    keyFinsupp d l (some (some j)) = l[j.val + 2]?.getD 0 := rfl

theorem ip_contactOrder_eq (d : ℕ) (e : LocalVariable d →₀ ℕ) :
    contactOrder d e = e none + d * e (some none) := by
  rw [contactOrder, Finsupp.sum_fintype _ _ (by intro v; simp)]
  simp [Fintype.sum_option, contactWeight]

theorem ip_anis_eq (d : ℕ) (e : LocalVariable d →₀ ℕ) :
    localAnisotropicWeight e = ∑ j : Fin d, (j : ℕ) * e (some (some j)) := by
  rw [localAnisotropicWeight, Finsupp.sum_fintype _ _ (by intro v; rcases v with (_ | (_ | j)) <;> simp)]
  simp [Fintype.sum_option]

def ip_encode {d : ℕ} (e : LocalVariable d →₀ ℕ) : List ℕ :=
  [e none, e (some none)] ++ List.ofFn (fun j : Fin d => e (some (some j)))

theorem ip_keyFinsupp_encode {d : ℕ} (e : LocalVariable d →₀ ℕ) : keyFinsupp d (ip_encode e) = e := by
  ext v
  rcases v with (_ | (_ | j))
  · simp [ip_keyFinsupp_none, ip_encode]
  · simp [ip_keyFinsupp_E, ip_encode]
  · rw [ip_keyFinsupp_Y]
    simp [ip_encode]

theorem ip_zip_ofFn_range {d : ℕ} (f : Fin d → ℕ) :
    (List.ofFn f).zip (List.range d) = List.ofFn (fun j : Fin d => (f j, (j : ℕ))) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

theorem ip_wsum_encode {d : ℕ} (e : LocalVariable d →₀ ℕ) :
    ((((ip_encode e).drop 2).zip (List.range d)).map (fun p => p.1 * p.2)).foldl (· + ·) 0 =
      localAnisotropicWeight e := by
  rw [ip_foldl_add, ip_anis_eq]
  simp only [ip_encode, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
  rw [ip_zip_ofFn_range, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl; intro j _; simp [Function.comp, mul_comm]

theorem ip_encode_mem_keysOf {d m W : ℕ} (hd : 0 < d) (e : LocalVariable d →₀ ℕ)
    (he : ContactEnvelopeExponent (d := d) m W e) : ip_encode e ∈ keysOf d m W := by
  obtain ⟨h1, h2, h3⟩ := he
  rw [ip_contactOrder_eq] at h1
  rw [localFirstJetExponent_eq hd] at h2
  have hanis := h3
  rw [ip_anis_eq] at h3
  unfold keysOf
  rw [List.mem_filter, ip_mem_vecs]
  refine ⟨⟨by simp [ip_encode], ?_⟩, ?_⟩
  · intro a ha
    simp only [ip_encode, List.cons_append, List.nil_append, List.mem_cons, List.mem_ofFn] at ha
    rw [List.mem_range]
    rcases ha with rfl | rfl | ⟨j, rfl⟩
    · omega
    · have : e (some none) ≤ d * e (some none) := Nat.le_mul_of_pos_left _ hd
      omega
    · by_cases hj : (j : ℕ) = 0
      · have : j = ⟨0, hd⟩ := Fin.ext hj
        subst this; simp [localY] at h2; omega
      · have hle : (j : ℕ) * e (some (some j)) ≤ ∑ i : Fin d, (i : ℕ) * e (some (some i)) :=
          Finset.single_le_sum (f := fun i : Fin d => (i : ℕ) * e (some (some i)))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        have : e (some (some j)) ≤ (j : ℕ) * e (some (some j)) := Nat.le_mul_of_pos_left _ (by omega)
        omega
  · rw [ip_wsum_encode]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, hanis⟩
    · simpa [ip_encode] using h1
    · have : (ip_encode e)[2]?.getD 0 = e (some (some ⟨0, hd⟩)) := by
        obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
        simp [ip_encode, List.ofFn_succ]
      rw [this]; simpa [localY] using h2

theorem ip_contactOrder_key {d m W : ℕ} {l : List ℕ} (hl : l ∈ keysOf d m W) :
    contactOrder d (keyFinsupp d l) < m := by
  rw [ip_contactOrder_eq, ip_keyFinsupp_none, ip_keyFinsupp_E]
  unfold keysOf at hl
  rw [List.mem_filter] at hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  exact hl.2.1.1

theorem constraints_iff_keys {q d : ℕ} (hd : 0 < d) {m A K B W C : ℕ}
    {Q : DifferentialPolynomial q d} (hQ : Q ∈ interpolationSpace q d m A K B W C) (α y : ZMod q) :
    SatisfiesLocalConstraints m α y Q ↔
      ∀ e ∈ keysOf d m W, MvPolynomial.coeff (keyFinsupp d e) (contactTranslate (d := d) α y Q) = 0 := by
  rw [SatisfiesLocalConstraints, lowContactCoefficients_eq_zero_iff]
  constructor
  · intro h e he
    exact h _ (ip_contactOrder_key he)
  · intro h e he
    by_contra hne
    have hmem : receivedConstraintMap (R := ZMod q) (d := d) m α y Q ∈
        contactEnvelopeSpace (R := ZMod q) (d := d) m W := by
      rw [receivedConstraintMap_eq_localConstraintMap_translatedTruncation]
      apply localConstraintMap_mem_contactEnvelopeSpace
      exact translatedTruncation_mem_localVSpace hQ α y
    rw [contactEnvelopeSpace, localExponentSpan, MvPolynomial.mem_restrictSupport_iff] at hmem
    have hsupp : e ∈ (receivedConstraintMap (R := ZMod q) (d := d) m α y Q).support := by
      rw [MvPolynomial.mem_support_iff]
      change MvPolynomial.coeff e (projectLowContact (R := ZMod q) (d := d) m
        (contactTranslate α y Q)) ≠ 0
      rw [projectLowContact, coeff_filterMonomials, if_pos he]
      exact hne
    have henv : ContactEnvelopeExponent (d := d) m W e := hmem hsupp
    have := h _ (ip_encode_mem_keysOf hd e henv)
    rw [ip_keyFinsupp_encode] at this
    exact hne this

end RSLDAlg
end

section
namespace RSLDAlg
open RSListDecoding

theorem ip_wsum_eq (l : List ℕ) (w : ℕ → ℕ) :
    wsum l w = ∑ i : Fin l.length, l[i] * w i := by
  unfold wsum
  rw [ip_foldl_add]
  have : l.zip (List.range l.length) = List.ofFn (fun i : Fin l.length => (l[i], (i : ℕ))) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [this, List.map_ofFn, List.sum_ofFn]
  rfl

theorem ip_wsum_eq' (l : List ℕ) (w : ℕ → ℕ) :
    wsum l w = ∑ i ∈ Finset.range l.length, l[i]?.getD 0 * w i := by
  rw [ip_wsum_eq, ← Fin.sum_univ_eq_sum_range (fun i => l[i]?.getD 0 * w i)]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem ip_expF_none (d x : ℕ) (ys : List ℕ) : expF d (x :: ys) none = x := rfl
theorem ip_expF_some (d x : ℕ) (ys : List ℕ) (j : Fin (d + 1)) :
    expF d (x :: ys) (some j) = ys[j.val]?.getD 0 := rfl

theorem ip_weight_expF (d x : ℕ) (ys : List ℕ) (hys : ys.length = d + 1) (w : ℕ → ℕ) :
    Finsupp.weight (fun j : Fin (d + 1) => w j) (expF d (x :: ys)).some = wsum ys w := by
  rw [ip_wsum_eq', Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by intro i; simp), hys,
    ← Fin.sum_univ_eq_sum_range (fun i => ys[i]?.getD 0 * w i)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finsupp.some_apply, ip_expF_some, smul_eq_mul]

theorem ip_firstJet_expF (d x : ℕ) (ys : List ℕ) (hys : ys.length = d + 1) :
    firstJetExponent (expF d (x :: ys)) = ys[1]?.getD 0 := by
  rw [firstJetExponent, ip_weight_expF d x ys hys (fun j => if j = 1 then 1 else 0), ip_wsum_eq]
  by_cases h : 1 < ys.length
  · rw [Finset.sum_eq_single ⟨1, h⟩]
    · simp [List.getElem?_eq_getElem h]
    · intro b _ hb
      have : (b : ℕ) ≠ 1 := fun h' => hb (Fin.ext h')
      simp [this]
    · simp
  · rw [Finset.sum_eq_zero]
    · rw [List.getElem?_eq_none (by omega)]; rfl
    · intro b _
      have : (b : ℕ) ≠ 1 := by omega
      simp [this]

theorem ip_eligible_iff (P : Params) (K A B x : ℕ) (ys : List ℕ) (hys : ys.length = P.d + 1) :
    eligible P K A B (x :: ys) = true ↔
      GlobalEligibleExponent P.d (mOf P) A K B P.W P.Cc (expF P.d (x :: ys)) := by
  unfold eligible GlobalEligibleExponent totalJetDegree fullHigherJetWeight fullHigherJetDegree
  rw [Finsupp.degree_eq_weight_one, ip_firstJet_expF _ _ _ hys,
    ip_weight_expF _ _ _ hys (fun _ => 1), ip_weight_expF _ _ _ hys (fun j => j - 1),
    ip_weight_expF _ _ _ hys (fun j => if 2 ≤ j then 1 else 0)]
  simp only [List.tail_cons, List.head?_cons, Option.getD_some, Bool.and_eq_true,
    ip_expF_none]
  simp only [and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3, of_decide_eq_true h4,
      of_decide_eq_true h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨decide_eq_true h1, decide_eq_true h2, decide_eq_true h3, decide_eq_true h4,
      decide_eq_true h5⟩

theorem ip_mem_mons (P : Params) (pad : List Unit) (n : ℕ)
    (hpad : mOf P * Aof P n ≤ pad.length) (hpadB : Bof P n + 1 ≤ pad.length) (u : List ℕ) :
    u ∈ mons P pad n ↔ ∃ x ys, u = x :: ys ∧ x < mOf P * Aof P n ∧ ys.length = P.d + 1 ∧
      (∀ a ∈ ys, a ≤ Bof P n) ∧ eligible P (Kof P n) (Aof P n) (Bof P n) (x :: ys) = true := by
  unfold mons
  rw [ip_rng_eq hpad, ip_rng_eq hpadB, List.mem_filter, List.mem_flatMap]
  constructor
  · rintro ⟨⟨x, hx, hu⟩, hel⟩
    rw [List.mem_map] at hu
    obtain ⟨ys, hys, rfl⟩ := hu
    rw [ip_mem_vecs] at hys
    refine ⟨x, ys, rfl, List.mem_range.mp hx, hys.1, fun a ha => ?_, hel⟩
    have := List.mem_range.mp (hys.2 a ha); omega
  · rintro ⟨x, ys, rfl, hx, hl, hB, hel⟩
    refine ⟨⟨x, List.mem_range.mpr hx, List.mem_map.mpr ⟨ys, ?_, rfl⟩⟩, hel⟩
    rw [ip_mem_vecs]
    exact ⟨hl, fun a ha => List.mem_range.mpr (by have := hB a ha; omega)⟩

theorem mons_spec (P : Params) (pad : List Unit) (n : ℕ)
    (hpad : mOf P * Aof P n ≤ pad.length) (hpadB : Bof P n + 1 ≤ pad.length) :
    (mons P pad n).Nodup ∧
    (∀ u ∈ mons P pad n, u.length = P.d + 2 ∧ u[0]?.getD 0 < mOf P * Aof P n ∧
      ∀ i : ℕ, u[i + 1]?.getD 0 ≤ Bof P n) ∧
    (∀ s, s ∈ globalEligibleExponents P.d (mOf P) (Aof P n) (Kof P n) (Bof P n) P.W P.Cc ↔
      ∃ u ∈ mons P pad n, expF P.d u = s) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold mons
    rw [ip_rng_eq hpad, ip_rng_eq hpadB]
    apply List.Nodup.filter
    rw [List.nodup_flatMap]
    refine ⟨fun x _ => (ip_nodup_vecs List.nodup_range _).map (fun v w h => by simpa using h), ?_⟩
    refine List.nodup_range.imp ?_
    intro a b hab
    simp only [List.disjoint_iff_ne, List.mem_map]
    rintro _ ⟨v, _, rfl⟩ _ ⟨w, _, rfl⟩ h
    exact hab (List.cons.inj h).1
  · intro u hu
    obtain ⟨x, ys, rfl, hx, hl, hB, -⟩ := (ip_mem_mons P pad n hpad hpadB u).mp hu
    refine ⟨by simp [hl], by simpa using hx, fun i => ?_⟩
    simp only [List.getElem?_cons_succ]
    rcases h : ys[i]? with _ | a
    · simp
    · simpa using hB a (List.mem_of_getElem? h)
  · intro s
    rw [mem_globalEligibleExponents]
    constructor
    · intro hs
      set ys := List.ofFn (fun j : Fin (P.d + 1) => s (some j)) with hysdef
      have hyl : ys.length = P.d + 1 := by simp [ys]
      have hexp : expF P.d (s none :: ys) = s := by
        ext v
        rcases v with _ | j
        · rfl
        · rw [ip_expF_some, hysdef, List.getElem?_ofFn]; simp [Nat.lt_succ_iff.mp j.isLt]
      refine ⟨s none :: ys, ?_, hexp⟩
      rw [ip_mem_mons P pad n hpad hpadB]
      refine ⟨s none, ys, rfl, ?_, hyl, ?_, ?_⟩
      · have := hs.2.2.1; omega
      · intro a ha
        have h2 := hs.2.1
        unfold totalJetDegree at h2
        rw [Finsupp.degree_eq_weight_one, ← hexp, ip_weight_expF _ _ _ hyl (fun _ => 1), ip_wsum_eq] at h2
        rw [List.mem_iff_getElem] at ha
        obtain ⟨i, hi, rfl⟩ := ha
        have := Finset.single_le_sum (f := fun j : Fin ys.length => ys[j] * 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨i, hi⟩)
        simp only [mul_one] at this h2
        exact le_trans this h2
      · rw [ip_eligible_iff P _ _ _ _ _ hyl, hexp]; exact hs
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨x, ys, rfl, hx, hl, hB, hel⟩ := (ip_mem_mons P pad n hpad hpadB u).mp hu
      exact (ip_eligible_iff P _ _ _ _ _ hl).mp hel

end RSLDAlg
end

section
namespace RSLDAlg
open RSListDecoding MvPolynomial

theorem ip_monomial_prod {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type} [CommRing R]
    (s : σ →₀ ℕ) : (monomial s (1 : R)) = ∏ v, X v ^ s v := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by intro i; simp)]

theorem ip_CT_X_none {q d : ℕ} (α y : ZMod q) :
    contactTranslate (d := d) α y (X none) = C α + X none := by
  simp [contactTranslate, translateToU, rewriteUToE, localT]

theorem ip_CT_X_zero {q d : ℕ} (α y : ZMod q) :
    contactTranslate (d := d) α y (X (some 0)) =
      C y + X none * (X (some none) + localJetSum (R := ZMod q) (d := d)) := by
  simp [contactTranslate, translateToU, rewriteUToE, localT, localU, localE]

theorem ip_CT_X_succ {q d : ℕ} (α y : ZMod q) (i : Fin d) :
    contactTranslate (d := d) α y (X (some i.succ)) = X (some (some i)) := by
  simp [contactTranslate, translateToU, rewriteUToE, localY]

theorem ip_CT_monomial {q d : ℕ} (α y : ZMod q) (u : List ℕ) :
    contactTranslate (d := d) α y (monomial (expF d u) 1) =
      ((C α + X none) ^ (u[0]?.getD 0) *
        (C y + X none * (X (some none) + localJetSum (R := ZMod q) (d := d))) ^ (u[1]?.getD 0)) *
      monomial (keyFinsupp d ([0, 0] ++ u.drop 2)) 1 := by
  rw [ip_monomial_prod, ip_monomial_prod, map_prod]
  simp only [map_pow]
  rw [Fintype.prod_option, Fin.prod_univ_succ, Fintype.prod_option, Fintype.prod_option]
  rw [ip_CT_X_none, ip_CT_X_zero]
  simp only [ip_CT_X_succ, ip_keyFinsupp_none, ip_keyFinsupp_E, ip_keyFinsupp_Y]
  have h1 : expF d u none = u[0]?.getD 0 := rfl
  have h2 : expF d u (some 0) = u[1]?.getD 0 := rfl
  have h3 : ∀ i : Fin d, expF d u (some i.succ) = u[i.val + 2]?.getD 0 := fun i => rfl
  simp only [h1, h2, h3]
  simp [mul_assoc, Nat.add_comm]

theorem ip_reindex {M : Type} [AddCommMonoid M] (g : ℕ → ℕ → M) (a b m : ℕ)
    (h1 : ∀ i c, a < i → g i c = 0) (h2 : ∀ i c, b < c → g i c = 0)
    (h3 : ∀ i c, m ≤ i + c → g i c = 0) :
    ∑ i ∈ Finset.range (a + 1), ∑ c ∈ Finset.range (b + 1), g i c =
      ∑ t ∈ Finset.range m, ∑ c ∈ Finset.range (t + 1), g (t - c) c := by
  set N := a + b + m + 1 with hN
  have hL : ∑ i ∈ Finset.range (a + 1), ∑ c ∈ Finset.range (b + 1), g i c =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N, g p.1 p.2 := by
    rw [← Finset.sum_product']
    apply Finset.sum_subset
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    · intro p _ hp
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
      rcases hp with hp | hp
      · exact h1 _ _ (by omega)
      · exact h2 _ _ (by omega)
  have hR : ∑ t ∈ Finset.range m, ∑ c ∈ Finset.range (t + 1), g (t - c) c =
      ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < m), g p.1 p.2 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij' (fun x _ => (x.1 - x.2, x.2)) (fun p _ => ⟨p.1 + p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · rintro ⟨t, c⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
      omega
    · intro p hp
      simp
    · intro x hx; rfl
  rw [hL, hR, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with h
  · rfl
  · exact h3 p.1 p.2 (by omega)

theorem ip_rwPoly_map {q d t c : ℕ} :
    map (Int.castRingHom (ZMod q)) (rwPoly d t c) =
      X none ^ t * (X (some none) + localJetSum (R := ZMod q) (d := d)) ^ c := by
  simp [rwPoly, localJetSum, localJetTerm, localT, localY, map_sum]

theorem ip_coeff_rwPoly_zero {d t c : ℕ} (k : LocalVariable d →₀ ℕ) (hk : k none < t) :
    coeff k (rwPoly d t c) = 0 := by
  classical
  unfold rwPoly
  rw [X_pow_eq_monomial, coeff_monomial_mul', if_neg]
  intro h
  have := h none
  simp at this
  omega

theorem ip_expand {q d : ℕ} (α y : ZMod q) (a b : ℕ) :
    (C α + X none) ^ a *
        (C y + X none * (X (some none) + localJetSum (R := ZMod q) (d := d))) ^ b =
      ∑ i ∈ Finset.range (a + 1), ∑ c ∈ Finset.range (b + 1),
        C (((b.choose c : ZMod q) * y ^ (b - c)) * ((a.choose i : ZMod q) * α ^ (a - i))) *
          map (Int.castRingHom (ZMod q)) (rwPoly d (i + c) c) := by
  rw [add_comm (C α), add_comm (C y), add_pow, add_pow, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro c _
  rw [ip_rwPoly_map]
  simp only [map_mul, map_pow, map_natCast, mul_pow]
  ring

theorem ip_coeff_F {q d m : ℕ} (α y : ZMod q) (a b : ℕ) (k : LocalVariable d →₀ ℕ) (hk : k none < m) :
    coeff k ((C α + X none) ^ a *
        (C y + X none * (X (some none) + localJetSum (R := ZMod q) (d := d))) ^ b) =
      ∑ t ∈ Finset.range m, ∑ c ∈ Finset.range (t + 1),
        ((b.choose c : ZMod q) * y ^ (b - c)) * ((a.choose (t - c) : ZMod q) * α ^ (a - (t - c))) *
          ((coeff k (rwPoly d t c) : ℤ) : ZMod q) := by
  rw [ip_expand]
  simp only [coeff_sum, coeff_C_mul, coeff_map, eq_intCast]
  have := ip_reindex (fun i c => ((b.choose c : ZMod q) * y ^ (b - c)) *
      ((a.choose i : ZMod q) * α ^ (a - i)) * ((coeff k (rwPoly d (i + c) c) : ℤ) : ZMod q)) a b m
    (fun i c h => by simp [Nat.choose_eq_zero_of_lt h])
    (fun i c h => by simp [Nat.choose_eq_zero_of_lt h])
    (fun i c h => by simp [ip_coeff_rwPoly_zero k (show k none < i + c by omega)])
  rw [this]
  apply Finset.sum_congr rfl; intro t _
  apply Finset.sum_congr rfl; intro c hc
  rw [Finset.mem_range] at hc
  rw [show t - c + c = t by omega]

end RSLDAlg
end

section
namespace RSLDAlg

theorem ip_md {q : ℕ} (hq : q ≠ 0) : md q = q := by simp [md, hq]

theorem ip_cast_mm {q : ℕ} (hq : q ≠ 0) (x y : ℕ) : ((mm q x y : ℕ) : ZMod q) = x * y := by
  simp [mm, ip_md hq, ZMod.natCast_mod]

theorem ip_cast_sumM {q : ℕ} (hq : q ≠ 0) (xs : List ℕ) :
    ((sumM q xs : ℕ) : ZMod q) = (xs.map (fun x : ℕ => (x : ZMod q))).sum := by
  unfold sumM
  suffices h : ∀ s0 : ℕ, ((xs.foldl (fun s x => (s + x) % md q) s0 : ℕ) : ZMod q) =
      (s0 : ZMod q) + (xs.map (fun x : ℕ => (x : ZMod q))).sum by simpa using h 0
  induction xs with
  | nil => intro s0; simp
  | cons x xs ih =>
    intro s0
    rw [List.foldl_cons, ih]
    simp [ip_md hq, ZMod.natCast_mod, add_assoc]

theorem ip_cast_mod_md {q : ℕ} (hq : q ≠ 0) (n : ℕ) : ((n % md q : ℕ) : ZMod q) = n := by
  rw [ip_md hq, ZMod.natCast_mod]

theorem ip_cast_pw {q : ℕ} (hq : q ≠ 0) (pad : List Unit) (x e : ℕ) (he : e ≤ pad.length) :
    ((pw pad q x e : ℕ) : ZMod q) = (x : ZMod q) ^ e := by
  unfold pw
  rw [ip_rng_eq he]
  clear he
  suffices h : ∀ s0 : ℕ, (((List.range e).foldl (fun acc _ => acc * x % md q) s0 : ℕ) : ZMod q) =
      (s0 : ZMod q) * (x : ZMod q) ^ e by
    rw [h, ip_cast_mod_md hq]; simp
  induction e with
  | zero => intro s0; simp
  | succ e ih =>
    intro s0
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ip_cast_mod_md hq,
      Nat.cast_mul, ih, pow_succ]
    ring

theorem ip_dfac_eq (pad : List Unit) (u s : ℕ) (hs : s ≤ pad.length) :
    dfac pad u s = u.descFactorial s := by
  unfold dfac
  rw [ip_rng_eq hs]
  clear hs
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ, List.foldl_append, ih, Nat.descFactorial_succ]
    simp [mul_comm]

theorem ip_fac_eq (pad : List Unit) (s : ℕ) (hs : s ≤ pad.length) :
    fac pad s = s.factorial := by
  unfold fac
  rw [ip_rng_eq hs]
  clear hs
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ, List.foldl_append, ih, Nat.factorial_succ]
    simp [mul_comm]

theorem ip_cast_chs {q : ℕ} (hq : q ≠ 0) (pad : List Unit) (u s : ℕ) (hs : s ≤ pad.length) :
    ((chs pad q u s : ℕ) : ZMod q) = ((u.choose s : ℕ) : ZMod q) := by
  unfold chs
  rw [ip_dfac_eq pad u s hs, ip_fac_eq pad s hs, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos s), ip_md hq, ZMod.natCast_mod]

theorem ip_cast_zres {q : ℕ} (hq : q ≠ 0) (z : ℤ) : ((zres q z : ℕ) : ZMod q) = (z : ZMod q) := by
  unfold zres nm
  split_ifs with h
  · have hle : z.natAbs % md q ≤ md q := (Nat.mod_lt _ (by rw [ip_md hq]; omega)).le
    rw [ip_cast_mod_md hq, Nat.cast_sub hle, ip_cast_mod_md hq, ip_md hq, ZMod.natCast_self, zero_sub]
    have h2 : ((z.natAbs : ℕ) : ZMod q) = ((-z : ℤ) : ZMod q) := by
      rw [← Int.cast_natCast]; congr 1; omega
    rw [h2]; push_cast; ring
  · rw [ip_cast_mod_md hq, ← Int.cast_natCast]
    congr 1; omega

theorem ip_list_sum_range {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem ip_lookup_eq (tab : List (List ℕ × ℤ)) (key : List ℕ) (F : List ℕ → ℤ)
    (hF : ∀ p ∈ tab, p.2 = F p.1) (hex : ∃ p ∈ tab, p.1 = key) : lookup tab key = F key := by
  unfold lookup
  obtain ⟨p, hp, rfl⟩ := hex
  have hne : tab.filter (fun r => leq r.1 p.1) ≠ [] := by
    intro h
    rw [List.filter_eq_nil_iff] at h
    exact h p hp (by simp [ip_leq_iff])
  obtain ⟨r, rs, hrs⟩ := List.exists_cons_of_ne_nil hne
  rw [hrs]
  have hr : r ∈ tab.filter (fun r => leq r.1 p.1) := by rw [hrs]; simp
  rw [List.mem_filter, ip_leq_iff] at hr
  simp only [List.head?_cons, Option.getD_some]
  rw [hF r hr.1, hr.2]

end RSLDAlg
end

section
namespace RSLDAlg
open RSListDecoding MvPolynomial

theorem ip_keysOf_iff {d m W : ℕ} {e : List ℕ} :
    e ∈ keysOf d m W ↔ (e.length = d + 2 ∧ ∀ a ∈ e, a ∈ List.range (W + 2 * m + 1)) ∧
      e[0]?.getD 0 + d * e[1]?.getD 0 < m ∧ e[2]?.getD 0 ≤ 2 * m - 1 ∧
      (((e.drop 2).zip (List.range d)).map (fun p => p.1 * p.2)).foldl (· + ·) 0 ≤ W + m - 1 := by
  unfold keysOf
  rw [List.mem_filter, ip_mem_vecs]
  constructor
  · rintro ⟨h0, h⟩
    simp only [Bool.and_eq_true] at h
    exact ⟨h0, of_decide_eq_true h.1.1, of_decide_eq_true h.1.2, of_decide_eq_true h.2⟩
  · rintro ⟨h0, h1, h2, h3⟩
    simp only [Bool.and_eq_true]
    exact ⟨h0, ⟨decide_eq_true h1, decide_eq_true h2⟩, decide_eq_true h3⟩

theorem ip_zip_mul_mono (l1 l2 r : List ℕ) (hlen : l1.length = l2.length)
    (h : ∀ i : ℕ, l1[i]?.getD 0 ≤ l2[i]?.getD 0) :
    ((l1.zip r).map (fun p => p.1 * p.2)).sum ≤ ((l2.zip r).map (fun p => p.1 * p.2)).sum := by
  induction l1 generalizing l2 r with
  | nil => simp
  | cons a l1 ih =>
    cases l2 with
    | nil => simp at hlen
    | cons b l2 =>
      cases r with
      | nil => simp
      | cons x r =>
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
        have hab : a ≤ b := by simpa using h 0
        have := ih l2 r (by simpa using hlen) (fun i => by simpa using h (i + 1))
        have : a * x ≤ b * x := Nat.mul_le_mul_right _ hab
        omega

theorem ip_sub_get (e u : List ℕ) (j : ℕ) (hj : j + 2 < e.length) (hju : j + 2 < u.length) :
    (e.take 2 ++ ((e.drop 2).zip (u.drop 2)).map (fun p => p.1 - p.2))[j + 2]?.getD 0 =
      e[j + 2]?.getD 0 - u[j + 2]?.getD 0 := by
  have h2 : (e.take 2).length = 2 := by simp; omega
  rw [List.getElem?_append_right (by omega), h2, Nat.add_sub_cancel]
  have h3 : ((e.drop 2).zip (u.drop 2))[j]? = some (e[j + 2], u[j + 2]) := by
    rw [List.getElem?_eq_getElem (by simp; omega)]
    simp [Nat.add_comm]
  rw [List.getElem?_map, h3, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hju]
  rfl

theorem ip_key_get01 (e zs : List ℕ) (he : 2 ≤ e.length) :
    (e.take 2 ++ zs)[0]?.getD 0 = e[0]?.getD 0 ∧ (e.take 2 ++ zs)[1]?.getD 0 = e[1]?.getD 0 := by
  constructor
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take]; simp
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take]; simp

theorem ip_zs_get (e u : List ℕ) (d : ℕ) (hl : e.length = d + 2) (hu : u.length = d + 2) (i : ℕ) :
    (((e.drop 2).zip (u.drop 2)).map (fun p => p.1 - p.2))[i]?.getD 0 ≤ (e.drop 2)[i]?.getD 0 := by
  by_cases hi : i < d
  · have := ip_sub_get e u i (by omega) (by omega)
    have h2 : (e.take 2).length = 2 := by simp; omega
    rw [List.getElem?_append_right (by omega), h2, Nat.add_sub_cancel] at this
    rw [this, List.getElem?_drop, Nat.add_comm]
    omega
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp

theorem ip_e'_mem {d m W : ℕ} {e u : List ℕ} (he : e ∈ keysOf d m W) (hu : u.length = d + 2) :
    e.take 2 ++ ((e.drop 2).zip (u.drop 2)).map (fun p => p.1 - p.2) ∈ keysOf d m W := by
  obtain ⟨⟨hl, hent⟩, h1, h2, h3⟩ := ip_keysOf_iff.mp he
  have hzl : (((e.drop 2).zip (u.drop 2)).map (fun p => p.1 - p.2)).length = d := by
    simp [hl, hu]
  obtain ⟨g0, g1⟩ := ip_key_get01 e (((e.drop 2).zip (u.drop 2)).map (fun p => p.1 - p.2)) (by omega)
  have hdrop : (e.take 2 ++ ((e.drop 2).zip (u.drop 2)).map (fun p => p.1 - p.2)).drop 2 =
      ((e.drop 2).zip (u.drop 2)).map (fun p => p.1 - p.2) :=
    List.drop_left' (by simp; omega)
  rw [ip_keysOf_iff]
  refine ⟨⟨by simp only [List.length_append, hzl, List.length_take]; omega, ?_⟩,
    by rw [g0, g1]; exact h1, ?_, ?_⟩
  · intro a ha
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · exact hent a (List.mem_of_mem_take ha)
    · rw [List.mem_map] at ha
      obtain ⟨p, hp, rfl⟩ := ha
      have := hent p.1 (List.mem_of_mem_drop (List.of_mem_zip hp).1)
      rw [List.mem_range] at this ⊢; omega
  · by_cases hd : 0 < d
    · have := ip_sub_get e u 0 (by omega) (by omega)
      simp only [Nat.zero_add] at this
      rw [this]; omega
    · rw [List.getElem?_eq_none (by simp only [List.length_append, hzl, List.length_take]; omega)]
      simp
  · rw [hdrop, ip_foldl_add]
    rw [ip_foldl_add] at h3
    refine le_trans (ip_zip_mul_mono _ (e.drop 2) _ (by simp [hl, hu]) (ip_zs_get e u d hl hu)) h3

theorem ip_key_sub (d : ℕ) (e u : List ℕ) (hl : e.length = d + 2) (hu : u.length = d + 2) :
    keyFinsupp d (e.take 2 ++ ((e.drop 2).zip (u.drop 2)).map (fun p => p.1 - p.2)) =
      keyFinsupp d e - keyFinsupp d ([0, 0] ++ u.drop 2) := by
  obtain ⟨g0, g1⟩ := ip_key_get01 e (((e.drop 2).zip (u.drop 2)).map (fun p => p.1 - p.2)) (by omega)
  ext v
  rcases v with _ | _ | j
  · rw [Finsupp.tsub_apply, ip_keyFinsupp_none, ip_keyFinsupp_none, ip_keyFinsupp_none, g0]; simp
  · rw [Finsupp.tsub_apply, ip_keyFinsupp_E, ip_keyFinsupp_E, ip_keyFinsupp_E, g1]; simp
  · rw [Finsupp.tsub_apply, ip_keyFinsupp_Y, ip_keyFinsupp_Y, ip_keyFinsupp_Y,
      ip_sub_get e u j (by omega) (by omega)]
    simp [List.getElem?_drop, Nat.add_comm]

theorem ip_cond_iff (d : ℕ) (e u : List ℕ) (hl : e.length = d + 2) (hu : u.length = d + 2) :
    (((u.drop 2).zip (e.drop 2)).filter (fun p => decide (p.2 < p.1))).isEmpty = true ↔
      keyFinsupp d ([0, 0] ++ u.drop 2) ≤ keyFinsupp d e := by
  rw [List.isEmpty_iff, List.filter_eq_nil_iff, Finsupp.le_def]
  constructor
  · intro h v
    rcases v with _ | _ | j
    · rw [ip_keyFinsupp_none]; simp
    · rw [ip_keyFinsupp_E]; simp
    · rw [ip_keyFinsupp_Y, ip_keyFinsupp_Y]
      have hmem : (u[j.val + 2], e[j.val + 2]) ∈ (u.drop 2).zip (e.drop 2) := by
        rw [List.mem_iff_getElem]
        exact ⟨j.val, by simp; omega, by simp [Nat.add_comm]⟩
      have := h _ hmem
      simp only [decide_eq_true_eq, not_lt] at this
      simp [List.getElem?_drop, Nat.add_comm, List.getElem?_eq_getElem (show j.val + 2 < e.length by omega),
        List.getElem?_eq_getElem (show j.val + 2 < u.length by omega)]
      simpa [Nat.add_comm] using this
  · intro h p hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    simp only [List.length_zip, List.length_drop, hl, hu, min_self] at hi
    have := h (some (some ⟨i, by omega⟩))
    rw [ip_keyFinsupp_Y, ip_keyFinsupp_Y] at this
    simp [List.getElem?_drop, List.getElem?_eq_getElem (show i + 2 < e.length by omega),
      List.getElem?_eq_getElem (show 2 + i < u.length by omega)] at this
    simp only [List.getElem_zip, List.getElem_drop, decide_eq_true_eq, not_lt]
    simpa [Nat.add_comm] using this

theorem ip_sum_flatMap {M : Type} [AddCommMonoid M] {β : Type} (l : List β) (f : β → List M) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem ip_tab_lookup {d m W t c : ℕ} {e' : List ℕ} (ht : t < m) (hc : c ≤ t) (he' : e' ∈ keysOf d m W) :
    lookup (tabOf d m W) ([t, c] ++ e') = (rwPoly d t c).coeff (keyFinsupp d e') := by
  have := ip_lookup_eq (tabOf d m W) ([t, c] ++ e')
    (fun l => (rwPoly d (l[0]?.getD 0) (l[1]?.getD 0)).coeff (keyFinsupp d (l.drop 2)))
    (by
      intro p hp
      unfold tabOf at hp
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp
      obtain ⟨t', _, c', _, e, _, rfl⟩ := hp
      simp)
    ⟨([t, c] ++ e', (rwPoly d t c).coeff (keyFinsupp d e')), by
      unfold tabOf
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨t, ht, c, by omega, e', he', rfl⟩, rfl⟩
  rw [this]; simp

theorem entry_spec (P : Params) {q : ℕ} [Fact q.Prime] (pad : List Unit) (α y : ZMod q)
    (e u : List ℕ) (he : e ∈ keysOf P.d (mOf P) P.W) (hu : u.length = P.d + 2)
    (hm : mOf P ≤ pad.length) (hu0 : u[0]?.getD 0 ≤ pad.length) (hu1 : u[1]?.getD 0 ≤ pad.length) :
    (entry P pad q α.val y.val e u : ZMod q) =
      MvPolynomial.coeff (keyFinsupp P.d e)
        (contactTranslate (d := P.d) α y (MvPolynomial.monomial (expF P.d u) 1)) := by
  have hq : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  have : NeZero q := ⟨hq⟩
  obtain ⟨⟨hel, _⟩, he1, _, _⟩ := ip_keysOf_iff.mp he
  rw [ip_CT_monomial, coeff_mul_monomial']
  unfold entry
  by_cases hc : keyFinsupp P.d ([0, 0] ++ u.drop 2) ≤ keyFinsupp P.d e
  · rw [if_pos ((ip_cond_iff P.d e u hel hu).mpr hc), if_pos hc, mul_one, ← ip_key_sub P.d e u hel hu]
    have hk : (keyFinsupp P.d (e.take 2 ++ ((e.drop 2).zip (u.drop 2)).map (fun p => p.1 - p.2))) none
        < mOf P := by
      rw [ip_keyFinsupp_none, (ip_key_get01 e _ (by omega)).1]; omega
    rw [ip_coeff_F (m := mOf P) α y _ _ _ hk]
    rw [ip_cast_sumM hq, List.map_flatMap, ip_sum_flatMap, ip_rng_eq hm, ip_list_sum_range]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    rw [ip_rng_eq (show t + 1 ≤ pad.length by omega), List.map_map, ip_list_sum_range]
    apply Finset.sum_congr rfl
    intro c hc'
    rw [Finset.mem_range] at hc'
    simp only [Function.comp_apply]
    rw [ip_cast_mm hq, ip_cast_mm hq, ip_cast_mm hq, ip_cast_mm hq,
      ip_cast_chs hq pad _ _ (by omega), ip_cast_pw hq pad _ _ (by omega),
      ip_cast_chs hq pad _ _ (by omega), ip_cast_pw hq pad _ _ (by omega), ip_cast_zres hq,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, List.append_assoc,
      ip_tab_lookup ht (by omega) (ip_e'_mem he hu)]
  · rw [if_neg (fun h => hc ((ip_cond_iff P.d e u hel hu).mp h)), if_neg hc]
    simp

end RSLDAlg
end

section

end


