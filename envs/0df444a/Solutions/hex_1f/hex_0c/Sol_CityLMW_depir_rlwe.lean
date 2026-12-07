-- Prove2me | solution 1 for CityLMW.depir_rlwe
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T22:31:26.676069+00:00
-- url     : https://prove2.me/submissions/9c95f724-3d1e-46bf-a8b2-e7bdbd1d0124

import Definitions.hex_60.hex_c0.Def_CityLMW

-- ===== Interp =====

namespace CityLMW

open MvPolynomial

lemma interp_eq_sum_indicator {d m : ℕ} [Fact d.Prime] (y : (Fin m → ZMod d) → ZMod d) :
    interp y = ∑ x : Fin m → ZMod d, C (y x) * MvPolynomial.indicator x := by
  simp only [interp, MvPolynomial.indicator, ZMod.card]

lemma indivDegLT_iff_mem {d m : ℕ} [Fact d.Prime] (f : MvPolynomial (Fin m) (ZMod d)) :
    IndivDegLT d f ↔ f ∈ restrictDegree (Fin m) (ZMod d) (Fintype.card (ZMod d) - 1) := by
  have hd : 0 < d := (Fact.out : d.Prime).pos
  rw [ZMod.card, mem_restrictDegree, IndivDegLT]
  simp only [degreeOf_lt_iff hd]
  constructor
  · intro h s hs i; have := h i s hs; omega
  · intro h i s hs; have := h s hs i; omega

lemma interp_mem {d m : ℕ} [Fact d.Prime] (y : (Fin m → ZMod d) → ZMod d) :
    interp y ∈ restrictDegree (Fin m) (ZMod d) (Fintype.card (ZMod d) - 1) := by
  rw [interp_eq_sum_indicator]
  refine Submodule.sum_mem _ fun x _ => ?_
  rw [C_mul']
  exact Submodule.smul_mem _ _ (indicator_mem_restrictDegree x)

lemma eval_interp {d m : ℕ} [Fact d.Prime] (y : (Fin m → ZMod d) → ZMod d)
    (x : Fin m → ZMod d) : eval x (interp y) = y x := by
  rw [interp_eq_sum_indicator, map_sum, Finset.sum_eq_single x]
  · simp [eval_indicator_apply_eq_one]
  · intro b _ hb
    simp [eval_indicator_apply_eq_zero x b (Ne.symm hb)]
  · simp

theorem interp_spec' (d m : ℕ) [Fact d.Prime] (y : (Fin m → ZMod d) → ZMod d) :
    IndivDegLT d (interp y) ∧ (∀ x, eval x (interp y) = y x) ∧
      ∀ g : MvPolynomial (Fin m) (ZMod d), IndivDegLT d g → (∀ x, eval x g = y x) →
        g = interp y := by
  refine ⟨(indivDegLT_iff_mem _).2 (interp_mem y), eval_interp y, fun g hg hgy => ?_⟩
  have h0 : g - interp y = 0 := by
    apply eq_zero_of_eval_eq_zero
    · intro v; simp [hgy, eval_interp]
    · exact Submodule.sub_mem _ ((indivDegLT_iff_mem _).1 hg) (interp_mem y)
  exact sub_eq_zero.1 h0

end CityLMW

-- ===== ToPoly =====

namespace CityLMW

open MvPolynomial

lemma nat_eq_of_digits_eq (d : ℕ) (hd : 0 < d) :
    ∀ (m a b : ℕ), a < d ^ m → b < d ^ m →
      (∀ j < m, a / d ^ j % d = b / d ^ j % d) → a = b := by
  intro m
  induction m with
  | zero => intro a b ha hb _; simp at ha hb; omega
  | succ m ih =>
    intro a b ha hb h
    have h0 := h 0 (by omega)
    simp only [pow_zero, Nat.div_one] at h0
    have hq : a / d = b / d := by
      apply ih
      · rw [Nat.div_lt_iff_lt_mul hd, ← pow_succ]; exact ha
      · rw [Nat.div_lt_iff_lt_mul hd, ← pow_succ]; exact hb
      · intro j hj
        have := h (j + 1) (by omega)
        rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
    rw [← Nat.div_add_mod a d, ← Nat.div_add_mod b d, hq, h0]

lemma digits_injective (d m : ℕ) [Fact d.Prime] (a b : ℕ) (ha : a < d ^ m) (hb : b < d ^ m)
    (h : digits d m a = digits d m b) : a = b := by
  have hd : 0 < d := (Fact.out : d.Prime).pos
  apply nat_eq_of_digits_eq d hd m a b ha hb
  intro j hj
  have := congrArg ZMod.val (congrFun h ⟨j, hj⟩)
  simp only [digits, ZMod.val_natCast, Nat.mod_mod] at this
  exact this

theorem to_poly' (d m : ℕ) [Fact d.Prime] {N : ℕ} (hN : N ≤ d ^ m) (DB : Fin N → Bool) :
    IndivDegLT d (toPoly d m DB) ∧ (toPoly d m DB).totalDegree ≤ m * (d - 1) ∧
      (toPoly d m DB).support.card ≤ d ^ m ∧
      ∀ i : Fin N, eval (digits d m i) (toPoly d m DB) = bit (DB i) := by
  have hd : 0 < d := (Fact.out : d.Prime).pos
  obtain ⟨hdeg, heval, -⟩ := interp_spec' d m
    (fun x => ∑ i : Fin N, if digits d m i = x then bit (DB i) else 0)
  have hdeg' : IndivDegLT d (toPoly d m DB) := hdeg
  have hlt : ∀ s ∈ (toPoly d m DB).support, ∀ i, s i < d := by
    intro s hs i
    exact (degreeOf_lt_iff hd).1 (hdeg' i) s hs
  refine ⟨hdeg', ?_, ?_, ?_⟩
  · rw [totalDegree, Finset.sup_le_iff]
    intro s hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ i : Fin m, s i ≤ ∑ _i : Fin m, (d - 1) :=
          Finset.sum_le_sum fun i _ => by have := hlt s hs i; omega
      _ = m * (d - 1) := by simp
  · calc (toPoly d m DB).support.card
        ≤ (Finset.univ : Finset (Fin m → Fin d)).card := by
          refine Finset.card_le_card_of_injOn (fun s i => (⟨s i % d, Nat.mod_lt _ hd⟩ : Fin d)) ?_ ?_
          · intro s _; simp
          · intro s hs t ht hst
            ext i
            have := congrArg Fin.val (congrFun hst i)
            simp only at this
            rwa [Nat.mod_eq_of_lt (hlt s hs i), Nat.mod_eq_of_lt (hlt t ht i)] at this
      _ = d ^ m := by simp
  · intro i
    show eval (digits d m i) (interp _) = _
    rw [heval, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [if_neg]
      intro h
      exact hj (Fin.ext (digits_injective d m j i (by omega) (by omega) h))
    · simp

end CityLMW

-- ===== Correct =====

namespace CityLMW

open MvPolynomial

open Classical in
theorem coeff_liftPoly {σ R : Type*} [CommRing R] {d : ℕ} (lift : ZMod d → R)
    (f : MvPolynomial σ (ZMod d)) (t : σ →₀ ℕ) :
    (liftPoly lift f).coeff t = if t ∈ f.support then lift (f.coeff t) else 0 := by
  unfold liftPoly
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']

theorem support_liftPoly {σ R : Type*} [CommRing R] {d : ℕ} (lift : ZMod d → R)
    (f : MvPolynomial σ (ZMod d)) : (liftPoly lift f).support ⊆ f.support := by
  intro t ht
  rw [mem_support_iff, coeff_liftPoly] at ht
  by_contra h
  exact ht (if_neg h)

theorem indiv_liftPoly {σ R : Type*} [CommRing R] {d : ℕ} (hd : 0 < d) (lift : ZMod d → R)
    (f : MvPolynomial σ (ZMod d)) (hf : IndivDegLT d f) : IndivDegLT d (liftPoly lift f) := by
  intro i
  rw [degreeOf_lt_iff hd]
  intro s hs
  exact (degreeOf_lt_iff hd).1 (hf i) s (support_liftPoly lift f hs)

theorem depir_correct' (d m N : ℕ) [Fact d.Prime] (E : ASHE d) (PP : PolyPrep E.R m)
    (D T : ℕ) (hN : N ≤ d ^ m) (hD : m * (d - 1) < D) (hT : d ^ m ≤ T)
    (hE : E.Correct D T) (hPP : PP.Correct d) :
    (depirOfASHE d m N E PP).Correct := by
  intro DB i qc
  have hd : 0 < d := (Fact.out : d.Prime).pos
  obtain ⟨hind, htot, hcard, heval⟩ := to_poly' d m hN DB
  show decide (E.dec (E.gen qc.1) (PP.evalAt (PP.prep (liftPoly E.lift (toPoly d m DB)))
    (fun j => E.enc (E.gen qc.1) (digits d m i j) (qc.2 j))) = 1) = DB i
  rw [hPP _ (indiv_liftPoly hd _ _ hind),
    hE m _ (le_trans hcard hT) (lt_of_le_of_lt htot hD), heval]
  have h10 : (1 : ZMod d) ≠ 0 := by
    have : Fact (1 < d) := ⟨(Fact.out : d.Prime).one_lt⟩
    exact one_ne_zero
  cases DB i <;> simp [bit, h10.symm]

end CityLMW

-- ===== Secure =====

namespace CityLMW

theorem depir_secure' (d m N : ℕ) [NeZero d] (E : ASHE d) (PP : PolyPrep E.R m)
    (A : DAdv N (depirOfASHE d m N E PP).Ct) :
    advDEPIR (depirOfASHE d m N E PP) A = advCPA E m (depirRed d m N E A) := by
  rfl

end CityLMW

-- ===== Hybrid =====

namespace CityLMW

section Hyb

variable {N : ℕ} {Ct : Type}

/-- Path-wise congruence for transcripts. -/
theorem trans_congr_path (A : MAdv N Ct) (ω : A.Ω) (ans ans' : ℕ → Fin N × Fin N → Ct) :
    ∀ T : ℕ, (∀ t < T, ans t (A.next ω (trans A ω ans t)) =
        ans' t (A.next ω (trans A ω ans t))) →
      trans A ω ans T = trans A ω ans' T
  | 0, _ => rfl
  | T + 1, h => by
    have ih := trans_congr_path A ω ans ans' T (fun t ht => h t (Nat.lt_succ_of_lt ht))
    simp only [trans]
    rw [← ih, h T (Nat.lt_succ_self T)]

theorem trans_congr (A : MAdv N Ct) (ω : A.Ω) (ans ans' : ℕ → Fin N × Fin N → Ct) (T : ℕ)
    (h : ∀ t < T, ∀ p, ans t p = ans' t p) : trans A ω ans T = trans A ω ans' T :=
  trans_congr_path A ω ans ans' T (fun t ht => h t ht _)

end Hyb

section Main

variable {N : ℕ} (P : DEPIR N) (k : ℕ) (A : MAdv N P.Ct)

/-- Hybrid answers: steps `t < j` use `i₁`, the others `i₀`. -/
noncomputable def hAns (j : ℕ) (qcs : Fin k → P.QC) : ℕ → Fin N × Fin N → P.Ct :=
  fun t p => (P.query (if t < j then p.2 else p.1) (coinAt P qcs t)).1

noncomputable def hOut (j : ℕ) (w : A.Ω × (Fin k → P.QC)) : Bool :=
  A.guess w.1 (trans A w.1 (hAns P k j w.2) k)

theorem coinAt_update (qcs : Fin k → P.QC) (j : Fin k) (c : P.QC) (t : ℕ) :
    coinAt P (Function.update qcs j c) t = if t = (j : ℕ) then c else coinAt P qcs t := by
  unfold coinAt
  by_cases ht : t = (j : ℕ)
  · subst ht; simp
  · rw [if_neg ht]
    by_cases h1 : t < k
    · rw [dif_pos h1, dif_pos h1, Function.update_of_ne]
      intro h; apply ht; rw [← h]
    · rw [dif_neg h1, dif_neg h1]

theorem mOut_false (w : A.Ω × (Fin k → P.QC)) : mOut P k A false w = hOut P k A 0 w := by
  unfold mOut hOut hAns
  congr 2

theorem mOut_true (w : A.Ω × (Fin k → P.QC)) : mOut P k A true w = hOut P k A k w := by
  unfold mOut hOut
  congr 1
  apply trans_congr
  intro t ht p
  simp [hAns, sel, ht]

theorem dOut_hyb (b : Bool) (ω : A.Ω) (j : Fin k) (qcs : Fin k → P.QC) (c : P.QC) :
    dOut P (hybRed P k A) b ((ω, j, qcs), c) =
      hOut P k A ((j : ℕ) + if b then 1 else 0) (ω, Function.update qcs j c) := by
  simp only [dOut, hybRed, hOut]
  congr 1
  -- the reduction's transcript agrees path-wise with the hybrid transcript
  have hpre : ∀ T ≤ (j : ℕ),
      trans A ω (fun t p => (P.query p.2 (coinAt P qcs t)).1) T =
        trans A ω (hAns P k ((j : ℕ) + if b then 1 else 0) (Function.update qcs j c)) T := by
    intro T hT
    apply trans_congr
    intro t ht p
    have htj : t < (j : ℕ) := lt_of_lt_of_le ht hT
    have : t < (j : ℕ) + if b then 1 else 0 := by omega
    simp only [hAns, this, if_true, coinAt_update, Nat.ne_of_lt htj, if_false]
  apply trans_congr_path
  intro t ht
  rcases lt_trichotomy t (j : ℕ) with h | h | h
  · have : t < (j : ℕ) + if b then 1 else 0 := by omega
    simp only [hAns, h, this, if_true, coinAt_update, Nat.ne_of_lt h, if_false]
  · subst h
    -- the challenge step: the pair used equals the reduction's chosen pair
    have htr : trans A ω (fun t p =>
        if t < (j : ℕ) then (P.query p.2 (coinAt P qcs t)).1
        else if t = (j : ℕ) then (P.query (sel b (A.next ω (trans A ω
          (fun t p => (P.query p.2 (coinAt P qcs t)).1) (j : ℕ)))) c).1
        else (P.query p.1 (coinAt P qcs t)).1) (j : ℕ) =
        trans A ω (fun t p => (P.query p.2 (coinAt P qcs t)).1) (j : ℕ) := by
      apply trans_congr
      intro t ht p
      simp [ht]
    rw [htr, hpre (j : ℕ) le_rfl]
    cases b <;> simp [hAns, sel, coinAt_update]
  · have h1 : ¬ t < (j : ℕ) + if b then 1 else 0 := by
      cases b <;> simp <;> omega
    simp only [hAns, h1, if_false, coinAt_update, Nat.ne_of_gt h, not_lt.mpr h.le]

theorem prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = (∑ w, if E w then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) := by
  unfold prob
  rw [Finset.card_filter]
  push_cast
  rfl

/-- Sum of the hybrid indicator. -/
noncomputable def hS (j : ℕ) : ℝ :=
  ∑ ω : A.Ω, ∑ qcs : Fin k → P.QC, if hOut P k A j (ω, qcs) = true then (1 : ℝ) else 0

theorem sum_update (j : Fin k) (F : (Fin k → P.QC) → ℝ) :
    ∑ qcs : Fin k → P.QC, ∑ c : P.QC, F (Function.update qcs j c) =
      (Fintype.card P.QC : ℝ) * ∑ qcs, F qcs := by
  classical
  let e : (Fin k → P.QC) × P.QC ≃ (Fin k → P.QC) × P.QC :=
    { toFun := fun x => (Function.update x.1 j x.2, x.1 j)
      invFun := fun y => (Function.update y.1 j y.2, y.1 j)
      left_inv := by
        rintro ⟨x, c⟩
        simp
      right_inv := by
        rintro ⟨y, c⟩
        simp }
  rw [← Fintype.sum_prod_type' (f := fun qcs c => F (Function.update qcs j c))]
  have := Equiv.sum_comp e (fun y => F y.1)
  simp only [e, Equiv.coe_fn_mk] at this
  rw [this, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.mul_sum]

theorem prob_mOut (b : Bool) :
    prob (fun w => mOut P k A b w = true) =
      hS P k A (if b then k else 0) / (Fintype.card (A.Ω × (Fin k → P.QC)) : ℝ) := by
  classical
  rw [prob_eq_sum, hS, Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl; intro ω _
  apply Finset.sum_congr rfl; intro qcs _
  cases b
  · rw [mOut_false]; rfl
  · rw [mOut_true]; rfl

theorem prob_dOut (b : Bool) :
    prob (fun w => dOut P (hybRed P k A) b w = true) =
      (∑ j : Fin k, hS P k A ((j : ℕ) + if b then 1 else 0)) /
        ((k : ℝ) * (Fintype.card (A.Ω × (Fin k → P.QC)) : ℝ)) := by
  classical
  have hQ : (Fintype.card P.QC : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := P.QC)).ne'
  rw [prob_eq_sum]
  have hcard : (Fintype.card ((hybRed P k A).Ω × P.QC) : ℝ) =
      (Fintype.card P.QC : ℝ) *
        ((k : ℝ) * (Fintype.card (A.Ω × (Fin k → P.QC)) : ℝ)) := by
    show (Fintype.card ((A.Ω × Fin k × (Fin k → P.QC)) × P.QC) : ℝ) = _
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast; ring
  have hsum : (∑ w : (hybRed P k A).Ω × P.QC,
      if dOut P (hybRed P k A) b w = true then (1 : ℝ) else 0) =
      (Fintype.card P.QC : ℝ) * ∑ j : Fin k, hS P k A ((j : ℕ) + if b then 1 else 0) := by
    show (∑ w : (A.Ω × Fin k × (Fin k → P.QC)) × P.QC,
      if dOut P (hybRed P k A) b w = true then (1 : ℝ) else 0) = _
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    trans (∑ ω : A.Ω, ∑ j : Fin k, ∑ qcs : Fin k → P.QC, ∑ c : P.QC,
      if hOut P k A ((j : ℕ) + if b then 1 else 0) (ω, Function.update qcs j c) = true
      then (1 : ℝ) else 0)
    · refine Finset.sum_congr rfl (fun ω _ => Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun qcs _ => Finset.sum_congr rfl (fun c _ => ?_))))
      exact congrArg (fun x : Bool => if x = true then (1 : ℝ) else 0)
        (dOut_hyb P k A b ω j qcs c)
    · have hu : ∀ (ω : A.Ω) (j : Fin k), (∑ qcs : Fin k → P.QC, ∑ c : P.QC,
          if hOut P k A ((j : ℕ) + if b then 1 else 0) (ω, Function.update qcs j c) = true
          then (1 : ℝ) else 0) = (Fintype.card P.QC : ℝ) * ∑ qcs : Fin k → P.QC,
          if hOut P k A ((j : ℕ) + if b then 1 else 0) (ω, qcs) = true then (1 : ℝ) else 0 :=
        fun ω j => sum_update P k j (fun qcs =>
          if hOut P k A ((j : ℕ) + if b then 1 else 0) (ω, qcs) = true then (1 : ℝ) else 0)
      simp_rw [hu]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [hS, Finset.mul_sum]
  rw [hsum, hcard, mul_div_mul_left _ _ hQ]

theorem depir_hybrid' {N : ℕ} (P : DEPIR N) (k : ℕ) (A : MAdv N P.Ct) :
    advMulti P k A = k * advDEPIR P (hybRed P k A) := by
  unfold advMulti advDEPIR
  rw [prob_mOut, prob_mOut, prob_dOut, prob_dOut]
  simp only [Bool.false_eq_true, if_false, if_true, add_zero]
  set M : ℝ := (Fintype.card (A.Ω × (Fin k → P.QC)) : ℝ)
  have htel : (∑ j : Fin k, hS P k A (j : ℕ)) - ∑ j : Fin k, hS P k A ((j : ℕ) + 1) =
      hS P k A 0 - hS P k A k := by
    rw [Fin.sum_univ_eq_sum_range (fun j => hS P k A j),
      Fin.sum_univ_eq_sum_range (fun j => hS P k A (j + 1))]
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub']
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hX : (∑ j : Fin k, hS P k A (j : ℕ)) / ((k : ℝ) * M) -
        (∑ j : Fin k, hS P k A ((j : ℕ) + 1)) / ((k : ℝ) * M) =
        (hS P k A 0 - hS P k A k) / ((k : ℝ) * M) := by
      rw [div_sub_div_same, htel]
    convert (congrArg (fun z => (k : ℝ) * |z|) hX).symm using 1
    rw [div_sub_div_same, abs_div, abs_div, abs_mul]
    simp only [Nat.abs_cast]
    rcases eq_or_ne M 0 with hM | hM
    · simp [hM]
    · field_simp

end Main

end CityLMW

-- ===== Main =====

namespace CityLMW

theorem depir_main' (d m N : ℕ) [Fact d.Prime] (E : ASHE d) (PP : PolyPrep E.R m)
    (D T t : ℕ) (hN : N ≤ d ^ m) (hD : m * (d - 1) < D) (hT : d ^ m ≤ T)
    (hE : E.Correct D T) (hPP : PP.Correct d) (ht : ∀ x, (PP.probes x).length ≤ t) :
    (depirOfASHE d m N E PP).Correct ∧
    (∀ (ct : Fin m → E.R) (tab tab' : Fin PP.S → PP.Cell),
        (∀ a ∈ PP.probes ct, tab a = tab' a) →
          (depirOfASHE d m N E PP).resp tab ct = (depirOfASHE d m N E PP).resp tab' ct) ∧
    (∀ ct : Fin m → E.R, (PP.probes ct).length ≤ t) ∧
    ∀ (k : ℕ) (A : MAdv N (depirOfASHE d m N E PP).Ct),
      advMulti (depirOfASHE d m N E PP) k A =
        k * advCPA E m (depirRed d m N E (hybRed (depirOfASHE d m N E PP) k A)) := by
  refine ⟨depir_correct' d m N E PP D T hN hD hT hE hPP, fun ct tab tab' h => ?_, ht,
    fun k A => ?_⟩
  · show PP.recon ct ((PP.probes ct).map tab) = PP.recon ct ((PP.probes ct).map tab')
    rw [List.map_congr_left h]
  · have : NeZero d := ⟨(Fact.out : d.Prime).ne_zero⟩
    rw [depir_hybrid', depir_secure']

end CityLMW

-- ===== OptionA =====

namespace CityLMW

theorem option_a' (ε c : ℝ) (hε : 0 < ε) (hc : 1 ≤ c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ d m : ℕ, d.Prime ∧ N ≤ d ^ m ∧
      Real.logb 2 N ^ (2 / ε) < d ∧ (d : ℝ) ≤ 2 * Real.logb 2 N ^ (2 / ε) + 2 ∧
      (m : ℝ) ≤ ε / 2 * Real.logb 2 N / Real.logb 2 (Real.logb 2 N) + 1 ∧
      (d : ℝ) ^ m * (m * c * Real.logb 2 N) ^ m ≤
        d * (m * c * Real.logb 2 N) * (N : ℝ) ^ (1 + ε) := by
  set K : ℝ := max (max (2 * c) 4) ((2:ℝ) ^ (c * ε)) with hK
  refine ⟨⌈(2:ℝ) ^ K⌉₊, fun N hN => ?_⟩
  have hK4 : (4:ℝ) ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hKc2 : 2 * c ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKe : (2:ℝ) ^ (c * ε) ≤ K := le_max_right _ _
  have hKc : c ≤ K := by linarith
  have h2K : (2:ℝ) ^ K ≤ N := (Nat.ceil_le).1 hN
  have h16 : (16:ℝ) ≤ (2:ℝ) ^ K := by
    have : (2:ℝ) ^ (4:ℝ) ≤ (2:ℝ) ^ K := Real.rpow_le_rpow_of_exponent_le (by norm_num) hK4
    have h4 : (2:ℝ) ^ (4:ℝ) = 16 := by norm_num
    linarith
  have hNpos : (0:ℝ) < N := by linarith
  set L : ℝ := Real.logb 2 N with hL
  have hLK : K ≤ L := (Real.le_logb_iff_rpow_le (by norm_num) hNpos).2 h2K
  have hL1 : 1 < L := by linarith
  have hLpos : 0 < L := by linarith
  have hcpos : 0 < c := by linarith
  set lL : ℝ := Real.logb 2 L with hlL
  have hce : c * ε ≤ lL := (Real.le_logb_iff_rpow_le (by norm_num) hLpos).2 (by linarith)
  have hlLpos : 0 < lL := Real.logb_pos (by norm_num) hL1
  have hlc : Real.logb 2 c ≤ lL :=
    (Real.logb_le_logb (by norm_num) hcpos hLpos).2 (by linarith)
  set x : ℝ := L ^ (2 / ε) with hx
  have hxpos : 0 < x := Real.rpow_pos_of_pos hLpos _
  have hn0 : ⌈x⌉₊ ≠ 0 := by
    have := Nat.ceil_pos.2 hxpos
    omega
  obtain ⟨d, hd, hnd, hd2⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn0
  have hxn : x ≤ ⌈x⌉₊ := Nat.le_ceil _
  have hnx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hxpos.le
  have hnd' : (⌈x⌉₊ : ℝ) < d := by exact_mod_cast hnd
  have hd2' : (d : ℝ) ≤ 2 * (⌈x⌉₊ : ℝ) := by exact_mod_cast hd2
  have hxd : x < d := lt_of_le_of_lt hxn hnd'
  have hd1 : 1 < d := hd.one_lt
  have hN1 : 1 < N := by
    have : (1:ℝ) < N := by linarith
    exact_mod_cast this
  set m := Nat.clog d N with hm
  have hmpos : 0 < m := Nat.clog_pos hd1 hN1
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hpred : d ^ k < N := by
    have := Nat.pow_pred_clog_lt_self hd1 hN1
    rw [← hm, hk] at this
    simpa using this
  have hdpos : (0:ℝ) < d := by linarith
  have hpred' : (d : ℝ) ^ k < N := by exact_mod_cast hpred
  -- log bounds
  have hlogd : 2 / ε * lL < Real.logb 2 d := by
    have := Real.logb_lt_logb (b := 2) (by norm_num) hxpos hxd
    rwa [hx, Real.logb_rpow_eq_mul_logb_of_pos hLpos] at this
  have hkd : (k : ℝ) * Real.logb 2 d < L := by
    have := Real.logb_lt_logb (b := 2) (by norm_num) (pow_pos hdpos k) hpred'
    rwa [Real.logb_pow] at this
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hkb : (k : ℝ) * (2 / ε * lL) ≤ L := by
    have := mul_le_mul_of_nonneg_left hlogd.le hk0
    linarith
  have hkb2 : (k : ℝ) * (2 * lL) ≤ ε * L := by
    have h := mul_le_mul_of_nonneg_left hkb hε.le
    have : ε * ((k : ℝ) * (2 / ε * lL)) = (k : ℝ) * (2 * lL) := by
      field_simp
    linarith
  have hkL : (k : ℝ) ≤ ε / 2 * L / lL := by
    rw [le_div_iff₀ hlLpos]; linarith
  have hmR : (m : ℝ) = k + 1 := by rw [hk]; push_cast; ring
  have hmc : (m : ℝ) * c ≤ L := by
    rw [hmR]
    have h1 : (k : ℝ) * c ≤ L / 2 := by
      have : (k : ℝ) * c ≤ ε / 2 * L / lL * c := mul_le_mul_of_nonneg_right hkL hcpos.le
      have h2 : ε / 2 * L / lL * c = (c * ε / lL) * (L / 2) := by field_simp
      have h3 : c * ε / lL ≤ 1 := by rw [div_le_one hlLpos]; exact hce
      have h4 : (c * ε / lL) * (L / 2) ≤ 1 * (L / 2) :=
        mul_le_mul_of_nonneg_right h3 (by linarith)
      linarith
    nlinarith
  have hmpos' : (0:ℝ) < m := by exact_mod_cast hmpos
  refine ⟨d, m, hd, Nat.le_pow_clog hd1 N, hxd, by linarith, ?_, ?_⟩
  · rw [hmR]; linarith
  · have hmcpos : 0 < (m : ℝ) * c := mul_pos hmpos' hcpos
    have hlmc : Real.logb 2 ((m : ℝ) * c) ≤ lL :=
      (Real.logb_le_logb (by norm_num) hmcpos hLpos).2 hmc
    generalize hB : (m : ℝ) * c * L = B
    have hcL : 0 < B := by rw [← hB]; exact mul_pos hmcpos hLpos
    have hcLk : B ^ k ≤ (N : ℝ) ^ ε := by
      rw [← Real.logb_le_logb (b := 2) (by norm_num) (pow_pos hcL k)
        (Real.rpow_pos_of_pos hNpos _), Real.logb_pow,
        Real.logb_rpow_eq_mul_logb_of_pos hNpos, ← hB, Real.logb_mul hmcpos.ne' hLpos.ne']
      have : (k : ℝ) * (Real.logb 2 ((m : ℝ) * c) + lL) ≤ (k : ℝ) * (2 * lL) :=
        mul_le_mul_of_nonneg_left (by linarith) hk0
      linarith
    rw [hk, Real.rpow_add hNpos, Real.rpow_one, pow_succ, pow_succ]
    have h1 : (d : ℝ) ^ k * B ^ k ≤ N * (N : ℝ) ^ ε :=
      mul_le_mul hpred'.le hcLk (pow_pos hcL k).le hNpos.le
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hdpos hcL).le
    nlinarith [h2]
end CityLMW


-- ===== Negacyclic =====

namespace CityLMW
open Polynomial

namespace NC

variable {n : ℕ}

lemma monic_g {R : Type*} [CommRing R] (hn : 0 < n) : (X ^ n + 1 : R[X]).Monic := by
  simpa using monic_X_pow_add_C (1 : R) hn.ne'

lemma degree_g {R : Type*} [CommRing R] [Nontrivial R] (hn : 0 < n) :
    (X ^ n + 1 : R[X]).degree = n := by
  simpa using degree_X_pow_add_C hn (1 : R)

lemma modg_eq_self {R : Type*} [CommRing R] [Nontrivial R] (hn : 0 < n) {p : R[X]}
    (h : ∀ i, n ≤ i → p.coeff i = 0) : p %ₘ (X ^ n + 1) = p := by
  rw [modByMonic_eq_self_iff (monic_g hn), degree_g hn, degree_lt_iff_coeff_zero]
  intro i hi; exact h i (by exact_mod_cast hi)

lemma coeff_mod_ge {R : Type*} [CommRing R] [Nontrivial R] (hn : 0 < n) (p : R[X]) :
    ∀ i, n ≤ i → (p %ₘ (X ^ n + 1)).coeff i = 0 := by
  have h := degree_modByMonic_lt p (monic_g (R := R) hn)
  rw [degree_g hn, degree_lt_iff_coeff_zero] at h
  intro i hi; exact h i (by exact_mod_cast hi)

lemma mod_mul_left {R : Type*} [CommRing R] {g : R[X]} (hg : g.Monic) (p q : R[X]) :
    (p * q) %ₘ g = ((p %ₘ g) * q) %ₘ g := by
  apply modByMonic_eq_of_dvd_sub hg
  refine ⟨(p /ₘ g) * q, ?_⟩
  rw [modByMonic_eq_sub_mul_div p g]
  ring

/-- rotation by `X` modulo `X^n+1` -/
lemma rot_bound (hn : 0 < n) (w : ℤ[X]) (hw : ∀ i, n ≤ i → w.coeff i = 0) :
    ∀ i, ∃ k, (((w * X) %ₘ (X ^ n + 1)).coeff i).natAbs ≤ (w.coeff k).natAbs := by
  set c := w.coeff (n - 1)
  have hcoef : ∀ i, (w * X - C c * (X ^ n + 1)).coeff i =
      (if i = 0 then -c else w.coeff (i - 1) - (if i = n then c else 0)) := by
    intro i
    rcases i with _ | i
    · have h0n : (0 = n) = False := by simp; omega
      simp [coeff_X_pow, h0n]
    · simp only [coeff_sub, coeff_mul_X, coeff_C_mul, coeff_add, coeff_X_pow, coeff_one]
      simp
  have hz : (w * X) %ₘ (X ^ n + 1) = w * X - C c * (X ^ n + 1) := by
    rw [modByMonic_eq_of_dvd_sub (monic_g hn) (p₂ := w * X - C c * (X ^ n + 1))]
    · apply modg_eq_self hn
      intro i hi
      rw [hcoef]
      have : i ≠ 0 := by omega
      simp only [this, if_false]
      by_cases hin : i = n
      · subst hin; simp [c]
      · simp [hin, hw (i - 1) (by omega)]
    · exact ⟨C c, by ring⟩
  intro i
  rw [hz, hcoef]
  by_cases h0 : i = 0
  · exact ⟨n - 1, by simp [h0, c]⟩
  · by_cases hin : i = n
    · exact ⟨0, by simp [hin, c, hn.ne']⟩
    · exact ⟨i - 1, by simp [h0, hin]⟩

lemma shift_bound (hn : 0 < n) (v : ℤ[X]) (hv : ∀ i, n ≤ i → v.coeff i = 0) :
    ∀ j i, ∃ k, (((X ^ j * v) %ₘ (X ^ n + 1)).coeff i).natAbs ≤ (v.coeff k).natAbs := by
  intro j
  induction j with
  | zero => intro i; exact ⟨i, by rw [pow_zero, one_mul, modg_eq_self hn hv]⟩
  | succ j ih =>
    intro i
    have : (X ^ (j + 1) * v) %ₘ (X ^ n + 1) =
        (((X ^ j * v) %ₘ (X ^ n + 1)) * X) %ₘ (X ^ n + 1) := by
      rw [← mod_mul_left (monic_g hn)]; ring_nf
    obtain ⟨k', hk'⟩ := rot_bound hn _ (coeff_mod_ge hn (X ^ j * v)) i
    obtain ⟨k, hk⟩ := ih k'
    exact ⟨k, by rw [this]; exact hk'.trans hk⟩


lemma mod_coeff_mul_eq_sum (u v : ℤ[X]) (hu : u.natDegree < n) (i : ℕ) :
    ((u * v) %ₘ (X ^ n + 1)).coeff i =
      ∑ j ∈ Finset.range n, u.coeff j * ((X ^ j * v) %ₘ (X ^ n + 1)).coeff i := by
  conv_lhs => rw [as_sum_range' u n hu]
  rw [Finset.sum_mul]
  have h1 : ∀ j, monomial j (u.coeff j) * v = u.coeff j • (X ^ j * v) := by
    intro j; rw [smul_eq_C_mul, ← C_mul_X_pow_eq_monomial]; ring
  simp_rw [h1]
  have h2 := map_sum (modByMonicHom (X ^ n + 1 : ℤ[X])) (fun j => u.coeff j • (X ^ j * v))
    (Finset.range n)
  simp only [modByMonicHom_apply, smul_modByMonic] at h2
  rw [h2, finsetSum_coeff]
  simp

lemma natDegree_lt_of_coeff (hn : 0 < n) {u : ℤ[X]} (h : ∀ i, n ≤ i → u.coeff i = 0) :
    u.natDegree < n := by
  by_contra hc
  push Not at hc
  have h' := h _ hc
  rw [coeff_natDegree, leadingCoeff_eq_zero] at h'
  subst h'
  simp at hc
  omega

/-- `Good n A x`: all coefficients of `x mod (X^n+1)` have absolute value at most `A`. -/
def Good (n A : ℕ) (x : ℤ[X]) : Prop := ∀ i, ((x %ₘ (X ^ n + 1)).coeff i).natAbs ≤ A

/-- Core negacyclic product bound. -/
lemma good_mul (hn : 0 < n) {A G : ℕ} {x w : ℤ[X]} (hx : Good n A x)
    (hw : ∀ i, n ≤ i → w.coeff i = 0) (hG : ∀ i, (w.coeff i).natAbs ≤ G) :
    Good n (n * A * G) (x * w) := by
  intro i
  rw [mod_mul_left (monic_g hn), mod_coeff_mul_eq_sum _ _
    (natDegree_lt_of_coeff hn (coeff_mod_ge hn x))]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range n, ((x %ₘ (X ^ n + 1)).coeff j *
        ((X ^ j * w) %ₘ (X ^ n + 1)).coeff i).natAbs
      ≤ ∑ j ∈ Finset.range n, A * G := by
        apply Finset.sum_le_sum
        intro j _
        rw [Int.natAbs_mul]
        obtain ⟨k, hk⟩ := shift_bound hn w hw j i
        exact Nat.mul_le_mul (hx j) (hk.trans (hG k))
    _ = n * A * G := by simp [mul_assoc]


lemma good_mono {A B : ℕ} {x : ℤ[X]} (h : Good n A x) (hAB : A ≤ B) : Good n B x :=
  fun i => (h i).trans hAB

/-! ### From `ℤ[X]` to `Q n q` -/

/-- The reduction map `ℤ[X] → Q n q`. -/
noncomputable def phi (n q : ℕ) : ℤ[X] →+* Q n q :=
  (AdjoinRoot.mk _).comp (mapRingHom (Int.castRingHom (ZMod q)))

lemma repQ_mk {q : ℕ} (hn : 0 < n) (p : (ZMod q)[X]) :
    repQ (n := n) (AdjoinRoot.mk _ p) = p %ₘ (X ^ n + 1) := by
  unfold repQ
  have h := Classical.choose_spec (AdjoinRoot.mk_surjective (AdjoinRoot.mk (X ^ n + 1) p))
  rw [AdjoinRoot.mk_eq_mk] at h
  exact modByMonic_eq_of_dvd_sub (monic_g hn) h

lemma map_g {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (X ^ n + 1 : R[X]).map f = X ^ n + 1 := by
  simp [Polynomial.map_add, Polynomial.map_pow]

lemma repQ_phi {q : ℕ} (hn : 0 < n) (u : ℤ[X]) :
    repQ (phi n q u) = (u %ₘ (X ^ n + 1)).map (Int.castRingHom (ZMod q)) := by
  rw [map_modByMonic _ (monic_g hn), map_g]
  exact repQ_mk hn _

lemma valMinAbs_cast_le {q : ℕ} [NeZero q] (z : ℤ) :
    ((z : ZMod q).valMinAbs).natAbs ≤ z.natAbs :=
  ZMod.natAbs_min_of_le_div_two q _ z (by rw [ZMod.coe_valMinAbs]) (ZMod.natAbs_valMinAbs_le _)

lemma normQ_phi_le {q : ℕ} [NeZero q] (hn : 0 < n) {A : ℕ} {u : ℤ[X]} (h : Good n A u) :
    normQ (phi n q u) ≤ A := by
  unfold normQ
  apply Finset.sup_le
  intro i _
  rw [repQ_phi hn, coeff_map]
  exact (valMinAbs_cast_le _).trans (h i)

/-- Centered integer lift of the first `n` coefficients. -/
noncomputable def liftInt (n : ℕ) {q : ℕ} (p : (ZMod q)[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range n, monomial i ((p.coeff i).valMinAbs)

lemma coeff_liftInt {q : ℕ} (p : (ZMod q)[X]) (k : ℕ) :
    (liftInt n p).coeff k = if k < n then (p.coeff k).valMinAbs else 0 := by
  simp [liftInt, finsetSum_coeff, coeff_monomial]

lemma phi_liftInt_repQ {q : ℕ} (hn : 0 < n) (a : Q n q) : phi n q (liftInt n (repQ a)) = a := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  rcases subsingleton_or_nontrivial (ZMod q) with hs | hs
  · show AdjoinRoot.mk _ _ = AdjoinRoot.mk _ _
    congr 1
    exact Subsingleton.elim _ _
  have hm : (liftInt n (repQ (AdjoinRoot.mk (X ^ n + 1) p))).map (Int.castRingHom (ZMod q)) =
      p %ₘ (X ^ n + 1) := by
    ext k
    rw [coeff_map, coeff_liftInt, repQ_mk hn]
    split_ifs with hk
    · simp [ZMod.coe_valMinAbs]
    · simp [coeff_mod_ge hn p k (by omega)]
  show AdjoinRoot.mk _ _ = _
  rw [coe_mapRingHom, hm, AdjoinRoot.mk_eq_mk, modByMonic_eq_sub_mul_div p (X ^ n + 1)]
  exact ⟨-(p /ₘ (X ^ n + 1)), by ring⟩

lemma liftInt_coeff_ge {q : ℕ} (p : (ZMod q)[X]) : ∀ k, n ≤ k → (liftInt n p).coeff k = 0 := by
  intro k hk; rw [coeff_liftInt]; simp; omega

lemma liftInt_repQ_bound {q : ℕ} (a : Q n q) (k : ℕ) :
    ((liftInt n (repQ a)).coeff k).natAbs ≤ normQ a := by
  rw [coeff_liftInt]
  split_ifs with hk
  · exact Finset.le_sup (f := fun i => ((repQ a).coeff i).valMinAbs.natAbs)
      (Finset.mem_range.2 hk)
  · simp

lemma good_of_coeff (hn : 0 < n) {A : ℕ} {u : ℤ[X]} (hu : ∀ k, n ≤ k → u.coeff k = 0)
    (hA : ∀ k, (u.coeff k).natAbs ≤ A) : Good n A u := by
  intro i; rw [modg_eq_self hn hu]; exact hA i

end NC

open NC in
/-- **Norm of a product in `ZMod q[Z]/(Z^n+1)`**. -/
theorem negacyclic_norm' (n q : ℕ) [NeZero q] (hn : 0 < n) (a b : Q n q) :
    normQ (a * b) ≤ n * normQ a * normQ b := by
  have ha := phi_liftInt_repQ hn a
  have hb := phi_liftInt_repQ hn b
  rw [← ha, ← hb, ← map_mul]
  rw [ha, hb]
  apply normQ_phi_le hn
  exact good_mul hn (good_of_coeff hn (liftInt_coeff_ge _) (liftInt_repQ_bound a))
    (liftInt_coeff_ge _) (liftInt_repQ_bound b)

end CityLMW

-- ===== BVCorrect =====

namespace CityLMW
open Polynomial

namespace BVC
open NC

variable {n : ℕ}

/-! ### Calculus of `Good` bounds -/

lemma good_add {A B : ℕ} {x y : ℤ[X]} (hx : Good n A x) (hy : Good n B y) :
    Good n (A + B) (x + y) := by
  intro i
  rw [add_modByMonic, coeff_add]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hx i) (hy i))

lemma good_zero : Good n 0 (0 : ℤ[X]) := by intro i; simp

lemma good_sum {ι : Type*} (S : Finset ι) (A : ι → ℕ) (x : ι → ℤ[X])
    (h : ∀ i ∈ S, Good n (A i) (x i)) : Good n (∑ i ∈ S, A i) (∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using good_zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact good_add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma good_C_mul {A : ℕ} {x : ℤ[X]} (c : ℤ) (hx : Good n A x) :
    Good n (c.natAbs * A) (C c * x) := by
  intro i
  rw [← smul_eq_C_mul, smul_modByMonic, coeff_smul, smul_eq_mul, Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (hx i)

lemma good_one (hn : 0 < n) : Good n 1 (1 : ℤ[X]) := by
  apply good_of_coeff hn
  · intro k hk; rw [coeff_one]; simp; omega
  · intro k; rw [coeff_one]; split_ifs <;> simp

lemma good_mul_pow (hn : 0 < n) {A G : ℕ} {x w : ℤ[X]} (hx : Good n A x)
    (hw : ∀ i, n ≤ i → w.coeff i = 0) (hG : ∀ i, (w.coeff i).natAbs ≤ G) (b : ℕ) :
    Good n (A * (n * G) ^ b) (x * w ^ b) := by
  induction b with
  | zero => simpa using hx
  | succ b ih =>
    have := good_mul hn ih hw hG
    convert this using 1 <;> ring

/-! ### `liftPoly` and ring homomorphisms -/

lemma eval_liftPoly {R : Type*} [CommRing R] {d m : ℕ} (l : ZMod d → R) (x : Fin m → R)
    (f : MvPolynomial (Fin m) (ZMod d)) :
    MvPolynomial.eval x (liftPoly l f) =
      ∑ t ∈ f.support, l (f.coeff t) * ∏ j ∈ t.support, x j ^ t j := by
  simp [liftPoly, map_sum, MvPolynomial.eval_monomial, Finsupp.prod]

lemma map_eval_liftPoly {R S : Type*} [CommRing R] [CommRing S] {d m : ℕ} (g : R →+* S)
    (l : ZMod d → R) (x : Fin m → R) (f : MvPolynomial (Fin m) (ZMod d)) :
    g (MvPolynomial.eval x (liftPoly l f)) =
      MvPolynomial.eval (fun j => g (x j)) (liftPoly (fun μ => g (l μ)) f) := by
  rw [eval_liftPoly, eval_liftPoly]
  simp [map_sum, map_prod, map_pow]

lemma liftPoly_id {d m : ℕ} (f : MvPolynomial (Fin m) (ZMod d)) :
    liftPoly (fun μ => μ) f = f := by
  unfold liftPoly
  exact MvPolynomial.support_sum_monomial_coeff f


/-! ### Degree in `Y` -/

lemma natDegree_eval_liftPoly {R : Type*} [CommRing R] {d m : ℕ} (l : ZMod d → R)
    (y : Fin m → R[X]) (hy : ∀ j, (y j).natDegree ≤ 1) (f : MvPolynomial (Fin m) (ZMod d)) :
    (MvPolynomial.eval y (liftPoly (fun μ => C (l μ)) f)).natDegree ≤ f.totalDegree := by
  rw [eval_liftPoly]
  apply natDegree_sum_le_of_forall_le
  intro t ht
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree ht)
  rw [Finsupp.sum]
  apply Finset.sum_le_sum
  intro j _
  refine (natDegree_pow_le).trans ?_
  calc t j * (y j).natDegree ≤ t j * 1 := Nat.mul_le_mul_left _ (hy j)
    _ = t j := mul_one _

/-! ### Representatives in `AdjoinRoot` -/

lemma choose_mod {R : Type*} [CommRing R] {g : R[X]} (hg : g.Monic) (p : R[X]) :
    Classical.choose (AdjoinRoot.mk_surjective (AdjoinRoot.mk g p)) %ₘ g = p %ₘ g := by
  have h := Classical.choose_spec (AdjoinRoot.mk_surjective (AdjoinRoot.mk g p))
  rw [AdjoinRoot.mk_eq_mk] at h
  exact modByMonic_eq_of_dvd_sub hg h

lemma repR_mk {q D : ℕ} (hD : 0 < D) (P : (Q n q)[X]) (hP : P.natDegree < D) :
    repR (n := n) (q := q) (D := D) (AdjoinRoot.mk _ P) = P := by
  unfold repR
  rw [choose_mod (monic_g hD)]
  rcases subsingleton_or_nontrivial (Q n q) with hs | hs
  · exact Subsingleton.elim _ _
  rw [modByMonic_eq_self_iff (monic_g hD), degree_g hD]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast hP)

end BVC

open BVC NC in
/-- **Theorem 3.2, correctness (noise growth of BV).** -/
theorem bv_correct' (n q d D T β : ℕ) [NeZero q] [Fact d.Prime] {Ωχ : Type} [Fintype Ωχ]
    [Nonempty Ωχ] (χ : Ωχ → Q n q) (hn : 0 < n) (hχ : ∀ ω, normQ (χ ω) ≤ β)
    (hq : 2 * T * d * (d * n * (β + 1)) ^ D < q) :
    (bv n q d D χ).Correct D T := by
  intro m f hT hDeg kc μ ec
  have hd2 : 2 ≤ d := (Fact.out : d.Prime).two_le
  have hD : 0 < D := lt_of_le_of_lt (Nat.zero_le _) hDeg
  set sk : Q n q := ofVec kc with hsk
  set a : Fin m → Q n q := fun j => ofVec (ec j).1 with ha
  set e : Fin m → Q n q := fun j => χ (ec j).2 with he
  set y : Fin m → (Q n q)[X] := fun j =>
    C (a j * sk + (d : Q n q) * e j + liftQ (μ j)) - C (a j) * X with hy
  set P : (Q n q)[X] :=
    MvPolynomial.eval y (liftPoly (fun ν => C (liftQ (n := n) (q := q) ν)) f) with hP
  have hct : MvPolynomial.eval (fun j => (bv n q d D χ).enc ((bv n q d D χ).gen kc) (μ j) (ec j))
      (liftPoly (bv n q d D χ).lift f) = AdjoinRoot.mk _ P := by
    rw [hP, map_eval_liftPoly]; rfl
  have hPdeg : P.natDegree < D := by
    refine lt_of_le_of_lt (natDegree_eval_liftPoly _ _ ?_ f) hDeg
    intro j
    simp only [hy]
    compute_degree
  have hrep : repR (AdjoinRoot.mk _ P) = P := repR_mk hD P hPdeg
  have hevs : Polynomial.eval sk P = MvPolynomial.eval (fun j => (d : Q n q) * e j + liftQ (μ j))
      (liftPoly (liftQ (n := n) (q := q)) f) := by
    have := map_eval_liftPoly (Polynomial.evalRingHom sk) (fun ν => C (liftQ (n := n) (q := q) ν)) y f
    simp only [coe_evalRingHom, eval_C] at this
    have hy' : (fun j => Polynomial.eval sk (y j)) = fun j => (d : Q n q) * e j + liftQ (μ j) := by
      funext j; simp [hy]; ring
    rw [hP, this, hy']
  -- integer lift
  set et : Fin m → ℤ[X] := fun j => liftInt n (repQ (e j)) with het
  set l : ZMod d → ℤ[X] := fun ν => C (ν.valMinAbs) with hl
  set w : Fin m → ℤ[X] := fun j => C (d : ℤ) * et j + l (μ j) with hw
  set W : ℤ[X] := MvPolynomial.eval w (liftPoly l f) with hW
  have hphiW : phi n q W = MvPolynomial.eval (fun j => (d : Q n q) * e j + liftQ (μ j))
      (liftPoly (liftQ (n := n) (q := q)) f) := by
    rw [hW, map_eval_liftPoly]
    have h1 : (fun j => phi n q (w j)) = fun j => (d : Q n q) * e j + liftQ (μ j) := by
      funext j
      simp only [hw, hl, map_add, map_mul, het, phi_liftInt_repQ hn]
      simp [phi, liftQ, liftZ]
    have h2 : (fun ν => phi n q (l ν)) = liftQ (n := n) (q := q) := by
      funext ν
      simp [hl, phi, liftQ, liftZ]
    rw [h1, h2]
  -- noise bound
  have hwG : ∀ j, (∀ i, n ≤ i → (w j).coeff i = 0) ∧
      ∀ i, ((w j).coeff i).natAbs ≤ d * (β + 1) := by
    intro j
    have hc : ∀ i, (w j).coeff i = (d : ℤ) * (et j).coeff i +
        (if i = 0 then (μ j).valMinAbs else 0) := by
      intro i; simp only [hw, hl, coeff_add, coeff_C_mul, coeff_C]
    refine ⟨fun i hi => ?_, fun i => ?_⟩
    · rw [hc, het]
      simp only [liftInt_coeff_ge _ i hi]
      have : i ≠ 0 := by omega
      simp [this]
    · rw [hc]
      refine (Int.natAbs_add_le _ _).trans ?_
      have h1 : ((et j).coeff i).natAbs ≤ β :=
        (liftInt_repQ_bound (e j) i).trans (hχ _)
      have h2 : (if i = 0 then (μ j).valMinAbs else 0).natAbs ≤ d := by
        split_ifs
        · exact (ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self _ _)
        · simp
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      calc d * ((et j).coeff i).natAbs + _ ≤ d * β + d := Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2
        _ = d * (β + 1) := by ring
  have hprod : ∀ (t : Fin m →₀ ℕ) (S : Finset (Fin m)),
      Good n ((d * n * (β + 1)) ^ (∑ j ∈ S, t j)) (∏ j ∈ S, w j ^ t j) := by
    intro t S
    classical
    induction S using Finset.induction_on with
    | empty => simpa using good_one hn
    | insert b S hb ih =>
      rw [Finset.sum_insert hb, Finset.prod_insert hb]
      have := good_mul_pow hn ih (hwG b).1 (hwG b).2 (t b)
      convert this using 1 <;> ring
  have hK : 1 ≤ d * n * (β + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hgood : Good n (T * (d * (d * n * (β + 1)) ^ D)) W := by
    rw [hW, eval_liftPoly]
    refine good_mono (good_sum _ (fun _ => d * (d * n * (β + 1)) ^ D) _ ?_) ?_
    · intro t ht
      refine good_mono (good_C_mul _ (hprod t t.support)) ?_
      apply Nat.mul_le_mul
      · exact (ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self _ _)
      · apply Nat.pow_le_pow_right hK
        have := MvPolynomial.le_totalDegree ht
        rw [Finsupp.sum] at this
        omega
    · rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hT
  -- reduction mod d
  set ψ : ℤ →+* ZMod d := Int.castRingHom (ZMod d) with hψ
  have hWd : W.map ψ = C (MvPolynomial.eval μ f) := by
    have h1 := map_eval_liftPoly (mapRingHom ψ) l w f
    have hw' : (fun j => mapRingHom ψ (w j)) = fun j => C (μ j) := by
      funext j
      simp [hw, hl, hψ]
      rw [← map_intCast (Polynomial.C : ZMod d →+* (ZMod d)[X]), ZMod.coe_valMinAbs]
    have hl' : (fun ν => mapRingHom ψ (l ν)) = fun ν => C ν := by
      funext ν
      simp [hl, hψ]
      rw [← map_intCast (Polynomial.C : ZMod d →+* (ZMod d)[X]), ZMod.coe_valMinAbs]
    rw [hw', hl'] at h1
    have h2 := map_eval_liftPoly (Polynomial.C : ZMod d →+* (ZMod d)[X]) (fun ν => ν) μ f
    rw [liftPoly_id] at h2
    rw [← coe_mapRingHom, hW, h1, h2]
  have hmodd : (((W %ₘ (X ^ n + 1)).coeff 0 : ℤ) : ZMod d) = MvPolynomial.eval μ f := by
    have h1 : (W %ₘ (X ^ n + 1)).map ψ = C (MvPolynomial.eval μ f) := by
      rw [map_modByMonic _ (monic_g hn), map_g, hWd]
      apply modg_eq_self hn
      intro i hi
      rw [coeff_C]
      simp; omega
    have h2 := congrArg (fun p => Polynomial.coeff p 0) h1
    simpa [coeff_map, hψ] using h2
  -- conclusion
  have hdec : ∀ ct : RR n q D, ct = AdjoinRoot.mk _ P →
      (bv n q d D χ).dec ((bv n q d D χ).gen kc) ct = MvPolynomial.eval μ f := by
    intro ct hct'
    subst hct'
    show (((repQ (Polynomial.eval sk (repR (AdjoinRoot.mk _ P)))).coeff 0).valMinAbs : ZMod d) = _
    rw [hrep, hevs, ← hphiW, repQ_phi hn, coeff_map, eq_intCast]
    set z := (W %ₘ (X ^ n + 1)).coeff 0 with hz
    have hzb : z.natAbs ≤ T * (d * (d * n * (β + 1)) ^ D) := hgood 0
    have hz2 : (z.natAbs : ℤ) * 2 < q := by
      have : z.natAbs * 2 < q := by
        calc z.natAbs * 2 ≤ T * (d * (d * n * (β + 1)) ^ D) * 2 := Nat.mul_le_mul_right _ hzb
          _ = 2 * T * d * (d * n * (β + 1)) ^ D := by ring
          _ < q := hq
      exact_mod_cast this
    have hval : ((z : ZMod q)).valMinAbs = z := by
      rw [ZMod.valMinAbs_spec]
      refine ⟨rfl, ?_, ?_⟩ <;> rcases Int.natAbs_eq z with h | h <;> omega
    rw [hval, hmodd]
  exact hdec _ hct

end CityLMW

-- ===== BVSecure =====

namespace CityLMW

private lemma prob_equiv {Ω : Type*} [Fintype Ω] (e : Ω ≃ Ω) (E : Ω → Prop) :
    prob (fun w => E (e w)) = prob E := by
  classical
  unfold prob
  congr 2
  exact_mod_cast Finset.card_equiv e (by simp)

private lemma ofVec_add {n q : ℕ} (x y : Fin n → ZMod q) :
    ofVec (x + y) = ofVec x + ofVec y := by
  unfold ofVec
  rw [← map_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Polynomial.monomial (i : ℕ)).map_add _ _

private lemma liftQ_eq {d n q : ℕ} (hn : 0 < n) (μ : ZMod d) :
    (liftQ μ : Q n q) = ofVec (Pi.single (⟨0, hn⟩ : Fin n) (liftZ μ : ZMod q)) := by
  unfold liftQ ofVec
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp [AdjoinRoot.mk_C]
  · intro b _ hb; simp [hb]
  · simp

theorem bv_secure' (n q d D k : ℕ) [NeZero q] {Ωχ : Type} [Fintype Ωχ] [Nonempty Ωχ]
    (χ : Ωχ → Q n q) (hn : 0 < n) (A : CPAAdv d (RR n q D) k) :
    advCPA (bv n q d D χ) k A ≤
      advRLWE n q d χ k (bvRed n q d D k A false) +
        advRLWE n q d χ k (bvRed n q d D k A true) := by
  classical
  -- uniform world with arbitrary plaintext shift
  set U : (A.Ω → Fin k → ZMod d) → ℝ := fun f =>
    prob (fun w : A.Ω × (Fin k → (Fin n → ZMod q) × (Fin n → ZMod q)) =>
      A.guess w.1 (fun i => AdjoinRoot.mk _ (Polynomial.C (ofVec (w.2 i).2 + liftQ (f w.1 i)) -
        Polynomial.C (ofVec (w.2 i).1) * Polynomial.X)) = true) with hU
  have hUf : ∀ f, U (fun _ _ => 0) = U f := by
    intro f
    let v : A.Ω → Fin k → Fin n → ZMod q := fun ω i =>
      Pi.single (⟨0, hn⟩ : Fin n) (liftZ (f ω i) : ZMod q)
    let e : (A.Ω × (Fin k → (Fin n → ZMod q) × (Fin n → ZMod q))) ≃
        (A.Ω × (Fin k → (Fin n → ZMod q) × (Fin n → ZMod q))) :=
      { toFun := fun w => (w.1, fun i => ((w.2 i).1, (w.2 i).2 + v w.1 i))
        invFun := fun w => (w.1, fun i => ((w.2 i).1, (w.2 i).2 - v w.1 i))
        left_inv := fun w => by simp
        right_inv := fun w => by simp }
    simp only [hU]
    rw [← prob_equiv e]
    congr 1
    funext w
    simp only [e, Equiv.coe_fn_mk, ofVec_add, v]
    congr 3
    funext i
    rw [liftQ_eq hn, liftQ_eq hn]
    simp [liftZ, ofVec]
  have hreal : ∀ c : Bool,
      advRLWE n q d χ k (bvRed n q d D k A c) =
        |prob (fun w => cpaOut (bv n q d D χ) k A c w = true) -
          U (fun _ _ => 0)| := by
    intro c
    rw [hUf (fun ω => if c then (A.choose ω).2 else (A.choose ω).1)]
    rfl
  unfold advCPA
  rw [hreal false, hreal true]
  have := abs_sub_le (prob (fun w => cpaOut (bv n q d D χ) k A false w = true))
    (U fun _ _ => 0) (prob (fun w => cpaOut (bv n q d D χ) k A true w = true))
  rw [abs_sub_comm (U fun _ _ => 0)] at this
  exact this

end CityLMW

-- ===== RLWE =====

namespace CityLMW

theorem depir_rlwe' (n q d m N D β : ℕ) [NeZero q] [Fact d.Prime] {Ωχ : Type} [Fintype Ωχ]
    [Nonempty Ωχ] (χ : Ωχ → Q n q) (PP : PolyPrep (RR n q D) m) (hn : 0 < n)
    (hχ : ∀ ω, normQ (χ ω) ≤ β) (hN : N ≤ d ^ m) (hD : m * (d - 1) < D)
    (hq : 2 * d ^ m * d * (d * n * (β + 1)) ^ D < q) (hPP : PP.Correct d) :
    (depirOfASHE d m N (bv n q d D χ) PP).Correct ∧
    ∀ (k : ℕ) (A : MAdv N (depirOfASHE d m N (bv n q d D χ) PP).Ct),
      advMulti (depirOfASHE d m N (bv n q d D χ) PP) k A ≤
        k * (advRLWE n q d χ m
              (bvRed n q d D m (depirRed d m N (bv n q d D χ)
                (hybRed (depirOfASHE d m N (bv n q d D χ) PP) k A)) false) +
            advRLWE n q d χ m
              (bvRed n q d D m (depirRed d m N (bv n q d D χ)
                (hybRed (depirOfASHE d m N (bv n q d D χ) PP) k A)) true)) := by
  have hE := bv_correct' n q d D (d ^ m) β χ hn hχ hq
  refine ⟨depir_correct' d m N (bv n q d D χ) PP D (d ^ m) hN hD le_rfl hE hPP, fun k A => ?_⟩
  rw [depir_hybrid']
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le (depir_secure' d m N _ PP _) ?_)
    (Nat.cast_nonneg k)
  exact bv_secure' n q d D m χ hn _

end CityLMW


open CityLMW MvPolynomial

theorem solution (n q d m N D β : ℕ) [NeZero q] [Fact d.Prime] {Ωχ : Type} [Fintype Ωχ]
    [Nonempty Ωχ] (χ : Ωχ → Q n q) (PP : PolyPrep (RR n q D) m) (hn : 0 < n)
    (hχ : ∀ ω, normQ (χ ω) ≤ β) (hN : N ≤ d ^ m) (hD : m * (d - 1) < D)
    (hq : 2 * d ^ m * d * (d * n * (β + 1)) ^ D < q) (hPP : PP.Correct d) :
    (depirOfASHE d m N (bv n q d D χ) PP).Correct ∧
    ∀ (k : ℕ) (A : MAdv N (depirOfASHE d m N (bv n q d D χ) PP).Ct),
      advMulti (depirOfASHE d m N (bv n q d D χ) PP) k A ≤
        k * (advRLWE n q d χ m
              (bvRed n q d D m (depirRed d m N (bv n q d D χ)
                (hybRed (depirOfASHE d m N (bv n q d D χ) PP) k A)) false) +
            advRLWE n q d χ m
              (bvRed n q d D m (depirRed d m N (bv n q d D χ)
                (hybRed (depirOfASHE d m N (bv n q d D χ) PP) k A)) true)) := by
  apply CityLMW.depir_rlwe' <;> assumption
