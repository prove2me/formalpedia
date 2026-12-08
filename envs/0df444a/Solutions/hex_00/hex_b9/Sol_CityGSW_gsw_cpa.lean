-- Prove2me | solution 1 for CityGSW.gsw_cpa
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:33:46.149929+00:00
-- url     : https://prove2.me/submissions/26e835e0-d6dc-4ec0-9c3c-2c1f4eecb6f5

import Mathlib
import Definitions.hex_1b.hex_5d.Def_CityGSW

/-!
# Leftover hash lemma core for `x ↦ A x`, `A` uniform over `ZMod q`, `x` binary

Namespace-agnostic, no probability definitions: everything is stated with `Finset.card` and
real sums, for an arbitrary modulus `q ≥ 1` (`[NeZero q]`, composite allowed) and arbitrary
finite index types `ι` (rows) and `κ` (columns).
-/

namespace GSWLHL

open Matrix

section Fiber

variable {q : ℕ} [NeZero q] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- If `d` has a unit entry, all fibres of `A ↦ A d` have the same size. -/
lemma card_mulVec_eq (d : κ → ZMod q) (j : κ) (hu : IsUnit (d j)) (v : ι → ZMod q) :
    (Finset.univ.filter fun A : Matrix ι κ (ZMod q) => A *ᵥ d = v).card
      = (Finset.univ.filter fun A : Matrix ι κ (ZMod q) => A *ᵥ d = 0).card := by
  obtain ⟨u, hu⟩ := hu
  let S : Matrix ι κ (ZMod q) := fun i c => if c = j then v i * (↑u⁻¹ : ZMod q) else 0
  have hS : S *ᵥ d = v := by
    ext i
    simp only [S, Matrix.mulVec, dotProduct, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [← hu, mul_assoc, Units.inv_mul, mul_one]
  symm
  refine Finset.card_equiv (Equiv.addRight S) (fun A => ?_)
  simp [Matrix.add_mulVec, hS]

/-- If `d` has a unit entry, `#{A : A d = 0} · q^|ι| = #matrices`. -/
lemma card_mulVec_zero (d : κ → ZMod q) (j : κ) (hu : IsUnit (d j)) :
    (Finset.univ.filter fun A : Matrix ι κ (ZMod q) => A *ᵥ d = 0).card * q ^ Fintype.card ι
      = Fintype.card (Matrix ι κ (ZMod q)) := by
  have h := Finset.card_eq_sum_card_fiberwise (f := fun A : Matrix ι κ (ZMod q) => A *ᵥ d)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [Finset.card_univ] at h
  rw [h, Finset.sum_congr rfl (fun v _ => card_mulVec_eq d j hu v), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Fintype.card_fun, ZMod.card, mul_comm]

/-- `{0,1}` encoding of a Boolean vector in `ZMod q`. -/
def enc (q : ℕ) (r : κ → Bool) : κ → ZMod q := fun c => if r c then 1 else 0

/-- Universality of `A ↦ A r` on binary inputs (any modulus). -/
lemma card_coll_pair (r r' : κ → Bool) :
    (Finset.univ.filter fun A : Matrix ι κ (ZMod q) => A *ᵥ enc q r = A *ᵥ enc q r').card
        * q ^ Fintype.card ι
      ≤ (if r = r' then q ^ Fintype.card ι * Fintype.card (Matrix ι κ (ZMod q)) else 0)
        + Fintype.card (Matrix ι κ (ZMod q)) := by
  by_cases h : r = r'
  · subst h
    simp [Finset.card_univ, mul_comm]
  · obtain ⟨j, hj⟩ : ∃ j, r j ≠ r' j := Function.ne_iff.mp h
    have hu : IsUnit ((enc q r - enc q r') j) := by
      simp only [enc, Pi.sub_apply]
      cases hr : r j <;> cases hr' : r' j <;> simp_all
    have hset : (Finset.univ.filter fun A : Matrix ι κ (ZMod q) =>
        A *ᵥ enc q r = A *ᵥ enc q r')
        = (Finset.univ.filter fun A : Matrix ι κ (ZMod q) => A *ᵥ (enc q r - enc q r') = 0) := by
      ext A; simp [Matrix.mulVec_sub, sub_eq_zero]
    rw [hset, card_mulVec_zero _ j hu]
    simp [h]

end Fiber

section Counting

/-- `∑_v #{s : h s = v}² = #{(s, s') : h s = h s'}`. -/
lemma sum_sq_card_fiber {S V : Type*} [Fintype S] [Fintype V] [DecidableEq V] (h : S → V) :
    ∑ v : V, (Finset.univ.filter fun s : S => h s = v).card ^ 2
      = (Finset.univ.filter fun p : S × S => h p.1 = h p.2).card := by
  have h1 : ∀ v : V, (Finset.univ.filter fun s : S => h s = v).card ^ 2
      = ∑ s ∈ Finset.univ.filter (fun s : S => h s = v),
          (Finset.univ.filter fun s' : S => h s' = h s).card := by
    intro v
    rw [Finset.sum_congr rfl (g := fun _ => (Finset.univ.filter fun s : S => h s = v).card)
      (fun s hs => by rw [(Finset.mem_filter.mp hs).2])]
    rw [Finset.sum_const, smul_eq_mul, sq]
  rw [Finset.sum_congr rfl (fun v _ => h1 v),
    Finset.sum_fiberwise (s := Finset.univ) (g := h)
      (f := fun s => (Finset.univ.filter fun s' : S => h s' = h s).card)]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun s' _ => ?_)
  simp only [eq_comm]

variable {q : ℕ} [NeZero q] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Total collision count:
`q^|ι| · ∑_A ∑_v #{r : A r = v}² ≤ 2^|κ| · q^|ι| · N + 4^|κ| · N`, `N = #matrices`. -/
lemma sum_sq_le :
    q ^ Fintype.card ι * ∑ A : Matrix ι κ (ZMod q), ∑ v : ι → ZMod q,
        (Finset.univ.filter fun r : κ → Bool => A *ᵥ enc q r = v).card ^ 2
      ≤ 2 ^ Fintype.card κ * (q ^ Fintype.card ι * Fintype.card (Matrix ι κ (ZMod q)))
        + (2 ^ Fintype.card κ) ^ 2 * Fintype.card (Matrix ι κ (ZMod q)) := by
  have h1 : ∑ A : Matrix ι κ (ZMod q), ∑ v : ι → ZMod q,
        (Finset.univ.filter fun r : κ → Bool => A *ᵥ enc q r = v).card ^ 2
      = ∑ p : (κ → Bool) × (κ → Bool),
        (Finset.univ.filter fun A : Matrix ι κ (ZMod q) =>
          A *ᵥ enc q p.1 = A *ᵥ enc q p.2).card := by
    simp_rw [sum_sq_card_fiber, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [h1, Finset.mul_sum]
  calc ∑ p : (κ → Bool) × (κ → Bool), q ^ Fintype.card ι *
        (Finset.univ.filter fun A : Matrix ι κ (ZMod q) =>
          A *ᵥ enc q p.1 = A *ᵥ enc q p.2).card
      ≤ ∑ p : (κ → Bool) × (κ → Bool),
        ((if p.1 = p.2 then q ^ Fintype.card ι * Fintype.card (Matrix ι κ (ZMod q)) else 0)
          + Fintype.card (Matrix ι κ (ZMod q))) := by
        refine Finset.sum_le_sum (fun p _ => ?_)
        rw [mul_comm]; exact card_coll_pair p.1 p.2
    _ = _ := by
        rw [Finset.sum_add_distrib, Fintype.sum_prod_type]
        simp [Finset.card_univ, sq]

end Counting

section Real

/-- Cauchy–Schwarz: `∑ |a| ≤ √(|X| · ∑ a²)`. -/
lemma sum_abs_le_sqrt {X : Type*} [Fintype X] (a : X → ℝ) :
    ∑ x, |a x| ≤ Real.sqrt (Fintype.card X * ∑ x, a x ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun x => |a x|)
  simpa [sq_abs, Finset.card_univ] using this

variable {q : ℕ} [NeZero q] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **Leftover hash lemma, conditional (`ℓ₁`) form.**  With
`D_A(v) = Pr_r[A r = v]` for uniform binary `r ∈ {0,1}^κ`,
`∑_A ∑_v |D_A(v) − q^{-|ι|}| ≤ N · √(q^|ι| / 2^|κ|)`, where `N` is the number of matrices.
Dividing by `2N` gives `SD((A, A r), (A, u)) ≤ ½ √(q^|ι| / 2^|κ|)`. -/
theorem lhl_core :
    ∑ A : Matrix ι κ (ZMod q), ∑ v : ι → ZMod q,
        |((Finset.univ.filter fun r : κ → Bool => A *ᵥ enc q r = v).card : ℝ)
            / 2 ^ Fintype.card κ - 1 / (q : ℝ) ^ Fintype.card ι|
      ≤ (Fintype.card (Matrix ι κ (ZMod q)) : ℝ)
        * Real.sqrt ((q : ℝ) ^ Fintype.card ι / 2 ^ Fintype.card κ) := by
  set Qn : ℝ := (q : ℝ) ^ Fintype.card ι with hQn
  set T : ℝ := (2 : ℝ) ^ Fintype.card κ with hT
  set N : ℝ := (Fintype.card (Matrix ι κ (ZMod q)) : ℝ) with hN
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hQpos : 0 < Qn := by positivity
  have hTpos : 0 < T := by positivity
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set c : Matrix ι κ (ZMod q) → (ι → ZMod q) → ℕ :=
    fun A v => (Finset.univ.filter fun r : κ → Bool => A *ᵥ enc q r = v).card with hc
  -- ∑_v c A v = 2^|κ|
  have hsum1 : ∀ A, ∑ v, (c A v : ℝ) = T := by
    intro A
    have h := Finset.card_eq_sum_card_fiberwise (f := fun r : κ → Bool => A *ᵥ enc q r)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at h
    have h' : ((2 ^ Fintype.card κ : ℕ) : ℝ) = ((∑ v, c A v : ℕ) : ℝ) := by
      rw [h]
    push_cast at h'
    rw [hT, h']
  -- collision bound in ℝ
  have hcoll : Qn * ∑ A, ∑ v, (c A v : ℝ) ^ 2 ≤ T * (Qn * N) + T ^ 2 * N := by
    have h := sum_sq_le (q := q) (ι := ι) (κ := κ)
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at h'
    exact h'
  -- per-A second moment
  have hA : ∀ A, ∑ v, ((c A v : ℝ) / T - 1 / Qn) ^ 2 = (∑ v, (c A v : ℝ) ^ 2) / T ^ 2 - 1 / Qn := by
    intro A
    have e : ∀ v, ((c A v : ℝ) / T - 1 / Qn) ^ 2
        = (c A v : ℝ) ^ 2 / T ^ 2 - 2 / (Qn * T) * (c A v : ℝ) + 1 / Qn ^ 2 := by
      intro v; field_simp; ring
    rw [Finset.sum_congr rfl (fun v _ => e v), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum1, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, ZMod.card, nsmul_eq_mul]
    push_cast
    rw [← hQn]
    field_simp
    ring
  have htot : ∑ x : Matrix ι κ (ZMod q) × (ι → ZMod q), ((c x.1 x.2 : ℝ) / T - 1 / Qn) ^ 2
      ≤ N / T := by
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl (fun A _ => hA A), Finset.sum_sub_distrib,
      ← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
    have h2 : ∑ A, ∑ v, (c A v : ℝ) ^ 2 ≤ (T * (Qn * N) + T ^ 2 * N) / Qn := by
      rw [le_div_iff₀ hQpos, mul_comm]; exact hcoll
    have h3 : (∑ A, ∑ v, (c A v : ℝ) ^ 2) / T ^ 2 ≤ (T * (Qn * N) + T ^ 2 * N) / Qn / T ^ 2 :=
      div_le_div_of_nonneg_right h2 (by positivity)
    have h4 : (T * (Qn * N) + T ^ 2 * N) / Qn / T ^ 2 = N / T + N * (1 / Qn) := by
      field_simp
    linarith
  have hcs := sum_abs_le_sqrt (fun x : Matrix ι κ (ZMod q) × (ι → ZMod q) =>
    (c x.1 x.2 : ℝ) / T - 1 / Qn)
  rw [Fintype.sum_prod_type] at hcs
  refine hcs.trans ?_
  have hcard : (Fintype.card (Matrix ι κ (ZMod q) × (ι → ZMod q)) : ℝ) = N * Qn := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]; push_cast; rfl
  rw [hcard]
  calc Real.sqrt (N * Qn * ∑ x : Matrix ι κ (ZMod q) × (ι → ZMod q),
          ((c x.1 x.2 : ℝ) / T - 1 / Qn) ^ 2)
      ≤ Real.sqrt (N * Qn * (N / T)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htot (by positivity))
    _ = N * Real.sqrt (Qn / T) := by
        rw [show N * Qn * (N / T) = N ^ 2 * (Qn / T) by ring, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq hN0]

end Real

section Product

/-- **Product distributions.** For probability vectors `D`, `U` on `V` and a finite index
type `C`: `∑_y |∏_c D(y c) − ∏_c U(y c)| ≤ |C| · ∑_v |D v − U v|`. -/
theorem prod_dist_le {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (D U : V → ℝ) (hD : ∀ v, 0 ≤ D v) (hU : ∀ v, 0 ≤ U v)
    (hD1 : ∑ v, D v = 1) (hU1 : ∑ v, U v = 1) :
    ∑ y : C → V, |∏ c, D (y c) - ∏ c, U (y c)| ≤ (Fintype.card C : ℝ) * ∑ v, |D v - U v| := by
  set δ := ∑ v, |D v - U v| with hδ
  let hyb : Finset C → (C → V) → ℝ := fun s y => ∏ c, (if c ∈ s then D (y c) else U (y c))
  have step : ∀ (a : C) (s : Finset C), a ∉ s →
      ∑ y : C → V, |hyb (insert a s) y - hyb s y| = δ := by
    intro a s has
    let h : C → V → ℝ := fun c v =>
      if c = a then |D v - U v| else (if c ∈ s then D v else U v)
    have e : ∀ y : C → V, |hyb (insert a s) y - hyb s y| = ∏ c, h c (y c) := by
      intro y
      set P := ∏ c ∈ Finset.univ.erase a, (if c ∈ s then D (y c) else U (y c)) with hP
      have hP0 : 0 ≤ P := Finset.prod_nonneg (fun c _ => by split_ifs <;> [exact hD _; exact hU _])
      have e1 : hyb (insert a s) y = D (y a) * P := by
        simp only [hyb]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
        simp only [Finset.mem_insert, true_or, if_true]
        congr 1
        refine Finset.prod_congr rfl (fun c hc => ?_)
        have : c ≠ a := (Finset.mem_erase.mp hc).1
        simp [this]
      have e2 : hyb s y = U (y a) * P := by
        simp only [hyb]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
        simp [has, hP]
      have e3 : ∏ c, h c (y c) = |D (y a) - U (y a)| * P := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
        simp only [h, if_true]
        congr 1
        refine Finset.prod_congr rfl (fun c hc => ?_)
        have : c ≠ a := (Finset.mem_erase.mp hc).1
        simp [this]
      rw [e1, e2, e3, ← sub_mul, abs_mul, abs_of_nonneg hP0]
    rw [Finset.sum_congr rfl (fun y _ => e y)]
    have := Finset.prod_univ_sum (fun _ : C => (Finset.univ : Finset V)) h
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    have hs : ∀ c, ∑ v, h c v = if c = a then δ else 1 := by
      intro c
      by_cases hca : c = a
      · simp [h, hca, hδ]
      · by_cases hcs : c ∈ s <;> simp [h, hca, hcs, hD1, hU1]
    rw [Finset.prod_congr rfl (fun c _ => hs c)]
    simp
  have ind : ∀ s : Finset C, ∑ y : C → V, |hyb s y - hyb ∅ y| ≤ (s.card : ℝ) * δ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      calc ∑ y : C → V, |hyb (insert a s) y - hyb ∅ y|
          ≤ ∑ y : C → V, (|hyb (insert a s) y - hyb s y| + |hyb s y - hyb ∅ y|) :=
            Finset.sum_le_sum (fun y _ => abs_sub_le _ _ _)
        _ = δ + ∑ y : C → V, |hyb s y - hyb ∅ y| := by
            rw [Finset.sum_add_distrib, step a s has]
        _ ≤ δ + (s.card : ℝ) * δ := by linarith
        _ = ((insert a s).card : ℝ) * δ := by
            rw [Finset.card_insert_of_notMem has]; push_cast; ring
  have := ind Finset.univ
  simpa [hyb, Finset.card_univ] using this

end Product

end GSWLHL

namespace CityGSW

open Matrix

/-! ### `prob` / `sd` calculus -/

lemma g_prob_card {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr!

lemma g_prob_id {X : Type*} [Fintype X] (x : X) :
    prob (fun y : X => y = x) = 1 / (Fintype.card X : ℝ) := by
  classical
  have h : (Finset.univ.filter fun y : X => y = x).card = 1 :=
    Finset.card_eq_one.mpr ⟨x, by ext; simp⟩
  rw [g_prob_card, h]; simp

lemma g_prob_pair {M S Y : Type*} [Fintype M] [Fintype S] [DecidableEq M] [DecidableEq Y]
    (h : M → S → Y) (A : M) (y : Y) :
    prob (fun p : M × S => (p.1, h p.1 p.2) = (A, y))
      = ((Finset.univ.filter fun s : S => h A s = y).card : ℝ)
          / ((Fintype.card M : ℝ) * (Fintype.card S : ℝ)) := by
  rw [g_prob_card, Fintype.card_prod, Nat.cast_mul]
  congr 2
  refine Finset.card_nbij' Prod.snd (fun s => (A, s)) ?_ ?_ ?_ ?_
  · rintro ⟨A', s⟩ hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Prod.mk.injEq] at hp ⊢
    obtain ⟨rfl, hp⟩ := hp; exact hp
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Prod.mk.injEq] at hs ⊢
    exact hs
  · rintro ⟨A', s⟩ hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Prod.mk.injEq] at hp ⊢
    exact ⟨hp.1.symm, trivial⟩
  · intro s _; rfl

/-! ### One column -/

lemma g_enc {k m : ℕ} (r : Fin m → Bool) :
    (fun i => bitq k (r i)) = GSWLHL.enc (2 ^ k) r := by
  funext i
  cases h : r i <;> simp [bitq, GSWLHL.enc, h]

/-- conditional distribution of `A r` given `A`. -/
noncomputable def gD (ι : Type) [Fintype ι] [DecidableEq ι] (k m : ℕ)
    (A : Matrix ι (Fin m) (Zq k)) (v : ι → Zq k) : ℝ :=
  ((Finset.univ.filter fun r : Fin m → Bool =>
      A *ᵥ (fun i => bitq k (r i)) = v).card : ℝ) / 2 ^ m

lemma g_core (ι : Type) [Fintype ι] [DecidableEq ι] (k m : ℕ) :
    ∑ A : Matrix ι (Fin m) (Zq k), ∑ v : ι → Zq k,
        |gD ι k m A v - 1 / ((2 : ℝ) ^ k) ^ Fintype.card ι|
      ≤ (Fintype.card (Matrix ι (Fin m) (Zq k)) : ℝ)
        * Real.sqrt (((2 : ℝ) ^ k) ^ Fintype.card ι / 2 ^ m) := by
  have h := GSWLHL.lhl_core (q := 2 ^ k) (ι := ι) (κ := Fin m)
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
  simpa only [gD, g_enc] using h

lemma g_gD_nonneg (ι : Type) [Fintype ι] [DecidableEq ι] (k m : ℕ)
    (A : Matrix ι (Fin m) (Zq k)) (v : ι → Zq k) : 0 ≤ gD ι k m A v := by
  unfold gD; positivity

lemma g_gD_sum (ι : Type) [Fintype ι] [DecidableEq ι] (k m : ℕ)
    (A : Matrix ι (Fin m) (Zq k)) : ∑ v, gD ι k m A v = 1 := by
  unfold gD
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun r : Fin m → Bool => A *ᵥ (fun i => bitq k (r i)))
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [← h, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  exact div_self (by positivity)

lemma g_cardV (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    (Fintype.card (ι → Zq k) : ℝ) = ((2 : ℝ) ^ k) ^ Fintype.card ι := by
  rw [Fintype.card_fun, ZMod.card]; push_cast; rfl

/-! ### All columns -/

lemma g_mul_col {ι : Type} [Fintype ι] {k m : ℕ} {C : Type} (A : Matrix ι (Fin m) (Zq k))
    (Rb : Matrix (Fin m) C Bool) (i : ι) (c : C) :
    (A * bmat k Rb) i c = (A *ᵥ (fun j => bitq k (Rb j c))) i := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, bmat]

lemma g_card_mat {ι : Type} [Fintype ι] [DecidableEq ι] {k m : ℕ} {C : Type} [Fintype C]
    [DecidableEq C] (A : Matrix ι (Fin m) (Zq k)) (Y : Matrix ι C (Zq k)) :
    ((Finset.univ.filter fun Rb : Matrix (Fin m) C Bool =>
        A * bmat k Rb = Y).card : ℝ) / ((2 : ℝ) ^ m) ^ Fintype.card C
      = ∏ c, gD ι k m A (fun i => Y i c) := by
  unfold gD
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, ← Nat.cast_prod,
    ← Fintype.card_piFinset]
  congr 2
  refine Finset.card_equiv (Equiv.piComm (fun _ _ => Bool)) (fun Rb => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · intro h c
    funext i
    rw [← h]; exact (g_mul_col A Rb i c).symm
  · intro h
    ext i c
    rw [g_mul_col]; exact congrFun (h c) i

/-- columns of a matrix. -/
def gCols (ι C R : Type) : Matrix ι C R ≃ (C → ι → R) := Equiv.piComm (fun _ _ => R)

theorem g_lhl_matrix (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (k m : ℕ) :
    sd (fun w : Matrix ι (Fin m) (Zq k) × Matrix (Fin m) κ Bool => (w.1, w.1 * bmat k w.2))
        (fun w : Matrix ι (Fin m) (Zq k) × Matrix ι κ (Zq k) => w) ≤
      (Fintype.card κ : ℝ) *
        ((1 / 2) * Real.sqrt (((2 : ℝ) ^ k) ^ Fintype.card ι / 2 ^ m)) := by
  set N : ℝ := (Fintype.card (Matrix ι (Fin m) (Zq k)) : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set u : ℝ := 1 / ((2 : ℝ) ^ k) ^ Fintype.card ι with hu
  have hcardY : (Fintype.card (Matrix ι κ (Zq k)) : ℝ)
      = (((2 : ℝ) ^ k) ^ Fintype.card ι) ^ Fintype.card κ := by
    rw [Fintype.card_congr (gCols ι κ (Zq k)), Fintype.card_fun,
      Nat.cast_pow, g_cardV]
  have hcardR : (Fintype.card (Matrix (Fin m) κ Bool) : ℝ)
      = ((2 : ℝ) ^ m) ^ Fintype.card κ := by
    rw [Fintype.card_congr (gCols (Fin m) κ Bool), Fintype.card_fun,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast; rfl
  unfold sd
  rw [Fintype.sum_prod_type]
  have e : ∀ (A : Matrix ι (Fin m) (Zq k)) (Y : Matrix ι κ (Zq k)),
      |prob (fun w : Matrix ι (Fin m) (Zq k) × Matrix (Fin m) κ Bool =>
          (w.1, w.1 * bmat k w.2) = (A, Y))
        - prob (fun w : Matrix ι (Fin m) (Zq k) × Matrix ι κ (Zq k) => w = (A, Y))|
      = (1 / N) * |∏ c, gD ι k m A (fun i => Y i c) - ∏ _c : κ, u| := by
    intro A Y
    rw [g_prob_pair (fun (A : Matrix ι (Fin m) (Zq k)) (Rb : Matrix (Fin m) κ Bool) =>
        A * bmat k Rb) A Y, g_prob_id, Fintype.card_prod, Nat.cast_mul,
      hcardY, hcardR, ← hN, ← abs_of_pos (show (0 : ℝ) < 1 / N by positivity), ← abs_mul]
    congr 1
    have := g_card_mat A Y
    rw [← this, Finset.prod_const, Finset.card_univ, hu, _root_.one_div_pow]
    field_simp
  simp_rw [e, ← Finset.mul_sum]
  have hA : ∀ A : Matrix ι (Fin m) (Zq k),
      ∑ Y : Matrix ι κ (Zq k),
        |∏ c, gD ι k m A (fun i => Y i c) - ∏ _c : κ, u|
      ≤ (Fintype.card κ : ℝ) * ∑ v : ι → Zq k, |gD ι k m A v - u| := by
    intro A
    rw [Fintype.sum_equiv (gCols ι κ (Zq k))
      (fun Y : Matrix ι κ (Zq k) => |∏ c, gD ι k m A (fun i => Y i c) - ∏ _c : κ, u|)
      (fun y : κ → ι → Zq k => |∏ c, gD ι k m A (y c) - ∏ _c : κ, u|) (fun Y => rfl)]
    refine GSWLHL.prod_dist_le (C := κ) (gD ι k m A) (fun _ => u) (g_gD_nonneg ι k m A)
      (fun _ => by positivity) (g_gD_sum ι k m A) ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, g_cardV, hu]
    field_simp
  have h := g_core ι k m
  rw [← hN, ← hu] at h
  have h2 : ∑ A : Matrix ι (Fin m) (Zq k), ∑ Y : Matrix ι κ (Zq k),
        |∏ c, gD ι k m A (fun i => Y i c) - ∏ _c : κ, u|
      ≤ (Fintype.card κ : ℝ) * (N * Real.sqrt (((2 : ℝ) ^ k) ^ Fintype.card ι / 2 ^ m)) := by
    calc _ ≤ ∑ A : Matrix ι (Fin m) (Zq k),
          (Fintype.card κ : ℝ) * ∑ v : ι → Zq k, |gD ι k m A v - u| :=
          Finset.sum_le_sum (fun A _ => hA A)
      _ = (Fintype.card κ : ℝ) * ∑ A : Matrix ι (Fin m) (Zq k),
          ∑ v : ι → Zq k, |gD ι k m A v - u| := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  have h3 : (1 / N) * (∑ A : Matrix ι (Fin m) (Zq k), ∑ Y : Matrix ι κ (Zq k),
        |∏ c, gD ι k m A (fun i => Y i c) - ∏ _c : κ, u|)
      ≤ (Fintype.card κ : ℝ) * Real.sqrt (((2 : ℝ) ^ k) ^ Fintype.card ι / 2 ^ m) := by
    rw [one_div, inv_mul_le_iff₀ hNpos]
    calc _ ≤ _ := h2
      _ = _ := by ring
  calc _ ≤ 1 / 2 * ((Fintype.card κ : ℝ) * Real.sqrt (((2 : ℝ) ^ k) ^ Fintype.card ι / 2 ^ m)) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = _ := by ring

end CityGSW

namespace CityGSW

open Matrix

lemma g_prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = (∑ ω, if E ω then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) := by
  unfold prob
  rw [Finset.sum_boole]
  congr!

lemma g_prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (F : Ω → Prop)
    (E : Ω' → Prop) (h : ∀ ω, F ω ↔ E (e ω)) : prob F = prob E := by
  classical
  rw [g_prob_eq_sum, g_prob_eq_sum, Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun ω => by simp [h ω])

lemma g_prob_congr {Ω : Type*} [Fintype Ω] (F E : Ω → Prop) (h : ∀ ω, F ω ↔ E ω) :
    prob F = prob E := by
  have : F = E := funext fun ω => propext (h ω)
  rw [this]

lemma g_prob_guess {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Bool → Ω → Bool) :
    prob (fun w : Bool × Ω => (f w.1 w.2 == w.1) = true) =
      1 / 2 + (prob (fun ω => f true ω = true) - prob (fun ω => f false ω = true)) / 2 := by
  classical
  simp only [g_prob_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_prod,
    Fintype.card_bool]
  have h : ∀ ω, (if (f false ω == false) = true then (1 : ℝ) else 0)
      = 1 - (if f false ω = true then 1 else 0) := by
    intro ω; cases f false ω <;> simp
  have h' : ∀ ω, (if (f true ω == true) = true then (1 : ℝ) else 0)
      = (if f true ω = true then 1 else 0) := by
    intro ω; cases f true ω <;> simp
  simp only [h, h', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp
  ring

/-- guessing lemma with a reindexing of the coin space. -/
lemma g_prob_guess' {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [Nonempty Ω'] (e : Ω ≃ Bool × Ω')
    (F : Ω → Prop) (f : Bool → Ω' → Bool)
    (h : ∀ ω, F ω ↔ (f (e ω).1 (e ω).2 == (e ω).1) = true) :
    prob F = 1 / 2 + (prob (fun ω => f true ω = true) - prob (fun ω => f false ω = true)) / 2 := by
  rw [← g_prob_guess f]
  exact g_prob_equiv e F _ h

lemma g_sum_fiber {Ω Z : Type*} [Fintype Ω] [Fintype Z] [DecidableEq Z] (X : Ω → Z) (g : Z → ℝ) :
    ∑ ω, g (X ω) = ∑ z, g z * (∑ ω, if X ω = z then (1 : ℝ) else 0) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  simp

lemma g_sum_prob_eq_one {Ω Z : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Z] (X : Ω → Z) :
    ∑ z, prob (fun ω => X ω = z) = 1 := by
  classical
  simp_rw [g_prob_eq_sum]
  rw [← Finset.sum_div]
  have h := g_sum_fiber X (fun _ => (1 : ℝ))
  simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  rw [← h]
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact div_self hN

lemma g_prob_test {Γ Ω Z : Type*} [Fintype Γ] [Fintype Ω] [Fintype Z] (X : Ω → Z)
    (D : Γ → Z → Bool) :
    prob (fun w : Γ × Ω => D w.1 (X w.2) = true)
      = (∑ γ, ∑ z, (if D γ z = true then (1 : ℝ) else 0) * prob (fun ω => X ω = z))
          / (Fintype.card Γ : ℝ) := by
  classical
  rw [g_prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_comm, ← div_div]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  dsimp only
  rw [g_sum_fiber X (fun z => if D γ z = true then (1 : ℝ) else 0), Finset.sum_div]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [g_prob_eq_sum, mul_div_assoc]

lemma g_half_bound {Z : Type*} [Fintype Z] (g d : Z → ℝ) (hg0 : ∀ z, 0 ≤ g z) (hg1 : ∀ z, g z ≤ 1)
    (hd : ∑ z, d z = 0) : |∑ z, g z * d z| ≤ (1 / 2) * ∑ z, |d z| := by
  have h1 : |∑ z, g z * d z| ≤ ∑ z, g z * |d z| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [abs_mul, abs_of_nonneg (hg0 z)]
  have h2 : |∑ z, (1 - g z) * d z| ≤ ∑ z, (1 - g z) * |d z| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [abs_mul, abs_of_nonneg (by linarith [hg1 z])]
  have h3 : ∑ z, (1 - g z) * d z = -∑ z, g z * d z := by
    simp_rw [sub_mul, one_mul]
    rw [Finset.sum_sub_distrib, hd]; ring
  rw [h3, abs_neg] at h2
  have h4 : ∑ z, g z * |d z| + ∑ z, (1 - g z) * |d z| = ∑ z, |d z| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun z _ => by ring)
  linarith

lemma g_sd_nonneg {Ω₁ Ω₂ Z : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype Z]
    (X : Ω₁ → Z) (Y : Ω₂ → Z) : 0 ≤ sd X Y := by
  unfold sd
  have : 0 ≤ ∑ z, |prob (fun ω => X ω = z) - prob (fun ω => Y ω = z)| :=
    Finset.sum_nonneg (fun z _ => abs_nonneg _)
  linarith

theorem g_adv_le_sd' {Ω₁ Ω₂ Γ Z : Type*} [Fintype Ω₁] [Nonempty Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
    [Fintype Γ] [Fintype Z] (X : Ω₁ → Z) (Y : Ω₂ → Z) (D : Γ → Z → Bool) :
    |prob (fun w : Γ × Ω₁ => D w.1 (X w.2) = true) -
        prob (fun w : Γ × Ω₂ => D w.1 (Y w.2) = true)| ≤ sd X Y := by
  classical
  rw [g_prob_test X D, g_prob_test Y D, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
    Nat.abs_cast]
  have hγ : ∀ γ, |∑ z, (if D γ z = true then (1 : ℝ) else 0) * prob (fun ω => X ω = z)
      - ∑ z, (if D γ z = true then (1 : ℝ) else 0) * prob (fun ω => Y ω = z)| ≤ sd X Y := by
    intro γ
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    unfold sd
    refine g_half_bound _ _ (fun z => by split_ifs <;> norm_num) (fun z => by split_ifs <;> norm_num) ?_
    rw [Finset.sum_sub_distrib, g_sum_prob_eq_one, g_sum_prob_eq_one, sub_self]
  by_cases hG : (Fintype.card Γ : ℝ) = 0
  · rw [hG, div_zero]; exact g_sd_nonneg X Y
  · have hpos : (0 : ℝ) < Fintype.card Γ := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hG)
    rw [div_le_iff₀ hpos]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _γ : Γ, sd X Y := Finset.sum_le_sum (fun γ _ => hγ γ)
      _ = sd X Y * Fintype.card Γ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end CityGSW

namespace CityGSW

open Matrix

/-- `(M, b) ↦ pkMat M b` is a bijection onto all `(n+1) × m` matrices. -/
def gPkE (k n m : ℕ) :
    (Matrix (Fin m) (Fin n) (Zq k) × (Fin m → Zq k)) ≃ PK k n m where
  toFun p := pkMat p.1 p.2
  invFun A := ((fun i j => A (Sum.inl j) i), fun i => A (Sum.inr ()) i)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · ext i j; simp [pkMat]
    · ext i; simp [pkMat]
  right_inv A := by
    ext (i | u) j
    · simp [pkMat]; rfl
    · simp [pkMat]

def gReA (α γ δ : Type*) : ((α × Bool × γ) × δ) ≃ Bool × (α × δ × γ) where
  toFun w := (w.1.2.1, (w.1.1, w.2, w.1.2.2))
  invFun v := ((v.2.1, v.1, v.2.2.2), v.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- real world: reorder `((ω, μ, R), M, s, e)` to `(μ, (ω, M, s, e, R))`. -/
def gReR (α γ M S E : Type*) : ((α × Bool × γ) × M × S × E) ≃ Bool × (α × M × S × E × γ) where
  toFun w := (w.1.2.1, (w.1.1, w.2.1, w.2.2.1, w.2.2.2, w.1.2.2))
  invFun v := ((v.2.1, v.1, v.2.2.2.2.2), v.2.2.1, v.2.2.2.1, v.2.2.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma g_fin (P1 P0 R U Q1 Q0 W1 W0 s : ℝ) (hR : R = 1 / 2 + (P1 - P0) / 2)
    (hU : U = 1 / 2 + (Q1 - Q0) / 2) (h1 : |Q1 - W1| ≤ 1 / 2 * s) (h0 : |Q0 - W0| ≤ 1 / 2 * s)
    (hW : W1 = W0) : |P1 - P0| ≤ 2 * |R - U| + s := by
  have a1 := abs_le.mp h1
  have a0 := abs_le.mp h0
  have e : R - U = ((P1 - P0) - (Q1 - Q0)) / 2 := by rw [hR, hU]; ring
  rw [e, abs_le]
  have b1 := le_abs_self (((P1 - P0) - (Q1 - Q0)) / 2)
  have b2 := neg_abs_le (((P1 - P0) - (Q1 - Q0)) / 2)
  constructor <;> linarith

theorem g_gsw_cpa {k n m : ℕ} (χ : Samp k) (A : CPAAdv k n m) :
    advCPA χ A ≤
      2 * advLWE χ (gswRed A) +
        (((n + 1) * k : ℕ) : ℝ) * Real.sqrt (((2 : ℝ) ^ k) ^ (n + 1) / 2 ^ m) := by
  have hR := g_prob_guess'
    (gReR A.Ω (EC k n m) (Matrix (Fin m) (Fin n) (Zq k)) (Fin n → Zq k) (Fin m → χ.Ω))
    (fun w => (gswRed A).run w.1 w.2.1 (w.2.1 *ᵥ w.2.2.1 + χ.vec w.2.2.2) = true)
    (fun μ w => A.run w.1 (pkMat w.2.1 (w.2.1 *ᵥ w.2.2.1 + χ.vec w.2.2.2.1))
        (enc (pkMat w.2.1 (w.2.1 *ᵥ w.2.2.1 + χ.vec w.2.2.2.1)) (bitq k μ) w.2.2.2.2))
    (fun w => Iff.rfl)
  have hU := g_prob_guess'
    ((gReA A.Ω (EC k n m) (Matrix (Fin m) (Fin n) (Zq k) × (Fin m → Zq k))).trans
      (Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodCongr (Equiv.refl A.Ω)
        (Equiv.prodCongr (gPkE k n m) (Equiv.refl (EC k n m))))))
    (fun w => (gswRed A).run w.1 w.2.1 w.2.2 = true)
    (fun μ (v : A.Ω × PK k n m × EC k n m) => A.run v.1 v.2.1 (enc v.2.1 (bitq k μ) v.2.2))
    (fun w => Iff.rfl)
  have hsd : ∀ μ : Bool, _ := fun μ => (g_adv_le_sd'
    (fun w : PK k n m × EC k n m => (w.1, w.1 * bmat k w.2))
    (fun w : PK k n m × CT (Row n) k => w)
    (fun (γ : A.Ω) (p : PK k n m × CT (Row n) k) =>
      A.run γ p.1 (p.2 + bitq k μ • G (Row n) k))).trans
    (g_lhl_matrix (Row n) (Row n × Fin k) k m)
  have hcard : (Fintype.card (Row n × Fin k) : ℝ) *
      ((1 / 2) * Real.sqrt (((2 : ℝ) ^ k) ^ Fintype.card (Row n) / 2 ^ m))
      = 1 / 2 * ((((n + 1) * k : ℕ) : ℝ) * Real.sqrt (((2 : ℝ) ^ k) ^ (n + 1) / 2 ^ m)) := by
    have h1 : Fintype.card (Row n) = n + 1 := by simp [Row]
    have h2 : Fintype.card (Row n × Fin k) = (n + 1) * k := by simp [Row]
    rw [h1, h2]; ring
  have h1 := hsd true
  have h0 := hsd false
  rw [hcard] at h1 h0
  have hW : prob (fun w : A.Ω × PK k n m × CT (Row n) k =>
        A.run w.1 w.2.1 (w.2.2 + bitq k true • G (Row n) k) = true)
      = prob (fun w : A.Ω × PK k n m × CT (Row n) k =>
        A.run w.1 w.2.1 (w.2.2 + bitq k false • G (Row n) k) = true) := by
    refine g_prob_equiv (Equiv.prodCongr (Equiv.refl A.Ω)
      (Equiv.prodCongr (Equiv.refl (PK k n m)) (Equiv.addRight (bitq k true • G (Row n) k))))
      _ _ (fun w => ?_)
    refine Iff.of_eq (congrArg (fun C => A.run w.1 w.2.1 C = true) ?_)
    simp [bitq]
  exact g_fin _ _ _ _ _ _ _ _ _ hR hU h1 h0 hW

end CityGSW

open CityGSW Matrix in
theorem solution {k n m : ℕ} (χ : Samp k) (A : CPAAdv k n m) :
    advCPA χ A ≤
      2 * advLWE χ (gswRed A) +
        (((n + 1) * k : ℕ) : ℝ) * Real.sqrt (((2 : ℝ) ^ k) ^ (n + 1) / 2 ^ m) :=
  CityGSW.g_gsw_cpa χ A
