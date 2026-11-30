-- Prove2me | solution 1 for TeschlODE.LocalBehavior.HG.conjugacy_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T09:21:47.122863+00:00
-- url     : https://prove2.me/submissions/36af62a0-02ec-4236-85c9-772699fb7876

import Mathlib

open BoundedContinuousFunction


theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T Tinv P : E →L[ℝ] E)
    (hTTi : ∀ v, T (Tinv v) = v) (hTiT : ∀ v, Tinv (T v) = v)
    (hPP : ∀ v, P (P v) = P v) (hPT : ∀ v, P (T v) = T (P v))
    (θ p ε M1 M2 : ℝ) (hθ : 0 ≤ θ) (hp : 0 ≤ p) (hε : 0 ≤ ε) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hTP : ∀ v, ‖T (P v)‖ ≤ θ * ‖v‖) (hTQ : ∀ v, ‖Tinv (v - P v)‖ ≤ θ * ‖v‖)
    (hPn : ∀ v, ‖P v‖ ≤ p * ‖v‖)
    (g1 g2 F2inv : E → E)
    (hg1 : ∀ x y, ‖g1 x - g1 y‖ ≤ ε * ‖x - y‖) (hg1b : ∀ x, ‖g1 x‖ ≤ M1)
    (hg2 : Continuous g2) (hg2b : ∀ x, ‖g2 x‖ ≤ M2)
    (hF2i : Continuous F2inv) (hF2a : ∀ x, F2inv (T x + g2 x) = x)
    (hF2b : ∀ y, T (F2inv y) + g2 (F2inv y) = y)
    (hsmall : 2 * θ + ε * (p + θ) < 1) :
    ∃ h : BoundedContinuousFunction E E, (∀ x, (T x + g2 x) + h (T x + g2 x) = T (x + h x) + g1 (x + h x)) ∧
      (∀ x, ‖h x‖ ≤ (p + θ) * (M1 + M2) / (1 - (2 * θ + ε * (p + θ)))) ∧
      ∀ h' : BoundedContinuousFunction E E, (∀ x, (T x + g2 x) + h' (T x + g2 x) = T (x + h' x) + g1 (x + h' x)) →
        h' = h := by
  -- auxiliary facts
  have hPTi : ∀ v, P (Tinv v) = Tinv (P v) := by
    intro v
    calc P (Tinv v) = Tinv (T (P (Tinv v))) := (hTiT _).symm
      _ = Tinv (P (T (Tinv v))) := by rw [hPT]
      _ = Tinv (P v) := by rw [hTTi]
  have hg1c : Continuous g1 := by
    have : LipschitzWith (Real.toNNReal ε) g1 := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hε]; exact hg1 x y
    exact this.continuous
  have hF2c : Continuous fun y => T y + g2 y := T.continuous.add hg2
  set κ := 2 * θ + ε * (p + θ) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  -- the operator
  let φ : (BoundedContinuousFunction E E) → E → E := fun h y =>
    T (P (h (F2inv y))) + P (g1 (F2inv y + h (F2inv y)) - g2 (F2inv y)) +
      Tinv (h (T y + g2 y) - P (h (T y + g2 y))) -
      Tinv ((g1 (y + h y) - g2 y) - P (g1 (y + h y) - g2 y))
  have φc : ∀ h : BoundedContinuousFunction E E, Continuous (φ h) := by
    intro h
    have c1 : Continuous fun y => h (F2inv y) := h.continuous.comp hF2i
    have c2 : Continuous fun y => h (T y + g2 y) := h.continuous.comp hF2c
    have c3 : Continuous fun y => g1 (y + h y) - g2 y :=
      (hg1c.comp (continuous_id.add h.continuous)).sub hg2
    have c4 : Continuous fun y => g1 (F2inv y + h (F2inv y)) - g2 (F2inv y) :=
      c3.comp hF2i
    exact (((T.continuous.comp (P.continuous.comp c1)).add (P.continuous.comp c4)).add
      (Tinv.continuous.comp (c2.sub (P.continuous.comp c2)))).sub
      (Tinv.continuous.comp (c3.sub (P.continuous.comp c3)))
  have hD : ∀ (h : BoundedContinuousFunction E E) y, ‖g1 (y + h y) - g2 y‖ ≤ M1 + M2 := fun h y =>
    (norm_sub_le _ _).trans (add_le_add (hg1b _) (hg2b _))
  have φb : ∀ (h : BoundedContinuousFunction E E) y, ‖φ h y‖ ≤ 2 * θ * ‖h‖ + (p + θ) * (M1 + M2) := by
    intro h y
    have e1 := hTP (h (F2inv y))
    have e2 := hPn (g1 (F2inv y + h (F2inv y)) - g2 (F2inv y))
    have e3 := hTQ (h (T y + g2 y))
    have e4 := hTQ (g1 (y + h y) - g2 y)
    have n1 := h.norm_coe_le_norm (F2inv y)
    have n2 := h.norm_coe_le_norm (T y + g2 y)
    have d1 := hD h (F2inv y)
    have d2 := hD h y
    calc ‖φ h y‖ ≤ ‖T (P (h (F2inv y)))‖ + ‖P (g1 (F2inv y + h (F2inv y)) - g2 (F2inv y))‖ +
          ‖Tinv (h (T y + g2 y) - P (h (T y + g2 y)))‖ +
          ‖Tinv ((g1 (y + h y) - g2 y) - P (g1 (y + h y) - g2 y))‖ := by
          have := norm_sub_le (T (P (h (F2inv y))) + P (g1 (F2inv y + h (F2inv y)) - g2 (F2inv y)) +
            Tinv (h (T y + g2 y) - P (h (T y + g2 y))))
            (Tinv ((g1 (y + h y) - g2 y) - P (g1 (y + h y) - g2 y)))
          have := norm_add_le (T (P (h (F2inv y))) + P (g1 (F2inv y + h (F2inv y)) - g2 (F2inv y)))
            (Tinv (h (T y + g2 y) - P (h (T y + g2 y))))
          have := norm_add_le (T (P (h (F2inv y)))) (P (g1 (F2inv y + h (F2inv y)) - g2 (F2inv y)))
          linarith
      _ ≤ θ * ‖h‖ + p * (M1 + M2) + θ * ‖h‖ + θ * (M1 + M2) := by
          gcongr
          · exact e1.trans (by gcongr)
          · exact e2.trans (by gcongr)
          · exact e3.trans (by gcongr)
          · exact e4.trans (by gcongr)
      _ = 2 * θ * ‖h‖ + (p + θ) * (M1 + M2) := by ring
  let Φ : (BoundedContinuousFunction E E) → (BoundedContinuousFunction E E) := fun h =>
    BoundedContinuousFunction.ofNormedAddCommGroup (φ h) (φc h)
      (2 * θ * ‖h‖ + (p + θ) * (M1 + M2)) (φb h)
  have Φapp : ∀ h y, Φ h y = φ h y := fun h y => rfl
  have Φlip : ∀ h1 h2 : BoundedContinuousFunction E E, dist (Φ h1) (Φ h2) ≤ κ * dist h1 h2 := by
    intro h1 h2
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun y => ?_
    rw [Φapp, Φapp, dist_eq_norm]
    have hd : ∀ z, ‖h1 z - h2 z‖ ≤ dist h1 h2 := fun z => by
      rw [← dist_eq_norm]; exact h1.dist_le_iff_of_nonempty.1 le_rfl z |>.trans le_rfl
    have key : φ h1 y - φ h2 y =
        T (P (h1 (F2inv y) - h2 (F2inv y))) +
        P (g1 (F2inv y + h1 (F2inv y)) - g1 (F2inv y + h2 (F2inv y))) +
        Tinv ((h1 (T y + g2 y) - h2 (T y + g2 y)) - P (h1 (T y + g2 y) - h2 (T y + g2 y))) -
        Tinv ((g1 (y + h1 y) - g1 (y + h2 y)) - P (g1 (y + h1 y) - g1 (y + h2 y))) := by
      simp only [φ, map_sub, map_add]; abel
    rw [key]
    have e1 := hTP (h1 (F2inv y) - h2 (F2inv y))
    have e2 := hPn (g1 (F2inv y + h1 (F2inv y)) - g1 (F2inv y + h2 (F2inv y)))
    have e3 := hTQ (h1 (T y + g2 y) - h2 (T y + g2 y))
    have e4 := hTQ (g1 (y + h1 y) - g1 (y + h2 y))
    have l1 : ‖g1 (F2inv y + h1 (F2inv y)) - g1 (F2inv y + h2 (F2inv y))‖ ≤ ε * dist h1 h2 := by
      refine (hg1 _ _).trans ?_
      rw [add_sub_add_left_eq_sub]; exact mul_le_mul_of_nonneg_left (hd _) hε
    have l2 : ‖g1 (y + h1 y) - g1 (y + h2 y)‖ ≤ ε * dist h1 h2 := by
      refine (hg1 _ _).trans ?_
      rw [add_sub_add_left_eq_sub]; exact mul_le_mul_of_nonneg_left (hd _) hε
    have := norm_sub_le (T (P (h1 (F2inv y) - h2 (F2inv y))) +
        P (g1 (F2inv y + h1 (F2inv y)) - g1 (F2inv y + h2 (F2inv y))) +
        Tinv ((h1 (T y + g2 y) - h2 (T y + g2 y)) - P (h1 (T y + g2 y) - h2 (T y + g2 y))))
        (Tinv ((g1 (y + h1 y) - g1 (y + h2 y)) - P (g1 (y + h1 y) - g1 (y + h2 y))))
    have := norm_add_le (T (P (h1 (F2inv y) - h2 (F2inv y))) +
        P (g1 (F2inv y + h1 (F2inv y)) - g1 (F2inv y + h2 (F2inv y))))
        (Tinv ((h1 (T y + g2 y) - h2 (T y + g2 y)) - P (h1 (T y + g2 y) - h2 (T y + g2 y))))
    have := norm_add_le (T (P (h1 (F2inv y) - h2 (F2inv y))))
        (P (g1 (F2inv y + h1 (F2inv y)) - g1 (F2inv y + h2 (F2inv y))))
    have m1 : θ * ‖h1 (F2inv y) - h2 (F2inv y)‖ ≤ θ * dist h1 h2 :=
      mul_le_mul_of_nonneg_left (hd _) hθ
    have m2 : p * ‖g1 (F2inv y + h1 (F2inv y)) - g1 (F2inv y + h2 (F2inv y))‖ ≤
        p * (ε * dist h1 h2) := mul_le_mul_of_nonneg_left l1 hp
    have m3 : θ * ‖h1 (T y + g2 y) - h2 (T y + g2 y)‖ ≤ θ * dist h1 h2 :=
      mul_le_mul_of_nonneg_left (hd _) hθ
    have m4 : θ * ‖g1 (y + h1 y) - g1 (y + h2 y)‖ ≤ θ * (ε * dist h1 h2) :=
      mul_le_mul_of_nonneg_left l2 hθ
    nlinarith
  -- fixed points ↔ equation
  have hPQ : ∀ v, P (v - P v) = 0 := fun v => by rw [map_sub, hPP, sub_self]
  have hPTP : ∀ v, P (T (P v)) = T (P v) := fun v => by rw [hPT, hPP]
  have hPTiQ : ∀ v, P (Tinv (v - P v)) = 0 := fun v => by rw [hPTi, hPQ, map_zero]
  have hQTP : ∀ v, T (P v) - P (T (P v)) = 0 := fun v => by rw [hPTP, sub_self]
  have fix_iff : ∀ h : BoundedContinuousFunction E E, Φ h = h ↔
      ∀ x, (T x + g2 x) + h (T x + g2 x) = T (x + h x) + g1 (x + h x) := by
    intro h
    constructor
    · intro hfix x
      have hy : ∀ y, h y = φ h y := fun y => by rw [← Φapp, hfix]
      set a := h x
      set b := h (T x + g2 x)
      set D := g1 (x + a) - g2 x
      have i1 : P b = T (P a) + P D := by
        have := congrArg P (hy (T x + g2 x))
        simp only [φ, hF2a] at this
        rw [this, map_sub, map_add, map_add, hPTP, hPP, hPTiQ, hPTiQ]; simp [a, D]
      have i2 : T (a - P a) = (b - P b) - (D - P D) := by
        have := hy x
        simp only [φ] at this
        have e : a - P a = Tinv (b - P b) - Tinv (D - P D) := by
          conv_lhs => rw [show a = h x from rfl, this]
          simp only [map_sub, map_add, hPTP, hPP, hPTiQ, hPTi]
          simp only [map_sub, hPP, sub_self, map_zero, b, D, a]
          abel
        rw [e, map_sub, hTTi, hTTi]
      have i3 : b - P b = T (a - P a) + (D - P D) := by rw [i2]; abel
      have hb : b = T a + D := by
        calc b = P b + (b - P b) := by abel
          _ = (T (P a) + P D) + (T (a - P a) + (D - P D)) := by rw [i3, i1]
          _ = T a + D := by simp only [map_sub]; abel
      rw [hb, map_add]; simp only [D]; abel
    · intro heq
      ext y
      rw [Φapp]
      set x := F2inv y
      have hx : T x + g2 x = y := hF2b y
      have e1 := heq x
      have e2 := heq y
      rw [hx] at e1
      -- e1 : y + h y = T (x + h x) + g1 (x + h x)
      -- e2 : (T y + g2 y) + h (T y + g2 y) = T (y + h y) + g1 (y + h y)
      have hy : h y = T (h x) + (g1 (x + h x) - g2 x) := by
        have : h y = T (x + h x) + g1 (x + h x) - y := by rw [← e1]; abel
        rw [this, map_add, ← hx]; abel
      have hy2 : h (T y + g2 y) = T (h y) + (g1 (y + h y) - g2 y) := by
        have : h (T y + g2 y) = T (y + h y) + g1 (y + h y) - (T y + g2 y) := by rw [← e2]; abel
        rw [this, map_add]; abel
      simp only [φ]
      rw [hy2]
      set D1 := g1 (x + h x) - g2 x
      set D2 := g1 (y + h y) - g2 y
      have q : T (h y) + D2 - P (T (h y) + D2) - (D2 - P D2) = T (h y - P (h y)) := by
        rw [map_add, map_sub, map_sub, hPT]; abel
      rw [add_sub_assoc, ← map_sub (Tinv), q, hTiT]
      have r : P (h y) = T (P (h x)) + P D1 := by rw [hy, map_add, hPT]
      rw [← r]; abel
  have hcon : ContractingWith (Real.toNNReal κ) Φ := by
    refine ⟨by rw [Real.toNNReal_lt_one]; exact hsmall, LipschitzWith.of_dist_le_mul fun h1 h2 => ?_⟩
    rw [Real.coe_toNNReal _ hκ0]; exact Φlip h1 h2
  refine ⟨ContractingWith.fixedPoint Φ hcon, (fix_iff _).1 (ContractingWith.fixedPoint_isFixedPt hcon),
    ?_, fun h' hh' => ContractingWith.fixedPoint_unique hcon ((fix_iff h').2 hh')⟩
  intro x
  have hb := ContractingWith.dist_fixedPoint_le hcon 0
  rw [Real.coe_toNNReal _ hκ0, dist_comm, dist_zero_right, dist_zero_left] at hb
  have h0 : ‖Φ 0‖ ≤ (p + θ) * (M1 + M2) := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun y => ?_
    have := φb 0 y; rw [norm_zero, mul_zero, zero_add] at this; exact this
  refine ((ContractingWith.fixedPoint Φ hcon).norm_coe_le_norm x).trans (hb.trans ?_)
  exact div_le_div_of_nonneg_right h0 (by linarith)

