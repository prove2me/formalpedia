-- Prove2me | solution 1 for FourierDimTesting102.Quantum.amplified_measurement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:46:50.961886+00:00
-- url     : https://prove2.me/submissions/d94bb913-8052-424d-bc15-f39e7a555f2d

import Definitions.hex_5c.hex_14.Def_FourierDimTesting102_Quantum_Algorithm

namespace FourierDimTesting102.Quantum
namespace AmpA

open QAlgorithms

theorem neg_boolfn {n : ℕ} (f : BoolFn n) : (-f : V n → Bool) = f := by
  funext x; simp only [Pi.neg_apply]; cases f x <;> rfl

theorem xor_mul_self {n : ℕ} (f : BoolFn n) : xorOracle f * xorOracle f = 1 := by
  have h := xorOracle_mul_neg f
  rwa [neg_boolfn] at h

/-- the oracle extended by the one-point workspace -/
noncomputable abbrev Ox {n : ℕ} (f : BoolFn n) : Matrix (Reg n) (Reg n) ℂ :=
  Matrix.kronecker (xorOracle f) (1 : Matrix (Fin 1) (Fin 1) ℂ)

theorem Ox_mul_self {n : ℕ} (f : BoolFn n) : Ox f * Ox f = 1 := by
  simp [Ox, ← Matrix.mul_kronecker_mul, xor_mul_self]

theorem prepOp_mul_self {n : ℕ} (f : BoolFn n) : prepOp f * prepOp f = 1 := by
  unfold prepOp
  have h1 := hadAll_mul_self n
  have h2 := Ox_mul_self f
  simp only [Ox] at h2
  calc hadAll n * Matrix.kronecker (xorOracle f) 1 * hadAll n *
        (hadAll n * Matrix.kronecker (xorOracle f) 1 * hadAll n)
      = hadAll n * (Matrix.kronecker (xorOracle f) 1 * (hadAll n * hadAll n) *
          Matrix.kronecker (xorOracle f) 1) * hadAll n := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h1, Matrix.mul_one, h2, Matrix.mul_one, h1]

theorem Ox_apply {n : ℕ} (f : BoolFn n) (y x : V n) (d c : Bool) (v w : Fin 1) :
    Ox f ((y, d), v) ((x, c), w) = if y = x ∧ d = c + f x then 1 else 0 := by
  have h3 : v = w := Subsingleton.elim _ _
  subst h3
  show xorOracle f (y, d) (x, c) * (1 : Matrix (Fin 1) (Fin 1) ℂ) v v = _
  simp [xorOracle]

theorem hadAll_apply (n : ℕ) (s x : V n) (b c : Bool) (v w : Fin 1) :
    hadAll n ((s, b), v) ((x, c), w) = hadV n s x * hadamard b c := by
  have h3 : v = w := Subsingleton.elim _ _
  subst h3
  show hadV n s x * hadamard b c * (1 : Matrix (Fin 1) (Fin 1) ℂ) v v = _
  simp

theorem hadamard_inner (b b' e : Bool) :
    ∑ c : Bool, hadamard b (c + e) * hadamard c b' =
      if b = b' then (if b && e then -1 else 1) else 0 := by
  have hs : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have t1 : (true + false : Bool) = true := rfl
  have t2 : (false + true : Bool) = true := rfl
  have t3 : (true + true : Bool) = false := rfl
  have t4 : (false + false : Bool) = false := rfl
  cases b <;> cases b' <;> cases e <;>
    simp only [Fintype.sum_bool, t1, t2, t3, t4, hadamard, Matrix.of_apply] <;>
    simp <;> first | linear_combination 2 * hs | linear_combination (-2) * hs | linear_combination hs | linear_combination (-1) * hs

/-- Explicit block form of the preparation operator. -/
theorem prepOp_apply {n : ℕ} (f : BoolFn n) (p q : Reg n) :
    prepOp f p q = if p.1.2 = q.1.2 then
      (if p.1.2 then ((coeff f (p.1.1 + q.1.1) : ℝ) : ℂ) else if p.1.1 = q.1.1 then 1 else 0)
      else 0 := by
  have hOx : ∀ (M : Matrix (Reg n) (Reg n) ℂ) (p t : Reg n),
      (M * Ox f) p t = M p ((t.1.1, t.1.2 + f t.1.1), t.2) := by
    rintro M p ⟨⟨x, c⟩, w⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single ((x, c + f x), w)]
    · rw [Ox_apply, if_pos ⟨rfl, rfl⟩, mul_one]
    · rintro ⟨⟨y, d⟩, v⟩ _ hr
      have : Ox f ((y, d), v) ((x, c), w) = 0 := by
        rw [Ox_apply, if_neg]
        rintro ⟨h1, h2⟩
        apply hr
        have h3 : v = w := Subsingleton.elim _ _
        rw [h1, h2, h3]
      rw [this, mul_zero]
    · simp
  have hsq : ∀ (s s' x : V n), hadV n s x * hadV n x s' =
      ((((2 : ℝ) ^ n)⁻¹ * chi (s + s') x : ℝ) : ℂ) := by
    intro s s' x
    have hsq' : ((Real.sqrt (2 ^ n))⁻¹ * (Real.sqrt (2 ^ n))⁻¹ : ℝ) = (2 ^ n : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    simp only [hadV, Matrix.of_apply]
    rw [← Complex.ofReal_mul, chi_comm x s', chi_add_left, ← hsq']
    congr 1; ring
  have hexp : prepOp f p q = ∑ x : V n, hadV n p.1.1 x * hadV n x q.1.1 *
      (if p.1.2 = q.1.2 then (if p.1.2 && f x then -1 else 1) else 0) := by
    unfold prepOp
    rw [Matrix.mul_apply]
    simp only [show Matrix.kronecker (xorOracle f) (1 : Matrix (Fin 1) (Fin 1) ℂ) = Ox f from rfl,
      hOx]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨⟨s, b⟩, w⟩ := p
    obtain ⟨⟨s', b'⟩, w'⟩ := q
    simp only [Fintype.sum_unique, hadAll_apply]
    rw [← hadamard_inner b b' (f x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [hexp]
  by_cases hb : p.1.2 = q.1.2
  · simp only [if_pos hb]
    cases hp : p.1.2
    · simp only [Bool.false_and, Bool.false_eq_true, if_false, mul_one]
      have := congrFun (congrFun (hadV_mul_self n) p.1.1) q.1.1
      rw [Matrix.mul_apply] at this
      rw [this, Matrix.one_apply]
    · simp only [Bool.true_and, if_true]
      simp only [hsq]
      rw [coeff, boolFourier, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [toSign, signOf, chi]
      cases f x <;> simp <;> ring
  · simp [hb]


theorem act_apply {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) (p : ι) :
    (act M v) p = ∑ q, M p q * v q := rfl

theorem act_mul {ι : Type} [Fintype ι] (M N : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (M * N) v = act M (act N v) := by
  simp [act, Matrix.mulVec_mulVec]

theorem prepOp_act_act {n : ℕ} (f : BoolFn n) (v : EuclideanSpace ℂ (Reg n)) :
    act (prepOp f) (act (prepOp f) v) = v := by
  rw [← act_mul, prepOp_mul_self]; simp [act]

theorem prepOp_star {n : ℕ} (f : BoolFn n) : star (prepOp f) = prepOp f := by
  ext p q
  rw [Matrix.star_apply, prepOp_apply, prepOp_apply]
  by_cases hb : q.1.2 = p.1.2
  · rw [if_pos hb, if_pos hb.symm, hb]
    cases p.1.2
    · by_cases h : q.1.1 = p.1.1
      · simp [h]
      · simp [h, Ne.symm h]
    · simp [add_comm]
  · rw [if_neg hb, if_neg (Ne.symm hb)]; simp

open Classical in
/-- The two-parameter family `α Ψ_G + β Ψ_B` (target bit `1`). -/
noncomputable def vec2 {n : ℕ} (f : BoolFn n) (W : Submodule (ZMod 2) (V n)) (α β : ℝ) :
    EuclideanSpace ℂ (Reg n) :=
  WithLp.toLp 2 fun p => if p.1.2 then ((coeff f p.1.1 * (if p.1.1 ∈ W then β else α) : ℝ) : ℂ)
    else 0

theorem vec2_apply {n : ℕ} (f : BoolFn n) (W : Submodule (ZMod 2) (V n)) (α β : ℝ) (p : Reg n) :
    open Classical in
    vec2 f W α β p = if p.1.2 then ((coeff f p.1.1 * (if p.1.1 ∈ W then β else α) : ℝ) : ℂ)
      else 0 := rfl

theorem prep_init {n : ℕ} (f : BoolFn n) (W : Submodule (ZMod 2) (V n)) :
    act (prepOp f) (ket (initIndex n)) = vec2 f W 1 1 := by
  ext p
  rw [act_apply, Finset.sum_eq_single (initIndex n)]
  · rw [vec2_apply, prepOp_apply]
    simp only [initIndex, ket, PiLp.single_apply, if_true, mul_one, add_zero]
    cases p.1.2 <;> simp
  · intro q _ hq
    simp [ket, PiLp.single_apply, hq]
  · simp


theorem prepAlg_final {n : ℕ} (f : BoolFn n) :
    (prepAlg n).finalState (xorOracle f) = act (prepOp f) (ket (initIndex n)) := by
  show act (hadAll n) (act (Ox f) (act (hadAll n) (ket (initIndex n)))) = _
  rw [← act_mul, ← act_mul]; rfl

theorem lemma_3_1 (n : ℕ) (f : BoolFn n) :
    (prepAlg n).finalState (xorOracle f) =
      tensorVec (tensorVec (fourierState f) (ket true)) (ket (0 : Fin 1)) := by
  rw [prepAlg_final, prep_init f ⊥]
  ext p
  obtain ⟨⟨s, b⟩, w⟩ := p
  have hw : w = 0 := Subsingleton.elim _ _
  subst hw
  rw [vec2_apply]
  simp only [tensorVec, fourierState, ket, PiLp.single_apply, mul_one]
  cases b <;> simp


theorem init_inner {n : ℕ} (f : BoolFn n) (W : Submodule (ZMod 2) (V n)) (a b : ℝ) :
    (act (prepOp f) (vec2 f W a b)) (initIndex n) = ((a * wtOut f W + b * wtIn f W : ℝ) : ℂ) := by
  classical
  rw [act_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, Fintype.sum_bool]
  have hz : ∀ x : V n, prepOp f (initIndex n) ((x, false), default) = 0 := by
    intro x; rw [prepOp_apply]; simp [initIndex]
  have ht : ∀ x : V n, prepOp f (initIndex n) ((x, true), default) = ((coeff f x : ℝ) : ℂ) := by
    intro x; rw [prepOp_apply]; simp [initIndex]
  simp only [hz, ht, zero_mul, add_zero, vec2_apply, if_true]
  unfold wtOut wtIn
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ W
  · simp only [hx, if_true, not_true_eq_false, if_false]; push_cast; ring
  · simp only [hx, if_false, not_false_eq_true, if_true]; push_cast; ring

theorem parseval_W {n : ℕ} (f : BoolFn n) (W : Submodule (ZMod 2) (V n)) :
    wtOut f W + wtIn f W = 1 := by
  have h := congrArg (fun v : EuclideanSpace ℂ (Reg n) => v (initIndex n))
    (prepOp_act_act f (ket (initIndex n)))
  simp only at h
  rw [prep_init f W, init_inner] at h
  simp only [one_mul, ket, PiLp.single_apply, if_true] at h
  exact_mod_cast h

theorem wtOut_nonneg {n : ℕ} (f : BoolFn n) (W : Submodule (ZMod 2) (V n)) : 0 ≤ wtOut f W := by
  unfold wtOut; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem wtIn_nonneg {n : ℕ} (f : BoolFn n) (W : Submodule (ZMod 2) (V n)) : 0 ≤ wtIn f W := by
  unfold wtIn; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mark_act {n : ℕ} (f : BoolFn n) (W : Submodule (ZMod 2) (V n)) (α β : ℝ) :
    act (markOp W) (vec2 f W α β) = vec2 f W (-α) β := by
  classical
  ext p
  simp only [act, markOp, Matrix.mulVec_diagonal]
  show (if p.1.1 ∈ W then (1 : ℂ) else -1) * vec2 f W α β p = vec2 f W (-α) β p
  rw [vec2_apply, vec2_apply]
  by_cases h : p.1.1 ∈ W
  · simp [h]
  · cases p.1.2 <;> simp [h]

theorem refl_sandwich {n : ℕ} (f : BoolFn n) (y : EuclideanSpace ℂ (Reg n)) (p : Reg n) :
    (act (prepOp f) (act (reflAt (initIndex n)) y)) p =
      2 * prepOp f p (initIndex n) * y (initIndex n) - (act (prepOp f) y) p := by
  have hr : ∀ q, (act (reflAt (initIndex n)) y) q =
      2 * (if q = initIndex n then y q else 0) - y q := by
    intro q
    simp only [act, reflAt, Matrix.mulVec_diagonal]
    show (if q = initIndex n then (1 : ℂ) else -1) * y q = _
    split_ifs <;> ring
  rw [act_apply, act_apply]
  simp only [hr, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

theorem prepOp_col {n : ℕ} (f : BoolFn n) (W : Submodule (ZMod 2) (V n)) (p : Reg n) :
    prepOp f p (initIndex n) = vec2 f W 1 1 p := by
  rw [← prep_init f W, act_apply, Finset.sum_eq_single (initIndex n)]
  · simp [ket]
  · intro q _ hq; simp [ket, hq]
  · simp

theorem grover_act {n : ℕ} (f : BoolFn n) (W : Submodule (ZMod 2) (V n)) (α β : ℝ) :
    act (groverOp f W) (vec2 f W α β) =
      vec2 f W (α * (1 - 2 * wtOut f W) + 2 * β * (1 - wtOut f W))
        (-2 * α * wtOut f W + β * (1 - 2 * wtOut f W)) := by
  classical
  have hP := parseval_W f W
  have hG : groverOp f W = prepOp f * reflAt (initIndex n) * prepOp f * markOp W := by
    unfold groverOp ampAmpIterate; rw [prepOp_star]
  ext p
  rw [hG, act_mul, act_mul, act_mul, mark_act, refl_sandwich, prepOp_act_act, init_inner,
    prepOp_col f W]
  rw [vec2_apply, vec2_apply, vec2_apply]
  have hin : wtIn f W = 1 - wtOut f W := by linarith
  rw [hin]
  by_cases hb : p.1.2 = true
  · simp only [hb, if_true]
    by_cases h : p.1.1 ∈ W
    · simp only [h, if_true]; push_cast; ring
    · simp only [h, if_false]; push_cast; ring
  · simp [hb]


theorem stateAt_zero' {ι κ W : Type} [Fintype ι] [Fintype κ] [Fintype W] [DecidableEq ι]
    [DecidableEq κ] [DecidableEq W] {T : ℕ} (A : QueryAlg ι κ W T) (O : Matrix (ι × κ) (ι × κ) ℂ) :
    A.stateAt O ⟨0, by omega⟩ = act (A.U 0 : Matrix _ _ ℂ) A.start := rfl

theorem stateAt_succ' {ι κ W : Type} [Fintype ι] [Fintype κ] [Fintype W] [DecidableEq ι]
    [DecidableEq κ] [DecidableEq W] {T : ℕ} (A : QueryAlg ι κ W T) (O : Matrix (ι × κ) (ι × κ) ℂ)
    (i : ℕ) (h : i + 1 < T + 1) :
    A.stateAt O ⟨i + 1, h⟩ = act (A.U ⟨i + 1, h⟩ : Matrix _ _ ℂ)
      (act (Matrix.kronecker O (1 : Matrix W W ℂ)) (A.stateAt O ⟨i, by omega⟩)) := by
  show A.stateAt O (Fin.succ ⟨i, by omega⟩) = _
  simp only [QueryAlg.stateAt, Fin.induction_succ]
  rfl

theorem gate_val {n : ℕ} (W : Submodule (ZMod 2) (V n)) (T i : ℕ) :
    ((ampGate W T i : Matrix.unitaryGroup (Reg n) ℂ) : Matrix (Reg n) (Reg n) ℂ) =
      if i = 0 ∨ i = T then hadAll n
      else if i % 2 = 1 then hadAll n * markOp W * hadAll n
      else hadAll n * reflAt (initIndex n) * hadAll n := by
  unfold ampGate; split_ifs <;> first | rfl | skip

theorem sandwich_act {n : ℕ} (f : BoolFn n) (X : Matrix (Reg n) (Reg n) ℂ)
    (v : EuclideanSpace ℂ (Reg n)) :
    act (hadAll n * X * hadAll n) (act (Ox f) (act (hadAll n) v)) =
      act (hadAll n) (act X (act (prepOp f) v)) := by
  simp only [act_mul, prepOp]

noncomputable def uSeq {n : ℕ} (f : BoolFn n) (W : Submodule (ZMod 2) (V n)) :
    ℕ → EuclideanSpace ℂ (Reg n)
  | 0 => vec2 f W 1 1
  | m + 1 => act (groverOp f W) (uSeq f W m)

theorem state_even {n : ℕ} (f : BoolFn n) (W : Submodule (ZMod 2) (V n)) (j : ℕ) :
    ∀ m (hm : m ≤ j), (amplifiedAlg W j).stateAt (xorOracle f) ⟨2 * m, by omega⟩ =
      act (hadAll n) (act (prepOp f) (uSeq f W m)) := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [stateAt_zero']
    simp only [uSeq]
    rw [← prep_init f W, prepOp_act_act]
    rfl
  | succ m ih =>
    intro hm
    have h1 : (amplifiedAlg W j).stateAt (xorOracle f) ⟨2 * m + 1, by omega⟩ =
        act (hadAll n) (act (markOp W) (uSeq f W m)) := by
      rw [stateAt_succ', ih (by omega)]
      show act ((ampGate W (2 * j + 1) (2 * m + 1) : Matrix.unitaryGroup (Reg n) ℂ) :
        Matrix (Reg n) (Reg n) ℂ) _ = _
      rw [gate_val, if_neg (by omega), if_pos (by omega)]
      rw [show Matrix.kronecker (xorOracle f) (1 : Matrix (Fin 1) (Fin 1) ℂ) = Ox f from rfl,
        sandwich_act, prepOp_act_act]
    rw [show (⟨2 * (m + 1), by omega⟩ : Fin (2 * j + 1 + 1)) = ⟨2 * m + 1 + 1, by omega⟩ from
      Fin.ext (by simp only; ring), stateAt_succ', h1]
    show act ((ampGate W (2 * j + 1) (2 * m + 1 + 1) : Matrix.unitaryGroup (Reg n) ℂ) :
        Matrix (Reg n) (Reg n) ℂ) _ = _
    rw [gate_val, if_neg (by omega), if_neg (by omega)]
    rw [show Matrix.kronecker (xorOracle f) (1 : Matrix (Fin 1) (Fin 1) ℂ) = Ox f from rfl,
      sandwich_act]
    congr 1
    simp only [uSeq]
    have hG : groverOp f W = prepOp f * reflAt (initIndex n) * prepOp f * markOp W := by
      unfold groverOp ampAmpIterate; rw [prepOp_star]
    rw [hG, act_mul, act_mul, act_mul, prepOp_act_act]

theorem final_eq {n : ℕ} (f : BoolFn n) (W : Submodule (ZMod 2) (V n)) (j : ℕ) :
    (amplifiedAlg W j).finalState (xorOracle f) = uSeq f W j := by
  show (amplifiedAlg W j).stateAt (xorOracle f) ⟨2 * j + 1, by omega⟩ = _
  rw [stateAt_succ', state_even f W j j le_rfl]
  show act ((ampGate W (2 * j + 1) (2 * j + 1) : Matrix.unitaryGroup (Reg n) ℂ) :
      Matrix (Reg n) (Reg n) ℂ) _ = _
  rw [gate_val, if_pos (Or.inr rfl)]
  rw [show Matrix.kronecker (xorOracle f) (1 : Matrix (Fin 1) (Fin 1) ℂ) = Ox f from rfl]
  have : act (hadAll n) (act (Ox f) (act (hadAll n) (act (prepOp f) (uSeq f W j)))) =
      act (prepOp f) (act (prepOp f) (uSeq f W j)) := by
    simp only [prepOp, act_mul]
  rw [this, prepOp_act_act]


noncomputable def abSeq (p : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | m + 1 => ((abSeq p m).1 * (1 - 2 * p) + 2 * (abSeq p m).2 * (1 - p),
      -2 * (abSeq p m).1 * p + (abSeq p m).2 * (1 - 2 * p))

theorem uSeq_eq {n : ℕ} (f : BoolFn n) (W : Submodule (ZMod 2) (V n)) (m : ℕ) :
    uSeq f W m = vec2 f W (abSeq (wtOut f W) m).1 (abSeq (wtOut f W) m).2 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [uSeq, ih, grover_act, abSeq]

theorem abSeq_trig (θ : ℝ) (m : ℕ) :
    (abSeq (Real.sin θ ^ 2) m).1 * Real.sin θ = Real.sin ((2 * (m : ℝ) + 1) * θ) ∧
    (abSeq (Real.sin θ ^ 2) m).2 * Real.cos θ = Real.cos ((2 * (m : ℝ) + 1) * θ) := by
  induction m with
  | zero => simp [abSeq]
  | succ m ih =>
    obtain ⟨hA, hB⟩ := ih
    have hc := Real.sin_sq_add_cos_sq θ
    have h2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by rw [Real.cos_two_mul]; linarith
    have hs2 := Real.sin_two_mul θ
    have e : (2 * ((m + 1 : ℕ) : ℝ) + 1) * θ = (2 * (m : ℝ) + 1) * θ + 2 * θ := by push_cast; ring
    rw [e, Real.sin_add, Real.cos_add, h2, hs2]
    simp only [abSeq]
    constructor
    · linear_combination (1 - 2 * Real.sin θ ^ 2) * hA + 2 * Real.sin θ * Real.cos θ * hB -
        2 * (abSeq (Real.sin θ ^ 2) m).2 * Real.sin θ * hc
    · linear_combination (1 - 2 * Real.sin θ ^ 2) * hB - 2 * Real.sin θ * Real.cos θ * hA

theorem prob_vec2 {n : ℕ} (f : BoolFn n) (W : Submodule (ZMod 2) (V n)) (α β : ℝ) (z : Reg n) :
    open Classical in
    prob (vec2 f W α β) z = if z.1.2 then (coeff f z.1.1 * (if z.1.1 ∈ W then β else α)) ^ 2
      else 0 := by
  simp only [prob, ket, EuclideanSpace.inner_single_left, map_one, one_mul, vec2_apply]
  split_ifs <;> simp [Complex.norm_real, mul_pow, sq_abs]

theorem sum_reg {n : ℕ} (g : Reg n → ℝ) :
    ∑ z, g z = ∑ s : V n, (g ((s, true), 0) + g ((s, false), 0)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Fintype.sum_unique, Fintype.sum_bool]
  rfl

theorem amplified_measurement' {n : ℕ} (f : BoolFn n) (W : Submodule (ZMod 2) (V n)) (j : ℕ) :
    open Classical in
    (∑ z, prob ((amplifiedAlg W j).finalState (xorOracle f)) z = 1) ∧
    (∀ z, 0 < prob ((amplifiedAlg W j).finalState (xorOracle f)) z → coeff f z.1.1 ≠ 0) ∧
    wtOut f W ≤ 1 ∧
    (∑ z ∈ Finset.univ.filter (fun z : Reg n => z.1.1 ∉ W),
        prob ((amplifiedAlg W j).finalState (xorOracle f)) z) =
      Real.sin ((2 * (j : ℝ) + 1) * Real.arcsin (Real.sqrt (wtOut f W))) ^ 2 := by
  classical
  have hP := parseval_W f W
  have h0 := wtOut_nonneg f W
  have h1 : wtOut f W ≤ 1 := by linarith [wtIn_nonneg f W]
  set p := wtOut f W with hp
  set θ := Real.arcsin (Real.sqrt p) with hθ
  have hsin : Real.sin θ = Real.sqrt p :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg p]) (Real.sqrt_le_one.mpr h1)
  have hsq : Real.sin θ ^ 2 = p := by rw [hsin]; exact Real.sq_sqrt h0
  rw [final_eq, uSeq_eq, ← hp]
  set α := (abSeq p j).1
  set β := (abSeq p j).2
  have htr := abSeq_trig θ j
  rw [hsq] at htr
  obtain ⟨hA, hB⟩ := htr
  have hcos : Real.cos θ ^ 2 = 1 - p := by
    have := Real.sin_sq_add_cos_sq θ; linarith
  refine ⟨?_, ?_, h1, ?_⟩
  · rw [sum_reg]
    simp only [prob_vec2, if_true, Bool.false_eq_true, if_false, add_zero]
    have : ∑ s : V n, (coeff f s * (if s ∈ W then β else α)) ^ 2 =
        α ^ 2 * wtOut f W + β ^ 2 * wtIn f W := by
      unfold wtOut wtIn
      rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : s ∈ W <;> simp [hs] <;> ring
    rw [this, ← hp, show wtIn f W = 1 - p by linarith]
    have := Real.sin_sq_add_cos_sq ((2 * (j : ℝ) + 1) * θ)
    rw [← hA, ← hB] at this
    nlinarith [this, hsq, hcos]
  · intro z hz hc
    rw [prob_vec2] at hz
    simp [hc] at hz
  · rw [Finset.sum_filter, sum_reg]
    simp only [prob_vec2, if_true, Bool.false_eq_true, if_false, ite_self, add_zero]
    have : ∑ s : V n, (if s ∉ W then (coeff f s * (if s ∈ W then β else α)) ^ 2 else 0) =
        α ^ 2 * wtOut f W := by
      unfold wtOut
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : s ∈ W <;> simp [hs] <;> ring
    rw [this, ← hp, ← hA, mul_pow, hsq]

end AmpA
end FourierDimTesting102.Quantum

open FourierDimTesting102.Quantum QAlgorithms in
open Classical in
theorem solution {n : ℕ} (f : BoolFn n) (W : Submodule (ZMod 2) (V n)) (j : ℕ) :
    (∑ z, prob ((amplifiedAlg W j).finalState (xorOracle f)) z = 1) ∧
    (∀ z, 0 < prob ((amplifiedAlg W j).finalState (xorOracle f)) z → coeff f z.1.1 ≠ 0) ∧
    wtOut f W ≤ 1 ∧
    (∑ z ∈ Finset.univ.filter (fun z : Reg n => z.1.1 ∉ W),
        prob ((amplifiedAlg W j).finalState (xorOracle f)) z) =
      Real.sin ((2 * (j : ℝ) + 1) * Real.arcsin (Real.sqrt (wtOut f W))) ^ 2 :=
  FourierDimTesting102.Quantum.AmpA.amplified_measurement' f W j
