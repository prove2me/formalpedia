-- Prove2me | solution 1 for OnlineSteinitz.Reduction.local_mgf_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:44:39.807798+00:00
-- url     : https://prove2.me/submissions/5dd02eae-7557-4ce3-ad93-683fdb03303e

import Definitions.hex_91.hex_14.Def_OnlineSteinitz_Reduction_Randomness

open MeasureTheory
open scoped BigOperators

namespace OnlineSteinitz.Reduction.ProbAux

theorem signHistory_append {E Ω : Type*} (rule : Signer E Ω) (t : Ω) (l : List E) (x : E) :
    signHistory rule t (l ++ [x]) =
      signHistory rule t l ++ [(x, rule t (signHistory rule t l) x)] := by
  simp [signHistory, List.foldl_append]

theorem signHistory_map_fst {E Ω : Type*} (rule : Signer E Ω) (t : Ω) (l : List E) :
    (signHistory rule t l).map Prod.fst = l := by
  induction l using List.reverseRecOn with
  | nil => simp [signHistory]
  | append_singleton l x ih => simp [signHistory_append, ih]

theorem signHistory_augmented {d : ℕ} {Ω : Type*} (r : Signer (Vec (d + 1)) Ω) (t : Ω)
    (l : List (Vec d)) :
    signHistory r t (l.map augment) =
      (signHistory (augmentedRule r) t l).map (fun e => (augment e.1, e.2)) := by
  induction l using List.reverseRecOn with
  | nil => simp [signHistory]
  | append_singleton l x ih =>
    simp only [List.map_append, List.map_cons, List.map_nil, signHistory_append, ih]
    rfl

theorem repair_pairs {E : Type*} (m : ℕ) (props : List (E × Bool)) :
    (repair m props).map (fun e => (e.vector, e.proposed)) = props := by
  induction props using List.reverseRecOn with
  | nil => simp [repair]
  | append_singleton l x ih =>
    have : repair m (l ++ [x]) = repair m l ++ [⟨x.1, x.2, quotaSign m (repair m l) x.2⟩] := by
      simp [repair, List.foldl_append]
    rw [this, List.map_append, ih]
    simp

theorem signHistory_finmeas {E Ω : Type*} [MeasurableSpace Ω] (rule : Signer E Ω)
    (hr : MeasurableSigner rule) (l : List E) :
    (Set.range (fun t => signHistory rule t l)).Finite ∧
      ∀ h, MeasurableSet {t | signHistory rule t l = h} := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨Set.finite_range_const, fun h => by simp [signHistory]⟩
  | append_singleton l x ih =>
    obtain ⟨hfin, hfib⟩ := ih
    refine ⟨?_, ?_⟩
    · apply ((hfin.prod (Set.finite_univ (α := Bool))).image
        (fun p => p.1 ++ [(x, p.2)])).subset
      rintro _ ⟨t, rfl⟩
      exact ⟨(signHistory rule t l, rule t (signHistory rule t l) x),
        ⟨⟨t, rfl⟩, trivial⟩, (signHistory_append rule t l x).symm⟩
    · intro h'
      have heq : {t | signHistory rule t (l ++ [x]) = h'} =
          ⋃ h ∈ Set.range (fun t => signHistory rule t l),
            ({t | signHistory rule t l = h} ∩
              (fun t => rule t h x) ⁻¹' {b | h ++ [(x, b)] = h'}) := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
          signHistory_append]
        constructor
        · intro ht; exact ⟨_, ⟨t, rfl⟩, rfl, ht⟩
        · rintro ⟨h, -, rfl, ht⟩; exact ht
      rw [heq]
      exact MeasurableSet.biUnion hfin.countable
        (fun h _ => (hfib h).inter (hr h x (Set.toFinite _).measurableSet))

theorem finmeas_comp {Ω β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ] (A : Ω → β)
    (hfin : (Set.range A).Finite) (hfib : ∀ b, MeasurableSet {t | A t = b}) (φ : β → γ) :
    Measurable (fun t => φ (A t)) := by
  intro S _
  have : (fun t => φ (A t)) ⁻¹' S = ⋃ b ∈ {b | b ∈ Set.range A ∧ φ b ∈ S}, {t | A t = b} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro ht; exact ⟨A t, ⟨⟨t, rfl⟩, ht⟩, rfl⟩
    · rintro ⟨b, ⟨-, hb⟩, rfl⟩; exact hb
  rw [this]
  exact MeasurableSet.biUnion (hfin.subset (fun b hb => hb.1)).countable (fun b _ => hfib b)

theorem finmeas_integrable {Ω β : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (A : Ω → β)
    (hfin : (Set.range A).Finite) (hfib : ∀ b, MeasurableSet {t | A t = b}) (φ : β → ℝ) :
    Integrable (fun t => φ (A t)) μ := by
  have hm := finmeas_comp A hfin hfib φ
  obtain ⟨C, hC⟩ := (hfin.image (fun b => ‖φ b‖)).bddAbove
  refine Integrable.mono' (integrable_const C) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => hC ⟨A t, ⟨t, rfl⟩, rfl⟩))


/-- Test direction in the augmented space. -/
noncomputable def theta {d : ℕ} (a : Vec d) (c : ℝ) : Vec (d + 1) :=
  WithLp.toLp 2 (fun i : Fin (d + 1) =>
    if h : i.val < d then a ⟨i.val, h⟩ / Real.sqrt 2 else -c / Real.sqrt 2)

theorem augment_eq_theta {d : ℕ} (y : Vec d) : augment y = theta y (-1) := by
  unfold augment theta
  congr 1
  funext i
  split_ifs <;> simp

theorem inner_theta_augment {d : ℕ} (a y : Vec d) (c : ℝ) :
    inner ℝ (theta a c) (augment y) = (inner ℝ a y - c) / 2 := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  simp only [theta, augment, PiLp.inner_apply, Fin.sum_univ_castSucc, Fin.val_castSucc,
    Fin.is_lt, dif_pos, Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true]
  simp only [RCLike.inner_apply, conj_trivial, Fin.eta]
  have hterm : ∀ u v : ℝ, u / Real.sqrt 2 * (v / Real.sqrt 2) = u * v / 2 := by
    intro u v; rw [div_mul_div_comm, hs]
  simp_rw [hterm]
  rw [← Finset.sum_div]
  ring

theorem norm_sq_theta {d : ℕ} (a : Vec d) (c : ℝ) :
    ‖theta a c‖ ^ 2 = (‖a‖ ^ 2 + c ^ 2) / 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [theta, Fin.val_castSucc, Fin.is_lt, dif_pos, Fin.val_last, lt_irrefl, dif_neg,
    not_false_eq_true, Fin.eta, div_pow, hs, neg_sq]
  rw [← Finset.sum_div]
  ring


theorem inner_theta_signed {d : ℕ} (a : Vec d) (c : ℝ) (l : List (Vec d × Bool)) :
    inner ℝ (theta a c) (signedVector (l.map (fun e => (augment e.1, e.2)))) =
      (l.map (fun e => sign e.2 * ((inner ℝ a e.1 - c) / 2))).sum := by
  induction l with
  | nil => simp [signedVector]
  | cons e l ih =>
    simp only [signedVector, List.map_cons, List.sum_cons] at ih ⊢
    rw [inner_add_right, real_inner_smul_right, inner_theta_augment, ih]

theorem inner_centered {d : ℕ} (a μ : Vec d) (l : List (Vec d × Bool)) :
    inner ℝ a ((l.map (fun e => sign e.2 • (e.1 - μ))).sum) / 2 =
      (l.map (fun e => sign e.2 * ((inner ℝ a e.1 - inner ℝ a μ) / 2))).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [inner_add_right, real_inner_smul_right, inner_sub_right, ← ih]
    ring

theorem count_eq {d : ℕ} (lam : ℝ) (l : List (Vec d × Bool)) :
    lam * signedCount l =
      (l.map (fun e => sign e.2 * ((inner ℝ (0 : Vec d) e.1 - (-2 * lam)) / 2))).sum := by
  induction l with
  | nil => simp [signedCount]
  | cons e l ih =>
    simp only [signedCount, List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_add, ih, inner_zero_left]
    ring

theorem centeredSum_repair {E : Type*} [AddCommGroup E] [Module ℝ E] (m : ℕ)
    (props : List (E × Bool)) :
    centeredSum (repair m props) =
      (props.map (fun e => sign e.2 •
        (e.1 - (1 / (props.length : ℝ)) • (props.map Prod.fst).sum))).sum := by
  have key : ∀ h : List (Visit E), h.map (fun e => (e.vector, e.proposed)) = props →
      centeredSum h = (props.map (fun e => sign e.2 •
        (e.1 - (1 / (props.length : ℝ)) • (props.map Prod.fst).sum))).sum := by
    intro h hh
    subst hh
    simp only [centeredSum, localMean, List.map_map, List.length_map]
    rfl
  exact key _ (repair_pairs m props)

end OnlineSteinitz.Reduction.ProbAux

open OnlineSteinitz.Reduction OnlineSteinitz.Reduction.ProbAux

theorem solution {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (r : Signer (Vec (d + 1)) Ω) (hr : MeasurableSigner r)
    (sigma : ℝ) (hs : HasScale μ m r sigma) (x : Fin m → Vec d) (hx : ∀ i, ‖x i‖ ≤ 1)
    (θ : Vec d) (lam : ℝ) :
    Integrable (fun t => Real.exp (inner ℝ θ
        (centeredSum (repair m (signHistory (augmentedRule r) t (List.ofFn x)))) / 2)) μ ∧
      ∫ t, Real.exp (inner ℝ θ
          (centeredSum (repair m (signHistory (augmentedRule r) t (List.ofFn x)))) / 2) ∂μ ≤
        Real.exp (sigma ^ 2 * ‖θ‖ ^ 2 / 2) ∧
      Integrable (fun t => Real.exp
        (lam * signedCount (signHistory (augmentedRule r) t (List.ofFn x)))) μ ∧
      ∫ t, Real.exp (lam * signedCount (signHistory (augmentedRule r) t (List.ofFn x))) ∂μ ≤
        Real.exp (sigma ^ 2 * lam ^ 2) := by
  set xs := List.ofFn x with hxs
  set A : Ω → ProposalHistory (Vec d) := fun t => signHistory (augmentedRule r) t xs with hA
  have hrA : MeasurableSigner (augmentedRule r) := fun h y => hr _ _
  obtain ⟨hfin, hfib⟩ := signHistory_finmeas (augmentedRule r) hrA xs
  have hfst : ∀ t, (A t).map Prod.fst = xs := fun t => signHistory_map_fst _ t xs
  have hlenA : ∀ t, (A t).length = m := by
    intro t; rw [← List.length_map (f := Prod.fst), hfst, hxs, List.length_ofFn]
  -- augmented stream
  set x' : Fin m → Vec (d + 1) := fun i => augment (x i) with hx'
  have hx'b : ∀ i, ‖x' i‖ ≤ 1 := by
    intro i
    have h2 : ‖x' i‖ ^ 2 ≤ 1 := by
      simp only [hx', augment_eq_theta, norm_sq_theta]
      have := hx i
      have : ‖x i‖ ^ 2 ≤ 1 := by
        have h0 := norm_nonneg (x i); nlinarith
      nlinarith
    have h0 := norm_nonneg (x' i)
    nlinarith
  have hB : ∀ t, signHistory r t (List.ofFn x') = (A t).map (fun e => (augment e.1, e.2)) := by
    intro t
    have : List.ofFn x' = xs.map augment := by rw [hxs, List.map_ofFn]; rfl
    rw [this, signHistory_augmented]
  -- the mean
  set μb : Vec d := (1 / (m : ℝ)) • xs.sum with hμb
  have hμb_norm : ‖μb‖ ≤ 1 := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp [hμb, hxs]
    · rw [hμb, norm_smul, hxs, List.sum_ofFn]
      have h1 : ‖∑ i, x i‖ ≤ m := by
        calc ‖∑ i, x i‖ ≤ ∑ i, ‖x i‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hx i)
          _ = m := by simp
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc 1 / (m : ℝ) * ‖∑ i, x i‖ ≤ 1 / m * m := by gcongr
        _ = 1 := by field_simp
  set c := inner ℝ θ μb with hc
  have hc2 : c ^ 2 ≤ ‖θ‖ ^ 2 := by
    have h1 : |c| ≤ ‖θ‖ * ‖μb‖ := abs_real_inner_le_norm θ μb
    have h2 : ‖θ‖ * ‖μb‖ ≤ ‖θ‖ := by
      have := norm_nonneg θ; nlinarith
    have h3 : |c| ≤ ‖θ‖ := h1.trans h2
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  -- pointwise identities
  have hdir : ∀ t, inner ℝ θ (centeredSum (repair m (A t))) / 2 =
      inner ℝ (theta θ c) (signedVector (signHistory r t (List.ofFn x'))) := by
    intro t
    rw [hB, inner_theta_signed, centeredSum_repair, hlenA, hfst, ← hμb, inner_centered]
  have hcnt : ∀ t, lam * signedCount (A t) =
      inner ℝ (theta (0 : Vec d) (-2 * lam)) (signedVector (signHistory r t (List.ofFn x'))) := by
    intro t
    rw [hB, inner_theta_signed, count_eq]
  have hint1 := finmeas_integrable μ A hfin hfib
    (fun h => Real.exp (inner ℝ θ (centeredSum (repair m h)) / 2))
  have hint2 := finmeas_integrable μ A hfin hfib
    (fun h => Real.exp (lam * signedCount h))
  have hsig : 0 ≤ sigma ^ 2 := sq_nonneg sigma
  refine ⟨hint1, ?_, hint2, ?_⟩
  · calc ∫ t, Real.exp (inner ℝ θ (centeredSum (repair m (A t))) / 2) ∂μ
        = ∫ t, Real.exp (inner ℝ (theta θ c)
            (signedVector (signHistory r t (List.ofFn x')))) ∂μ := by
          congr 1; funext t; rw [hdir]
      _ ≤ Real.exp (sigma ^ 2 / 2 * ‖theta θ c‖ ^ 2) := hs.2 x' hx'b (theta θ c)
      _ ≤ Real.exp (sigma ^ 2 * ‖θ‖ ^ 2 / 2) := by
          apply Real.exp_le_exp.mpr
          rw [norm_sq_theta]
          have : (‖θ‖ ^ 2 + c ^ 2) / 2 ≤ ‖θ‖ ^ 2 := by linarith
          calc sigma ^ 2 / 2 * ((‖θ‖ ^ 2 + c ^ 2) / 2) ≤ sigma ^ 2 / 2 * ‖θ‖ ^ 2 := by gcongr
            _ = _ := by ring
  · calc ∫ t, Real.exp (lam * signedCount (A t)) ∂μ
        = ∫ t, Real.exp (inner ℝ (theta (0 : Vec d) (-2 * lam))
            (signedVector (signHistory r t (List.ofFn x')))) ∂μ := by
          congr 1; funext t; rw [hcnt]
      _ ≤ Real.exp (sigma ^ 2 / 2 * ‖theta (0 : Vec d) (-2 * lam)‖ ^ 2) :=
          hs.2 x' hx'b _
      _ = Real.exp (sigma ^ 2 * lam ^ 2) := by
          rw [norm_sq_theta]; congr 1; simp; ring
