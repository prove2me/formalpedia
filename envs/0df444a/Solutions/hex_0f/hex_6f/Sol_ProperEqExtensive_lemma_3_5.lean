-- Prove2me | solution 1 for ProperEqExtensive.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T04:30:14.808481+00:00
-- url     : https://prove2.me/submissions/fe7a428e-ce9a-4bd4-bf6a-dd70aa0de156

import Theorems.hex_a3.hex_a2.Thm_ProperEqExtensive_lemma_3_4

open ProperEqExtensive

-- Partition construction and incentive argument: arXiv:2602.10096v1, pp. 10–11 (PDF).
noncomputable section
-- NFGame indexes profiles using classical equality on the player type.
local instance (priority := high) : DecidableEq (Fin 2) := Classical.typeDecidableEq _

private lemma profiles_two {S : Fin 2 → Type} [∀ i, Fintype (S i)]
    (p : ∀ i, S i → ℝ) (u : S 0 → S 1 → ℝ) :
    (∑ s : ∀ i, S i, (∏ i, p i (s i)) * u (s 0) (s 1)) =
      ∑ a, ∑ b, p 0 a * p 1 b * u a b := by
  rw [← Fintype.sum_prod_type' (fun a b => p 0 a * p 1 b * u a b)]
  apply Fintype.sum_equiv (piFinTwoEquiv S)
  intro s
  rw [Fin.prod_univ_two]
  rfl

private lemma first_dev {S : Fin 2 → Type} [∀ i, Fintype (S i)]
    (p : ∀ i, S i → ℝ) (u : S 0 → S 1 → ℝ) (a : S 0) :
    (∑ s : ∀ i, S i, (∏ i, Function.update p 0 (pureMixed a) i (s i)) * u (s 0) (s 1)) =
      ∑ b, p 1 b * u a b := by
  classical
  rw [profiles_two, Finset.sum_eq_single a]
  · simp [pureMixed]
  · intro c _ h
    simp [pureMixed, h]
  · simp

private lemma second_dev {S : Fin 2 → Type} [∀ i, Fintype (S i)]
    (p : ∀ i, S i → ℝ) (u : S 0 → S 1 → ℝ) (b : S 1) :
    (∑ s : ∀ i, S i, (∏ i, Function.update p 1 (pureMixed b) i (s i)) * u (s 0) (s 1)) =
      ∑ a, p 0 a * u a b := by
  classical
  rw [profiles_two, Finset.sum_comm, Finset.sum_eq_single b]
  · simp [pureMixed]
  · intro c _ h
    simp [pureMixed, h]
  · simp

end

private lemma partition_corner {d : ℕ} (w : Fin d → ℤ) (hsol : HasPartition w) :
    ∃ v ∈ Set.extremePoints ℝ (partX w), v 0 = 0 ∧ wz w v = 0 := by
  obtain ⟨z, hz, hw⟩ := hsol
  let v : Fin (d + 1) → ℝ := Fin.cons 0 (fun i => (z i : ℝ))
  have hv : wz w v = 0 := by
    simp only [wz, v, Fin.cons_succ]
    exact_mod_cast hw
  refine ⟨v, mem_extremePoints_iff_left.mpr ⟨?_, ?_⟩, rfl, hv⟩
  · refine ⟨le_rfl, zero_le_one, fun i => ?_, ?_⟩
    · rcases hz i with hi | hi <;> simp [v, hi]
    · rw [hv]; simp [v]
  intro x hx y hy hxy
  obtain ⟨a, b, ha, hb, hab, he⟩ := hxy
  have coord (i : Fin (d + 1)) : a * x i + b * y i = v i := congrFun he i
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · have e := coord 0
    change a * x 0 + b * y 0 = 0 at e
    change x 0 = 0
    nlinarith [hx.1, mul_nonneg hb.le hy.1]
  · have bx := abs_le.mp (hx.2.2.1 i)
    have by' := abs_le.mp (hy.2.2.1 i)
    have e := coord i.succ
    rcases hz i with hi | hi <;> simp [v, hi] at e ⊢
    · nlinarith [hx.1, hy.1, mul_nonneg hb.le (show 0 ≤ 1 - y i.succ by linarith [hy.1])]
    · nlinarith [hx.1, hy.1, mul_nonneg hb.le (show 0 ≤ 1 + y i.succ by linarith [hy.1])]

private lemma apex_cases {d : ℕ} (w : Fin d → ℤ) :
    ∃ a ∈ Set.extremePoints ℝ (partX w), a 0 = 1 ∧ wz w a = 0 ∧
      ∀ v ∈ Set.extremePoints ℝ (partX w), v ≠ a → v 0 = 0 := by
  let a : Fin (d + 1) → ℝ := Fin.cons 1 (fun _ => 0)
  have wa : wz w a = 0 := by simp [wz, a]
  have ma : a ∈ partX w := by simp [partX, a, wz]
  have unique (x : Fin (d + 1) → ℝ) (hx : x ∈ partX w) (h : x 0 = 1) : x = a := by
    funext j
    refine Fin.cases h (fun i => ?_) j
    simpa [a, h] using hx.2.2.1 i
  refine ⟨a, mem_extremePoints_iff_left.mpr ⟨ma, ?_⟩, rfl, wa, ?_⟩
  · rintro x hx y hy ⟨r, s, hr, hs, hrs, e⟩
    have e0 : r * x 0 + s * y 0 = 1 := congrFun e 0
    apply unique x hx
    nlinarith [hx.2.1, mul_le_mul_of_nonneg_left hy.2.1 hs.le]
  intro v hv hne
  have mv : v ∈ partX w := hv.1
  have h : 0 < 1 - v 0 := sub_pos.mpr (lt_of_le_of_ne mv.2.1 (hne ∘ unique v mv))
  by_contra h0
  let x : Fin (d + 1) → ℝ := Fin.cons 0 (fun i => v i.succ / (1 - v 0))
  have mx : x ∈ partX w := by
    refine ⟨le_rfl, zero_le_one, fun i => ?_, ?_⟩
    · simp only [x, Fin.cons_succ, Fin.cons_zero, sub_zero, abs_div, abs_of_pos h]
      exact (div_le_one h).mpr (mv.2.2.1 i)
    · simp only [wz, x, Fin.cons_succ, Fin.cons_zero, sub_zero, ← mul_div_assoc,
        ← Finset.sum_div]
      exact (div_le_one h).mpr mv.2.2.2
  apply hne
  symm
  apply (mem_extremePoints_iff_left.mp hv).2 a ma x mx
  refine ⟨v 0, 1 - v 0, lt_of_le_of_ne mv.1 (Ne.symm h0), h, by ring, ?_⟩
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [a, x]
  · simp [a, x, mul_div_cancel₀ _ h.ne']

set_option maxHeartbeats 800000 in
theorem solution {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w))
    (ε : ℝ) (hε : 0 < ε) (π : ∀ i, ↥((partGame w V0).V i) → ℝ)
    (hπ : (partGame w V0).toNF.IsEpsProperEq ε π) (hsol : HasPartition w) :
    1 - ε ≤ partY ((partGame w V0).expect π) := by
  classical
  let S := fun i => ↥((partGame w V0).V i)
  let B : S 1 := ⟨fun _ => 0, Finset.mem_insert_self _ _⟩
  let T : S 1 := ⟨fun _ => 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have ne : B ≠ T := fun h => zero_ne_one (congrFun (congrArg Subtype.val h) ⟨0, by simp [partDims]⟩ : (0 : ℝ) = 1)
  have two (f : S 1 → ℝ) : ∑ b, f b = f B + f T := by
    have hu : Finset.univ = ({B,T} : Finset (S 1)) := by
      ext b
      simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
      have hb : (b.val : Fin 1 → ℝ) ∈ ({fun _ => 0, fun _ => 1} : Finset (Fin 1 → ℝ)) := b.property
      rcases Finset.mem_insert.mp hb with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h))
    rw [hu, Finset.sum_pair ne]
  have mass : π 1 B + π 1 T = 1 := (two (π 1)).symm.trans (hπ 1).1.2
  have pb := (hπ 1).1.1 B
  have pt := (hπ 1).1.1 T
  have lt : π 1 T < 1 := by linarith
  have ey : partY ((partGame w V0).expect π) = π 1 T := by
    unfold partY VGame.expect
    rw [Finset.sum_apply, two]
    simp [B, T]
  rw [ey]
  by_cases small : ε < 1
  case neg => linarith
  let u : S 0 → S 1 → ℝ := fun x b => partU w x.val (b.val ⟨0, by simp [partDims]⟩)
  have dev (x : S 0) : (partGame w V0).toNF.devUtil 0 x π = partU w x.val (π 1 T) := by
    refine (first_dev (S := S) π u x).trans ?_
    rw [two]
    change π 1 B * partU w x.val 0 + π 1 T * partU w x.val 1 = _
    unfold partU partDelta
    rw [show π 1 B = 1 - π 1 T by linarith]
    ring
  obtain ⟨p, hp, tp, wp⟩ := partition_corner w hsol
  obtain ⟨a, ha, ta, wa, base⟩ := apex_cases w
  let P : S 0 := ⟨p, show p ∈ (V0 : Set _) from hV.symm ▸ hp⟩
  let A : S 0 := ⟨a, show a ∈ (V0 : Set _) from hV.symm ▸ ha⟩
  have ord : partUtilde w a < partUtilde w p := by norm_num [partUtilde, ta, wa, tp, wp]
  have bound : π 0 A ≤ ε * π 0 P := by
    apply (hπ 0).2
    rw [dev, dev]
    exact lemma_3_4 w p a hp ha ord _ pt.le lt.le (fun h => (lt.ne h).elim)
  have strict : π 0 A < π 0 P := bound.trans_lt (mul_lt_of_lt_one_left ((hπ 0).1.1 P) small)
  let gain (x : S 0) := 1 - wz w x.val - 2 * x.val (0 : Fin (d + 1))
  have total : 0 < ∑ x : S 0, π 0 x * gain x := by
    apply lt_of_lt_of_le (sub_pos.mpr strict)
    calc
      π 0 P - π 0 A = ∑ x : S 0, ((if x = P then π 0 P else 0) - (if x = A then π 0 A else 0)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x _
        have diff : P ≠ A := by
          intro e
          exact strict.ne (congrArg (π 0) e.symm)
        by_cases xp : x = P
        · subst x; simp [diff, gain, P, wp, tp]
        by_cases xa : x = A
        · subst x
          simp only [if_neg diff.symm, if_true, gain]
          change 0 - π 0 A ≤ π 0 A * (1 - wz w a - 2 * a 0)
          rw [wa, ta]
          linarith
        simp only [if_neg xp, if_neg xa, sub_zero]
        apply mul_nonneg ((hπ 0).1.1 x).le
        have hx : x.val ∈ Set.extremePoints ℝ (partX w) := by rw [← hV]; exact x.property
        have tx := base x.val hx (fun e => xa (Subtype.ext e))
        unfold gain
        linarith [(show x.val ∈ partX w from hx.1).2.2.2]
  have improve : (partGame w V0).toNF.devUtil 1 B π < (partGame w V0).toNF.devUtil 1 T π := by
    rw [show (partGame w V0).toNF.devUtil 1 B π = _ from second_dev (S := S) π u B,
        show (partGame w V0).toNF.devUtil 1 T π = _ from second_dev (S := S) π u T]
    apply sub_pos.mp
    have den : 0 < 3 * (1 + wnorm1 w) := by unfold wnorm1; positivity
    refine lt_of_lt_of_eq (mul_pos (one_div_pos.mpr den) total) ?_
    symm
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    change π 0 x * partU w x.val 1 - π 0 x * partU w x.val 0 = _
    unfold partU partDelta gain
    ring
  linarith [(hπ 1).2 B T improve, mul_le_of_le_one_right hε.le lt.le]
