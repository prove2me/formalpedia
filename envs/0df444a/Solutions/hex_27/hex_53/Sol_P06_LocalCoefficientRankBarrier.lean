-- Prove2me | solution 1 for P06_LocalCoefficientRankBarrier
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T23:04:55.344761+00:00
-- url     : https://prove2.me/submissions/d001bb91-aafb-4c3e-89ab-c1320f601287

import Definitions.hex_7e.hex_e0.Def_P06_LocalChainRankBarrierModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean

/-!
# Local-coefficient obstruction for implication chains

The coefficient functions below are completely arbitrary Boolean functions of
an indicated clipped local window.  No polynomiality or circuit restriction is
imposed.  The theorem only concerns a separator whose weighted sum of native
edge violations is nonzero on every endpoint-respecting Boolean assignment.
-/

namespace LocalChainRankBarrier



private theorem mul_lt_ceilDiv {N d k : ℕ} (hd : 0 < d)
    (hk : k < (N + d - 1) / d) : d * k < N := by
  by_contra h
  have hN : N ≤ d * k := Nat.le_of_not_gt h
  have hq : d * ((N + d - 1) / d) ≤ N + d - 1 := by
    have hq' := Nat.div_mul_le_self (N + d - 1) d
    nlinarith [hq']
  have hk' : k + 1 ≤ (N + d - 1) / d := by omega
  have hmul := Nat.mul_le_mul_left d hk'
  have hstep : d * (k + 1) = d * k + d := by ring
  omega

private theorem edge_window_bound (m t k : ℕ) (hk : k < windowCount m t) :
    edgeIndex t k + t + 1 ≤ m := by
  have hd : 0 < 2 * t + 2 := by omega
  have hprod : (2 * t + 2) * k < m - 2 * t := by
    simpa [windowCount] using
      (mul_lt_ceilDiv (N := m - 2 * t) (d := 2 * t + 2) (k := k) hd
        (by simpa [windowCount] using hk))
  dsimp [edgeIndex]
  omega

def selectedEdge (m t : ℕ) (k : Fin (windowCount m t)) : Fin m :=
  ⟨edgeIndex t k.val, by
    have h := edge_window_bound m t k.val k.isLt
    dsimp [edgeIndex] at h ⊢
    omega⟩

def selectedEdges {m : ℕ} {t : ℕ} (T : Finset (Fin (windowCount m t))) : Finset (Fin m) :=
  T.image (selectedEdge m t)

private theorem selectedEdge_margins {m t : ℕ}
    (T : Finset (Fin (windowCount m t))) :
    WindowMargins t (selectedEdges T) := by
  intro i hi
  rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
  constructor
  · simp [selectedEdge, edgeIndex]
  · have h := edge_window_bound m t k.val k.isLt
    simpa [selectedEdge, edgeIndex] using h

private theorem selectedEdge_separation {m t : ℕ}
    {k l : Fin (windowCount m t)} (hkl : k.val < l.val) :
    (selectedEdge m t k).val + (2 * t + 2) ≤ (selectedEdge m t l).val := by
  have hmul := Nat.mul_le_mul_left (2 * t + 2) (Nat.succ_le_of_lt hkl)
  have hstep : (2 * t + 2) * (k.val + 1) = (2 * t + 2) * k.val + (2 * t + 2) := by ring
  change edgeIndex t k.val + (2 * t + 2) ≤ edgeIndex t l.val
  dsimp [edgeIndex] at *
  nlinarith

private theorem selectedWindows_disjoint {m t : ℕ}
    {k l : Fin (windowCount m t)} (hkl : k.val < l.val)
    (z : Fin (m + 1)) :
    ¬ (inRadiusWindow t (selectedEdge m t k) z ∧
        inRadiusWindow t (selectedEdge m t l) z) := by
  rintro ⟨⟨hleft, hright⟩, ⟨hleft', hright'⟩⟩
  have hsep := selectedEdge_separation hkl
  change edgeIndex t k.val + (2 * t + 2) ≤ edgeIndex t l.val at hsep
  change edgeIndex t k.val ≤ z.val + t at hleft
  change z.val ≤ edgeIndex t k.val + t + 1 at hright
  change edgeIndex t l.val ≤ z.val + t at hleft'
  omega

private theorem selectedEdges_separated {m t : ℕ}
    (T : Finset (Fin (windowCount m t))) :
    WindowSeparated t (selectedEdges T) := by
  intro i hi j hj hij
  rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
  rcases Finset.mem_image.mp hj with ⟨l, hl, rfl⟩
  have hkl : k.val < l.val := by
    by_contra hnot
    have hle : l.val ≤ k.val := by omega
    have hmul := Nat.mul_le_mul_left (2 * t + 2) hle
    have hval : (selectedEdge m t l).val ≤ (selectedEdge m t k).val := by
      change edgeIndex t l.val ≤ edgeIndex t k.val
      dsimp [edgeIndex]
      nlinarith
    omega
  exact selectedEdge_separation hkl

private theorem descendingAssignment_true_iff {m t : ℕ}
    (S : Finset (Fin m)) (k : Fin (m + 1)) :
    descendingAssignment t S k = true ↔ activeAt t S k := by
  classical
  simp [descendingAssignment]

private theorem descendingAssignment_local_pattern {m t : ℕ}
    {S : Finset (Fin m)} (hsep : WindowSeparated t S)
    {i : Fin m} (hi : i ∈ S) {k : Fin (m + 1)}
    (hleft : i.val ≤ k.val + t) (hright : k.val ≤ i.val + t + 1) :
    descendingAssignment t S k = decide (k.val ≤ i.val) := by
  by_cases hki : k.val ≤ i.val
  · have hactive : activeAt t S k := Or.inr ⟨i, hi, by omega, hki⟩
    simp [descendingAssignment, hactive, hki]
  · have hik : i.val < k.val := by omega
    have hprefix : ¬ ∀ j ∈ S, k.val ≤ j.val := by
      intro hp
      have h := hp i hi
      omega
    have hblock : ¬ ∃ j ∈ S, j.val ≤ k.val + t ∧ k.val ≤ j.val := by
      rintro ⟨j, hj, hjleft, hjright⟩
      have hij : i.val < j.val := by omega
      have hspacing := hsep i hi j hj hij
      omega
    have hnotactive : ¬ activeAt t S k := by
      intro h
      rcases h with hp | hp
      · exact hprefix hp
      · exact hblock hp
    simp [descendingAssignment, hki, hnotactive]

private theorem descendingAssignment_local_agreement {m t : ℕ}
    {S : Finset (Fin m)} (hsep : WindowSeparated t S)
    {i : Fin m} (hi : i ∈ S) {k : Fin (m + 1)}
    (hleft : i.val ≤ k.val + t) (hright : k.val ≤ i.val + t + 1) :
    descendingAssignment t S k = descendingAssignment t {i} k := by
  have hsepSingle : WindowSeparated t ({i} : Finset (Fin m)) := by
    intro a ha b hb hab
    simp only [Finset.mem_singleton] at ha hb
    subst a
    subst b
    omega
  rw [descendingAssignment_local_pattern hsep hi hleft hright,
    descendingAssignment_local_pattern hsepSingle (by simp) hleft hright]

theorem descendingAssignment_endpoints {m t : ℕ}
    {S : Finset (Fin m)} (hne : S.Nonempty)
    (hmargin : WindowMargins t S) :
    descendingAssignment t S ⟨0, Nat.zero_lt_succ m⟩ = true ∧
      descendingAssignment t S ⟨m, Nat.lt_succ_self m⟩ = false := by
  constructor
  · apply (descendingAssignment_true_iff S _).2
    left
    intro j hj
    change 0 ≤ j.val
    omega
  · have hnot : ¬ activeAt t S ⟨m, Nat.lt_succ_self m⟩ := by
      rintro (hpre | ⟨j, hj, hjleft, hjright⟩)
      · rcases hne with ⟨j, hj⟩
        have h := hmargin j hj
        have h' := hpre j hj
        change m ≤ j.val at h'
        omega
      · have h := hmargin j hj
        change m ≤ j.val at hjright
        omega
    have hne' : descendingAssignment t S ⟨m, Nat.lt_succ_self m⟩ ≠ true := by
      intro heq
      exact hnot ((descendingAssignment_true_iff S _).1 heq)
    cases hval : descendingAssignment t S ⟨m, Nat.lt_succ_self m⟩ <;> simp_all

private theorem descendingAssignment_violations {m t : ℕ}
    {S : Finset (Fin m)} (hsep : WindowSeparated t S) :
    ∀ i : Fin m, edgeViolation (descendingAssignment t S) i ↔ i ∈ S := by
  intro i
  have hcast : i.castSucc.val = i.val := rfl
  have hsucc : i.succ.val = i.val + 1 := rfl
  constructor
  · rintro ⟨hleft, hright⟩
    by_contra hnot
    have hactive := (descendingAssignment_true_iff S i.castSucc).1 hleft
    rcases hactive with hprefix | ⟨j, hj, hjleft, hjright⟩
    · have hnext : activeAt t S i.succ := Or.inl (by
        intro j hj
        have h := hprefix j hj
        change i.val ≤ j.val at h
        have hne : i.val ≠ j.val := by
          intro heq
          have hij : i = j := Fin.ext heq
          subst j
          exact hnot hj
        change i.val + 1 ≤ j.val
        omega)
      have heq := (descendingAssignment_true_iff S i.succ).2 hnext
      rw [hright] at heq
      cases heq
    · by_cases heq : i.val = j.val
      · have hij : i = j := Fin.ext heq
        subst j
        exact hnot hj
      · have hlt : i.val < j.val := by change i.val ≤ j.val at hjright; omega
        have hnext : activeAt t S i.succ := Or.inr ⟨j, hj, by
          change j.val ≤ i.val + 1 + t
          change j.val ≤ i.val + t at hjleft
          omega, by
          change i.val + 1 ≤ j.val
          omega⟩
        have heq := (descendingAssignment_true_iff S i.succ).2 hnext
        rw [hright] at heq
        cases heq
  · intro hi
    have hleftCond : activeAt t S i.castSucc := Or.inr ⟨i, hi, by
      change i.val ≤ i.val + t
      omega, by change i.val ≤ i.val; exact le_rfl⟩
    have hleft' := (descendingAssignment_true_iff S i.castSucc).2 hleftCond
    have hnotnext : ¬ activeAt t S i.succ := by
      rintro (hprefix | ⟨j, hj, hjleft, hjright⟩)
      · have h := hprefix i hi
        change i.val + 1 ≤ i.val at h
        omega
      · change j.val ≤ i.val + 1 + t at hjleft
        change i.val + 1 ≤ j.val at hjright
        have hij : i.val < j.val := by omega
        have hspacing := hsep i hi j hj hij
        omega
    have hright' : descendingAssignment t S i.succ = false := by
      have hneq : descendingAssignment t S i.succ ≠ true := by
        intro h
        exact hnotnext ((descendingAssignment_true_iff S i.succ).1 h)
      cases hval : descendingAssignment t S i.succ <;> simp_all
    exact ⟨hleft', hright'⟩

private theorem selectedEdge_injective {m t : ℕ} :
    Function.Injective (selectedEdge m t : Fin (windowCount m t) → Fin m) := by
  intro k l hkl
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsep := selectedEdge_separation hlt
    have hval := congrArg Fin.val hkl
    have hd : 0 < 2 * t + 2 := by omega
    omega
  · have hsep := selectedEdge_separation hgt
    have hval := congrArg Fin.val hkl
    have hd : 0 < 2 * t + 2 := by omega
    omega

private theorem weighted_sum_on_selected {V : Type*} [AddCommGroup V]
    {m t : ℕ} (a : Fin m → Assignment m → V)
    (hloc : ∀ i x y, (∀ k : Fin (m + 1), inRadiusWindow t i k →
        x k = y k) → a i x = a i y)
    (T : Finset (Fin (windowCount m t))) :
    weightedViolationSum a (descendingAssignment t (selectedEdges T)) =
      ∑ k ∈ T, a (selectedEdge m t k)
        (descendingAssignment t ({selectedEdge m t k} : Finset (Fin m))) := by
  classical
  let S := selectedEdges T
  let x := descendingAssignment t S
  have hmargin := selectedEdge_margins T
  have hsep := selectedEdges_separated T
  have hdesc := descendingAssignment_violations hsep
  have hfilter : Finset.univ.filter (fun i : Fin m => edgeViolation x i) = S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hdesc i
  have hsumfilter : weightedViolationSum a x = ∑ i ∈ Finset.univ.filter
      (fun i : Fin m => edgeViolation x i), a i x := by
    classical
    unfold weightedViolationSum
    rw [← Finset.sum_filter]
  rw [hsumfilter, hfilter]
  change (∑ i ∈ T.image (selectedEdge m t), a i x) =
    ∑ k ∈ T, a (selectedEdge m t k)
      (descendingAssignment t ({selectedEdge m t k} : Finset (Fin m)))
  rw [Finset.sum_image (fun k hk l hl hkl => selectedEdge_injective hkl)]
  apply Finset.sum_congr rfl
  intro k hk
  have hlocal : a (selectedEdge m t k) x =
      a (selectedEdge m t k)
        (descendingAssignment t ({selectedEdge m t k} : Finset (Fin m))) := by
    apply hloc
    intro z hz
    exact descendingAssignment_local_agreement hsep
      (Finset.mem_image.mpr ⟨k, hk, rfl⟩) hz.1 hz.2
  exact hlocal

private theorem subset_sums_nonzero_imply_linearIndependent
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {ι : Type*} [Fintype ι]
    (v : ι → V)
    (hnz : ∀ S : Finset ι, S.Nonempty → (∑ i ∈ S, v i) ≠ 0) :
    LinearIndependent F2 v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let S : Finset ι := Finset.univ.filter (fun j => c j ≠ 0)
  have coeff {j : ι} (hj : j ∈ S) : c j = 1 := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hv := (c j).val_lt
    have hval : (c j).val = 0 ∨ (c j).val = 1 := by omega
    rcases hval with hzero | hone
    · have : c j = 0 := by
        apply ZMod.val_injective
        simpa using hzero
      exact (hj this).elim
    · apply ZMod.val_injective
      simpa only [ZMod.val_one] using hone
  have hsum : (∑ j : ι, c j • v j) = ∑ j ∈ S, v j := by
    calc
      (∑ j : ι, c j • v j) = ∑ j : ι, if j ∈ S then v j else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hmem : j ∈ S
        · simp [hmem, coeff hmem]
        · have hz : c j = 0 := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            by_contra hnz
            exact hmem hnz
          simp [hmem, hz]
      _ = ∑ j ∈ S, v j := by
        rw [← Finset.sum_filter]
        simp [S]
  have hempty : S = ∅ := by
    by_contra hne
    have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hn := hnz S hS
    have heq : (∑ j ∈ S, v j) = 0 := by rw [← hsum, hc]
    exact hn heq
  by_contra hci
  have hi : i ∈ S := by
    simp [S, hci]
  simp [hempty] at hi

/--
For `m` directed implication edges, coefficients depending only on the clipped
radius-`t` Boolean window around their edge cannot form a nowhere-zero weighted
separator in extension dimension smaller than
`ceil((m - 2t)/(2t+2))` (with saturated natural subtraction, this is zero when
`m ≤ 2t`).  The proof constructs that many pairwise disjoint full windows,
assigns each selected nonempty subset its fixed descending witness, and obtains
an F₂-linearly independent family of coefficient values.  This is a local
representation obstruction only; it is not a general IPS lower bound.
-/
theorem localCoefficientRankBarrier
    {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {m t : ℕ} (a : Fin m → Assignment m → V)
    (hloc : ∀ i x y, (∀ k : Fin (m + 1), inRadiusWindow t i k →
        x k = y k) → a i x = a i y)
    (hsep : ∀ x : Assignment m,
      x ⟨0, Nat.zero_lt_succ m⟩ = true →
      x ⟨m, Nat.lt_succ_self m⟩ = false →
      weightedViolationSum a x ≠ 0) :
    windowCount m t ≤ Module.finrank F2 V := by
  classical
  let β : Fin (windowCount m t) → V := fun k =>
    a (selectedEdge m t k)
      (descendingAssignment t ({selectedEdge m t k} : Finset (Fin m)))
  have hsub : ∀ T : Finset (Fin (windowCount m t)), T.Nonempty →
      (∑ k ∈ T, β k) ≠ 0 := by
    intro T hT
    have hneImage : (selectedEdges T).Nonempty := by
      rcases hT with ⟨k, hk⟩
      exact ⟨selectedEdge m t k, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩
    have hmargin := selectedEdge_margins (m := m) (t := t) T
    have hend := descendingAssignment_endpoints hneImage hmargin
    have hsum := weighted_sum_on_selected a hloc T
    rw [← hsum]
    exact hsep _ hend.1 hend.2
  have hli : LinearIndependent F2 β :=
    subset_sums_nonzero_imply_linearIndependent β hsub
  let W : Submodule F2 V := Submodule.span F2 (Set.range β)
  have hspan : Module.finrank F2 W = Fintype.card (Fin (windowCount m t)) := by
    simpa [W] using (finrank_span_eq_card hli)
  have hle : Module.finrank F2 W ≤ Module.finrank F2 V := by
    simpa using
      (Submodule.finrank_mono (show W ≤ (⊤ : Submodule F2 V) from le_top))
  calc
    windowCount m t = Module.finrank F2 W := by
      rw [hspan]
      simp
    _ ≤ Module.finrank F2 V := hle

end LocalChainRankBarrier
theorem solution : LocalChainRankBarrier.Statement := by
  intro V instAdd instModule instFinite m t a hlocal hsep
  exact LocalChainRankBarrier.localCoefficientRankBarrier a hlocal hsep
