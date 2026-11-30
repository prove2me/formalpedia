-- Prove2me | solution 1 for PvsNP.exists_tuple_with_injective_observations
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T10:46:51.725724+00:00
-- url     : https://prove2.me/submissions/b88d6fbd-c8c0-4f5d-a064-87b8d98726bd

import Mathlib

set_option autoImplicit false

namespace DonorSubspaceSubmission

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype V]

/-- A nonzero coefficient in a linear combination determines one tuple
entry once the other entries and the combined value are given. -/
theorem linear_sum_range_fiber_bound {I : Type} [Fintype I] [DecidableEq I]
    (coefficient : I → K) (pivot : I) (nonzero : coefficient pivot ≠ 0)
    (allowed : Finset V) :
    Nat.card {u : I → V // (∑ i, coefficient i • u i) ∈ allowed} ≤
      (Fintype.card V) ^ (Fintype.card I - 1) * allowed.card := by
  classical
  let pack (u : {u : I → V // (∑ i, coefficient i • u i) ∈ allowed}) :
      ({i : I // i ≠ pivot} → V) × ↥allowed :=
    (fun i => u.val i.val, ⟨∑ i, coefficient i • u.val i, u.property⟩)
  have inj : Function.Injective pack := by
    intro a b equal
    have others (i : I) (different : i ≠ pivot) : a.val i = b.val i :=
      congrFun (congrArg Prod.fst equal) ⟨i, different⟩
    have total : (∑ i, coefficient i • a.val i) = ∑ i, coefficient i • b.val i :=
      congrArg (fun pair => pair.2.val) equal
    have offPivot :
        (∑ i ∈ Finset.univ.erase pivot, coefficient i • a.val i) =
          ∑ i ∈ Finset.univ.erase pivot, coefficient i • b.val i := by
      apply Finset.sum_congr rfl
      intro i mem
      rw [others i (Finset.mem_erase.mp mem).1]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ pivot),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ pivot), offPivot] at total
    have pivotValues : coefficient pivot • a.val pivot = coefficient pivot • b.val pivot :=
      add_left_cancel total
    have pivotEqual : a.val pivot = b.val pivot := by
      simpa only [smul_smul, inv_mul_cancel₀ nonzero, one_smul] using
        congrArg (fun v : V => (coefficient pivot)⁻¹ • v) pivotValues
    apply Subtype.ext
    funext i
    by_cases eq : i = pivot
    · subst i
      exact pivotEqual
    · exact others i eq
  have count := Fintype.card_le_of_injective pack inj
  have othersCard : Fintype.card {i : I // i ≠ pivot} = Fintype.card I - 1 := by
    rw [Fintype.card_subtype_compl (fun i => i = pivot)]
    simp
  rw [Fintype.card_prod, Fintype.card_fun, othersCard, Fintype.card_coe] at count
  exact (Nat.card_eq_fintype_card.trans_le count)

/-- One short vector tuple avoids every forbidden subspace test, as
long as the combined nonzero-combination count is small enough. -/
theorem exists_tuple_avoiding_forbidden {Group : Type} [Fintype Group] [Fintype K]
    (r cap : ℕ) (positive : 0 < r) (forbidden : Group → Finset V)
    (small : ∀ g, (forbidden g).card ≤ cap)
    (fit : Fintype.card Group * (Fintype.card K)^r * cap < Fintype.card V) :
    ∃ u : Fin r → V, ∀ g (c : Fin r → K), c ≠ 0 →
      (∑ i, c i • u i) ∉ forbidden g := by
  classical
  let bad := fun q : Group × (Fin r → K) =>
    (Finset.univ : Finset (Fin r → V)).filter
      (fun u => q.2 ≠ 0 ∧ (∑ i, q.2 i • u i) ∈ forbidden q.1)
  have each (q : Group × (Fin r → K)) :
      (bad q).card ≤ (Fintype.card V)^(r-1) * cap := by
    by_cases zero : q.2 = 0
    · simp [bad, zero]
    · have existsPivot : ∃ i, q.2 i ≠ 0 := by
        by_contra! allZero
        exact zero (funext allZero)
      obtain ⟨pivot, nonzero⟩ := existsPivot
      have hb := linear_sum_range_fiber_bound q.2 pivot nonzero (forbidden q.1)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_fin] at hb
      have reduced : (bad q).card ≤
          (Fintype.card V)^(r-1) * (forbidden q.1).card := by
        simpa [bad, zero] using hb
      exact reduced.trans (Nat.mul_le_mul_left _ (small q.1))
  let allBad := (Finset.univ : Finset (Group × (Fin r → K))).biUnion bad
  have omitted : allBad.card < (Finset.univ : Finset (Fin r → V)).card := by
    have positiveV : 0 < Fintype.card V := Fintype.card_pos
    have power : (Fintype.card V)^r =
        (Fintype.card V)^(r - 1) * Fintype.card V := by
      conv_lhs => rw [show r = (r-1)+1 by omega]
      rw [pow_succ]
    calc
      _ ≤ ∑ q, (bad q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q : Group × (Fin r → K), (Fintype.card V)^(r-1) * cap :=
        Finset.sum_le_sum (fun q _ => each q)
      _ = (Fintype.card V)^(r-1) * (Fintype.card Group * (Fintype.card K)^r * cap) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
        exact Nat.mul_left_comm _ _ _
      _ < (Fintype.card V)^(r-1) * Fintype.card V :=
        Nat.mul_lt_mul_of_pos_left fit (pow_pos positiveV _)
      _ = (Finset.univ : Finset (Fin r → V)).card := by
        rw [← power]
        simp
  have existsGood : ∃ u : Fin r → V, u ∉ allBad := by
    by_contra! all
    exact (not_le.mpr omitted) (Finset.card_le_card (fun u _ => all u))
  obtain ⟨u, good⟩ := existsGood
  refine ⟨u, fun g c notZero inside => good ?_⟩
  exact Finset.mem_biUnion.mpr ⟨(g,c), Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, notZero, inside⟩⟩

/-- A simultaneous donor tuple whose coefficient maps stay injective
under every listed linear observation. -/
theorem exists_tuple_with_injective_observations {Group W : Type} [Fintype Group]
    [Fintype K] [AddCommGroup W] [Module K W]
    (r cap : ℕ) (positive : 0 < r) (observation : Group → V →ₗ[K] W)
    (small : ∀ g, Nat.card {v : V // observation g v = 0} ≤ cap)
    (fit : Fintype.card Group * (Fintype.card K)^r * cap < Fintype.card V) :
    ∃ u : Fin r → V, ∀ g,
      Function.Injective (fun c : Fin r → K => observation g (∑ i, c i • u i)) := by
  classical
  let forbidden (g : Group) : Finset V := Finset.univ.filter (fun v => observation g v = 0)
  have cardBound (g : Group) : (forbidden g).card ≤ cap := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, forbidden] using small g
  obtain ⟨u, avoid⟩ := exists_tuple_avoiding_forbidden r cap positive forbidden cardBound fit
  refine ⟨u, ?_⟩
  intro g a b equal
  by_contra different
  apply avoid g (a - b) (sub_ne_zero.mpr different)
  have combination :
      (∑ i, (a - b) i • u i) = (∑ i, a i • u i) - ∑ i, b i • u i := by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have vanishes : observation g (∑ i, (a - b) i • u i) = 0 := by
    rw [combination, map_sub]
    exact sub_eq_zero.mpr equal
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, vanishes⟩

end DonorSubspaceSubmission

theorem solution {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    {Group W : Type} [Fintype Group]
    [Fintype K] [AddCommGroup W] [Module K W]
    (r cap : ℕ) (positive : 0 < r) (observation : Group → V →ₗ[K] W)
    (small : ∀ g, Nat.card {v : V // observation g v = 0} ≤ cap)
    (fit : Fintype.card Group * (Fintype.card K)^r * cap < Fintype.card V) :
    ∃ u : Fin r → V, ∀ g,
      Function.Injective (fun c : Fin r → K => observation g (∑ i, c i • u i)) := by
  exact DonorSubspaceSubmission.exists_tuple_with_injective_observations r cap positive observation small fit

#print axioms solution
