-- Prove2me | solution 1 for FTOneShotEnt.lemma_2_6_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:19:34.878875+00:00
-- url     : https://prove2.me/submissions/51fd9cc6-7944-45ae-b109-bd0cc33b0228

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves

open MeasureTheory

open FTOneShotEnt

namespace A8L261

open scoped Kronecker Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma liftRef_eq_kron (r : ℕ) (A : Op V) :
    Comb.liftRef r A = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) ⊗ₖ A := by
  ext p q
  simp only [Comb.liftRef, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- `A ↦ I_R ⊗ A` as a monoid homomorphism. -/
noncomputable def liftRefHom (r : ℕ) :
    Op V →* Matrix (Fin (r + 1) × (V → Fin 2)) (Fin (r + 1) × (V → Fin 2)) ℂ where
  toFun := Comb.liftRef r
  map_one' := by
    rw [liftRef_eq_kron, Matrix.one_kronecker_one]
  map_mul' A B := by
    rw [liftRef_eq_kron, liftRef_eq_kron, liftRef_eq_kron, ← Matrix.mul_kronecker_mul, one_mul]

lemma pauliOp_fault_one (D : ℕ) (t : Fin D) : pauliOp (Fault.one D V t) = 1 := by
  ext i j
  simp only [pauliOp, Fault.one, tensorOp, Pauli.mat, Pauli.I, Matrix.of_apply, Matrix.one_apply]
  simp only [show ((0 : Fin 2) = 1) = False from by decide, if_false, mul_one, Matrix.one_apply]
  rw [Fintype.prod_boole]
  congr 1
  simp only [funext_iff]

lemma traceOut_conj (r : ℕ) (M ρ : Op V) :
    (Matrix.of fun i j => ∑ a, (Comb.liftRef r M *
        (Matrix.of fun p q => if p.1 = 0 ∧ q.1 = 0 then ρ p.2 q.2 else 0 :
          Matrix (Fin (r + 1) × (V → Fin 2)) (Fin (r + 1) × (V → Fin 2)) ℂ) *
        (Comb.liftRef r M)ᴴ) (a, i) (a, j)) = conj M ρ := by
  have hσ : (Matrix.of fun p q => if p.1 = 0 ∧ q.1 = 0 then ρ p.2 q.2 else 0 :
      Matrix (Fin (r + 1) × (V → Fin 2)) (Fin (r + 1) × (V → Fin 2)) ℂ) =
      (Matrix.single (0 : Fin (r + 1)) (0 : Fin (r + 1)) (1 : ℂ)) ⊗ₖ ρ := by
    ext p q
    simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
    by_cases h1 : p.1 = 0 <;> by_cases h2 : q.1 = 0 <;> simp [h1, h2, eq_comm]
  rw [hσ, liftRef_eq_kron, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  ext i j
  simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, conj]
  rw [Finset.sum_eq_single (0 : Fin (r + 1))]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A comb with empty support executes the ideal circuit. -/
lemma noisyChannel_of_supp_empty (C : Circuit V) (E : Comb C) (hE : E.supp = ∅) :
    E.noisyChannel = C.channel := by
  have hnf : ∀ t, ¬ E.IsFaultyLayer t := by
    intro t ⟨ℓ, hℓ, _⟩
    rw [hE] at hℓ
    exact absurd hℓ (Finset.notMem_empty ℓ)
  have hLK : ∀ t x y κ, E.layerKraus t x y κ =
      if κ = 0 then Comb.liftRef E.r (FTOneShotEnt.layerKraus (C.layerAt t) x y) else 0 := by
    intro t x y κ
    unfold Comb.layerKraus
    rw [if_neg (hnf t)]
  funext ρ
  unfold Comb.noisyChannel Circuit.channel Circuit.noisyChannel Circuit.noisyBranch
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hc : ∀ t v, y t v ≠ 0 → C.IsPrepAt t v
  · rw [if_pos hc]
    rw [Finset.sum_congr rfl (fun κ _ => if_pos hc)]
    rw [Finset.sum_eq_single (0 : Fin C.depth → Fin (E.k + 1))]
    · -- the term `κ = 0`
      simp only []
      have hK : ((List.finRange C.depth).map fun t : Fin C.depth =>
            E.layerKraus t (C.extLabels x) (y t) ((0 : Fin C.depth → Fin (E.k + 1)) t)).reverse.prod =
          Comb.liftRef E.r (((List.finRange C.depth).map fun t : Fin C.depth =>
            FTOneShotEnt.layerKraus (C.layerAt t) (C.extLabels x) (y t)).reverse.prod) := by
        have h1 : (fun t : Fin C.depth => E.layerKraus t (C.extLabels x) (y t)
              ((0 : Fin C.depth → Fin (E.k + 1)) t)) =
            fun t : Fin C.depth =>
              liftRefHom E.r (FTOneShotEnt.layerKraus (C.layerAt t) (C.extLabels x) (y t)) := by
          funext t
          rw [hLK, Pi.zero_apply, if_pos rfl]
          rfl
        rw [h1]
        change _ = liftRefHom E.r _
        rw [MonoidHom.map_list_prod, List.map_reverse, List.map_map]
        rfl
      have hN : C.noisyKraus (Fault.one C.depth V) (C.extLabels x) y =
          ((List.finRange C.depth).map fun t : Fin C.depth =>
            FTOneShotEnt.layerKraus (C.layerAt t) (C.extLabels x) (y t)).reverse.prod := by
        unfold Circuit.noisyKraus
        congr 3
        funext t
        rw [pauliOp_fault_one, one_mul]
      rw [hK, hN, traceOut_conj]
    · -- the terms `κ ≠ 0` vanish
      intro κ _ hκ
      obtain ⟨t, ht⟩ : ∃ t, κ t ≠ 0 := by
        by_contra h
        push_neg at h
        exact hκ (funext h)
      have hK : ((List.finRange C.depth).map fun t : Fin C.depth =>
          E.layerKraus t (C.extLabels x) (y t) (κ t)).reverse.prod = 0 := by
        apply List.prod_eq_zero
        rw [List.mem_reverse, List.mem_map]
        exact ⟨t, List.mem_finRange t, by rw [hLK, if_neg ht]⟩
      simp only []
      rw [hK]
      ext i j
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hc]
    exact Finset.sum_eq_zero (fun κ _ => if_neg hc)

end A8L261

open A8L261 in
/-- Lemma 2.6.1 (arXiv:2604.05870v1, p. 19), for general local stochastic noise `E` (random combs)
of strength `p` on a circuit `C`: (i) `Pr[E ▷◁ C ≠ C] ≤ |Loc(C)| p`; (ii) for every set `L` of
locations, `Pr[E ▷◁ C ≠ E↾L ▷◁ C] ≤ |Loc(C) \ L| p`; (iii) if two local stochastic noises `E, Ẽ`
of strength `p` have equal localizations `E↾L = Ẽ↾L`, then `Pr[E ▷◁ C ≠ Ẽ ▷◁ C] ≤ 2 |Loc(C) \ L| p`.
Noisy executions are compared as CPTP maps on all qubits. -/
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (C : Circuit V) (hC : C.WellFormed)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ E : Ω → Comb C, IsLocalStochasticComb μ E p →
        μ {ω | (E ω).noisyChannel ≠ C.channel} ≤ ENNReal.ofReal (Fintype.card (Loc C) * p)) ∧
    (∀ (E : Ω → Comb C) (L : Finset (Loc C)), IsLocalStochasticComb μ E p →
        μ {ω | (E ω).noisyChannel ≠ ((E ω).restrict L).noisyChannel} ≤
          ENNReal.ofReal ((Finset.univ \ L).card * p)) ∧
    (∀ (E E' : Ω → Comb C) (L : Finset (Loc C)), IsLocalStochasticComb μ E p →
        IsLocalStochasticComb μ E' p → (∀ ω, (E ω).restrict L = (E' ω).restrict L) →
        μ {ω | (E ω).noisyChannel ≠ (E' ω).noisyChannel} ≤
          ENNReal.ofReal (2 * (Finset.univ \ L).card * p)) := by
  classical
  -- (ii), the basic union bound
  have h2 : ∀ (E : Ω → Comb C) (L : Finset (Loc C)), IsLocalStochasticComb μ E p →
      μ {ω | (E ω).noisyChannel ≠ ((E ω).restrict L).noisyChannel} ≤
        ENNReal.ofReal ((Finset.univ \ L).card * p) := by
    intro E L hE
    have hsub : {ω | (E ω).noisyChannel ≠ ((E ω).restrict L).noisyChannel} ⊆
        ⋃ x ∈ (Finset.univ \ L), {ω | ({x} : Finset (Loc C)) ⊆ (E ω).supp} := by
      intro ω hω
      have hns : ¬ (E ω).supp ⊆ L := by
        intro hs
        apply hω
        simp only [Comb.restrict, if_pos hs]
      obtain ⟨x, hxs, hxL⟩ := Finset.not_subset.mp hns
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.singleton_subset_iff]
      exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxL⟩, hxs⟩
    calc μ {ω | (E ω).noisyChannel ≠ ((E ω).restrict L).noisyChannel}
        ≤ μ (⋃ x ∈ (Finset.univ \ L), {ω | ({x} : Finset (Loc C)) ⊆ (E ω).supp}) :=
          measure_mono hsub
      _ ≤ ∑ x ∈ (Finset.univ \ L), μ {ω | ({x} : Finset (Loc C)) ⊆ (E ω).supp} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _x ∈ (Finset.univ \ L), ENNReal.ofReal p := by
          apply Finset.sum_le_sum
          intro x _
          have := hE.2 {x}
          rwa [Finset.card_singleton, pow_one] at this
      _ = ENNReal.ofReal ((Finset.univ \ L).card * p) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
  refine ⟨?_, h2, ?_⟩
  · -- (i): the localization to `∅` executes the ideal circuit
    intro E hE
    have hres : ∀ ω, ((E ω).restrict ∅).noisyChannel = C.channel := by
      intro ω
      apply noisyChannel_of_supp_empty
      unfold Comb.restrict
      split_ifs with h
      · exact Finset.subset_empty.mp h
      · rfl
    have := h2 E ∅ hE
    simp only [hres, Finset.sdiff_empty, Finset.card_univ] at this
    exact this
  · -- (iii)
    intro E E' L hE hE' hEE'
    have hsub : {ω | (E ω).noisyChannel ≠ (E' ω).noisyChannel} ⊆
        {ω | (E ω).noisyChannel ≠ ((E ω).restrict L).noisyChannel} ∪
          {ω | (E' ω).noisyChannel ≠ ((E' ω).restrict L).noisyChannel} := by
      intro ω hω
      by_contra h
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
      apply hω
      rw [h.1, h.2, hEE' ω]
    calc μ {ω | (E ω).noisyChannel ≠ (E' ω).noisyChannel}
        ≤ μ ({ω | (E ω).noisyChannel ≠ ((E ω).restrict L).noisyChannel} ∪
          {ω | (E' ω).noisyChannel ≠ ((E' ω).restrict L).noisyChannel}) := measure_mono hsub
      _ ≤ μ {ω | (E ω).noisyChannel ≠ ((E ω).restrict L).noisyChannel} +
          μ {ω | (E' ω).noisyChannel ≠ ((E' ω).restrict L).noisyChannel} := measure_union_le _ _
      _ ≤ ENNReal.ofReal ((Finset.univ \ L).card * p) +
          ENNReal.ofReal ((Finset.univ \ L).card * p) := add_le_add (h2 E L hE) (h2 E' L hE')
      _ = ENNReal.ofReal (2 * (Finset.univ \ L).card * p) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
