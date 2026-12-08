-- Prove2me | solution 1 for HybridXorLift.one_query_eq_parallel_one_slot
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T01:00:59.301246+00:00
-- url     : https://prove2.me/submissions/e88047a4-3b44-4443-999e-15910c4b0273

import Mathlib
import Definitions.hex_a9.hex_9f.Def_HybridXorLift_HybridAlg_outProb
import Definitions.hex_01.hex_38.Def_HybridXorLift_HybridAlg_cost
import Definitions.hex_10.hex_1a.Def_HybridXorLift_HybridAlg_RoundsAtMost
import Definitions.hex_f0.hex_1f.Def_HybridXorLift_ParallelHybridAlg_outProb
import Definitions.hex_bb.hex_9f.Def_HybridXorLift_ParallelHybridAlg_cost
import Definitions.hex_ab.hex_fe.Def_HybridXorLift_ParallelHybridAlg_SlotsAtMost

noncomputable section

namespace HybridXorLift
namespace OQ

open QAlgorithms

/-! ### Reindexing vectors and unitaries along an equivalence -/

def rv {X Y : Type} (E : Y ≃ X) (φ : EuclideanSpace ℂ X) : EuclideanSpace ℂ Y :=
  WithLp.toLp 2 (fun y => φ (E y))

lemma rv_apply {X Y : Type} (E : Y ≃ X) (φ : EuclideanSpace ℂ X) (y : Y) : rv E φ y = φ (E y) :=
  rfl

lemma rv_norm {X Y : Type} [Fintype X] [Fintype Y] (E : Y ≃ X) (φ : EuclideanSpace ℂ X) :
    ‖rv E φ‖ = ‖φ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp E (fun x => ‖φ x‖ ^ 2)

lemma ru_mem {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (E : Y ≃ X)
    (U : Matrix.unitaryGroup X ℂ) :
    (U : Matrix X X ℂ).submatrix E E ∈ Matrix.unitaryGroup Y ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hU := Matrix.mem_unitaryGroup_iff.1 U.2
  rw [Matrix.star_eq_conjTranspose] at hU ⊢
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hU, Matrix.submatrix_one_equiv]

def ru {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (E : Y ≃ X)
    (U : Matrix.unitaryGroup X ℂ) : Matrix.unitaryGroup Y ℂ :=
  ⟨(U : Matrix X X ℂ).submatrix E E, ru_mem E U⟩

lemma act_ru {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (E : Y ≃ X)
    (M : Matrix X X ℂ) (φ : EuclideanSpace ℂ X) :
    act (M.submatrix E E) (rv E φ) = rv E (act M φ) := by
  unfold act rv
  congr 1
  rw [Matrix.submatrix_mulVec_equiv]
  funext y
  simp only [Function.comp_apply]
  congr 1
  funext x
  simp

lemma prob_eq {X : Type} [Fintype X] [DecidableEq X] (ψ : EuclideanSpace ℂ X) (z : X) :
    prob ψ z = ‖ψ z‖ ^ 2 := by
  unfold prob ket
  rw [EuclideanSpace.inner_single_left]
  simp

lemma transport {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (E : Y ≃ X)
    (ψY : EuclideanSpace ℂ Y) (ψX : EuclideanSpace ℂ X) (h : ∀ y, ψY y = ψX (E y)) (g : X → ℝ) :
    ∑ y, prob ψY y * g (E y) = ∑ z, prob ψX z * g z := by
  simp only [prob_eq, h]
  exact Equiv.sum_comp E (fun z => ‖ψX z‖ ^ 2 * g z)

lemma sup_equiv {X Y : Type} [Fintype X] [Fintype Y] (E : Y ≃ X) (f : X → ℕ) :
    (Finset.univ.sup fun y => f (E y)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun y _ => Finset.le_sup (f := f) (Finset.mem_univ _)
  · refine Finset.sup_le fun z _ => ?_
    rw [← E.apply_symm_apply z]
    exact Finset.le_sup (f := fun y => f (E y)) (Finset.mem_univ _)

/-! ### Oracles -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma kron_diag_mulVec {P W : Type} [Fintype P] [Fintype W] [DecidableEq P] [DecidableEq W]
    (d : P → ℂ) (φ : P × W → ℂ) :
    Matrix.mulVec (Matrix.kronecker (Matrix.diagonal d) (1 : Matrix W W ℂ)) φ = fun q => d q.1 * φ q := by
  funext q
  obtain ⟨p, v⟩ := q
  simp [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
    Matrix.one_apply, Fintype.sum_prod_type]

def E1 (w : ℕ) : (Fin 1 → ι × Bool) × Fin w ≃ (ι × Bool) × Fin w :=
  Equiv.prodCongr (Equiv.funUnique (Fin 1) (ι × Bool)) (Equiv.refl _)

lemma oracle1 (w : ℕ) (x : ι → Bool) (φ : EuclideanSpace ℂ ((ι × Bool) × Fin w)) :
    act (parallelOracle 1 w x) (rv (E1 w) φ) =
      rv (E1 w) (act (Matrix.kronecker (controlledPhaseOracle x) (1 : Matrix (Fin w) (Fin w) ℂ)) φ) := by
  unfold act rv parallelOracle controlledPhaseOracle
  congr 1
  rw [kron_diag_mulVec]
  funext y
  rw [Matrix.mulVec_diagonal]
  simp [E1, Equiv.funUnique]

lemma oracle0 (w : ℕ) (x : ι → Bool) : parallelOracle 0 w x = (1 : Matrix _ _ ℂ) := by
  unfold parallelOracle
  simp

lemma act_one {X : Type} [Fintype X] [DecidableEq X] (ψ : EuclideanSpace ℂ X) :
    act (1 : Matrix X X ℂ) ψ = ψ := by
  simp [act]

/-! ### Final states of 0- and 1-query subroutines -/

lemma fs0 {w : ℕ} (Q : QueryAlg ι Bool (Fin w) 0) (O : Matrix (ι × Bool) (ι × Bool) ℂ) :
    Q.finalState O = act (Q.U 0 : Matrix _ _ ℂ) Q.start := rfl

lemma fs1 {w : ℕ} (Q : QueryAlg ι Bool (Fin w) 1) (O : Matrix (ι × Bool) (ι × Bool) ℂ) :
    Q.finalState O = act (Q.U 1 : Matrix _ _ ℂ)
      (act (Matrix.kronecker O (1 : Matrix (Fin w) (Fin w) ℂ)) (act (Q.U 0 : Matrix _ _ ℂ) Q.start)) := by
  unfold QueryAlg.finalState QueryAlg.stateAt
  rfl

/-! ### Part 1: hybrid ⇒ parallel -/

variable {α : Type} [DecidableEq α]

theorem part1 : ∀ A : HybridAlg ι α, A.RoundsAtMost 1 →
    ∃ B : ParallelHybridAlg ι α, B.SlotsAtMost 1 ∧ B.cost = A.cost ∧ B.outProb = A.outProb := by
  intro A
  induction A with
  | halt a => intro _; exact ⟨.halt a, trivial, rfl, rfl⟩
  | round T w Q next ih =>
    intro hA
    simp only [HybridAlg.RoundsAtMost] at hA
    obtain ⟨hT, hnext⟩ := hA
    choose Bf hBf using fun z => ih z (hnext z)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hT with rfl | rfl
    · -- zero queries
      let N := Fintype.card ((ι × Bool) × Fin w)
      let E : (Fin 0 → ι × Bool) × Fin N ≃ (ι × Bool) × Fin w :=
        (Equiv.uniqueProd (Fin N) (Fin 0 → ι × Bool)).trans (Fintype.equivFin _).symm
      let ψ := act (Q.U 0 : Matrix _ _ ℂ) Q.start
      have hψ : ‖ψ‖ = 1 := by
        rw [act_norm_of_mem_unitaryGroup (Q.U 0).2, Q.start_unit]
      let S : ParallelSub ι 0 N := ⟨rv E ψ, by rw [rv_norm, hψ], 1⟩
      refine ⟨.round 0 N S (fun y => Bf (E y)), ⟨le_of_lt zero_lt_one, fun y => (hBf (E y)).1⟩, ?_, ?_⟩
      · simp only [ParallelHybridAlg.cost, HybridAlg.cost]
        rw [show (fun y => (Bf (E y)).cost) = fun y => (next (E y)).cost from
          funext fun y => (hBf (E y)).2.1, sup_equiv E (fun z => (next z).cost)]
      · funext x a
        simp only [ParallelHybridAlg.outProb, HybridAlg.outProb]
        rw [show (fun y => prob (S.finalState x) y * (Bf (E y)).outProb x a) =
          fun y => prob (S.finalState x) y * (next (E y)).outProb x a from
          funext fun y => by rw [(hBf (E y)).2.2]]
        refine transport E _ _ (fun y => ?_) (fun z => (next z).outProb x a)
        rw [fs0]
        show (act ((S.V : Matrix _ _ ℂ))
          (act (parallelOracle 0 N x) (rv E ψ))) y = _
        rw [oracle0, act_one]
        have hV : ((S.V : Matrix ((Fin 0 → ι × Bool) × Fin N) ((Fin 0 → ι × Bool) × Fin N) ℂ)) = 1 := by
          simp [S]
        rw [hV, act_one]
        rfl
    · -- one query
      let E := E1 (ι := ι) w
      let ψ := act (Q.U 0 : Matrix _ _ ℂ) Q.start
      have hψ : ‖ψ‖ = 1 := by
        rw [act_norm_of_mem_unitaryGroup (Q.U 0).2, Q.start_unit]
      let S : ParallelSub ι 1 w := ⟨rv E ψ, by rw [rv_norm, hψ], ru E (Q.U 1)⟩
      refine ⟨.round 1 w S (fun y => Bf (E y)), ⟨le_rfl, fun y => (hBf (E y)).1⟩, ?_, ?_⟩
      · simp only [ParallelHybridAlg.cost, HybridAlg.cost]
        rw [show (fun y => (Bf (E y)).cost) = fun y => (next (E y)).cost from
          funext fun y => (hBf (E y)).2.1, sup_equiv E (fun z => (next z).cost)]
      · funext x a
        simp only [ParallelHybridAlg.outProb, HybridAlg.outProb]
        rw [show (fun y => prob (S.finalState x) y * (Bf (E y)).outProb x a) =
          fun y => prob (S.finalState x) y * (next (E y)).outProb x a from
          funext fun y => by rw [(hBf (E y)).2.2]]
        refine transport E _ _ (fun y => ?_) (fun z => (next z).outProb x a)
        rw [fs1]
        show (act ((Q.U 1 : Matrix _ _ ℂ).submatrix E E)
          (act (parallelOracle 1 w x) (rv E ψ))) y = _
        rw [oracle1, act_ru]
        rfl

lemma embed_sum {P W : Type} [Fintype P] [Fintype W] [DecidableEq P] (p0 : P) (g : W → ℝ)
    (f : P × W → ℝ) (hf : ∀ q, f q = if q.1 = p0 then g q.2 else 0) :
    ∑ q, f q = ∑ v, g v := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p0]
  · exact Finset.sum_congr rfl fun v _ => by rw [hf]; simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun v _ => by rw [hf]; simp [hb]
  · simp

lemma sum_fin0 {X W : Type} [Fintype X] [Fintype W] (F : (Fin 0 → X) × W → ℝ) :
    ∑ y, F y = ∑ v, F (Fin.elim0, v) := by
  rw [← Equiv.sum_comp (Equiv.uniqueProd W (Fin 0 → X)).symm]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1

/-! ### Part 2: parallel ⇒ hybrid -/

theorem part2 [Nonempty ι] : ∀ B : ParallelHybridAlg ι α, B.SlotsAtMost 1 →
    ∃ A : HybridAlg ι α, A.RoundsAtMost 1 ∧ A.cost = B.cost ∧ A.outProb = B.outProb := by
  intro B
  induction B with
  | halt a => intro _; exact ⟨.halt a, trivial, rfl, rfl⟩
  | round k w S next ih =>
    intro hB
    simp only [ParallelHybridAlg.SlotsAtMost] at hB
    obtain ⟨hk, hnext⟩ := hB
    choose Af hAf using fun y => ih y (hnext y)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · -- no slot: embed the workspace state at a fixed query label
      obtain ⟨i0⟩ := ‹Nonempty ι›
      let p0 : ι × Bool := (i0, false)
      let f0 : Fin 0 → ι × Bool := Fin.elim0
      let φ := act (S.V : Matrix _ _ ℂ) S.start
      have hφ : ‖φ‖ = 1 := by rw [act_norm_of_mem_unitaryGroup S.V.2, S.start_unit]
      let st : EuclideanSpace ℂ ((ι × Bool) × Fin w) :=
        WithLp.toLp 2 (fun q => if q.1 = p0 then φ (f0, q.2) else 0)
      have hst_apply : ∀ q, ‖st q‖ ^ 2 = if q.1 = p0 then ‖φ (f0, q.2)‖ ^ 2 else 0 := by
        intro q
        show ‖(if q.1 = p0 then φ (f0, q.2) else 0)‖ ^ 2 = _
        split_ifs <;> simp
      have hst : ‖st‖ = 1 := by
        rw [EuclideanSpace.norm_eq, ← hφ, EuclideanSpace.norm_eq]
        congr 1
        rw [embed_sum p0 (fun v => ‖φ (f0, v)‖ ^ 2) _ hst_apply,
          sum_fin0 (fun y => ‖φ y‖ ^ 2)]
      let Q : QueryAlg ι Bool (Fin w) 0 := ⟨st, hst, fun _ => 1⟩
      refine ⟨.round 0 w Q (fun z => Af (f0, z.2)), ⟨le_of_lt zero_lt_one, fun z => (hAf _).1⟩, ?_, ?_⟩
      · simp only [ParallelHybridAlg.cost, HybridAlg.cost]
        rw [show (fun z : (ι × Bool) × Fin w => (Af (f0, z.2)).cost) =
          fun z => (next (f0, z.2)).cost from funext fun z => (hAf _).2.1]
        congr 1
        apply le_antisymm
        · exact Finset.sup_le fun z _ => Finset.le_sup (f := fun y => (next y).cost) (Finset.mem_univ _)
        · refine Finset.sup_le fun y _ => ?_
          have : y = (f0, y.2) := Prod.ext (funext fun i => i.elim0) rfl
          rw [this]
          exact Finset.le_sup (f := fun z : (ι × Bool) × Fin w => (next (f0, z.2)).cost)
            (Finset.mem_univ (p0, y.2))
      · funext x a
        simp only [ParallelHybridAlg.outProb, HybridAlg.outProb]
        rw [show (fun z : (ι × Bool) × Fin w => prob (Q.finalState (controlledPhaseOracle x)) z *
            (Af (f0, z.2)).outProb x a) =
          fun z => prob (Q.finalState (controlledPhaseOracle x)) z * (next (f0, z.2)).outProb x a from
          funext fun z => by rw [(hAf _).2.2]]
        have hQ : Q.finalState (controlledPhaseOracle x) = st := by
          rw [fs0]; exact act_one _
        have hS : S.finalState x = φ := by
          show act (S.V : Matrix _ _ ℂ) (act (parallelOracle 0 w x) S.start) = φ
          rw [oracle0, act_one]
        rw [hQ, hS, sum_fin0 (fun y => prob φ y * (next y).outProb x a)]
        refine embed_sum p0 (fun v => prob φ (f0, v) * (next (f0, v)).outProb x a) _ (fun q => ?_)
        rw [prob_eq, prob_eq, hst_apply]
        split_ifs <;> simp
    · -- one slot
      let E := E1 (ι := ι) w
      let ψ := rv E.symm S.start
      have hψ : ‖ψ‖ = 1 := by rw [rv_norm, S.start_unit]
      let Q : QueryAlg ι Bool (Fin w) 1 := ⟨ψ, hψ, fun i => if i = 0 then 1 else ru E.symm S.V⟩
      refine ⟨.round 1 w Q (fun z => Af (E.symm z)), ⟨le_rfl, fun z => (hAf _).1⟩, ?_, ?_⟩
      · simp only [ParallelHybridAlg.cost, HybridAlg.cost]
        rw [show (fun z => (Af (E.symm z)).cost) = fun z => (next (E.symm z)).cost from
          funext fun z => (hAf _).2.1, sup_equiv E.symm (fun y => (next y).cost)]
      · funext x a
        simp only [ParallelHybridAlg.outProb, HybridAlg.outProb]
        rw [show (fun z => prob (Q.finalState (controlledPhaseOracle x)) z * (Af (E.symm z)).outProb x a) =
          fun z => prob (Q.finalState (controlledPhaseOracle x)) z * (next (E.symm z)).outProb x a from
          funext fun z => by rw [(hAf _).2.2]]
        refine transport E.symm _ _ (fun z => ?_) (fun y => (next y).outProb x a)
        -- S.finalState x = rv E (Q.finalState O)
        have key : S.finalState x = rv E (Q.finalState (controlledPhaseOracle x)) := by
          rw [fs1]
          have h0 : ((Q.U 0 : Matrix.unitaryGroup _ ℂ) : Matrix ((ι × Bool) × Fin w) ((ι × Bool) × Fin w) ℂ) = 1 := by simp [Q]
          have h1 : ((Q.U 1 : Matrix.unitaryGroup _ ℂ) : Matrix ((ι × Bool) × Fin w) ((ι × Bool) × Fin w) ℂ) = (S.V : Matrix ((Fin 1 → ι × Bool) × Fin w) ((Fin 1 → ι × Bool) × Fin w) ℂ).submatrix E.symm E.symm := by
            simp [Q, ru]
          rw [h0, act_one, h1, ← act_ru, ← oracle1]
          have e1 : rv E ψ = S.start := by
            unfold rv; ext y; simp [ψ, rv]
          have e2 : ((S.V : Matrix ((Fin 1 → ι × Bool) × Fin w) ((Fin 1 → ι × Bool) × Fin w) ℂ).submatrix E.symm E.symm).submatrix E E =
              (S.V : Matrix ((Fin 1 → ι × Bool) × Fin w) ((Fin 1 → ι × Bool) × Fin w) ℂ) := by
            ext i j; simp
          rw [e1, e2]
          rfl
        rw [key, rv_apply, Equiv.apply_symm_apply]

end OQ

theorem one_query_eq_parallel_one_slot' {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type}
    [DecidableEq α] :
    (∀ A : HybridAlg ι α, A.RoundsAtMost 1 →
      ∃ B : ParallelHybridAlg ι α, B.SlotsAtMost 1 ∧ B.cost = A.cost ∧ B.outProb = A.outProb) ∧
    ([Nonempty ι] → ∀ B : ParallelHybridAlg ι α, B.SlotsAtMost 1 →
      ∃ A : HybridAlg ι α, A.RoundsAtMost 1 ∧ A.cost = B.cost ∧ A.outProb = B.outProb) :=
  ⟨OQ.part1, fun B => OQ.part2 B⟩

end HybridXorLift
end

open HybridXorLift in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type}
    [DecidableEq α] :
    (∀ A : HybridAlg ι α, A.RoundsAtMost 1 →
      ∃ B : ParallelHybridAlg ι α, B.SlotsAtMost 1 ∧ B.cost = A.cost ∧ B.outProb = A.outProb) ∧
    ([Nonempty ι] → ∀ B : ParallelHybridAlg ι α, B.SlotsAtMost 1 →
      ∃ A : HybridAlg ι α, A.RoundsAtMost 1 ∧ A.cost = B.cost ∧ A.outProb = B.outProb) :=
  one_query_eq_parallel_one_slot'
