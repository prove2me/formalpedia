-- Prove2me | solution 1 for QMatVecLB.CO2.path_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:52:00.784852+00:00
-- url     : https://prove2.me/submissions/1b75ea72-588b-4fe8-9f72-0dcd50258d79

import Mathlib
import Definitions.hex_7e.hex_08.Def_QMatVecLB_CO2_Core
open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt QMatVecLB.CO2
open scoped BigOperators Matrix
set_option autoImplicit false
namespace QMatVecLB.CO2.PATHE
variable {Q W : Type} [Fintype Q] [Fintype W]
def proj [DecidableEq Q] (q : Q) (v : Ket (Q × W)) : Ket (Q × W) :=
  WithLp.toLp 2 (fun z => if z.1 = q then v z else 0)
theorem applyPhase_sum {κ : Type} [Fintype κ] (φ : Q → ℂ) (c : κ → ℂ) (w : κ → Ket (Q × W)) :
    applyPhase φ (∑ i, c i • w i) = ∑ i, c i • applyPhase φ (w i) := by
  ext z
  simp [applyPhase, Finset.mul_sum, mul_left_comm]
theorem applyPhase_eq [DecidableEq Q] (φ : Q → ℂ) (v : Ket (Q × W)) :
    applyPhase φ v = ∑ q, φ q • proj q v := by
  ext z
  simp [applyPhase, proj]
theorem foldl_sum {t : ℕ} (C : QueryCircuit Q W t) (φ : Q → ℂ) (l : List (Fin t))
    {κ : Type} [Fintype κ] (c : κ → ℂ) (w : κ → Ket (Q × W)) :
    l.foldl (fun v j => C.gates ⟨j.val + 1, by omega⟩ (applyPhase φ v)) (∑ i, c i • w i) =
      ∑ i, c i • l.foldl (fun v j => C.gates ⟨j.val + 1, by omega⟩ (applyPhase φ v)) (w i) := by
  induction l generalizing w with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [applyPhase_sum, map_sum]
    simp only [map_smul]
    exact ih _
theorem foldl_expand [DecidableEq Q] {t : ℕ} (C : QueryCircuit Q W t) (l : List (Fin t))
    (v0 : Ket (Q × W)) :
    ∃ vs : (Fin l.length → Q) → Ket (Q × W), ∀ φ : Q → ℂ,
      l.foldl (fun v j => C.gates ⟨j.val + 1, by omega⟩ (applyPhase φ v)) v0 =
        ∑ s, (∏ i, φ (s i)) • vs s := by
  induction l generalizing v0 with
  | nil =>
    refine ⟨fun _ => v0, fun φ => ?_⟩
    simp
  | cons a l ih =>
    choose vs hvs using fun q : Q => ih (C.gates ⟨a.val + 1, by omega⟩ (proj q v0))
    refine ⟨fun s => vs (s 0) (Fin.tail s), fun φ => ?_⟩
    simp only [List.foldl_cons]
    rw [applyPhase_eq, map_sum]
    simp only [map_smul]
    rw [foldl_sum]
    simp only [hvs, Finset.smul_sum, smul_smul]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (l.length + 1) => Q)) _ _ ?_
    rintro ⟨q, s⟩
    simp [Fin.consEquiv, Fin.prod_univ_succ, Fin.tail_cons]
theorem evolve_expand [DecidableEq Q] {t : ℕ} (C : QueryCircuit Q W t) (ψ : Ket (Q × W)) :
    ∃ vs : (Fin t → Q) → Ket (Q × W), ∀ φ : Q → ℂ,
      C.evolve φ ψ = ∑ s, (∏ i, φ (s i)) • vs s := by
  have h := foldl_expand C (List.finRange t) (C.gates ⟨0, by omega⟩ ψ)
  rw [List.length_finRange] at h
  exact h
theorem phaseExp_add (x y : ℝ) : phaseExp (x + y) = phaseExp x * phaseExp y := by
  unfold phaseExp; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem conj_phaseExp (x : ℝ) : starRingEnd ℂ (phaseExp x) = phaseExp (-x) := by
  unfold phaseExp; rw [← Complex.exp_conj]; congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
theorem prod_phaseExp {κ : Type} [Fintype κ] (u : κ → ℝ) :
    ∏ i, phaseExp (u i) = phaseExp (∑ i, u i) := by
  unfold phaseExp; rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum, Finset.sum_mul]
section
variable {n k : ℕ}
noncomputable def xv (q : FunQuery n k) : RVec n := gridVec q.1
open Classical in
noncomputable def yv (q : FunQuery n k) : ℝ := if gridVec q.1 ∈ unitBall n then gridValue q.2 else 0
theorem funPhase_eq (f : RVec n → ℝ) (q : FunQuery n k) :
    funPhase (unitBall n) f q = phaseExp (yv q * f (xv q)) := by
  unfold funPhase yv xv
  split_ifs <;> simp [phaseExp]
end
theorem outProb_expand {n k : ℕ} [NeZero n] {W : Type} [Fintype W] {t : ℕ} {Y : Type}
    (alg : QueryAlg (FunQuery n k) W Y t) (vs : (Fin t → FunQuery n k) → Ket (FunQuery n k × W))
    (hvs : ∀ φ : FunQuery n k → ℂ, alg.circuit.evolve φ alg.initial = ∑ s, (∏ i, φ (s i)) • vs s)
    (A : RMat n) (zz : FunQuery n k × W) :
    ((outProb alg A zz : ℝ) : ℂ) =
      ∑ p : (Fin t → FunQuery n k) × (Fin t → FunQuery n k),
        (vs p.1 zz * starRingEnd ℂ (vs p.2 zz)) *
          phaseExp (∑ a, yv (p.1 a) * hardF (hardAlpha n) (hardBeta n) A (xv (p.1 a)) +
                    ∑ a, -yv (p.2 a) * hardF (hardAlpha n) (hardBeta n) A (xv (p.2 a))) := by
  unfold outProb
  rw [hvs]
  set X := (∑ s, (∏ i, funPhase (unitBall n) (hardF (hardAlpha n) (hardBeta n) A) (s i)) • vs s) zz
    with hX
  have hX' : X = ∑ s, (∏ i, funPhase (unitBall n) (hardF (hardAlpha n) (hardBeta n) A) (s i)) *
      vs s zz := by
    rw [hX]; simp
  have hc : ((‖X‖ ^ 2 : ℝ) : ℂ) = X * starRingEnd ℂ X := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hc, hX', map_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [funPhase_eq, prod_phaseExp, map_mul, conj_phaseExp]
  rw [show ∑ a, -yv (p.2 a) * hardF (hardAlpha n) (hardBeta n) A (xv (p.2 a)) =
      -∑ a, yv (p.2 a) * hardF (hardAlpha n) (hardBeta n) A (xv (p.2 a)) by
    rw [← Finset.sum_neg_distrib]; simp [neg_mul], phaseExp_add]
  ring
end QMatVecLB.CO2.PATHE
open QMatVecLB.CO2.PATHE in
theorem solution {n k : ℕ} [NeZero n] {W : Type} [Fintype W] {t : ℕ} {Y : Type}
    (alg : QueryAlg (FunQuery n k) W Y t) (r : ℕ) (g : (Fin r → FunQuery n k × W) → ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (pts : ι → Fin (2 * t * r) → RVec n)
      (ys : ι → Fin (2 * t * r) → ℝ),
      ∀ A : RMat n,
        (((∑ z : Fin r → FunQuery n k × W, (∏ l, outProb alg A (z l)) * g z : ℝ)) : ℂ) =
          ∑ i, c i * phaseExp (∑ j, ys i j * hardF (hardAlpha n) (hardBeta n) A (pts i j)) := by
  classical
  obtain ⟨vs, hvs⟩ := evolve_expand alg.circuit alg.initial
  let P := (Fin t → FunQuery n k) × (Fin t → FunQuery n k)
  let D : FunQuery n k × W → P → ℂ := fun zz p => vs p.1 zz * starRingEnd ℂ (vs p.2 zz)
  let e : Fin r × (Fin t ⊕ Fin t) ≃ Fin (2 * t * r) :=
    (Equiv.prodComm _ _).trans ((Equiv.prodCongr (finSumFinEquiv.trans
      (finCongr (two_mul t).symm)) (Equiv.refl _)).trans finProdFinEquiv)
  let ptf : (Fin r → P) → Fin r × (Fin t ⊕ Fin t) → RVec n := fun ps x =>
    Sum.elim (fun a => xv ((ps x.1).1 a)) (fun a => xv ((ps x.1).2 a)) x.2
  let yf : (Fin r → P) → Fin r × (Fin t ⊕ Fin t) → ℝ := fun ps x =>
    Sum.elim (fun a => yv ((ps x.1).1 a)) (fun a => -yv ((ps x.1).2 a)) x.2
  refine ⟨(Fin r → FunQuery n k × W) × (Fin r → P), inferInstance,
    fun i => (g i.1 : ℂ) * ∏ l, D (i.1 l) (i.2 l),
    fun i j => ptf i.2 (e.symm j), fun i j => yf i.2 (e.symm j), fun A => ?_⟩
  push_cast
  simp only [outProb_expand alg vs hvs A]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.prod_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ps _ => ?_
  rw [Equiv.sum_comp e.symm (fun x => yf ps x * hardF (hardAlpha n) (hardBeta n) A (ptf ps x)),
    Fintype.sum_prod_type, ← prod_phaseExp, Finset.prod_mul_distrib]
  simp only [yf, ptf, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring
