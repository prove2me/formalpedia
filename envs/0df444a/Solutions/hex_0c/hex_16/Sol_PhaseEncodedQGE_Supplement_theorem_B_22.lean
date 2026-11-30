-- Prove2me | solution 1 for PhaseEncodedQGE.Supplement.theorem_B_22
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T01:40:31.637287+00:00
-- url     : https://prove2.me/submissions/d431c841-0e29-43ac-bbb1-9e54919b7c0c

import Definitions.hex_33.hex_16.Def_PhaseEncodedQGE_Supplement_Purity

set_option autoImplicit false

namespace PhaseEncodedQGE
namespace TemplateProof

open Matrix

@[simp] theorem flip_same {n : ℕ} (x : Outcome n) (i : Fin n) :
    flip x i i = !x i := by simp [flip]

@[simp] theorem flip_other {n : ℕ} (x : Outcome n) (i j : Fin n) (h : j ≠ i) :
    flip x i j = x j := by simp [flip, Function.update_of_ne h]


@[simp] theorem edgePhase_normSq {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    Complex.normSq (edgePhase G γ x) = 1 := by
  classical
  unfold edgePhase
  rw [map_prod]
  apply Finset.prod_eq_one
  intro e he
  simp [Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.div_re]

@[simp] theorem preMixer_normSq {n : ℕ} (prep : Outcome n → ℂ) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    Complex.normSq (preMixer prep r G γ x) = Complex.normSq (prep x) := by
  simp [preMixer, map_mul, map_pow]


end TemplateProof
end PhaseEncodedQGE

namespace PhaseEncodedQGE
namespace EdgeFlipProof

@[simp] theorem spin_flip_same {n : ℕ} (x : Outcome n) (i : Fin n) :
    spin (flip x i) i = -spin x i := by
  cases h : x i <;> simp [spin, flip, h]

@[simp] theorem spin_flip_other {n : ℕ} (x : Outcome n) (i j : Fin n) (h : j ≠ i) :
    spin (flip x i) j = spin x j := by simp [spin, flip, h]

open Classical in
noncomputable def orientedEdges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)

theorem incident_sum {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) (f : Fin n → ℤ) :
    (∑ e ∈ orientedEdges G, if e.1 = i then f e.2 else 0) +
      (∑ e ∈ orientedEdges G, if e.2 = i then f e.1 else 0) =
      ∑ j ∈ nbrs G i, f j := by
  classical
  simp only [orientedEdges, nbrs, Finset.sum_filter, Fintype.sum_prod_type]
  have hrow : (∑ x : Fin n, ∑ y : Fin n,
      if x < y ∧ G.Adj x y then (if x = i then f y else 0) else 0) =
      ∑ y : Fin n, if i < y ∧ G.Adj i y then f y else 0 := by
    simp_rw [show ∀ x y : Fin n,
      (if x < y ∧ G.Adj x y then (if x = i then f y else 0) else 0) =
      (if x = i then (if i < y ∧ G.Adj i y then f y else 0) else 0) from
        fun x y => by by_cases h : x = i <;> simp [h]]
    simp
  have hcol : (∑ x : Fin n, ∑ y : Fin n,
      if x < y ∧ G.Adj x y then (if y = i then f x else 0) else 0) =
      ∑ x : Fin n, if x < i ∧ G.Adj x i then f x else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    simp_rw [show ∀ y : Fin n,
      (if x < y ∧ G.Adj x y then (if y = i then f x else 0) else 0) =
      (if y = i then (if x < i ∧ G.Adj x i then f x else 0) else 0) from
        fun y => by by_cases h : y = i <;> simp [h]]
    simp
  rw [hrow, hcol, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rcases lt_trichotomy i j with hlt | heq | hgt
  · simp [hlt, not_lt_of_gt hlt, G.adj_comm]
  · subst j; simp
  · simp [hgt, not_lt_of_gt hgt, G.adj_comm]

noncomputable def edgeEnergy {n : ℕ} (G : SimpleGraph (Fin n)) (x : Outcome n) : ℤ :=
  ∑ e ∈ orientedEdges G, spin x e.1 * spin x e.2

theorem edgeEnergy_flip {n : ℕ} (G : SimpleGraph (Fin n)) (x : Outcome n) (i : Fin n) :
    edgeEnergy G (flip x i) = edgeEnergy G x - 2 * spin x i * spinSum G x i := by
  classical
  have hlocal : ∀ e ∈ orientedEdges G,
      spin (flip x i) e.1 * spin (flip x i) e.2 = spin x e.1 * spin x e.2 -
        2 * spin x i * ((if e.1 = i then spin x e.2 else 0) +
          (if e.2 = i then spin x e.1 else 0)) := by
    intro e he
    have he' := (Finset.mem_filter.mp he).2.1
    by_cases h1 : e.1 = i
    · have h2 : e.2 ≠ i := by intro h2; simp [h1, h2] at he'
      simp [h1, h2]
      ring
    · by_cases h2 : e.2 = i
      · simp [h1, h2]
        ring
      · simp [h1, h2]
  unfold edgeEnergy
  rw [Finset.sum_congr rfl hlocal, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_add_distrib, incident_sum]
  rfl

theorem edgePhase_eq_exp {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    edgePhase G γ x = Complex.exp (-(Complex.I * γ * (edgeEnergy G x : ℂ)) / 2) := by
  classical
  unfold edgePhase
  rw [← Complex.exp_sum]
  congr 1
  simp only [edgeEnergy, orientedEdges, Int.cast_sum, Int.cast_mul,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_div, Finset.sum_neg_distrib]
  rw [← Finset.sum_neg_distrib, Finset.sum_div]

theorem edgePhase_flip {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) (i : Fin n) :
    edgePhase G γ (flip x i) = edgePhase G γ x *
      Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)) := by
  rw [edgePhase_eq_exp, edgePhase_eq_exp, ← Complex.exp_add]
  congr 1
  rw [edgeEnergy_flip]
  push_cast
  ring

end EdgeFlipProof
end PhaseEncodedQGE

namespace PhaseEncodedQGE.Supplement

open ComplexConjugate

private theorem flip_involutive {n : ℕ} (x : Outcome n) (i : Fin n) :
    flip (flip x i) i = x := by
  funext v
  by_cases h : v = i
  · subst v
    simp
  · simp [TemplateProof.flip_other, h]

private theorem nonadjacent_spinSum {n : ℕ} (G : SimpleGraph (Fin n)) (x : Outcome n)
    (i j : Fin n) (hn : ¬ G.Adj i j) : spinSum G (flip x i) j = spinSum G x j := by
  classical
  unfold spinSum
  apply Finset.sum_congr rfl
  intro v hv
  have hvi : v ≠ i := by
    intro he
    subst v
    exact hn ((Finset.mem_filter.mp hv).2.symm)
  exact EdgeFlipProof.spin_flip_other x i v hvi

/-- Flipping the first root negates the kernel summand for constant preparation. -/
theorem constant_pair_kernel {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (i j : Fin n)
    (hne : i ≠ j) (hn : ¬ G.Adj i j) (prep : Outcome n → ℂ) (c : ℂ)
    (hc : ∀ x, prep x = c) : pairKernel prep G γ i j = 0 := by
  classical
  let ψ := preMixer prep 1 G γ
  let step (x : Outcome n) (v : Fin n) :=
    Complex.exp (Complex.I * γ * (spin x v : ℂ) * (spinSum G x v : ℂ))
  have hψ (x : Outcome n) : ψ x = edgePhase G γ x * c := by
    simp [ψ, preMixer, hc x]
  have hShift (x : Outcome n) (v : Fin n) : ψ (flip x v) = ψ x * step x v := by
    rw [hψ, hψ, EdgeFlipProof.edgePhase_flip]
    unfold step
    ring
  have hNorm (x y : Outcome n) : Complex.normSq (ψ x) = Complex.normSq (ψ y) := by
    dsimp only [ψ]
    rw [TemplateProof.preMixer_normSq, TemplateProof.preMixer_normSq, hc x, hc y]
  have hPair (x : Outcome n) (v : Fin n) :
      conj (ψ x) * ψ (flip x v) = (Complex.normSq (ψ x) : ℂ) * step x v := by
    rw [hShift, ← mul_assoc, mul_comm (conj (ψ x)) (ψ x), Complex.mul_conj]
  have hStep (x : Outcome n) : step (flip x i) j = step x j := by
    unfold step
    rw [nonadjacent_spinSum G x i j hn, EdgeFlipProof.spin_flip_other x i j hne.symm]
  let f (x : Outcome n) :=
    4 * (conj (ψ x) * ψ (flip x i)).im * (conj (ψ x) * ψ (flip x j)).im +
      2 * Complex.normSq (ψ x) * (ψ (flip x i) * conj (ψ (flip x j))).re -
      2 * Complex.normSq (ψ x) * (conj (ψ x) * ψ (flip (flip x i) j)).re
  have hanti (x : Outcome n) : f (flip x i) = -f x := by
    have hi : (conj (ψ (flip x i)) * ψ x).im = -(conj (ψ x) * ψ (flip x i)).im := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hj : conj (ψ (flip x i)) * ψ (flip (flip x i) j) =
        conj (ψ x) * ψ (flip x j) := by
      rw [hPair, hPair, hNorm (flip x i) x, hStep]
    have hre (a b : ℂ) : (a * conj b).re = (conj a * b).re := by
      simp [Complex.mul_re]
    dsimp only [f]
    rw [flip_involutive, hNorm (flip x i) x, hi, hj, hre, ← hre (ψ (flip x i)) (ψ (flip x j))]
    ring
  let e : Outcome n ≃ Outcome n :=
    ⟨fun x => flip x i, fun x => flip x i, fun x => flip_involutive x i, fun x => flip_involutive x i⟩
  have hs := e.sum_comp f
  change (∑ x, f (flip x i)) = ∑ x, f x at hs
  simp_rw [hanti] at hs
  rw [Finset.sum_neg_distrib] at hs
  change (∑ x, f x) = 0
  linarith

private theorem chi_hadamard_constant (n : ℕ) (x : Outcome n) :
    chiPrep n (Real.pi / 2) 0 x = ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ n := by
  have hθ : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  simp [chiPrep, hθ, Real.sin_pi_div_four, Real.cos_pi_div_four, div_pow]

theorem hadamard_pair_kernel {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ)
    (i j : Fin n) (hne : i ≠ j) (hn : ¬ G.Adj i j) :
    pairKernel (chiPrep n (Real.pi / 2) 0) G γ i j = 0 :=
  constant_pair_kernel G γ i j hne hn _ _ (chi_hadamard_constant n)

end PhaseEncodedQGE.Supplement

namespace PhaseEncodedQGE.Supplement

/-- Theorem B.22, Hadamard vanishing (Miller, Lee, *Structural Accessibility in Phase-Encoded
Quantum Graph Embeddings*, STOC 2027 submission (build 2026-11-03), App. B.2.6, p.33).

For the preparation `|χ(π/2, 0)⟩` the nonadjacent pair kernel vanishes identically: `F_{0,k} = 0`
for every codegree `k` and every `γ`.

**Formalization Note** Stated twice: for the class kernels, `classKernel (π/2) 0 γ n 0 k = 0` for
every `n`, every `γ` and every codegree `k ∈ {0, 1, 2, 3}` (the motif-based `F_{0,k}` of the
mission); and per pair, the kernel (53) under `|χ(π/2, 0)⟩^{⊗n}` (base `chiPrep n (π/2) 0`, the
Hadamard preparation) of every nonadjacent pair `i ≠ j` of every cubic graph on `Fin n` is `0`,
whatever its codegree. The `X` mixer with one repetition is implicit in the kernel (53). -/
theorem _root_.solution :
    (∀ (n k : ℕ) (γ : ℝ), k ≤ 3 → classKernel (Real.pi / 2) 0 γ n 0 k = 0) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCubic G → ∀ (γ : ℝ) (i j : Fin n), i ≠ j →
      ¬ G.Adj i j → pairKernel (chiPrep n (Real.pi / 2) 0) G γ i j = 0) := by
  constructor
  · intro n k γ _
    let i : Fin (motifSize 0 k) := ⟨0, by unfold motifSize; omega⟩
    let j : Fin (motifSize 0 k) := ⟨1, by unfold motifSize; omega⟩
    have hne : i ≠ j := by intro h; have := congrArg Fin.val h; norm_num [i, j] at this
    have hn : ¬ (motif 0 k).Adj i j := by
      simp [motif, SimpleGraph.fromRel, motifRel, i, j] <;> omega
    have h := hadamard_pair_kernel (motif 0 k) γ i j hne hn
    unfold classKernel
    change _ * pairKernel (chiPrep (motifSize 0 k) (Real.pi / 2) 0) (motif 0 k) γ i j = 0
    rw [h, mul_zero]
  · intro n G _ γ i j hne hn
    exact hadamard_pair_kernel G γ i j hne hn

end PhaseEncodedQGE.Supplement
