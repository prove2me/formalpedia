-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P57.cyclic_translation_invariance
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:28:53.654453+00:00
-- url     : https://prove2.me/submissions/29025cd8-4c28-4d10-976d-319a5cc60624

import Definitions.hex_c3.hex_a2.Def_QAlgorithms_Papers_Independent_Intakethird100_P57

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open QAlgorithms
open QAlgorithms.Papers.Independent.Intakethird100.P57

namespace CyclicTranslationProof

private theorem nextSite_eq_rotate {N : ℕ} (i : Fin N) :
    nextSite i = (finRotate N) i := by
  letI : NeZero N := i.neZero
  apply Fin.ext
  change (i.val + 1) % N = ((finRotate N) i).val
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

private theorem graphAngle_double {ι : Type*} [Fintype ι] [LinearOrder ι]
    (w : ι → ι → ℝ) (hs : ∀ i j, w i j = w j i)
    (hd : ∀ i, w i i = 0) (b : ι → Bool) :
    graphAngle w b + graphAngle w b =
      ∑ i, ∑ j, if b i = true ∧ b j = true then w i j else 0 := by
  classical
  let f : ι → ι → ℝ := fun i j =>
    if i < j ∧ b i = true ∧ b j = true then w i j else 0
  have hpoint (i j : ι) :
      f i j + f j i = if b i = true ∧ b j = true then w i j else 0 := by
    by_cases hi : b i = true
    · by_cases hj : b j = true
      · rcases lt_trichotomy i j with hlt | heq | hgt
        · simp [f, hi, hj, hlt, not_lt_of_ge (le_of_lt hlt)]
        · subst j
          simp [f, hd]
        · simp [f, hi, hj, hgt, not_lt_of_ge (le_of_lt hgt), hs i j]
      · simp [f, hi, hj]
    · simp [f, hi]
  have hangle : graphAngle w b = ∑ i, ∑ j, f i j := by
    unfold graphAngle
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j ∧ b i = true ∧ b j = true
    · simp [f, hij]
    · simp [f, hij]
  simp only [hangle]
  calc
    (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f i j) =
        (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f j i) := by
      congr 1
      exact Finset.sum_comm
    _ = ∑ i, ∑ j, (f i j + f j i) := by
      simp only [Finset.sum_add_distrib]
    _ = ∑ i, ∑ j, if b i = true ∧ b j = true then w i j else 0 := by
      simp_rw [hpoint]

private theorem graphAngle_perm {ι : Type*} [Fintype ι] [LinearOrder ι]
    (w : ι → ι → ℝ) (hs : ∀ i j, w i j = w j i)
    (hd : ∀ i, w i i = 0) (e : Equiv.Perm ι)
    (hw : ∀ i j, w (e i) (e j) = w i j) (b : ι → Bool) :
    graphAngle w (fun i => b (e i)) = graphAngle w b := by
  classical
  have hsum :
      (∑ i, ∑ j, if b (e i) = true ∧ b (e j) = true then w i j else 0) =
        ∑ i, ∑ j, if b i = true ∧ b j = true then w i j else 0 := by
    apply Fintype.sum_equiv e
    intro i
    apply Fintype.sum_equiv e
    intro j
    rw [hw]
  have hleft := graphAngle_double w hs hd (fun i => b (e i))
  have hright := graphAngle_double w hs hd b
  linarith

private theorem productOp_perm {N : ℕ}
    (V : Fin N → Matrix.unitaryGroup Bool ℂ)
    (hV : ∀ i j, V i = V j) (e : Equiv.Perm (Fin N))
    (a b : Qubits N) :
    productOp (fun k => (V k : Matrix Bool Bool ℂ))
        (fun i => a (e i)) (fun i => b (e i)) =
      productOp (fun k => (V k : Matrix Bool Bool ℂ)) a b := by
  classical
  change (∏ i, (V i : Matrix Bool Bool ℂ) (a (e i)) (b (e i))) =
    ∏ i, (V i : Matrix Bool Bool ℂ) (a i) (b i)
  apply Fintype.prod_equiv e
  intro i
  rw [hV i (e i)]

private theorem enhance_apply {N : ℕ} (G : PhaseGraph N)
    (V : Fin N → Matrix.unitaryGroup Bool ℂ)
    (v : EuclideanSpace ℂ (Qubits N)) (b : Qubits N) :
    enhance G V v b =
      ∑ c : Qubits N, productOp (fun k => (V k : Matrix Bool Bool ℂ)) b c *
        (Complex.exp (Complex.I * (graphAngle G.weight c : ℂ)) * v c) := by
  classical
  change Matrix.mulVec (productOp fun k => (V k : Matrix Bool Bool ℂ))
    (Matrix.mulVec (Matrix.diagonal fun c =>
      Complex.exp (Complex.I * (graphAngle G.weight c : ℂ))) (WithLp.ofLp v)) b = _
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [Matrix.mulVec_diagonal]

theorem invariant {N D : ℕ}
    (A : Tensors N D) (G : PhaseGraph N)
    (V : Fin N → Matrix.unitaryGroup Bool ℂ)
    (hA : CyclicInvariant (traceMPS A))
    (hG : ∀ i j, G.weight (nextSite i) (nextSite j) = G.weight i j)
    (hV : ∀ i j, V i = V j) : CyclicInvariant (rage A G V) := by
  classical
  let e : Equiv.Perm (Fin N) := finRotate N
  let s : Equiv.Perm (Qubits N) :=
    { toFun := fun b i => b (e i)
      invFun := fun b i => b (e.symm i)
      left_inv := by intro b; funext i; exact congrArg b (e.apply_symm_apply i)
      right_inv := by intro b; funext i; exact congrArg b (e.symm_apply_apply i) }
  have hs (b : Qubits N) : s b = fun i => b (nextSite i) := by
    funext i
    change b ((finRotate N) i) = b (nextSite i)
    rw [nextSite_eq_rotate]
  have hw (i j : Fin N) : G.weight (e i) (e j) = G.weight i j := by
    simpa only [nextSite_eq_rotate] using hG i j
  change ∀ b, enhance G V (traceMPS A) (fun i => b (nextSite i)) =
    enhance G V (traceMPS A) b
  intro b
  rw [← hs b, enhance_apply, enhance_apply]
  calc
    (∑ c : Qubits N,
        productOp (fun k => (V k : Matrix Bool Bool ℂ)) (s b) c *
          (Complex.exp (Complex.I * (graphAngle G.weight c : ℂ)) * traceMPS A c)) =
      ∑ c : Qubits N,
        productOp (fun k => (V k : Matrix Bool Bool ℂ)) (s b) (s c) *
          (Complex.exp (Complex.I * (graphAngle G.weight (s c) : ℂ)) *
            traceMPS A (s c)) := by
      exact (Equiv.sum_comp s (fun c : Qubits N =>
        productOp (fun k => (V k : Matrix Bool Bool ℂ)) (s b) c *
          (Complex.exp (Complex.I * (graphAngle G.weight c : ℂ)) *
            traceMPS A c))).symm
    _ = ∑ c : Qubits N,
        productOp (fun k => (V k : Matrix Bool Bool ℂ)) b c *
          (Complex.exp (Complex.I * (graphAngle G.weight c : ℂ)) * traceMPS A c) := by
      apply Finset.sum_congr rfl
      intro c _
      have hp : productOp (fun k => (V k : Matrix Bool Bool ℂ)) (s b) (s c) =
          productOp (fun k => (V k : Matrix Bool Bool ℂ)) b c :=
        productOp_perm V hV e b c
      have hg : graphAngle G.weight (s c) = graphAngle G.weight c :=
        graphAngle_perm G.weight G.symmetric G.diagonal e hw c
      have ha : traceMPS A (s c) = traceMPS A c := by
        rw [hs c]
        exact hA c
      rw [hp, hg, ha]

end CyclicTranslationProof

theorem solution {N D : ℕ} (hN : 1 ≤ N) (hD : 1 ≤ D)
    (A : Tensors N D) (G : PhaseGraph N)
    (V : Fin N → Matrix.unitaryGroup Bool ℂ)
    (hA : CyclicInvariant (traceMPS A))
    (hG : ∀ i j, G.weight (nextSite i) (nextSite j) = G.weight i j)
    (hV : ∀ i j, V i = V j) : CyclicInvariant (rage A G V) := by
  exact CyclicTranslationProof.invariant A G V hA hG hV

end
