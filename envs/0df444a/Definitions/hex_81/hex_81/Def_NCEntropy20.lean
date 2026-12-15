-- Prove2me | Definitions.hex_81.hex_81.Def_NCEntropy20
-- name    : NCEntropy20
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:48:20.643588+00:00
-- url     : https://prove2.me/theorems/81811d02-f49e-5859-befd-4500922dc671
-- title:
--   Activation and the cost of reporting payload symbols
-- statement:
--   At fixed public choices, the provisional output can be compared with a joint readout by an isometry. An equal-fiber map from a full payload word to a reported word controls the loss of entropy. Supermodularity of the conditional deficit then bounds the average information gained when a random set of empty ports is activated.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.ParallelExpansion, Noncomputability.FirstRecorder, Noncomputability.PairedRecorder, Noncomputability.BranchIsometry.

import Definitions.hex_d0.hex_37.Def_NCEntropy19
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/- Noncomputability.ParallelExpansion -/
section
/-! # Matrix-unit expansion of the provisional branch on a joint input -/

namespace Noncomputability.Sampling
open Finset
open scoped Matrix Kronecker
set_option maxHeartbeats 800000

/-- Both halves of every pair may be entangled with all other pairs.
The coefficients in this expansion are entries of the original input
matrix in the original order. -/
theorem parallel_expansion {n : ℕ} {A B C D Z Y X T : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
    [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
    (a : X ≃ (Fin n → A × C)) (b : T ≃ (Fin n → (Z × B) × Y × D))
    (L : Fin n → QIT.Channel A (Z × B)) (R : Fin n → QIT.Channel C (Y × D))
    (N : QIT.Channel X T)
    (along : Along a (b.trans (Equiv.piCongrRight fun _ =>
      Equiv.prodProdProdComm Z B Y D)) (fun i => parallelRead (L i) (R i)) N)
    (ρ : QIT.CMatrix X) (x y : T) :
    N.map ρ x y = ∑ w : X × X, ρ w.1 w.2 *
      ∏ i, ((L i).map (Matrix.single (a w.1 i).1 (a w.2 i).1 1) ⊗ₖ
        (R i).map (Matrix.single (a w.1 i).2 (a w.2 i).2 1)) (b x i) (b y i) := by
  have entry {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
      (e : U ≃ V) (M : QIT.CMatrix U) (i j : V) :
      (QIT.Channel.reindex e).map M i j = M (e.symm i) (e.symm j) := by
    simp only [QIT.Channel.reindex, QIT.MatrixMap.ofReferenceIsometry_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp [QIT.ReferenceIsometry.ofEquiv, ← Equiv.symm_apply_eq]
  have step (i : Fin n) (s t : A × C) (p q : (Z × B) × Y × D) :
      (parallelRead (L i) (R i)).map (Matrix.single s t 1)
        (Equiv.prodProdProdComm Z B Y D p) (Equiv.prodProdProdComm Z B Y D q) =
        ((L i).map (Matrix.single s.1 t.1 1) ⊗ₖ (R i).map (Matrix.single s.2 t.2 1)) p q := by
    let d := Equiv.prodProdProdComm Z B Y D
    change (QIT.Channel.reindex d).map (((L i).prod (R i)).map (Matrix.single s t 1)) (d p) (d q) = _
    rw [entry, d.symm_apply_apply, d.symm_apply_apply]
    obtain ⟨s₁,s₂⟩ := s
    obtain ⟨t₁,t₂⟩ := t
    rw [QIT.single_prod_eq_kronecker_single]
    erw [QIT.Channel.prod_map_kronecker (L i) (R i) (Matrix.single s₁ t₁ 1) (Matrix.single s₂ t₂ 1)]
    rfl
  rw [QIT.MatrixMap.map_eq_sum_single, Fintype.sum_prod_type]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [along]
  exact congrArg (ρ s t * ·) (prod_congr rfl fun i _ => step i (a s i) (a t i) (b x i) (b y i))

end Noncomputability.Sampling
end

/- Noncomputability.FirstRecorder -/
section
/-! # Reporting the first port with its full residual state -/

namespace Noncomputability.Sampling
open ReferencePurity Finset
open scoped Matrix Kronecker

/-- Only the reported fibre is measured. On active ports the erased
residual factor is η, and the channel prepares χ. A quiet port keeps
its entire residual matrix. The input X need not be a state. -/
theorem first_recorder {A Y Z : Type}
    [Fintype A] [DecidableEq A] [Fintype Y] [Fintype Z] [DecidableEq Z] [Zero Z]
    (active : Bool) (P : Y → QIT.CMatrix A) (g : Y → Z)
    (adj : ∀ y, (P y)ᴴ = P y) (idem : ∀ y, P y * P y = P y)
    (complete : ∑ y, P y = 1)
    (N : QIT.CMatrix A →ₗ[ℂ] QIT.CMatrix A) (χ η : QIT.State A)
    (Φ : QIT.Channel A (Z × A))
    (port : if active then
      (∀ X, N X = X.trace • η.matrix) ∧
      ∃ Ψ : QIT.Channel A Z, ReportsLabel P g Ψ ∧
        ∀ X z w, block (Φ.map X) z w = (Ψ.map X z w) • χ.matrix
    else (∀ y, g y = 0) ∧
      ∀ X (z w : Z), block (Φ.map X) z w = if z = 0 ∧ w = 0 then N X else 0)
    (X : QIT.CMatrix A) :
    let L : QIT.CMatrix (Z × A) := Matrix.of fun i j =>
      if i.1 = j.1 then (N (X * ∑ y, if g y = i.1 then P y else 0)) i.2 j.2 else 0
    if active then ∃ M : QIT.CMatrix Z, L = M ⊗ₖ η.matrix ∧ Φ.map X = M ⊗ₖ χ.matrix
    else L = Φ.map X := by
  intro L
  by_cases h : active = true
  · rw [if_pos h] at port ⊢
    obtain ⟨erase, Ψ, report, out⟩ := port
    have tr (y : Y) : (P y * X * (P y)ᴴ).trace = (X * P y).trace := by
      rw [Matrix.trace_mul_cycle, adj, idem, Matrix.trace_mul_comm]
    have fibre (z : Z) : Ψ.map X z z = (X * ∑ y, if g y = z then P y else 0).trace := by
      rw [report, if_pos rfl, Finset.mul_sum, Matrix.trace_sum]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : g y = z <;> simp [hy, tr]
    refine ⟨Ψ.map X, ?_, ?_⟩
    · ext ⟨z,a⟩ ⟨w,b⟩ : 1
      change (if z = w then _ else (0 : ℂ)) = Ψ.map X z w * η.matrix a b
      by_cases hz : z = w
      · subst w
        rw [if_pos rfl, erase, fibre]
        rfl
      · rw [if_neg hz, report, if_neg hz, zero_mul]
    · ext ⟨z,a⟩ ⟨w,b⟩ : 1
      change block (Φ.map X) z w a b = Ψ.map X z w * χ.matrix a b
      rw [out]
      rfl
  · rw [if_neg h] at port ⊢
    obtain ⟨zero, out⟩ := port
    ext ⟨z,a⟩ ⟨w,b⟩ : 1
    change (if z = w then _ else (0 : ℂ)) = block (Φ.map X) z w a b
    rw [out]
    by_cases hz : z = 0 <;> by_cases hw : w = 0
    · subst z w
      simp [zero, complete]
    · subst z
      simp [hw, Ne.symm hw]
    · subst w
      simp [hz]
    · simp [zero, hz, Ne.symm hz]

end Noncomputability.Sampling
end

/- Noncomputability.PairedRecorder -/
section
/-! # One local report, one recorded sector and an independent register -/

namespace Noncomputability.Switching
open Finset
open scoped Matrix Kronecker

/-- At a reporting port exchange the erased factor with the fresh state.
At all ports apply the second recorder. The isometry depends only on the
public choice and the recorder, including for off-diagonal input blocks. -/
theorem paired_recorder {Z A B D : Type}
    [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype D]
    (active : Bool) (R : Matrix D B ℂ) (iso : Rᴴ * R = 1) :
    ∃ V : Matrix (((Z × A) × D) × A) (((Z × A) × B) × A) ℂ, Vᴴ * V = 1 ∧
      ∀ (χ η : Matrix A A ℂ) (F G : Matrix (Z × A) (Z × A) ℂ) (H : Matrix B B ℂ),
        (if active then ∃ M : Matrix Z Z ℂ, F = M ⊗ₖ η ∧ G = M ⊗ₖ χ else F = G) →
        V * ((F ⊗ₖ H) ⊗ₖ χ) * Vᴴ = (G ⊗ₖ (R * H * Rᴴ)) ⊗ₖ (if active then η else χ) := by
  let swap : Equiv.Perm (((Z × A) × B) × A) :=
    { toFun := fun x => (((x.1.1.1, x.2), x.1.2), x.1.1.2)
      invFun := fun x => (((x.1.1.1, x.2), x.1.2), x.1.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let s := if active then swap else Equiv.refl _
  let L := ((1 : Matrix (Z × A) (Z × A) ℂ) ⊗ₖ R) ⊗ₖ (1 : Matrix A A ℂ)
  have hl : Lᴴ * L = 1 := by
    simp only [L, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, iso, Matrix.one_mul, Matrix.one_kronecker_one]
  refine ⟨L.submatrix (Equiv.refl _) s, ?_, ?_⟩
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hl,
      Matrix.submatrix_one_equiv]
  intro χ η F G H cond
  have sw : ((F ⊗ₖ H) ⊗ₖ χ) = ((G ⊗ₖ H) ⊗ₖ (if active then η else χ)).submatrix s s := by
    by_cases h : active = true
    · simp only [s, h, if_true] at cond ⊢
      obtain ⟨M,rfl,rfl⟩ := cond
      ext ⟨⟨⟨z,a⟩,b⟩,c⟩ ⟨⟨⟨z',a'⟩,b'⟩,c'⟩ : 1
      change M z z' * η a a' * H b b' * χ c c' = M z z' * χ c c' * H b b' * η a a'
      ac_rfl
    · simp only [s, if_neg h] at cond ⊢
      rw [cond]
      rfl
  rw [sw, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  change L * ((G ⊗ₖ H) ⊗ₖ _) * Lᴴ = _
  simp only [L, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

end Noncomputability.Switching
end

/- Noncomputability.BranchIsometry -/
section
/-! # Tensoring the isometries of a fixed branch -/

namespace Noncomputability.Switching
open Finset
open scoped Matrix

private noncomputable def along {n : ℕ} {A B X Y : Type}
    (d : Y ≃ (Fin n → B)) (e : X ≃ (Fin n → A))
    (F : Fin n → Matrix B A ℂ) : Matrix Y X ℂ :=
  Matrix.of fun y x => ∏ i, F i (d y i) (e x i)

private theorem along_mul {n : ℕ} {A B C X Y Z : Type}
    [Fintype B] [Fintype Y] (r : Z ≃ (Fin n → C)) (d : Y ≃ (Fin n → B))
    (e : X ≃ (Fin n → A)) (F : Fin n → Matrix C B ℂ) (G : Fin n → Matrix B A ℂ) :
    along r d F * along d e G = along r e (fun i => F i * G i) := by
  ext z x : 1
  simp only [Matrix.mul_apply, along, Matrix.of_apply, ← prod_mul_distrib]
  let h := fun (i : Fin n) (b : B) => F i (r z i) b * G i b (e x i)
  exact (d.sum_comp fun y => ∏ i, h i (y i)).trans (Fintype.prod_sum h).symm

private theorem along_adjoint {n : ℕ} {A B X Y : Type} (d : Y ≃ (Fin n → B))
    (e : X ≃ (Fin n → A)) (F : Fin n → Matrix B A ℂ) :
    (along d e F)ᴴ = along e d (fun i => (F i)ᴴ) := by
  ext x y : 1
  simp [along, star_prod]

/-- Choose the isometry before the coefficients of the input matrix.
The index w may run over all matrix units of the joint input, including
off-diagonal ones. Its coefficients need not factor across sites. -/
theorem branch_isometry {n : ℕ} {A B X Y : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype X] [DecidableEq X] [Fintype Y]
    (e : X ≃ (Fin n → A)) (d : Y ≃ (Fin n → B))
    (J : Fin n → Matrix B A ℂ) (iso : ∀ i, (J i)ᴴ * J i = 1) :
    ∃ V : Matrix Y X ℂ, Vᴴ * V = 1 ∧
      (∀ y x, V y x = ∏ i, J i (d y i) (e x i)) ∧
      ∀ {W : Type} [Fintype W] (c : W → ℂ)
        (F : W → Fin n → Matrix A A ℂ) (G : W → Fin n → Matrix B B ℂ)
        (M : Matrix X X ℂ) (N : Matrix Y Y ℂ),
        (∀ w i, J i * F w i * (J i)ᴴ = G w i) →
        (∀ x y, M x y = ∑ w, c w * ∏ i, F w i (e x i) (e y i)) →
        (∀ x y, N x y = ∑ w, c w * ∏ i, G w i (d x i) (d y i)) →
        V * M * Vᴴ = N := by
  refine ⟨along d e J, ?_, fun _ _ => rfl, ?_⟩
  · rw [along_adjoint, along_mul]
    simp only [iso]
    ext x y : 1
    simp only [along, Matrix.of_apply, Matrix.one_apply]
    by_cases h : x = y
    · simp [h]
    · have ne : e x ≠ e y := e.injective.ne h
      obtain ⟨i,hi⟩ : ∃ i, e x i ≠ e y i :=
        not_forall.mp (fun hxy => ne (funext hxy))
      rw [if_neg h]
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  · intro W _ c F G M N step hin hout
    have input : M = ∑ w, c w • along e e (F w) := by
      ext x y : 1
      simp only [hin, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, along, Matrix.of_apply]
    have output : N = ∑ w, c w • along d d (G w) := by
      ext x y : 1
      simp only [hout, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, along, Matrix.of_apply]
    rw [input, output, Matrix.mul_sum, Matrix.sum_mul, along_adjoint]
    refine sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, along_mul, along_mul]
    simp only [step]

end Noncomputability.Switching
end

/- Noncomputability.FlaggedReadoutCost -/
section
/-! # Entropy of the readout after a flag-dependent isometry -/

namespace Noncomputability.Switching
open Finset
open scoped Matrix Kronecker

open scoped ComplexOrder

private theorem entropy_rectangular {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (ρ : QIT.State X) (σ : QIT.State Y)
    (V : Matrix Y X ℂ) (iso : Vᴴ * V = 1) (eq : σ.matrix = V * ρ.matrix * Vᴴ) :
    σ.vonNeumann = ρ.vonNeumann := by
  have h := QIT.Matrix.charpoly_isometry_conj V ρ.matrix iso
  rw [← eq] at h
  have nz (n : ℕ) (M : QIT.State X) : (Polynomial.X ^ n : Polynomial ℂ) *
      M.matrix.charpoly ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero
  have zero (n : ℕ) :
      (((Polynomial.X ^ n : Polynomial ℂ).roots).map fun z => QIT.xlog2 z.re).sum = 0 := by
    rw [Polynomial.roots_X_pow, Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton]
    simp [QIT.xlog2]
  have roots := congrArg Polynomial.roots h
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    (Matrix.charpoly_monic _).ne_zero), Polynomial.roots_mul (nz _ ρ)] at roots
  have sums := congrArg (fun s : Multiset ℂ => (s.map fun z => QIT.xlog2 z.re).sum) roots
  rw [Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add, zero, zero,
    zero_add, zero_add, σ.pos.isHermitian.roots_charpoly_eq_eigenvalues,
    ρ.pos.isHermitian.roots_charpoly_eq_eigenvalues] at sums
  rw [QIT.State.vonNeumann_eq_neg_sum_eigenvalueMultiset,
    QIT.State.vonNeumann_eq_neg_sum_eigenvalueMultiset]
  congr 1
  simpa [QIT.eigenvalueMultiset, Multiset.map_map, Function.comp_def] using sums

/-- The switch flag remains classical. Attach χ, then apply an isometry
chosen by that flag. The output in each branch factors into the actual
branch and an independent spectator. The input blocks are unnormalized,
so this calculation applies even to flags of weight zero. -/
theorem flagged_readout_cost {K Q F X A D T : Type}
    [Fintype K] [DecidableEq K] [Fintype Q] [DecidableEq Q]
    [Fintype F] [DecidableEq F] [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
    (σ : QIT.State (K × Q)) (e : (K × Q) ≃ (X × F))
    (χ : QIT.State A) (η : QIT.State T) (β : F → QIT.State D)
    (p : F → ℝ) (pos : ∀ u, 0 ≤ p u) (one : ∑ u, p u = 1)
    (M : F → Matrix X X ℂ) (J : F → Matrix (D × T) (X × A) ℂ)
    (flags : (σ.reindex e).matrix = Matrix.blockDiagonal M)
    (iso : ∀ u, (J u)ᴴ * J u = 1)
    (branch : ∀ u, J u * (M u ⊗ₖ χ.matrix) * (J u)ᴴ =
      (p u : ℂ) • ((β u).prod η).matrix) :
    σ.marginalB.vonNeumann - (-(∑ u, QIT.xlog2 (p u))) -
      (η.vonNeumann - χ.vonNeumann) + σ.conditionalEntropy =
      ∑ u, p u * (β u).vonNeumann := by
  let d := (Equiv.prodAssoc X F A).trans
    (((Equiv.refl X).prodCongr (Equiv.prodComm F A)).trans (Equiv.prodAssoc X A F).symm)
  let ρ := ((σ.reindex e).prod χ).reindex d
  have raw : ρ.matrix = Matrix.blockDiagonal fun u => M u ⊗ₖ χ.matrix := by
    ext ⟨⟨x,a⟩,u⟩ ⟨⟨y,b⟩,v⟩ : 1
    change (σ.reindex e).matrix (x,u) (y,v) * χ.matrix a b = _
    rw [flags, Matrix.blockDiagonal_apply', Matrix.blockDiagonal_apply', ite_mul, zero_mul]
    rfl
  let V := Matrix.blockDiagonal J
  have hv : Vᴴ * V = 1 := by
    unfold V
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
    simp only [iso]
    exact Matrix.blockDiagonal_one
  let ω : QIT.State ((D × T) × F) :=
    ⟨V * ρ.matrix * Vᴴ, ρ.pos.mul_mul_conjTranspose_same V, by
      rw [Matrix.trace_mul_cycle, hv, Matrix.one_mul, ρ.trace_eq_one]⟩
  have out : ω.matrix = Matrix.blockDiagonal fun u => (p u : ℂ) • ((β u).prod η).matrix := by
    change V * ρ.matrix * Vᴴ = _
    unfold V
    rw [raw, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul,
      ← Matrix.blockDiagonal_mul]
    simp only [branch]
  have cost := QIT.State.vonNeumann_eq_shannon_add_average_of_blockDiagonal
    ω p (fun u => (β u).prod η) pos out
  rw [entropy_rectangular ρ ω V hv rfl] at cost
  unfold ρ at cost
  simp only [QIT.State.vonNeumann_reindex, QIT.State.vonNeumann_prod, mul_add,
    sum_add_distrib, ← sum_mul, one, one_mul] at cost
  rw [QIT.State.conditionalEntropy_eq]
  linarith

end Noncomputability.Switching
end

/- Noncomputability.PairedReadoutCost -/
section
/-! # Entropy cost of reporting on a subset of ports -/

namespace Noncomputability.Switching
open Finset
open scoped Matrix Kronecker
set_option maxHeartbeats 1200000

/-- A tuple of possibly different states, including the empty tuple. -/
theorem tuple_states {n : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    (ρ : Fin n → QIT.State A) :
    ∃ σ : QIT.State (Fin n → A),
      (∀ x y, σ.matrix x y = ∏ i, (ρ i).matrix (x i) (y i)) ∧
      σ.vonNeumann = ∑ i, (ρ i).vonNeumann := by
  induction n with
  | zero =>
    let e := Equiv.ofUnique PUnit.{1} (Fin 0 → A)
    refine ⟨QIT.State.unit.reindex e, ?_, ?_⟩
    · intro x y
      simp [QIT.State.reindex, QIT.State.unit, Subsingleton.elim x y]
    · rw [QIT.State.vonNeumann_reindex]
      have h := QIT.State.vonNeumann_tensorPower QIT.State.unit.{0} 0
      rw [Nat.cast_zero, zero_mul] at h
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact h
  | succ n ih =>
    obtain ⟨τ, entries, ent⟩ := ih (fun i => ρ i.succ)
    let e : A × (Fin n → A) ≃ (Fin (n+1) → A) := Fin.consEquiv (fun _ => A)
    refine ⟨((ρ 0).prod τ).reindex e, ?_, ?_⟩
    · intro x y
      change (ρ 0).matrix (x 0) (y 0) *
        τ.matrix (fun j => x j.succ) (fun j => y j.succ) = _
      rw [entries, Fin.prod_univ_succ]
    · rw [QIT.State.vonNeumann_reindex, QIT.State.vonNeumann_prod, ent, Fin.sum_univ_succ]

private def pairedRows {n : ℕ} {X C A : Type} (a : X ≃ (Fin n → C)) :
    (X × (Fin n → A)) ≃ (Fin n → C × A) where
  toFun x i := (a x.1 i, x.2 i)
  invFun x := (a.symm fun i => (x i).1, fun i => (x i).2)
  left_inv x := by simp
  right_inv x := by funext i; simp

/-- The two output states are specified on the same matrix units w.
The coefficients may describe an arbitrary entangled input. Only the
local second recorder and the two local first-output formulas are needed.
A reporting port contributes S(η) − S(χ) to the entropy difference. -/
theorem paired_readout_cost {n : ℕ} {F K Q X Y Z A B D W : Type}
    [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
    [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D] [Fintype W]
    (σ : QIT.State (K × Q)) (e : (K × Q) ≃ (X × F))
    (a : X ≃ (Fin n → (Z × A) × B)) (b : Y ≃ (Fin n → (Z × A) × D))
    (χ η : QIT.State A) (β : F → QIT.State Y)
    (p : F → ℝ) (pos : ∀ u, 0 ≤ p u) (one : ∑ u, p u = 1)
    (M : F → Matrix X X ℂ) (flags : (σ.reindex e).matrix = Matrix.blockDiagonal M)
    (S : Finset (Fin n)) (c : W → ℂ)
    (L G : W → Fin n → Matrix (Z × A) (Z × A) ℂ)
    (H : F → W → Fin n → Matrix B B ℂ) (T : F → W → Fin n → Matrix D D ℂ)
    (first : ∀ w i, if i ∈ S then ∃ P : Matrix Z Z ℂ,
      L w i = P ⊗ₖ η.matrix ∧ G w i = P ⊗ₖ χ.matrix else L w i = G w i)
    (second : ∀ u i, ∃ R : Matrix D B ℂ, Rᴴ * R = 1 ∧ ∀ w, R * H u w i * Rᴴ = T u w i)
    (hin : ∀ u x y, M u x y = (p u : ℂ) * ∑ w, c w *
      ∏ i, (L w i ⊗ₖ H u w i) (a x i) (a y i))
    (hout : ∀ u x y, (β u).matrix x y = ∑ w, c w *
      ∏ i, (G w i ⊗ₖ T u w i) (b x i) (b y i)) :
    σ.marginalB.vonNeumann - (-(∑ u, QIT.xlog2 (p u))) -
      S.card * (η.vonNeumann - χ.vonNeumann) + σ.conditionalEntropy =
      ∑ u, p u * (β u).vonNeumann := by
  let ψ (i : Fin n) := if i ∈ S then η else χ
  obtain ⟨χn, hχ, eχ⟩ := tuple_states (n := n) (fun _ => χ)
  obtain ⟨ηn, hη, eη⟩ := tuple_states ψ
  have diff : ηn.vonNeumann - χn.vonNeumann = S.card * (η.vonNeumann - χ.vonNeumann) := by
    rw [eη, eχ, ← sum_sub_distrib]
    have term (i : Fin n) : (ψ i).vonNeumann - χ.vonNeumann =
        if i ∈ S then η.vonNeumann - χ.vonNeumann else 0 := by
      by_cases h : i ∈ S <;> simp [ψ, h]
    simp only [term, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  choose R hR act using second
  have loc (u : F) (i : Fin n) :=
    paired_recorder (Z := Z) (A := A) (decide (i ∈ S)) (R u i) (hR u i)
  choose J hJ hlocal using loc
  have tensor (u : F) := branch_isometry (pairedRows a) (pairedRows b) (J u) (hJ u)
  choose V hV _hentry ht using tensor
  rw [← diff]
  refine flagged_readout_cost σ e χn ηn β p pos one M V flags hV ?_
  intro u
  refine ht u (fun w => (p u : ℂ) * c w)
    (fun w i => (L w i ⊗ₖ H u w i) ⊗ₖ χ.matrix)
    (fun w i => (G w i ⊗ₖ T u w i) ⊗ₖ (ψ i).matrix)
    _ _ ?_ ?_ ?_
  · intro w i
    have hl := hlocal u i χ.matrix η.matrix (L w i) (G w i) (H u w i)
    simp only [decide_eq_true_eq, act] at hl
    rw [hl (first w i)]
    by_cases h : i ∈ S <;> simp [ψ, h]
  · rintro ⟨x,v⟩ ⟨y,r⟩
    change M u x y * χn.matrix v r = _
    rw [hin, hχ, mul_sum, sum_mul]
    refine sum_congr rfl fun w _ => ?_
    simp only [pairedRows, Equiv.coe_fn_mk, Matrix.kroneckerMap_apply, prod_mul_distrib,
      mul_assoc]
  · rintro ⟨x,v⟩ ⟨y,r⟩
    change (p u : ℂ) * ((β u).matrix x y * ηn.matrix v r) = _
    rw [hout, hη, sum_mul, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    simp only [pairedRows, Equiv.coe_fn_mk, Matrix.kroneckerMap_apply, prod_mul_distrib,
      mul_assoc]

end Noncomputability.Switching
end

/- Noncomputability.JointBranchCost -/
section
/-! # Comparing a masked readout with a branch of the parallel channel -/

namespace Noncomputability.Sampling
open Finset ReferencePurity
open scoped Matrix Kronecker
set_option maxHeartbeats 2700000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384

/-- A report fibre on the masked input and the parallel output of the
two instruments have exactly the same entropy after accounting for
the public flag and the exchanged atoms. The state ρ on the two arrays
is arbitrary, including entanglement across ports. -/
theorem joint_branch_cost {n : ℕ} {F K Q X T A W Z : Type}
    [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
    [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]
    [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
    [Fintype W] [Fintype Z] [DecidableEq Z] [Zero Z]
    (a : X ≃ (Fin n → A)) (b : T ≃ (Fin n → (Z × A) × Z × A))
    (p : F → ℝ) (pos : ∀ u, 0 ≤ p u) (one : ∑ u, p u = 1)
    (χ η : QIT.State A) (S : Finset (Fin n)) (g : Fin n → W → Z)
    (D : W → QIT.CMatrix A) (adj : ∀ w, (D w)ᴴ = D w) (idem : ∀ w, D w * D w = D w)
    (complete : ∑ w, D w = 1)
    (P : (Fin n → W) → QIT.CMatrix X)
    (effect : ∀ w i j, P w i j = ∏ k, D (w k) (a i k) (a j k))
    (N : QIT.CMatrix X →ₗ[ℂ] QIT.CMatrix X)
    (H : F → QIT.CMatrix X →ₗ[ℂ] QIT.CMatrix X)
    (L : Fin n → QIT.CMatrix A →ₗ[ℂ] QIT.CMatrix A)
    (R : F → Fin n → QIT.CMatrix A →ₗ[ℂ] QIT.CMatrix A)
    (left : ∀ (M : QIT.CMatrix X) (B : Fin n → QIT.CMatrix A),
      (∀ i j, M i j = ∏ k, B k (a i k) (a j k)) →
      ∀ x y, N M x y = ∏ k, L k (B k) (a x k) (a y k))
    (right : ∀ u (M : QIT.CMatrix X) (B : Fin n → QIT.CMatrix A),
      (∀ i j, M i j = ∏ k, B k (a i k) (a j k)) →
      ∀ x y, H u M x y = ∏ k, R u k (B k) (a x k) (a y k))
    (Φ : Fin n → QIT.Channel A (Z × A)) (Ψ : F → Fin n → QIT.Channel A (Z × A))
    (first : ∀ i, if i ∈ S then
      (∀ M, L i M = M.trace • η.matrix) ∧
        ∃ Λ : QIT.Channel A Z, ReportsLabel D (g i) Λ ∧
          ∀ M z w, block ((Φ i).map M) z w = (Λ.map M z w) • χ.matrix
      else (∀ w, g i w = 0) ∧
        ∀ M (z w : Z), block ((Φ i).map M) z w = if z = 0 ∧ w = 0 then L i M else 0)
    (second : ∀ u i, ∃ J : Matrix (Z × A) A ℂ, Jᴴ * J = 1 ∧
      ∀ M, J * R u i M * Jᴴ = (Ψ u i).map M)
    (β : F → QIT.Channel (X × X) T)
    (branch : ∀ u, Along (pairRows a a)
      (b.trans (Equiv.piCongrRight fun _ => Equiv.prodProdProdComm Z A Z A))
      (fun i => parallelRead (Φ i) (Ψ u i)) (β u))
    (ρ : QIT.State (X × X)) (σ : QIT.State (K × Q))
    (e : (K × Q) ≃ ((((Fin n → Z) × X) × X) × F))
    (M : F → QIT.CMatrix (((Fin n → Z) × X) × X))
    (flags : (σ.reindex e).matrix = Matrix.blockDiagonal M)
    (readout : ∀ u z t x y r s,
      let B := Matrix.of fun i j => H u (Matrix.of fun c d => ρ.matrix (i,c) (j,d)) r s
      let E := ∑ w : Fin n → W, if (fun k => g k (w k)) = z then P w else 0
      M u ((z,x),r) ((t,y),s) = (p u : ℂ) * (if z = t then N (B * E) x y else 0)) :
    σ.marginalB.vonNeumann - (-(∑ u, QIT.xlog2 (p u))) -
      S.card * (η.vonNeumann - χ.vonNeumann) + σ.conditionalEntropy =
      ∑ u, p u * ((β u).applyState ρ).vonNeumann := by
  let unit (i j : X) (k : Fin n) : QIT.CMatrix A := Matrix.single (a i k) (a j k) 1
  let front (k : Fin n) (Y : QIT.CMatrix A) : QIT.CMatrix (Z × A) :=
    Matrix.of fun i j => if i.1 = j.1 then
      (L k (Y * ∑ r, if g k r = i.1 then D r else 0)) i.2 j.2 else 0
  let c (w : (X × X) × (X × X)) := ρ.matrix w.1 w.2
  let d := pairRows (pairRows (Equiv.refl (Fin n → Z)) a) a
  refine Switching.paired_readout_cost σ e d b χ η (fun u => (β u).applyState ρ)
    p pos one M flags S c
    (fun w i => front i (unit w.1.1 w.2.1 i))
    (fun w i => (Φ i).map (unit w.1.1 w.2.1 i))
    (fun u w i => R u i (unit w.1.2 w.2.2 i))
    (fun u w i => (Ψ u i).map (unit w.1.2 w.2.2 i)) ?_ ?_ ?_ ?_
  · intro w i
    have h := first_recorder (decide (i ∈ S)) D (g i) adj idem complete (L i) χ η
      (Φ i) (by simpa only [decide_eq_true_eq] using first i) (unit w.1.1 w.2.1 i)
    simpa only [decide_eq_true_eq] using h
  · intro u i
    obtain ⟨J, iso, act⟩ := second u i
    exact ⟨J, iso, fun w => act (unit w.1.2 w.2.2 i)⟩
  · rintro u ⟨⟨z,x⟩,r⟩ ⟨⟨t,y⟩,s⟩
    rw [readout]
    exact congrArg ((p u : ℂ) * ·) (masked_expansion a a N (H u) L (R u) left (right u)
      P (fun _ => D) effect g ρ.matrix z t x y r s)
  · intro u x y
    exact parallel_expansion (pairRows a a) b Φ (Ψ u) (β u) (branch u) ρ.matrix x y

end Noncomputability.Sampling
end

/- Noncomputability.ProvisionalBranchCost -/
section
/-! # Entropy of the provisional channel at a fixed assignment and activation -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset Graph Layout ReferencePurity RealPauli
open scoped Classical Matrix
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

variable {b m k Δ : ℕ} {C : Ports b} {p F : ℝ}

/-- The channel-side comparison takes the exact report blocks as its sole
input-dependent premise. Neither the input nor its recorded flags need
factor over the ports. -/
theorem provisional_branch_cost {J : Gates C} {valid : C.Valid p}
    {r : BellPlan m k Δ b p F} {h : OfferGraph r.n Δ}
    {up : Switching.Law r.n (3/5)} {act sw : Switching.Law r.n p}
    (P : Provisional J valid r h up act sw) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Mask.Dual (Mask.portWidths (widths b) r.n) → unitary (Register (Graph.total b*r.n) 1))
    (signs : Mask.ActsBySigns (Mask.portWidths (widths b) r.n)
      (Mask.flatEquiv (widths b) (physical C.control C.helper) r.n) A)
    (ρ : QIT.State (PortWord b r.n × PortWord b r.n)) (t : Assignment b r.n) (S : Masks r.n)
    (σ : QIT.State (PortRows b r.n × PortWord b r.n ×
      (Fin r.n → Mask.SwitchFlag (widths b)) × PortWord b r.n)) :
    let d := Mask.portWidths (widths b) r.n
    let U := t.1 ∪ (t.2.1 ×ˢ univ)
    let N := noiseMap A (Mask.forget d U)
    let H := fun u : Fin r.n → Mask.SwitchFlag (widths b) =>
      noiseMap A (Mask.erase d (Mask.flagEquiv (widths b) r.n (Mask.choice (widths b) C.R ∘ u)))
    let q := fun u : Fin r.n → Mask.SwitchFlag (widths b) =>
      ∏ j, Mask.switchWeight (widths b) p (u j)
    let X := PortWord b r.n
    let K := PortRows b r.n
    let Y := Fin r.n → Mask.SwitchFlag (widths b)
    (∃ (e : (K × X × Y × X) ≃ (((K × X) × X) × Y))
      (M : Y → QIT.CMatrix ((K × X) × X)),
      (σ.reindex e).matrix = Matrix.blockDiagonal M ∧
      ∀ u z v x y a c,
        let B := Matrix.of fun i j => H u (Matrix.of fun l s => ρ.matrix (i,l) (j,s)) a c
        let E := ∑ w, if message (draw t S) w = z then C.arrayProjector w else 0
        M u ((z,x),a) ((v,y),c) = (q u : ℂ) * (if z = v then N (B * E) x y else 0)) →
    σ.marginalB.vonNeumann - bits q - discardedBits t S + σ.conditionalEntropy =
      ∑ u, q u * branchEntropy P ρ t S u := by
  intro d U N H q X K Y blocks
  obtain ⟨e, M, flags, readout⟩ := blocks
  let β (u : Y) := P.branch (representative m k (activeFlags t S u))
  obtain ⟨Φ, Ψ, first, second, product⟩ :=
    gate_products (m := m) (k := k) J valid t S β (fun u => P.build _)
  let a := portRows b r.n
  let out := (pairRows (letters b r.n) (Equiv.refl (Fin r.n → Pair b))).trans
    (Equiv.piCongrRight fun _ => (Equiv.prodProdProdComm (PortData b) (Atom b)
      (PortData b) (Atom b)).symm)
  let L := fun i => noiseMap J.U (Mask.forget (widths b) (Mask.portSet U i))
  let R := fun (u : Y) i =>
    noiseMap J.V (Mask.erase (widths b) (Mask.choice (widths b) C.R (u i)))
  let g := fun i => ⇑(readWord (draw t S i).1 (draw t S i).2)
  let η := QIT.State.maximallyMixed (Atom b)
  let I := univ.filter fun i => (draw t S i).1 ≠ none
  obtain ⟨-, pos, one⟩ := Mask.switch_law (widths b) p hp hp1 r.n
  have charge : η.vonNeumann = (Graph.total b : ℝ) := by
    have card : (Fintype.card (Atom b) : ℝ) = (2:ℝ)^(Graph.total b) := by
      simp [Atom, Rows, Word, ZMod.card]
    dsimp only [η]
    rw [QIT.State.vonNeumann_maximallyMixed, card, QIT.log2, Real.log_pow,
      mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have effects (w : Rows b r.n) (i j : X) : C.arrayProjector w i j =
      ∏ k, payloadProjector C.control C.helper (w k) (a i k) (a j k) := by
    have h := C.array_factors w
      ((Mask.flatRows (Graph.total b) r.n).symm i) ((Mask.flatRows (Graph.total b) r.n).symm j)
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at h
    exact h
  have cost := joint_branch_cost a out q pos one J.χ η I g
    (payloadProjector C.control C.helper) (payload_projector_adjoint C.control C.helper)
    (fun w => by rw [payload_projector_mul, if_pos rfl]) (payload_projector_sum C.control C.helper)
    C.arrayProjector effects N H L R
    (fun B T entry => (Mask.port_noise_products (widths b) (physical C.control C.helper)
      a (fun _ _ => rfl) A signs J.U J.first B T entry).1 U)
    (fun u B T entry => (Mask.port_noise_products (widths b) (physical C.control C.helper)
      a (fun _ _ => rfl) A signs J.V J.second B T entry).2 (Mask.choice (widths b) C.R ∘ u))
    Φ Ψ first second β (fun u i j x y => product u i j x y) ρ σ e M flags readout
  rw [charge, J.pure, sub_zero] at cost
  exact cost

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.BranchReadouts -/
section
/-! # Common readouts and the exact cost of every activated branch -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset Graph Layout ReferencePurity RealPauli
open scoped Classical Matrix
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

/-- The side states work for every activation, every physical report
with the prescribed fibres, and every provisional implementation. The
input may be mixed and entangled across all ports. -/
theorem branch_readouts {b m k Δ : ℕ} {p F : ℝ}
    (C : Ports b) (valid : C.Valid p) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (r : BellPlan m k Δ b p F)
    (A : Mask.Dual (Mask.portWidths (widths b) r.n) → unitary (Register (Graph.total b*r.n) 1))
    (signs : Mask.ActsBySigns (Mask.portWidths (widths b) r.n)
      (Mask.flatEquiv (widths b) (physical C.control C.helper) r.n) A)
    (ρ : QIT.State (PortWord b r.n × PortWord b r.n)) :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
      (side : Assignment b r.n → QIT.State ((Fin r.n → Word b) × B)),
      ∀ (E : QIT.Ensemble (Rows b r.n) (PortWord b r.n))
        (R : Readouts b r.n (Assignment b r.n) (Word b) B (Rows b r.n)),
        C.Reads ρ E → R.state = side →
        (∀ t S, ∃ g, Reports E (R.input t S) g ∧ ReportFibres t S g) →
        R.LocalReadout C (Mask.switchProfile (widths b) r.n p C.R A ρ) ∧
        ∀ {J : Gates C} {h : OfferGraph r.n Δ} {up : Switching.Law r.n (3/5)}
          {act sw : Switching.Law r.n p} (P : Provisional J valid r h up act sw)
          (t : Assignment b r.n) (S : Masks r.n),
          maskEntropy C p A ρ t - discardedBits t S + (R.bits t S - R.loss t S) =
            ∑ u, (∏ j, Mask.switchWeight (widths b) p (u j)) * branchEntropy P ρ t S u := by
  let X := PortWord b r.n
  let Y := Fin r.n → Mask.SwitchFlag (widths b)
  obtain ⟨side,realize⟩ := C.joint_readouts p hp hp1 A signs
    (C.action_entropy p valid hp hp1 r.n A signs) ρ
  refine ⟨X × Y × X,inferInstance,inferInstance,side,?_⟩
  intro E R read same reports
  obtain ⟨localRead,all⟩ := realize E R read same reports
  refine ⟨localRead,?_⟩
  intro J h up act sw P t S
  obtain ⟨σ,marg,cond,blocks⟩ := all t S
  have cost := provisional_branch_cost P hp hp1 A signs ρ t S σ blocks
  rw [marg, cond] at cost
  exact cost

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.MaskRetention -/
section
/-! # The one-block retention probability before activation -/

namespace Noncomputability.Sampling.Pivot
open Switching Finset

private theorem uniform_total {X : Type} [Fintype X] [Nonempty X] (r : ℝ) :
    (∑ _ : X, r / (Fintype.card X : ℝ)) = r := by
  rw [sum_const,card_univ,nsmul_eq_mul]
  field_simp

/-- Pair a fair subset with its complement. At each port, only the
upgrade marginal enters the retention probability. -/
theorem mask_retention {b n : ℕ} (up : Switching.Law n (3/5)) (i : Fin n) (l : Graph.Site) :
    (∑ t : Assignment b n, if l ∈ firstMask t i then assignmentMass up t else 0) = 4/5 := by
  letI := hash_nonempty b
  let B := Finset (Fin n × Graph.Site)
  let f (S : B) := (if (i,l) ∈ S then (1:ℝ) else 3/5) / Fintype.card B
  have stage (S : B) :
      (∑ U, if i ∈ U ∨ (i,l) ∈ S then up.mass U / Fintype.card B else 0) = f S := by
    by_cases h : (i,l) ∈ S
    · simp only [h,or_true,if_true,← sum_div,up.one,f]
    · have distribute (U) : (if i ∈ U then up.mass U / Fintype.card B else 0) =
          (if i ∈ U then up.mass U else 0) / Fintype.card B := by
        by_cases hi : i ∈ U <;> simp [hi]
      simp only [h,or_false,distribute,← sum_div,up.marginal,f,if_false]
  have paired (S : B) : f S + f Sᶜ = (8/5:ℝ) / Fintype.card B := by
    unfold f
    rw [← add_div]
    by_cases h : (i,l) ∈ S
    · have hn : (i,l) ∉ Sᶜ := fun hc => (Finset.mem_compl.mp hc) h
      rw [if_pos h, if_neg hn]
      norm_num
    · have hc : (i,l) ∈ Sᶜ := Finset.mem_compl.mpr h
      rw [if_neg h, if_pos hc]
      norm_num
  let e : B ≃ B := ⟨fun S => Sᶜ, fun S => Sᶜ, compl_compl, compl_compl⟩
  have both : (∑ S, f S) + (∑ S, f S) = 8/5 := by
    conv_lhs => rhs; rw [← e.sum_comp f]
    rw [← sum_add_distrib]
    exact (sum_congr rfl fun S _ => paired S).trans (uniform_total _)
  calc
    _ = ∑ S, f S := by
      simp only [Fintype.sum_prod_type,firstMask,mem_filter,mem_univ,true_and,assignmentMass]
      refine sum_congr rfl fun S _ => ?_
      rw [← stage]
      refine sum_congr rfl fun U _ => ?_
      by_cases h : i ∈ U ∨ (i,l) ∈ S
      · simp only [if_pos h,uniform_total,B]
      · simp only [if_neg h,sum_const_zero]
    _ = _ := by linarith only [both]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.MeanMask -/
section
/-! # Distribution and mean width of the masks after upgrades -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Switching Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

theorem assignment_width {b n : ℕ} (up : Switching.Law n (3/5)) :
    (∑ t : Assignment b n, assignmentMass up t *
      (Mask.width (Mask.portWidths (Graph.widths b) n) (t.1 ∪ (t.2.1 ×ˢ univ)) : ℝ)) =
      (4/5 : ℝ) * n * Graph.total b := by
  let d := Mask.portWidths (Graph.widths b) n
  have width (t : Assignment b n) :
      (Mask.width d (t.1 ∪ (t.2.1 ×ˢ univ)) : ℝ) =
      ∑ j, if j.2 ∈ firstMask t j.1 then (d j : ℝ) else 0 := by
    have sets : t.1 ∪ (t.2.1 ×ˢ (univ : Finset Graph.Site)) =
        univ.filter (fun j : Fin n × Graph.Site => j.2 ∈ firstMask t j.1) := by
      ext ⟨i,l⟩
      simp [firstMask, or_comm]
    rw [sets, Mask.width, Nat.cast_sum, sum_filter]
  unfold d at width
  calc
    _ = ∑ j, (4/5 : ℝ) * d j := by
      simp only [width, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← mask_retention (b := b) up j.1 j.2, sum_mul]
      simp only [ite_mul, mul_ite, mul_zero, zero_mul, d]
    _ = 4 / 5 * (Mask.width d univ : ℝ) := by rw [← mul_sum, Mask.width, Nat.cast_sum]
    _ = _ := by
      unfold d
      rw [Mask.graph_full_width, Nat.cast_mul]
      ring

private theorem uniform_mass {X : Type} [Fintype X] [Nonempty X] (r : ℝ) :
    (∑ _ : X, r / (Fintype.card X : ℝ)) = r := by
  rw [sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem assignment_profile {b n : ℕ} (up : Switching.Law n (3/5))
    (f : Finset (Fin n × Graph.Site) → ℝ) :
    (∑ t : Assignment b n, assignmentMass up t * f (t.1 ∪ (t.2.1 ×ˢ univ))) =
      (∑ S, ∑ U, up.mass U * f (S ∪ (U ×ˢ univ))) / Fintype.card (Finset (Fin n × Graph.Site)) := by
  letI := hash_nonempty b
  simp only [Fintype.sum_prod_type, assignmentMass, ← sum_mul, uniform_mass]
  simp only [div_mul_eq_mul_div, ← sum_div]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.ReadoutDPI -/
section
/-! # Local data processing for the extra readout information

Regroup `A × (P × Q)` as `(A × Q) × P`. A channel on `A` alone
decreases `I(AQ:P)` and preserves the state on `PQ`. This gives the
conditional inequality without any classicality assumption on the readout.
-/

namespace Noncomputability.Switching

variable {A P Q W : Type} [Fintype A] [DecidableEq A] [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] [Fintype W] [DecidableEq W]

/-- Processing the first register alone cannot increase `I(A:P|Q)`. -/
theorem readout_dpi (ρ : QIT.State (A × (P × Q))) (Φ : QIT.Channel A W) :
    let g := fun X : Type => (Equiv.prodCongr (Equiv.refl X) (Equiv.prodComm P Q)).trans
      (Equiv.prodAssoc X Q P).symm
    let σ := (Φ.prod (QIT.Channel.idChannel (P × Q))).applyState ρ
    (σ.reindex (g W)).condMutualInfo ≤ (ρ.reindex (g A)).condMutualInfo := by
  intro g σ
  have regroup :
      (((Φ.prod (QIT.Channel.idChannel Q)).prod (QIT.Channel.idChannel P)).applyState
        (ρ.reindex (g A))) = σ.reindex (g W) := by
    apply QIT.State.ext
    ext i j : 1
    change QIT.MatrixMap.kron (QIT.MatrixMap.kron Φ.map (QIT.Channel.idChannel Q).map)
        (QIT.Channel.idChannel P).map (ρ.reindex (g A)).matrix i j =
      QIT.MatrixMap.kron Φ.map (QIT.Channel.idChannel (P × Q)).map ρ.matrix
        ((g W).symm i) ((g W).symm j)
    rw [QIT.MatrixMap.kron_idChannel_apply_slice, QIT.MatrixMap.kron_idChannel_apply_slice]
    erw [QIT.MatrixMap.kron_idChannel_apply_slice (r := Q) Φ.map]
    rfl
  have dpi := QIT.mutualInformation_dataProcessing_local_channels_ge
    (ρ.reindex (g A)) (Φ.prod (QIT.Channel.idChannel Q)) (QIT.Channel.idChannel P)
  have side : (σ.reindex (g W)).marginalBC = (ρ.reindex (g A)).marginalBC := by
    have same : σ.marginalB = ρ.marginalB := QIT.State.marginalB_applyState_prod_id ρ Φ
    exact congrArg (fun τ => QIT.State.reindex τ (Equiv.prodComm P Q)) same
  rw [QIT.mutualInformation, QIT.mutualInformation,
    QIT.State.marginalB_applyState_prod_id, regroup] at dpi
  rw [QIT.State.condMutualInfo_eq, QIT.State.condMutualInfo_eq, side,
    QIT.State.marginalBOfABC_eq, QIT.State.marginalBOfABC_eq,
    QIT.State.marginalAB_eq_marginalA, QIT.State.marginalAB_eq_marginalA,
    ← regroup, QIT.State.marginalA_applyState_prod_id,
    QIT.State.marginalB_applyState_prod_id, regroup]
  rw [← regroup, QIT.State.marginalA_applyState_prod_id, regroup] at dpi
  linarith

/-- The information in the readout about both registers, less its
information about `Q` alone, is bounded by the pre-readout `I(A:P|Q)`. -/
theorem readout_extra (ρ : QIT.State (A × (P × Q))) (Φ : QIT.Channel A W) :
    let g := fun X : Type => (Equiv.prodCongr (Equiv.refl X) (Equiv.prodComm P Q)).trans
      (Equiv.prodAssoc X Q P).symm
    let σ := (Φ.prod (QIT.Channel.idChannel (P × Q))).applyState ρ
    (σ.marginalA.vonNeumann - σ.conditionalEntropy) -
      (σ.marginalA.vonNeumann - (σ.reindex (g W)).marginalA.conditionalEntropy) ≤
      (ρ.reindex (g A)).condMutualInfo := by
  intro g σ
  refine le_trans (b := (σ.reindex (g W)).condMutualInfo) ?_ (readout_dpi ρ Φ)
  have side : (σ.reindex (g W)).marginalBC =
      σ.marginalB.reindex (Equiv.prodComm P Q) := by rfl
  rw [QIT.State.condMutualInfo_eq, side, QIT.State.vonNeumann_reindex,
    QIT.State.vonNeumann_reindex, QIT.State.marginalBOfABC_eq,
    QIT.State.marginalAB_eq_marginalA, QIT.State.conditionalEntropy_eq,
    QIT.State.conditionalEntropy_eq]
  exact le_of_eq (by ring)

end Noncomputability.Switching
end

/- Noncomputability.OutcomeMeasurement -/
section
/-! # Measurement of the physical payload in the original state -/

namespace Noncomputability.Layout.Ports
open Graph RealPauli Survival Finset
open scoped Matrix Kronecker ComplexOrder

/-- An observable constant on each sector has expectation equal to its
eigenvalues averaged against the sector masses of the input. -/
private theorem sector_expectation {A I J : Type} [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (P : I × J ≃ A)
    (U : unitary (Matrix (I × J) (I × J) ℂ)) (ρ : QIT.State A) (O : Matrix A A ℂ)
    (f : I → ℂ) (diag : U.val * O.submatrix P P * U.valᴴ =
      Matrix.diagonal f ⊗ₖ (1 : Matrix J J ℂ)) :
    (ρ.matrix * O).trace = ∑ y, ((∑ j : J,
      ((U.val * ρ.matrix.submatrix P P * U.valᴴ) (y,j) (y,j)).re : ℝ) : ℂ) * f y := by
  let X := U.val * ρ.matrix.submatrix P P * U.valᴴ
  have pos : X.PosSemidef := (ρ.pos.submatrix P).mul_mul_conjTranspose_same U.val
  have real_diag (z) : ((X z z).re : ℂ) = X z z :=
    Complex.ext rfl (Complex.nonneg_iff.mp (pos.diag_nonneg (i := z))).2
  have unit : U.valᴴ * U.val = 1 := U.property.1
  have rotate : (ρ.matrix * O).trace = (X * (Matrix.diagonal f ⊗ₖ (1 : Matrix J J ℂ))).trace := by
    rw [← diag]
    have prod : X * (U.val * O.submatrix P P * U.valᴴ) =
        U.val * (ρ.matrix.submatrix P P * (U.valᴴ * U.val) * O.submatrix P P) * U.valᴴ := by
      simp only [X, Matrix.mul_assoc]
    rw [prod, unit, Matrix.mul_one, Matrix.trace_mul_cycle, unit, Matrix.one_mul,
      Matrix.submatrix_mul_equiv]
    exact (P.sum_comp fun z => (ρ.matrix * O) z z).symm
  change (ρ.matrix * O).trace = ∑ y, ((∑ j, (X (y,j) (y,j)).re : ℝ) : ℂ) * f y
  rw [rotate, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Matrix.mul_diagonal,
    mul_one, Complex.ofReal_sum, real_diag, sum_mul]

/-- The Fourier definition of the full array gives exactly the Born
probabilities in a fixed joint eigenbasis of the payload shifts. -/
theorem outcome_measurement {b n : ℕ} (C : Ports b) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
      (P : Rows b n × J ≃ Rows (Graph.total b*n) 1)
      (U : unitary (Matrix (Rows b n × J) (Rows b n × J) ℂ)),
      (∀ v : Rows b n,
        U.val * (Noncomputability.RealPauli.W (Control.payloadMap C.control C.helper n (v,0))).submatrix P P * U.valᴴ =
          Matrix.diagonal (fun y : Rows b n => sign (parity (v,y))) ⊗ₖ (1 : Matrix J J ℂ)) ∧
      ∀ (ρ : QIT.State (Rows (Graph.total b*n) 1)) (y : Rows b n),
        C.outcomes ρ y = ∑ j : J, ((U.val * ρ.matrix.submatrix P P * U.valᴴ) (y,j) (y,j)).re := by
  obtain ⟨J, fJ, dJ, nJ, P, U, diag⟩ := Control.payload_sectors C.control C.helper n
  refine ⟨J, fJ, dJ, nJ, P, U, diag, fun ρ y => ?_⟩
  let q (z : Rows b n) := ∑ j : J, ((U.val * ρ.matrix.submatrix P P * U.valᴴ) (z,j) (z,j)).re
  exact (Control.payload_inversion q (C.moment ρ)
    (fun v => sector_expectation P U ρ _ _ (diag v)) y).symm

end Noncomputability.Layout.Ports
end

/- Noncomputability.CoarseEnsemble -/
section
/-! # Coarse graining the classical index of a quantum ensemble -/

namespace Noncomputability.ReferencePurity

/-- Grouping the labels preserves the average state. The weighted matrix
identity also holds for outcomes of probability zero. -/
theorem coarse_ensemble {X M B : Type} [Fintype X] [DecidableEq X] [Fintype M]
    [DecidableEq M] [Fintype B] [DecidableEq B] [Nonempty B]
    (E : QIT.Ensemble X B) (f : X → M) :
    ∃ F : QIT.Ensemble M B, F.averageState = E.averageState ∧
      (∀ m, (F.probs m : ℝ) = ∑ x, if f x = m then (E.probs x : ℝ) else 0) ∧
      ∀ m, (F.probs m : ℝ) • (F.states m).matrix =
        ∑ x, if f x = m then (E.probs x : ℝ) • (E.states x).matrix else 0 := by
  obtain ⟨F,avg,prob,blocks⟩ := coarse_blocks E.cqState f
  refine ⟨F, avg.trans E.cqState_marginalB_eq_averageState, ?_, ?_⟩
  · intro m
    rw [prob]
    simp only [QIT.State.marginalA_matrix, QIT.Ensemble.partialTraceB_cqState,
      Matrix.diagonal_apply_eq, Complex.ofReal_re]
  · have diag (x : X) : block E.cqState.matrix x x = (E.probs x : ℝ) • (E.states x).matrix := by
      refine (QIT.Classical.cqState_block_self E x).trans ?_
      ext i j : 1
      rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    intro m
    simp only [blocks, diag]

end Noncomputability.ReferencePurity
end

/- Noncomputability.BalancedLaw -/
section
/-! # Shannon entropy deficits under maps with equal fibers -/

namespace Noncomputability.Control
open Finset Nonadditivity

private theorem observation_bound {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] (q : X → ℝ) (nonneg : ∀ x, 0 ≤ q x) (one : ∑ x, q x = 1) (f : X → Y) :
    bits (law q f) ≤ QIT.log2 (Fintype.card Y) := by
  have pos (y) : 0 ≤ law q f y := sum_nonneg fun x _ => ite_nonneg (nonneg x) le_rfl
  have mass : ∑ y, law q f y = 1 := by
    unfold law
    rw [sum_comm]
    simpa using one
  rw [QIT.log2, le_div_iff₀ (Real.log_pos one_lt_two), bits, FlagEntropy.shannon_bits_to_nats]
  exact Entropy.shannon_le_log_card _ pos mass

/-- A balanced observation cannot increase the deficit from uniform entropy.
Number each fiber by the same auxiliary set. The observation and this auxiliary
index together recover the sample, so subadditivity bounds the entropy loss. -/
theorem balanced_deficit {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    [Nonempty X] [Nonempty Y] (q : X → ℝ) (nonneg : ∀ x, 0 ≤ q x)
    (one : ∑ x, q x = 1) (f : X → Y)
    (equal : ∀ y z, (univ.filter (fun x => f x = y)).card =
      (univ.filter (fun x => f x = z)).card) :
    let r := fun y => ∑ x, if f x = y then q x else 0
    bits r ≤ QIT.log2 (Fintype.card Y) ∧
    QIT.log2 (Fintype.card Y) - bits r ≤ QIT.log2 (Fintype.card X) - bits q := by
  classical
  refine ⟨observation_bound q nonneg one f, ?_⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let C := {x // f x = f x₀}
  letI : Nonempty C := ⟨⟨x₀,rfl⟩⟩
  let index (y : Y) : {x // f x = y} ≃ C := Fintype.equivOfCardEq (by
    unfold C
    rw [Fintype.card_subtype, Fintype.card_subtype, equal y (f x₀)])
  let e : X ≃ Y × C := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight index).trans (Equiv.sigmaEquivProd Y C))
  let g (x : X) := (e x).2
  have h := shared_info q nonneg one f g (fun _ => ()) (fun _ => ()) (fun _ => ())
    (fun _ => rfl) (fun _ => rfl) e.injective
  have trivial : bits (law q (fun _ => ())) = 0 := by
    simp [bits, law, one, QIT.xlog2, QIT.log2]
  rw [trivial, zero_add] at h
  have size : QIT.log2 (Fintype.card X) =
      QIT.log2 (Fintype.card Y) + QIT.log2 (Fintype.card C) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, QIT.log2, QIT.log2, QIT.log2,
      Real.log_mul (by positivity) (by positivity), add_div]
  change QIT.log2 (Fintype.card Y) - bits (law q f) ≤ _
  linarith only [size, h, observation_bound q nonneg one g]

end Noncomputability.Control
end

/- Noncomputability.EncodedLaw -/
section
/-! # Equal-fiber observations encoded in a common alphabet -/
namespace Noncomputability.Control
open Finset

variable {X Y M : Type} [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype M] [DecidableEq M]

/-- An injective encoding and the original observation determine each other. -/
theorem encoded_bits (q : X → ℝ) (nonneg : ∀ x, 0 ≤ q x) (one : ∑ x, q x = 1)
    (f : X → Y) (e : Y ↪ M) :
    bits (law q (fun x => e (f x))) = bits (law q f) := by
  apply le_antisymm
  · exact determined_bits q nonneg one _ _ fun _ _ h => congrArg e h
  · exact determined_bits q nonneg one _ _ fun _ _ h => e.injective h

/-- The entropy bound uses the size of the observed alphabet, even when
its symbols are reported in a larger common alphabet. -/
theorem encoded_deficit [Nonempty X] [Nonempty Y]
    (q : X → ℝ) (nonneg : ∀ x, 0 ≤ q x) (one : ∑ x, q x = 1) (f : X → Y)
    (equal : ∀ y z, (univ.filter (fun x => f x = y)).card =
      (univ.filter (fun x => f x = z)).card) (e : Y ↪ M) :
    let r := fun m => ∑ x, if e (f x) = m then q x else 0
    bits r ≤ QIT.log2 (Fintype.card Y) ∧
    QIT.log2 (Fintype.card Y) - bits r ≤ QIT.log2 (Fintype.card X) - bits q := by
  have eq := encoded_bits q nonneg one f e
  unfold law at eq
  dsimp only
  rw [eq]
  exact balanced_deficit q nonneg one f equal

end Noncomputability.Control
end

/- Noncomputability.LinearObservations -/
section
/-! # Combining surjective observations on selected payload words -/

namespace Noncomputability.Control
open Sharing Survival Finset

/-- Translation by a preimage of the difference pairs the two fibers. -/
theorem surjective_fibers {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X]
    [DecidableEq Y] (f : X →+ Y) (onto : Function.Surjective f) (y z : Y) :
    (univ.filter (fun x => f x = y)).card = (univ.filter (fun x => f x = z)).card := by
  obtain ⟨t,ht⟩ := onto (z - y)
  refine card_equiv (Equiv.addRight t) fun x => ?_
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight, map_add, ht]
  rw [← eq_sub_iff_add_eq, sub_sub_cancel]

/-- Concatenate the selected outputs into one word. The order of its bits
does not affect which inputs are distinguished by the observation. -/
theorem observe_words {b n : ℕ} (r : Fin n → ℕ)
    (h : ∀ i, Word b →+ Word (r i)) (onto : ∀ i, Function.Surjective (h i))
    (S : Finset (Fin n)) :
    ∃ f : Rows b n →+ Word (∑ i ∈ S, r i), Function.Surjective f ∧
      ∀ x y, f x = f y ↔ ∀ i ∈ S, h i (x i) = h i (y i) := by
  let e : (Σ i : ↥S, Fin (r i)) ≃ Fin (∑ i ∈ S, r i) := Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    exact sum_attach S r)
  let f : Rows b n →+ Word (∑ i ∈ S, r i) :=
    { toFun := fun x z => h (e.symm z).1 (x (e.symm z).1) (e.symm z).2
      map_zero' := by funext z; simp
      map_add' := by intro x y; funext z; simp }
  have bit (x) (i : ↥S) (j : Fin (r i)) : f x (e ⟨i,j⟩) = h i (x i) j :=
    congrArg (fun t : Σ i : ↥S, Fin (r i) => h t.1 (x t.1) t.2) (e.symm_apply_apply ⟨i,j⟩)
  refine ⟨f, ?_, ?_⟩
  · intro y
    choose x hx using fun i : ↥S => onto i (fun j => y (e ⟨i,j⟩))
    refine ⟨fun i => if hi : i ∈ S then x ⟨i,hi⟩ else 0, ?_⟩
    funext z
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective z
    rw [bit, dif_pos i.property]
    exact congrFun (hx i) j
  · intro x y
    constructor
    · intro eq i hi
      funext j
      simpa only [bit] using congrFun eq (e ⟨⟨i,hi⟩,j⟩)
    · intro eq
      funext z
      obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective z
      rw [bit, bit, eq i i.property]

end Noncomputability.Control
end

/- Noncomputability.ArrayDeficit -/
section
/-! # Marginal entropy deficits of the physical readout -/

namespace Noncomputability.Layout.Ports
open Graph RealPauli ReferencePurity Survival
open scoped Classical

variable {b n : ℕ} (C : Ports b)

/-- After a twirl the state has at least its original entropy. Whenever
the unread dimensions are mixed spectators, only the observed bits can
contribute to the remaining deficit. -/
private theorem readout_deficit (ρ : QIT.State (Rows (Graph.total b*n) 1))
    {H : AddSubgroup (Mask.Dual (Mask.portWidths (widths b) n))} {a h : ℝ}
    (output : ∀ A : Mask.Dual (Mask.portWidths (widths b) n) →
        unitary (Register (Graph.total b*n) 1),
      Mask.ActsBySigns (Mask.portWidths (widths b) n)
        (Mask.flatEquiv (widths b) (physical C.control C.helper) n) A →
      (twirlState A H (ρ.reindex (Equiv.uniqueProd _ Unit).symm)).vonNeumann =
        h + (((Graph.total b*n : ℕ) : ℝ) - a)) :
    a - h ≤ ((Graph.total b*n : ℕ) : ℝ) - ρ.vonNeumann := by
  let d := Mask.portWidths (widths b) n
  let e := Mask.flatEquiv (widths b) (physical C.control C.helper) n
  let τ := ρ.reindex (Equiv.uniqueProd _ Unit).symm
  obtain ⟨A, act⟩ := Mask.displacements d e
  have inc := (Mask.reference_laws d e A act τ).1 (show ⊥ ≤ H from bot_le)
  have low := (Mask.reference_ends d e A act τ).1
  change (twirlState A ⊥ τ).vonNeumann ≤ (twirlState A H τ).vonNeumann at inc
  rw [low] at inc
  unfold τ at inc
  rw [QIT.State.vonNeumann_reindex, output A act] at inc
  linarith only [inc]

variable (p : ℝ) (valid : C.Valid p)
include valid

/-- The entropy deficit of any selected subarray is bounded by the
deficit of the full quantum input. -/
theorem restricted_deficit (S : Finset (Fin n)) (ρ : QIT.State (Rows (Graph.total b*n) 1)) :
    (b : ℝ)*S.card - Control.bits (C.restricted ρ S) ≤
      ((Graph.total b*n : ℕ) : ℝ) - ρ.vonNeumann :=
  C.readout_deficit ρ (fun A act => C.restricted_entropy p valid A act S ρ)

/-- The same estimate for the joint law in its original port order. -/
theorem outcomes_deficit (ρ : QIT.State (Rows (Graph.total b*n) 1)) :
    (b : ℝ)*n - Control.bits (C.outcomes ρ) ≤
      ((Graph.total b*n : ℕ) : ℝ) - ρ.vonNeumann :=
  C.readout_deficit ρ (fun A act => (C.outcomes_law p valid A act ρ).2.2.1)

end Noncomputability.Layout.Ports
end

/- Noncomputability.FirstMeasurement -/
section
/-! # First-side payload measurement followed by any surjective linear observation -/
namespace Noncomputability.Layout.Ports
open Graph RealPauli ReferencePurity Control Sharing Finset
open scoped Matrix Kronecker Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000

variable {b n : ℕ} (C : Ports b)

/-- Use one measurement for all subsequent choices of subset and hash.
The second register may be entangled with the entire first input. -/
theorem first_measurement (ρ : QIT.State (PortWord b n × PortWord b n)) :
    ∃ E : QIT.Ensemble (Survival.Rows b n) (PortWord b n), C.Reads ρ E := by
  obtain ⟨J,fJ,dJ,nJ,P,U,basis,prob⟩ := C.outcome_measurement (n := n)
  obtain ⟨E,avg,mass,blocks⟩ := measured_ensemble P U ρ Prod.fst
  refine ⟨E,avg,?_,J,fJ,dJ,nJ,P,U,basis,?_⟩
  · intro x
    rw [mass,prob,Fintype.sum_prod_type,Finset.sum_comm]
    simp
  · intro L R x
    rw [blocks,Fintype.sum_prod_type]
    simp [L,R]

private theorem word_bits (b n : ℕ) :
    QIT.log2 (Fintype.card (Survival.Rows b n)) = (b : ℝ)*n := by
  have dim : (Fintype.card (Survival.Rows b n) : ℝ) = (2:ℝ)^(b*n) := by
    simp [Survival.Rows, Word, ZMod.card, pow_mul]
  rw [QIT.log2, dim, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne',
    Nat.cast_mul]

/-- Report any surjective binary linear image, with an injective encoding
into a common label alphabet. Its entropy deficit is at most that of the
first marginal. The second marginal is preserved exactly. -/
theorem linear_report (p : ℝ) (valid : C.Valid p)
    (ρ : QIT.State (PortWord b n × PortWord b n))
    (E : QIT.Ensemble (Survival.Rows b n) (PortWord b n)) (read : C.Reads ρ E)
    {M : Type} [Fintype M] [DecidableEq M] {k : ℕ}
    (f : Survival.Rows b n →+ Word k) (onto : Function.Surjective f) (e : Word k ↪ M) :
    ∃ F : QIT.Ensemble M (PortWord b n), Reports E F (fun x => e (f x)) ∧
      F.averageState = ρ.marginalB ∧
      let H := -(∑ x, QIT.xlog2 (F.probs x : ℝ))
      H ≤ k ∧ (k : ℝ) - H ≤ ((total b*n : ℕ) : ℝ) - ρ.marginalA.vonNeumann := by
  obtain ⟨F,avg,mass,states⟩ := coarse_ensemble E (fun x => e (f x))
  refine ⟨F,⟨avg,mass,states⟩,avg.trans read.1,?_⟩
  have one : ∑ x, (E.probs x : ℝ) = 1 := by exact_mod_cast E.weights_sum
  have bounds := encoded_deficit (fun x => (E.probs x : ℝ)) (fun _ => NNReal.coe_nonneg _)
    one f (surjective_fibers f onto) e
  have size : QIT.log2 (Fintype.card (Word k)) = (k : ℝ) := by
    have dim : (Fintype.card (Word k) : ℝ) = (2:ℝ)^k := by simp [Word,ZMod.card]
    rw [QIT.log2, dim, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  dsimp only at bounds
  simp only [← mass, size, word_bits] at bounds
  have eq : (fun x => (E.probs x : ℝ)) = C.outcomes ρ.marginalA := funext read.2.1
  rw [eq] at bounds
  exact ⟨bounds.1, bounds.2.trans (C.outcomes_deficit p valid ρ.marginalA)⟩

end Noncomputability.Layout.Ports
end

/- Noncomputability.ObservationFamily -/
section
/-! # Subtuples of a single family of first-side observations

A width of zero denotes an omitted port. The identity and any surjective
binary hash give the raw and hashed cases. Each subtuple is coded in the
same finite alphabet, allowing zero-probability labels.
-/
namespace Noncomputability.Layout.Ports
open Nonadditivity Channels FlagEntropy Graph Control Sharing Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

variable {b n : ℕ} (C : Ports b) (p : ℝ) (valid : C.Valid p)
include valid

/-- Report all selected hashes and no other information. The equivalence
of fibers is independent of how the output word is encoded. -/
theorem subtuple (ρ : QIT.State (PortWord b n × PortWord b n))
    (E : QIT.Ensemble (Survival.Rows b n) (PortWord b n)) (read : C.Reads ρ E)
    (r : Fin n → ℕ) (h : ∀ i, Word b →+ Word (r i))
    (onto : ∀ i, Function.Surjective (h i)) (S : Finset (Fin n)) :
    ∃ (F : QIT.Ensemble (Survival.Rows b n) (PortWord b n)) (g : Survival.Rows b n → Survival.Rows b n),
      Reports E F g ∧ (∀ x y, g x = g y ↔ ∀ i ∈ S, h i (x i) = h i (y i)) ∧
      F.averageState = ρ.marginalB ∧
      let H := -(∑ x, QIT.xlog2 (F.probs x : ℝ))
      H ≤ (∑ i ∈ S, (r i : ℝ)) ∧ (∑ i ∈ S, (r i : ℝ)) - H ≤
        ((total b*n : ℕ) : ℝ) - ρ.marginalA.vonNeumann := by
  obtain ⟨f,hf,kernel⟩ := observe_words r h onto S
  obtain ⟨a,ha⟩ := hf.hasRightInverse
  let e : Word (∑ i ∈ S, r i) ↪ Survival.Rows b n := ⟨a,ha.injective⟩
  obtain ⟨F,report,avg,bounds⟩ := C.linear_report p valid ρ E read f hf e
  refine ⟨F,fun x => e (f x),report,fun x y => e.injective.eq_iff.trans (kernel x y),avg,?_⟩
  simpa only [Nat.cast_sum] using bounds

/-- Three of the four readout inequalities hold simultaneously for
every subtuple, for every preassignment of the hashes and for any
joint pure input. Only the side information comparison is left as a
hypothesis in the implication to Conditions. -/
theorem observation_family
    (v : Mask.PairRows (total b*n) 1 → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)
    {T D B : Type} [Fintype T] [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
    (q : T → ℝ) (nonneg : ∀ t, 0 ≤ q t) (one : ∑ t, q t = 1)
    (r : T → Fin n → ℕ) (h : ∀ t i, Word b →+ Word (r t i))
    (onto : ∀ t i, Function.Surjective (h t i)) (side : T → QIT.State ((Fin n → D) × B)) :
    let ρ := toState (pureState v hv)
    let Δ := ((total b*n : ℕ) : ℝ) - ρ.marginalA.vonNeumann
    ∃ (E : QIT.Ensemble (Survival.Rows b n) (PortWord b n))
      (R : Readouts b n T D B (Survival.Rows b n)), C.Reads ρ E ∧
      R.q = q ∧ R.width = (fun t i => (r t i : ℝ)) ∧ R.state = side ∧
      (∀ t S, ∃ g, Reports E (R.input t S) g ∧
        ∀ x y, g x = g y ↔ ∀ i ∈ S, h t i (x i) = h t i (y i)) ∧
      (∀ t S, (R.input t S).averageState = ρ.marginalB) ∧
      (∀ t S, R.labelEntropy t S ≤ R.bits t S) ∧
      (∀ t S, R.bits t S - R.labelEntropy t S ≤ Δ) ∧
      ∀ slack, (∀ t S, R.loss t S - (R.bits t S - R.labelEntropy t S) ≤ R.info C t S + slack) →
        R.Conditions C Δ slack := by
  intro ρ Δ
  obtain ⟨E,read⟩ := C.first_measurement ρ
  have pick := fun t S => C.subtuple p valid ρ E read (r t) (h t) (onto t) S
  choose input g good using pick
  let R : Readouts b n T D B (Survival.Rows b n) :=
    ⟨q,nonneg,one,fun t i => r t i,side,input⟩
  have avg (t S) : (R.input t S).averageState = ρ.marginalB := (good t S).2.2.1
  have size (t S) : R.labelEntropy t S ≤ R.bits t S := (good t S).2.2.2.1
  have uniform (t S) : R.bits t S - R.labelEntropy t S ≤ Δ := (good t S).2.2.2.2
  refine ⟨E,R,read,rfl,rfl,rfl,fun t S => ⟨g t S,(good t S).1,(good t S).2.1⟩,
    avg,size,uniform,fun slack extra => ⟨?_,size,uniform,extra⟩⟩
  intro t S
  have eq : ρ.marginalB = (ρ.reindex (Equiv.prodComm _ _)).marginalA := by
    apply QIT.State.ext
    rfl
  rw [avg, eq]
  exact le_of_eq (congrArg (fun z => ((total b*n : ℕ) : ℝ) - z) (Mask.pure_sides v hv))

end Noncomputability.Layout.Ports
end

/- Noncomputability.ReadoutDeficit -/
section
/-!
# Supermodularity of the conditional readout deficit

For two subsets, combine the intersection and the entire side register
into the conditioning system. Strong subadditivity then compares the
two differences. The argument applies to every joint state.
-/
noncomputable section
namespace Noncomputability.Switching
open Cyclic Finset QIT

section FourSystems
variable {A B C F : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype F] [DecidableEq F]

private def middle (A B C F : Type) : ((A × B) × C) × F ≃ B × A × C × F where
  toFun x := (x.1.1.2,x.1.1.1,x.1.2,x.2)
  invFun x := (((x.2.1,x.1),x.2.2.1),x.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def lastPair (A B C F : Type) : ((A × B) × C) × F ≃ (B × C) × A × F where
  toFun x := ((x.1.1.2,x.1.2),x.1.1.1,x.2)
  invFun x := (((x.2.1,x.1.1),x.1.2),x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Discard F and apply strong subadditivity conditioned on B. -/
private theorem four_systems (ρ : QIT.State (((A × B) × C) × F)) :
    (ρ.reindex (middle A B C F)).marginalA.vonNeumann + ρ.marginalA.vonNeumann ≤
      (ρ.reindex (Equiv.prodAssoc (A × B) C F)).marginalA.vonNeumann +
      (ρ.reindex (lastPair A B C F)).marginalA.vonNeumann := by
  have b : (ρ.reindex (middle A B C F)).marginalA = ρ.marginalA.marginalBOfABC := by
    apply QIT.State.ext
    ext i j
    simp [QIT.State.marginalBOfABC, QIT.State.marginalAB, QIT.State.marginalA,
      QIT.State.marginalB, QIT.State.reindex, middle, partialTraceA,
      partialTraceB, Fintype.sum_prod_type]
  have ab : (ρ.reindex (Equiv.prodAssoc (A × B) C F)).marginalA =
      ρ.marginalA.marginalAB := by
    apply QIT.State.ext
    ext i j
    simp [QIT.State.marginalAB, QIT.State.marginalA, QIT.State.reindex,
      partialTraceB, Fintype.sum_prod_type]
  have bc : (ρ.reindex (lastPair A B C F)).marginalA = ρ.marginalA.marginalBC := by
    apply QIT.State.ext
    ext i j
    simp [QIT.State.marginalA, QIT.State.marginalBC, QIT.State.reindex,
      lastPair, partialTraceB, Fintype.sum_prod_type]
  rw [b,ab,bc]
  have h := ρ.marginalA.condMutualInfo_nonneg
  rw [QIT.State.condMutualInfo_eq] at h
  linarith only [h]

end FourSystems

variable {n : ℕ} {D B : Type} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]

private def splitWords (D : Type) (a b s : Finset (Fin n))
    (eq : a ∪ b = s) (disj : Disjoint a b) : Words D s ≃ Words D a × Words D b where
  toFun f := (fun i => f ⟨i, eq ▸ mem_union_left b i.property⟩,
    fun i => f ⟨i, eq ▸ mem_union_right a i.property⟩)
  invFun p i := if h : i.val ∈ a then p.1 ⟨i,h⟩
    else p.2 ⟨i,(mem_union.mp (eq.symm ▸ i.property : i.val ∈ a ∪ b)).resolve_left h⟩
  left_inv f := by funext i; simp
  right_inv p := by
    apply Prod.ext <;> funext i
    · simp [i.property]
    · simp [Finset.disjoint_left.mp disj.symm i.property]

private def withLeft (B : Type) {I X Y : Type} (g : I ≃ X × Y) :
    I × B ≃ (X × B) × Y where
  toFun x := (((g x.1).1,x.2),(g x.1).2)
  invFun y := (g.symm (y.1.1,y.2),y.1.2)
  left_inv x := by simp
  right_inv y := by simp

private theorem regroup {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (ρ : QIT.State ((Fin n → D) × B)) (s : Finset (Fin n))
    (g : ((Fin n → D) × B) ≃ X × Y) (e : Words D s × B ≃ X) (f : Words D sᶜ ≃ Y)
    (h : ∀ x, g x = (e ((readoutCut D B s x).1), f ((readoutCut D B s x).2))) :
    (readoutState ρ s).vonNeumann = (ρ.reindex g).marginalA.vonNeumann := by
  have eq : ρ.reindex g =
      (ρ.reindex (readoutCut D B s)).reindex (e.prodCongr f) := by
    rw [show g = (readoutCut D B s).trans (e.prodCongr f) from Equiv.ext h]
    apply QIT.State.ext
    rfl
  rw [eq, QIT.State.marginalA_reindex_prodCongr, QIT.State.vonNeumann_reindex]
  rfl

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 1300000 in
private theorem readout_sub (ρ : QIT.State ((Fin n → D) × B)) (s t : Finset (Fin n)) :
    (readoutState ρ (s ∩ t)).vonNeumann + (readoutState ρ (s ∪ t)).vonNeumann ≤
      (readoutState ρ s).vonNeumann + (readoutState ρ t).vonNeumann := by
  let a := s \ t
  let b := s ∩ t
  let c := t \ s
  let f := (s ∪ t)ᶜ
  have hab : a ∪ b = s := by ext; simp [a,b]; tauto
  have hbc : b ∪ c = t := by ext; simp [b,c]; tauto
  have hcf : c ∪ f = sᶜ := by ext; simp [c,f]; tauto
  have haf : a ∪ f = tᶜ := by ext; simp [a,f]; tauto
  have has : a ∪ sᶜ = bᶜ := by ext; simp [a,b]; tauto
  have hsc : s ∪ c = s ∪ t := by ext; simp [c]
  have dab : Disjoint a b := by simp [Finset.disjoint_left,a,b]; tauto
  have dbc : Disjoint b c := by simp [Finset.disjoint_left,b,c]; tauto
  have dcf : Disjoint c f := by simp [Finset.disjoint_left,c,f]; tauto
  have daf : Disjoint a f := by simp [Finset.disjoint_left,a,f]; tauto
  have das : Disjoint a sᶜ := by simp [Finset.disjoint_left,a]; tauto
  have dsc : Disjoint s c := by simp [Finset.disjoint_left,c]; tauto
  let ab := ((splitWords D a b s hab dab).prodCongr (Equiv.refl B)).trans
    (Equiv.prodAssoc (Words D a) (Words D b) B)
  let bc := withLeft B (splitWords D b c t hbc dbc)
  let cf := splitWords D c f sᶜ hcf dcf
  let abc := (withLeft B (splitWords D s c (s ∪ t) hsc dsc)).trans
    (ab.prodCongr (Equiv.refl _))
  let acf := (splitWords D a sᶜ bᶜ has das).trans ((Equiv.refl _).prodCongr cf)
  let g := (readoutCut D B (s ∪ t)).trans (abc.prodCongr (Equiv.refl (Words D f)))
  let eB := middle (Words D a) (Words D b × B) (Words D c) (Words D f)
  let eAB := Equiv.prodAssoc (Words D a × (Words D b × B)) (Words D c) (Words D f)
  let eBC := lastPair (Words D a) (Words D b × B) (Words D c) (Words D f)
  have hB := regroup ρ b (g.trans eB) (Equiv.refl _) acf (fun _ => rfl)
  have hABC := regroup ρ (s ∪ t) g abc (Equiv.refl _) (fun _ => rfl)
  have hAB := regroup ρ s (g.trans eAB) ab cf (fun _ => rfl)
  have hBC := regroup ρ t (g.trans eBC) bc (splitWords D a f tᶜ haf daf) (fun _ => rfl)
  rw [hB,hABC,hAB,hBC]
  exact four_systems (ρ.reindex g)

variable (width : Fin n → ℝ) (ρ : QIT.State ((Fin n → D) × B))

theorem readout_zero : readoutDeficit width ρ ∅ = 0 := by
  simp [readoutDeficit]

theorem readout_super (U W : Finset (Fin n)) :
    readoutDeficit width ρ U + readoutDeficit width ρ W ≤
      readoutDeficit width ρ (U ∩ W) + readoutDeficit width ρ (U ∪ W) := by
  unfold readoutDeficit
  have total : (∑ i ∈ U ∪ W, width i) + (∑ i ∈ U ∩ W, width i) =
      (∑ i ∈ U, width i) + ∑ i ∈ W, width i := Finset.sum_union_inter
  linarith only [readout_sub ρ U W, total]

end Noncomputability.Switching
end
end

/- Noncomputability.Activation -/
section
/-! # Activation of preassigned readouts

At fixed choices of masks and readout widths, the deficit is supermodular
and vanishes on the empty set. Only a common marginal activation rate is
needed for the chord bound.
-/

namespace Noncomputability.Switching
open Finset

variable {n : ℕ} {p : ℝ}

theorem activation_at (w : Law n p) (d : Finset (Fin n) → ℝ) (zero : d ∅ = 0)
    (sup : ∀ U W, d U + d W ≤ d (U ∩ W) + d (U ∪ W)) :
    (∑ S, w.mass S * d S) ≤ p * d univ := by
  have sub (U W) : -d (U ∩ W) + -d (U ∪ W) ≤ -d U + -d W := by
    simpa only [← neg_add, neg_le_neg_iff] using sup U W
  have bound := Sampling.chord (fun S => -d S) sub w.mass w.nonneg w.one id p w.marginal univ
  simpa only [id_eq, univ_inter, zero, neg_zero, mul_zero, zero_add, mul_neg,
    sum_neg_distrib, neg_le_neg_iff] using bound

/-- Averaging the full deficit bound gives the activation cost in (6).
The explicit sign hypothesis also covers the empty array, where the
marginal condition on the law is vacuous. -/
theorem activation (w : Law n p) (hp : 0 ≤ p) {T : Type} [Fintype T] (q : T → ℝ)
    (nonneg : ∀ t, 0 ≤ q t) (one : ∑ t, q t = 1) (d : T → Finset (Fin n) → ℝ)
    (zero : ∀ t, d t ∅ = 0)
    (sup : ∀ t U W, d t U + d t W ≤ d t (U ∩ W) + d t (U ∪ W))
    (width : T → ℝ) (Δ K G M : ℝ) (mean : p * (∑ t, q t * width t) = M)
    (full : ∀ t, d t univ ≤ Δ + p * width t + K + 4 * (G + K)) :
    (∑ t, q t * ∑ S, w.mass S * d t S) ≤ p * M + p * (Δ + K + 4 * (G + K)) := by
  let C := Δ + K + 4 * (G + K)
  calc
    _ ≤ ∑ t, q t * (p * (p * width t + C)) := by
      refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (nonneg t)
      refine (activation_at w (d t) (zero t) (sup t)).trans (mul_le_mul_of_nonneg_left ?_ hp)
      unfold C
      linarith only [full t]
    _ = p * (p * (∑ t, q t * width t) + C * (∑ t, q t)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun _ _ => ?_
      ring
    _ = _ := by rw [mean, one, mul_one, mul_add]

end Noncomputability.Switching
end

/- Noncomputability.ReadoutScale -/
section
/-! # Scaling the readout bounds in the small-switch regime -/

namespace Noncomputability.Mask

/-- A common scale for the port count, the control cost, the input deficit
and the readout information. The switch-rate bound absorbs the term pΔ
into the absolute part of the information loss. -/
theorem readout_scale {N C p Δ H g I M : ℝ}
    (hn : 0 ≤ N) (hc : 0 ≤ C) (hp : 0 ≤ p) (small : p ≤ 1/(20*(1+C))) (hd : 0 ≤ Δ)
    (low : 40*N ≤ H+345*N) (high : 9*Δ ≤ 10*C*(H+345*N))
    (cost : (2/5)*H - (3/5)*(p*Δ + 180*(1-p)*N) -
      p*(Δ + (p*Δ + 180*(1-p)*N) + 4*(H+(p*Δ + 180*(1-p)*N))) ≤ g)
    (info : p*M - g + ((2/5)*H - (3/5)*(p*Δ + 180*(1-p)*N)) -
      Δ - 4*(H+(p*Δ + 180*(1-p)*N)) ≤ I) :
    let Ξ := g+246*N
    8*N ≤ Ξ ∧ H+345*N ≤ 5*Ξ ∧ 9*Δ ≤ 50*C*Ξ ∧ p*M - (6*C+21)*Ξ ≤ I := by
  intro Ξ
  have cap : p*(20*(1+C)) ≤ 1 := (le_div_iff₀ (by linarith only [hc])).mp small
  have p20 : 20*p ≤ 1 := by linarith only [cap, mul_nonneg hp hc]
  have nonneg : 0 ≤ H+345*N := by linarith only [low, hn]
  have loss : (8/5+5*p)*(p*Δ) ≤ 2*p*Δ := by
    linarith only [mul_le_mul_of_nonneg_right p20 (mul_nonneg hp hd), mul_nonneg hp hd]
  have base : (2/5-4*p)*(H+345*N) - 2*p*Δ ≤ Ξ := by
    unfold Ξ
    linarith only [cost, loss, mul_nonneg hp hn, mul_nonneg (mul_nonneg hp hp) hn]
  have coarse : Δ ≤ 2*C*(H+345*N) := by linarith only [high, hd]
  have scale : H+345*N ≤ 5*Ξ := by
    linarith only [base, mul_le_mul_of_nonneg_right cap nonneg, mul_le_mul_of_nonneg_left coarse hp]
  have deficit : 9*Δ ≤ 50*C*Ξ := by
    linarith only [high, mul_le_mul_of_nonneg_left scale hc]
  refine ⟨by linarith only [low, scale], scale, deficit, ?_⟩
  have pos : 0 ≤ Ξ := by linarith only [nonneg, scale]
  have pc : 20*p*C ≤ 1 := by linarith only [cap, hp]
  have switched : p*Δ ≤ Ξ/3 := by
    linarith only [mul_le_mul_of_nonneg_left deficit hp, mul_le_mul_of_nonneg_right pc pos, pos]
  have total : Δ ≤ 6*C*Ξ := by linarith only [deficit, hd]
  unfold Ξ at scale pos switched total ⊢
  linarith only [info, scale, switched, total, pos, hn, mul_nonneg hp hn]

end Noncomputability.Mask
end

/- Noncomputability.ActivatedScale -/
section
/-! # Readout scale after averaging over mask choices and activation sets -/

namespace Noncomputability.Switching
open Finset

private theorem average_split {T : Type} [Fintype T] (q : T → ℝ)
    (nonneg : ∀ t, 0 ≤ q t) (one : ∑ t, q t = 1)
    {d I : T → ℝ} {Δ k : ℝ} (bound : ∀ t, d t ≤ Δ + I t + k) :
    (∑ t, q t * d t) ≤ Δ + (∑ t, q t * I t) + k := by
  have step := sum_le_sum (s := univ) fun t _ => mul_le_mul_of_nonneg_left (bound t) (nonneg t)
  simpa only [mul_add, sum_add_distrib, ← sum_mul, one, one_mul] using step

/-- The full-set information bound controls the activated deficit. Averaging the
same pointwise split at all activation sets then bounds the information loss. -/
theorem activated_scale {n : ℕ} {p : ℝ} (w : Law n p) (hp : 0 ≤ p)
    {T : Type} [Fintype T] (q : T → ℝ) (nonneg : ∀ t, 0 ≤ q t) (one : ∑ t, q t = 1)
    (d : T → Finset (Fin n) → ℝ) (zero : ∀ t, d t ∅ = 0)
    (sup : ∀ t U W, d t U + d t W ≤ d t (U ∩ W) + d t (U ∪ W))
    (width : T → ℝ) (I : T → Finset (Fin n) → ℝ) (C Δ H M V : ℝ)
    (hc : 0 ≤ C) (small : p ≤ 1/(20*(1+C))) (hd : 0 ≤ Δ)
    (low : 40*(n:ℝ) ≤ H+345*n) (high : 9*Δ ≤ 10*C*(H+345*n))
    (upgrade : (2/5)*H - (3/5)*(p*Δ+180*(1-p)*n) ≤ V)
    (mean : p * (∑ t, q t * width t) = M)
    (info : ∀ t, I t univ ≤ p*width t + (p*Δ+180*(1-p)*n))
    (split : ∀ t S, d t S ≤ Δ + I t S + 4*(H+(p*Δ+180*(1-p)*n))) :
    let g := V + p*M - (∑ t, q t * ∑ S, w.mass S * d t S)
    let Ξ := g+246*n
    8*(n:ℝ) ≤ Ξ ∧ H+345*n ≤ 5*Ξ ∧ 9*Δ ≤ 50*C*Ξ ∧
      p*M - (6*C+21)*Ξ ≤ ∑ t, q t * ∑ S, w.mass S * I t S := by
  intro g
  have full (t) : d t univ ≤ Δ + p*width t + (p*Δ+180*(1-p)*n) +
      4*(H+(p*Δ+180*(1-p)*n)) := by
    linarith only [info t, split t univ]
  have cost := activation w hp q nonneg one d zero sup width Δ (p*Δ+180*(1-p)*n) H M mean full
  have avg := average_split q nonneg one
    (d := fun t => ∑ S, w.mass S * d t S) (I := fun t => ∑ S, w.mass S * I t S)
    (Δ := Δ) (k := 4*(H+(p*Δ+180*(1-p)*n)))
    (fun t => average_split w.mass w.nonneg w.one (d := d t) (I := I t) (split t))
  refine Mask.readout_scale (g := g) (M := M) (Nat.cast_nonneg n) hc hp small hd low high ?_ ?_
  · unfold g
    linarith only [upgrade, cost]
  · unfold g
    linarith only [upgrade, avg]

end Noncomputability.Switching
end

/- Noncomputability.JoinedScale -/
section
/-! # Averaging the conditional cycle estimate over the activated readouts -/

namespace Noncomputability.Switching
open Finset

private theorem average_step {T : Type} [Fintype T] (q : T → ℝ)
    (nonneg : ∀ t, 0 ≤ q t) (one : ∑ t, q t = 1) (I J L : T → ℝ) (p Δ c : ℝ)
    (step : ∀ t, 3*I t - 2*p*(Δ + L t) - c ≤ J t) :
    3*(∑ t, q t * I t) - 2*p*(Δ + ∑ t, q t * L t) - c ≤ ∑ t, q t * J t := by
  have shift : (∑ t, q t * (Δ + L t)) = Δ + ∑ t, q t * L t := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, one, one_mul]
  have avg := sum_le_sum (s := univ) fun t _ => mul_le_mul_of_nonneg_left (step t) (nonneg t)
  simpa only [mul_sub, mul_left_comm (q _) 3, mul_left_comm (q _) (2*p),
    sum_sub_distrib, ← mul_sum, ← sum_mul, shift, one, one_mul] using avg

/-- Equal switch marginals suffice to compute the expected activated width. -/
private theorem active_mean {n : ℕ} {p : ℝ} (w : Law n p) (r : Fin n → ℝ) :
    (∑ S, w.mass S * ∑ i ∈ S, r i) = p * ∑ i, r i := by
  have term (S : Finset (Fin n)) : w.mass S * ∑ i ∈ S, r i =
      ∑ i, (if i ∈ S then w.mass S else 0) * r i := by
    simp [mul_sum, ite_mul]
  simp_rw [term]
  rw [sum_comm]
  simp_rw [← sum_mul, w.marginal, mul_sum]

/-- The two subtracted conditional terms consume two of the three copies
of the readout contribution. The remaining losses are bounded at scale Ξ. -/
theorem joined_scale {n : ℕ} {p : ℝ} (w : Law n p) (hp : 0 ≤ p)
    {T : Type} [Fintype T] (q : T → ℝ) (nonneg : ∀ t, 0 ≤ q t) (one : ∑ t, q t = 1)
    (I J : T → Finset (Fin n) → ℝ) (width : T → Fin n → ℝ)
    (C Δ M Ξ : ℝ) (hc : 0 ≤ C) (small : p ≤ 1/(20*(1+C)))
    (many : 8*(n:ℝ) ≤ Ξ) (high : 9*Δ ≤ 50*C*Ξ)
    (info : p*M-(6*C+21)*Ξ ≤ ∑ t, q t * ∑ S, w.mass S * I t S)
    (mean : p*(∑ t, q t * ∑ i, width t i) = M)
    (step : ∀ t S, 3*I t S - 2*p*(Δ + ∑ i ∈ S, width t i) - 2*(1-p)*(180*n) ≤ J t S) :
    p*M - (18*C+109)*Ξ ≤ ∑ t, q t * ∑ S, w.mass S * J t S := by
  let L (t : T) (S : Finset (Fin n)) := ∑ i ∈ S, width t i
  have first (t) := average_step w.mass w.nonneg w.one (I t) (J t) (L t) p Δ
    (2*(1-p)*(180*n)) (step t)
  have avg := average_step q nonneg one (fun t => ∑ S, w.mass S * I t S)
    (fun t => ∑ S, w.mass S * J t S) (fun t => ∑ S, w.mass S * L t S) p Δ
    (2*(1-p)*(180*n)) first
  have total : (∑ t, q t * ∑ S, w.mass S * L t S) = M := by
    simp only [L, active_mean w, mul_left_comm (q _) p, ← mul_sum]
    exact mean
  rw [total] at avg
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have pos : 0 ≤ Ξ := by linarith only [many, hn]
  have cap : p*(20*(1+C)) ≤ 1 := (le_div_iff₀ (by linarith only [hc])).mp small
  have pc : 20*p*C ≤ 1 := by linarith only [cap, hp]
  have loss : 2*p*Δ ≤ Ξ := by
    linarith only [mul_le_mul_of_nonneg_left high hp, mul_le_mul_of_nonneg_right pc pos, pos]
  linarith only [avg, info, many, loss, mul_nonneg hp hn]

end Noncomputability.Switching
end


