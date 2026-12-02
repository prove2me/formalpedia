-- Prove2me | solution 1 for GL2QFT.Circuits.quadraticPowerProgram_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T13:51:23.002649+00:00
-- url     : https://prove2.me/submissions/b31effbd-8167-4a10-96b1-31544e4a100a

import Definitions.hex_4d.hex_1e.Def_GL2QFT_Circuits_QuadraticPowerCircuit
import Theorems.hex_6a.hex_11.Thm_GL2QFT_Circuits_quadraticPowerCircuit_correct
import Theorems.hex_b8.hex_a9.Thm_GL2QFT_Circuits_quadraticPowerCircuit_printer

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.QuadraticPowerProgram QuadraticCircuitRL QuadraticCircuitBoundsRL
namespace QuadraticCircuitUniformRL

@[simp]
lemma ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (ket i : EuclideanSpace ℂ ι) j = if i = j then 1 else 0 := by
  simp [ket, eq_comm]

lemma act_add {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    act A (ψ + φ) = act A ψ + act A φ := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_add]

lemma act_smul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (ψ : EuclideanSpace ℂ ι) :
    act A (c • ψ) = c • act A ψ := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_smul]

lemma ofLp_sum {ι κ : Type*} (s : Finset κ) (f : κ → EuclideanSpace ℂ ι) :
    WithLp.ofLp (∑ x ∈ s, f x) = ∑ x ∈ s, WithLp.ofLp (f x) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
      simp only [Finset.sum_cons]
      change WithLp.ofLp (f a) + WithLp.ofLp (∑ x ∈ s, f x) = _
      rw [ih]

lemma act_sum {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (s : Finset κ)
    (f : κ → EuclideanSpace ℂ ι) :
    act A (∑ x ∈ s, f x) = ∑ x ∈ s, act A (f x) := by
  induction s using Finset.cons_induction with
  | empty => apply WithLp.ofLp_injective; simp [act]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, act_add, ih]

lemma implements_of_act_ket_perm {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] {n : ℕ}
    (U : Matrix (Qubits n) (Qubits n) ℂ) (cin : X → Qubits n) (cout : Y → Qubits n)
    (f : X → Y) (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ x, act U (ket (cin x)) = ket (cout (f x))) :
    Implements U cin cout (permMat f) ε := by
  intro ψ
  have hembed_in : embedVec cin ψ = ∑ x : X, ψ x • ket (cin x) := by
    apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]; simp [embedVec, ket_apply, eq_comm]
  have hembed_out : embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) =
      ∑ x : X, ψ x • ket (cout (f x)) := by
    apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]
    simp only [embedVec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, ket_apply,
      Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
    calc (∑ y : Y, if cout y = q then ∑ x : X, (if y = f x then (1 : ℂ) else 0) * ψ x else 0)
        = ∑ y : Y, ∑ x : X, (if cout y = q then if y = f x then ψ x else 0 else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_; split_ifs
            · refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> simp
            · simp
      _ = ∑ x : X, ∑ y : Y, (if y = f x then if cout y = q then ψ x else 0 else 0) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            by_cases h1 : cout y = q <;> by_cases h2 : y = f x <;> simp [h1, h2]
      _ = ∑ x : X, if cout (f x) = q then ψ x else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_eq_single (f x)]
            · simp
            · intro y _ hy; simp [hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
      _ = ∑ x : X, ψ x * (if cout (f x) = q then 1 else 0) := by
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  have hact : act U (embedVec cin ψ) =
      embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) := by
    rw [hembed_in, hembed_out, act_sum]; refine Finset.sum_congr rfl fun x _ => ?_; rw [act_smul, h x]
  rw [hact, sub_self, norm_zero]; exact mul_nonneg hε (norm_nonneg ψ)

lemma size_bound (D : FieldData) (k m : ℕ) (hc : m ≤ 4000000*weight D) :
    m ≤ 32*(Nat.log 2 D.q+k+2)^32 := by
  set B := Nat.log 2 D.q+k+2
  have hB : 2 ≤ B := by omega
  have hrB : D.r ≤ B := by
    have hp2 : 2 ≤ D.p := D.hp.two_le
    have hpow : 2^D.r ≤ D.q := Nat.pow_le_pow_left hp2 D.r
    have hq0 : D.q≠0 := by have := D.one_lt_q; omega
    have hrlog : D.r ≤ Nat.log 2 D.q := by
      rw [←Nat.log2_eq_log_two]
      exact (Nat.le_log2 hq0).mpr hpow
    omega
  have hLB : D.labW ≤ 2*B := by
    have hq := Nat.lt_pow_succ_log_self (by decide : 1 < 2) D.q
    have hq2 : D.q^2 < 2^(2*Nat.log 2 D.q+2) := by
      calc D.q^2=D.q*D.q := sq D.q
        _ < 2^(Nat.log 2 D.q+1)*2^(Nat.log 2 D.q+1) := Nat.mul_lt_mul_of_lt_of_lt hq hq
        _ = _ := by rw [←Nat.pow_add]; ring_nf
    have hclog : D.labW ≤ 2*Nat.log 2 D.q+2 := (Nat.clog_le_iff_le_pow (by decide)).mpr (le_of_lt hq2)
    omega
  have hE1 : D.labW+1 ≤ 3*B := by omega
  have hL : L D ≤ 3*B := by dsimp [L]; omega
  have hr2 : D.r*D.r ≤ B^2 := by
    calc D.r*D.r ≤ B*B := Nat.mul_le_mul hrB hrB
      _ = _ := by ring
  have hL2 : L D*L D ≤ 9*B^2 := by
    calc L D*L D ≤ (3*B)*(3*B) := Nat.mul_le_mul hL hL
      _ = _ := by ring
  have hprod : weight D ≤ 27*B^5 := by
    calc weight D=(D.labW+1)*(D.r*D.r)*(L D*L D) := by dsimp [weight]; ring
      _ ≤ (3*B)*(B^2)*(9*B^2) := Nat.mul_le_mul (Nat.mul_le_mul hE1 hr2) hL2
      _ = _ := by ring
  have h32 : 108000000 ≤ 32*B^27 := by
    have hp : 2^27 ≤ B^27 := Nat.pow_le_pow_left hB 27
    norm_num at hp
    omega
  calc m ≤ 4000000*(27*B^5) := hc.trans (Nat.mul_le_mul_left _ hprod)
    _ = 108000000*B^5 := by ring
    _ ≤ (32*B^27)*B^5 := Nat.mul_le_mul_right _ h32
    _ = 32*B^32 := by rw [Nat.mul_assoc,←pow_add]

lemma pm_fit (D : FieldData) : pmI D ≤ pmW D ∧ pmB D ≤ pmW D := by
  dsimp [pmW,pmB]
  omega
lemma es_fit (D : FieldData) : esI D ≤ esW D := by
  dsimp [esW,esB]
  omega
end QuadraticCircuitUniformRL
open QuadraticCircuitUniformRL

theorem solution :
    UniformlyImplementsOn (fun _=>True) pmInCode pmOutCode (fun D=>permMat (pm D)) ∧
    UniformlyImplementsOn (fun _=>True) esCode esCode (fun D=>permMat (es D)) := by
  obtain ⟨N,buildPM,buildES,hPM,hES,hprint⟩ := quadraticPowerCircuit_printer
  constructor
  · refine ⟨fun D _=>pmW D,fun D k=>pmCircuit D (N D k),buildPM,32,hPM,?_,?_,?_⟩
    · intro D _ k
      exact (hprint D k).2.1
    · intro D _ k
      exact size_bound D k _ (quadraticPowerCircuit_correct D (N D k) (hprint D k).1).1.1
    · intro D _ k
      refine ⟨(pm_fit D).1,(pm_fit D).2,?_⟩
      exact implements_of_act_ket_perm (circUnitary (pmCircuit D (N D k)))
        (fun x : PMInput D=>padTo (pmW D) (pmInCode D x))
        (fun y : PMInput D×Pair D=>padTo (pmW D) (pmOutCode D y))
        (pm D) ((1/2 : ℝ)^k) (by positivity)
        (quadraticPowerCircuit_correct D (N D k) (hprint D k).1).1.2
  · refine ⟨fun D _=>esW D,fun D k=>esCircuit D (N D k),buildES,32,hES,?_,?_,?_⟩
    · intro D _ k
      exact (hprint D k).2.2
    · intro D _ k
      exact size_bound D k _ (quadraticPowerCircuit_correct D (N D k) (hprint D k).1).2.1
    · intro D _ k
      refine ⟨es_fit D,es_fit D,?_⟩
      exact implements_of_act_ket_perm (circUnitary (esCircuit D (N D k)))
        (fun x : ESInput D=>padTo (esW D) (esCode D x))
        (fun y : ESInput D=>padTo (esW D) (esCode D y))
        (es D) ((1/2 : ℝ)^k) (by positivity)
        (quadraticPowerCircuit_correct D (N D k) (hprint D k).1).2.2
