-- Prove2me | solution 1 for GL2QFT.Circuits.branchOutputBaseProgram_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T11:36:58.689416+00:00
-- url     : https://prove2.me/submissions/044d03fe-98f8-4a9f-8ddd-c7b682bb370f

import Definitions.hex_f3.hex_4d.Def_GL2QFT_Circuits_BranchOutputCircuit
import Theorems.hex_07.hex_1f.Thm_GL2QFT_Circuits_branchOutputCircuit_correct
import Theorems.hex_cb.hex_cf.Thm_GL2QFT_Circuits_branchOutputCircuit_printer

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.BranchOutputProgram BaseFieldProgramCoreRL BranchOutputArithmeticRL
open BranchOutputComputeRL BranchOutputCircuitRL
namespace BranchOutputUniformReductionRL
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

lemma natBits_length_le_iff {n k : ℕ} : n.bits.length ≤ k ↔ n < 2 ^ k := by
  constructor
  · intro h
    induction n using Nat.binaryRec generalizing k with
    | zero => exact Nat.two_pow_pos k
    | bit b n ih =>
      by_cases hn0 : Nat.bit b n = 0
      · rw [hn0]; exact Nat.two_pow_pos k
      · have hb_ne : ¬ (n = 0 ∧ b = false) := by rintro ⟨rfl, rfl⟩; simp [Nat.bit] at hn0
        have hbits := Nat.bits_append_bit n b (fun h0 => by subst h0; cases b <;> simp_all [Nat.bit])
        rw [hbits, List.length_cons] at h
        cases k with
        | zero => omega
        | succ k =>
          have hn : n < 2 ^ k := ih (by omega)
          rw [Nat.pow_succ', Nat.bit_val]
          cases b <;> simp <;> omega
  · intro h
    induction n using Nat.binaryRec generalizing k with
    | zero => simp
    | bit b n ih =>
      by_cases hn0 : Nat.bit b n = 0
      · rw [hn0]; simp
      · have hbits := Nat.bits_append_bit n b (fun h0 => by subst h0; cases b <;> simp_all [Nat.bit])
        cases k with
        | zero => rw [Nat.pow_zero] at h; exact absurd (Nat.lt_one_iff.mp h) hn0
        | succ k =>
          rw [hbits, List.length_cons]
          have hn : n < 2 ^ k := by
            rw [Nat.pow_succ', Nat.bit_val] at h
            cases b <;> simp at h <;> omega
          have := ih hn
          omega


lemma inWidth (D : FieldData) : 1*D.labW+(1+2*D.r*D.labW) ≤ width D := by
  dsimp [width,scratch,flag,cache,outW,inW,wordSize]; simp only [Nat.mul_assoc]; omega

lemma outWidth (D : FieldData) :
    (1*D.labW+(1+2*D.r*D.labW))+(D.labW+(D.r+1)*D.labW+(D.labW+2*D.r*D.labW)) ≤ width D := by
  have h : (D.r+1)*D.labW=D.r*D.labW+D.labW := by ring
  dsimp [width,scratch,flag,cache,outW,inW,wordSize]; rw [h]; simp only [Nat.mul_assoc]; omega

lemma size_bound (D : FieldData) (k : ℕ) {N : ℕ}
    (hc : (circuit D N).length ≤ 2928000 * (((D.q-2).bits.length+1)*D.r*D.r*D.labW*D.labW)) :
    (circuit D N).length ≤ 32*(Nat.log 2 D.q+k+2)^32 := by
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
  have hE : (D.q-2).bits.length ≤ D.labW := by
    rw [natBits_length_le_iff]
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (D.q^2)
    change D.q^2 ≤ 2^D.labW at hp
    have hq := D.one_lt_q
    have hq2 : D.q ≤ D.q^2 := Nat.le_self_pow (by decide) D.q
    omega
  have hE1 : (D.q-2).bits.length+1 ≤ 3*B := by omega
  have hr2 : D.r*D.r ≤ B^2 := by
    calc D.r*D.r ≤ B*B := Nat.mul_le_mul hrB hrB
      _ = _ := by ring
  have hL2 : D.labW*D.labW ≤ 4*B^2 := by
    calc D.labW*D.labW ≤ (2*B)*(2*B) := Nat.mul_le_mul hLB hLB
      _ = _ := by ring
  have hprod : ((D.q-2).bits.length+1)*D.r*D.r*D.labW*D.labW ≤ 12*B^5 := by
    calc ((D.q-2).bits.length+1)*D.r*D.r*D.labW*D.labW
        = ((D.q-2).bits.length+1)*(D.r*D.r)*(D.labW*D.labW) := by ring
      _ ≤ (3*B)*(B^2)*(4*B^2) := Nat.mul_le_mul (Nat.mul_le_mul hE1 hr2) hL2
      _ = _ := by ring
  have h32 : 35136000 ≤ 32*B^27 := by
    have hp : 2^27 ≤ B^27 := Nat.pow_le_pow_left hB 27
    norm_num at hp
    omega
  calc (circuit D N).length ≤ 2928000*(12*B^5) := le_trans hc (Nat.mul_le_mul_left _ hprod)
    _ = 35136000*B^5 := by ring
    _ ≤ (32*B^27)*B^5 := Nat.mul_le_mul_right _ h32
    _ = 32*B^32 := by ring

lemma perm_id {X : Type} [Fintype X] [DecidableEq X] : permMat (id : X→X)=(1 : Matrix X X ℂ) := by
  ext y x
  simp [permMat,Matrix.one_apply]

end BranchOutputUniformReductionRL
open BranchOutputUniformReductionRL

theorem solution :
    UniformlyImplementsOn (fun D=>2 < D.q) inputCode outputCode (fun _=>1) := by
  obtain ⟨N,build,hpoly,hprint⟩ := branchOutputCircuit_printer
  refine ⟨fun D _=>width D,fun D k=>circuit D (N D k),build,32,hpoly,?_,?_,?_⟩
  · intro D _ k
    exact (hprint D k).2
  · intro D hD k
    exact size_bound D k (branchOutputCircuit_correct D hD (N D k) (hprint D k).1).1
  · intro D hD k
    refine ⟨inWidth D,outWidth D,?_⟩
    have hp := implements_of_act_ket_perm (circUnitary (circuit D (N D k)))
      (fun x : Input D=>padTo (width D) (inputCode D x))
      (fun x : Input D=>padTo (width D) (outputCode D x)) id ((1/2 : ℝ)^k) (by positivity)
      (branchOutputCircuit_correct D hD (N D k) (hprint D k).1).2
    exact Eq.mp (congrArg (fun M : Matrix (Input D) (Input D) ℂ=>
      Implements (circUnitary (circuit D (N D k)))
        (fun x : Input D=>padTo (width D) (inputCode D x))
        (fun x : Input D=>padTo (width D) (outputCode D x)) M ((1/2 : ℝ)^k))
      (perm_id (X:=Input D))) hp
