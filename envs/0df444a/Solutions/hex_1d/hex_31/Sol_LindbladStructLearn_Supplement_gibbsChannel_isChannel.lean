-- Prove2me | solution 1 for LindbladStructLearn.Supplement.gibbsChannel_isChannel
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:35:26.88591+00:00
-- url     : https://prove2.me/submissions/cd19f938-9e1c-4570-9494-0839486536bf

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18


set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.refl (s : MState) : DetRun P 0 s s := ⟨fun i hi => absurd hi (by omega), rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt.comp_length (st : Stmt) (base : ℕ) : (st.comp base).length = st.len := by
  induction st generalizing base with
  | ins i => rfl
  | seq a b iha ihb => simp [Stmt.comp, Stmt.len, iha, ihb]
  | loop x y b ih => simp [Stmt.comp, Stmt.len, ih]
  | ite x y a b iha ihb => simp [Stmt.comp, Stmt.len, iha, ihb]; try ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Same.refl (s : MState) : Same s s := ⟨rfl, rfl, rfl, rfl⟩
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
lemma RegFix.refl (s : MState) (S : Finset ℕ) : RegFix s s S := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma tens_conjTranspose {n : ℕ} (a : Fin n → Op Bool) :
    (tens a)ᴴ = tens (fun i => (a i)ᴴ) := by
  ext x y
  simp [tens, Matrix.conjTranspose_apply]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma pauliMatrix_eq_tens {n : ℕ} (p : Pauli n) :
    pauliMatrix p = tens (fun i => onePauli (p i)) := rfl
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma onePauli_conjTranspose (a : Fin 4) : (onePauli a)ᴴ = onePauli a := by
  ext x y
  fin_cases a <;> cases x <;> cases y <;> simp [onePauli, Matrix.conjTranspose_apply]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliMatrix_conjTranspose (P : Pauli n) : (pauliMatrix P)ᴴ = pauliMatrix P := by
  rw [pauliMatrix_eq_tens, tens_conjTranspose]
  simp_rw [onePauli_conjTranspose]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Stmt2.comp_length (st : Stmt2) (base : ℕ) : (st.comp base).length = st.len := by
  induction st generalizing base with
  | ins i => rfl
  | seq a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]
  | loop x y b ih => simp [Stmt2.comp, Stmt2.len, ih]
  | ite x y a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]; try ring
  | iteR r a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]; try ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma loop_rule2 {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      ∃ s1 m, Exec2 b (tick s) s1 m ∧ m ≤ cost ∧ Inv (j + 1) (tick s1))
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) :
    ∀ s, Inv 0 s → ∃ sT m, Inv T sT ∧ Exec2 (.loop x y b) s (tick sT) m ∧ m ≤ T * (cost + 2) + 1 := by
  suffices H : ∀ r j, j + r = T → ∀ s, Inv j s →
      ∃ sT m, Inv T sT ∧ Exec2 (.loop x y b) s (tick sT) m ∧ m ≤ r * (cost + 2) + 1 by
    intro s hs; exact H T 0 (by ring) s hs
  intro r
  induction r with
  | zero =>
    intro j hj s hs
    simp only [add_zero] at hj; subst hj
    exact ⟨s, 1, hs, Exec2.loopDone (hend s hs), by simp⟩
  | succ r ih =>
    intro j hj s hs
    obtain ⟨hc, s1, m, hb, hm, hinv⟩ := hstep j (by omega) s hs
    obtain ⟨sT, m', hT, he, hm'⟩ := ih (j + 1) (by omega) (tick s1) hinv
    refine ⟨sT, m + m' + 2, hT, Exec2.loopStep hc hb he, ?_⟩
    nlinarith
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma Runs.loop {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      Runs b (tick s) (fun s1 => Inv (j + 1) (tick s1)) cost)
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) (s : MState) (h0 : Inv 0 s) :
    Runs (.loop x y b) s (fun s' => ∃ sT, Inv T sT ∧ s' = tick sT) (T * (cost + 2) + 1) := by
  obtain ⟨sT, m, hT, he, hm⟩ := loop_rule2 Inv T cost (fun j hj s hs => by
    obtain ⟨hc, s1, m, he, hm, hi⟩ := hstep j hj s hs
    exact ⟨hc, s1, m, he, hm, hi⟩) hend s h0
  exact ⟨tick sT, m, he, hm, sT, hT, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma FrP.refl (s : MState) (S : Set ℕ) : FrP s s S := ⟨rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
lemma tensorId_add (g h : Super I I) (x : Op (I × K)) : tensorId (g + h) x = tensorId g x + tensorId h x := by
  funext i j; simp [tensorId, add_mul, Finset.sum_add_distrib]
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
lemma tensorId_zero (x : Op (I × K)) : tensorId (0 : Super I I) x = 0 := by
  funext i j; simp [tensorId]
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
lemma isCP_add {g h : Super I I} (hg : IsCP g) (hh : IsCP h) : IsCP (g + h) := by
  intro r x hx; rw [tensorId_add]; exact (hg r x hx).add (hh r x hx)
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
lemma isCP_zero : IsCP (0 : Super I I) := by
  intro r x hx; rw [tensorId_zero]; exact PosSemidef.zero
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
lemma isCP_sum {ι : Type} (s : Finset ι) (f : ι → Super I I) (h : ∀ i ∈ s, IsCP (f i)) : IsCP (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCP_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isCP_add (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
lemma amp_mul (a : Op I) (y : Matrix (I × K) (I × K) ℂ) (u v : I × K) :
    ((amp a : Matrix (I × K) (I × K) ℂ) * y) u v = ∑ r, a u.1 r * y (r, u.2) v := by
  simp only [amp, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]; simp
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
lemma mul_amp (b : Op I) (y : Matrix (I × K) (I × K) ℂ) (u v : I × K) :
    (y * (amp b : Matrix (I × K) (I × K) ℂ)) u v = ∑ s, y u (s, v.2) * b s v.1 := by
  simp only [amp, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']; simp
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
lemma tensorId_leftRight (a b : Op I) (x : Op (I × K)) :
    tensorId (leftRight a b) x = (amp a : Matrix (I × K) (I × K) ℂ) * x * amp b := by
  funext i j
  rw [mul_amp]
  simp only [amp_mul, tensorId, leftRight, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
  ring
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
lemma amp_conjTranspose (a : Op I) : (amp (K := K) a)ᴴ = amp aᴴ := by
  funext u v; simp only [amp, conjTranspose_apply, eq_comm]; split_ifs <;> simp
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
lemma isCP_conj (a : Op I) : IsCP (leftRight a aᴴ) := by
  intro r x hx
  rw [tensorId_leftRight, ← amp_conjTranspose]
  exact hx.mul_mul_conjTranspose_same _
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix MatrixOrder
open LindbladTolerant.Testing LindbladStructLearn Matrix LindbladStructLearn.AAux
variable {n : ℕ}
lemma conjTranspose_sum {ι : Type} (s : Finset ι) (f : ι → Op (Qubits n)) :
    (∑ i ∈ s, f i)ᴴ = ∑ i ∈ s, (f i)ᴴ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, conjTranspose_add, ih]
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix MatrixOrder
open LindbladTolerant.Testing LindbladStructLearn Matrix LindbladStructLearn.AAux
variable {n : ℕ}
lemma psd_factor {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) (h : A.PosSemidef) :
    ∃ B : Matrix m m ℂ, A = Bᴴ * B := by
  have h0 : 0 ≤ A := (Matrix.nonneg_iff_posSemidef).2 h
  refine ⟨CFC.sqrt A, ?_⟩
  have hs : IsSelfAdjoint (CFC.sqrt A) := (CFC.sqrt_nonneg A).isSelfAdjoint
  rw [show (CFC.sqrt A)ᴴ = CFC.sqrt A from hs, CFC.sqrt_mul_sqrt_self A h0]
end LindbladStructLearn.CPT
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma PB.smul {X : Op (Qubits n)} {m : ℕ} {B : ℝ} (h : PB X m B) (a : ℂ) : PB (a • X) m (‖a‖ * B) := by
  obtain ⟨c, hX, hb, hs⟩ := h
  refine ⟨fun R => a * c R, ?_, ?_, ?_⟩
  · rw [hX, Finset.smul_sum]; simp [smul_smul]
  · simp only [norm_mul]; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  · intro R hR; exact hs R (right_ne_zero_of_mul hR)
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma hamOp_eq (x : HIdx n k → ℂ) : hamOp x = Complex.I • hamA x := rfl
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma hamA_conjTranspose (lam : HIdx n k → ℂ) (hlam : ∀ P, (lam P).re = 0) : (hamA lam)ᴴ = -hamA lam := by
  unfold hamA
  rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Matrix.conjTranspose_smul, pauliMatrix_conjTranspose, ← neg_smul]
  congr 1
  apply Complex.ext <;> simp [hlam Q]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m1 (k : ℕ) : (t1 k).length = PRE18a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m2 (k : ℕ) : (t2 k).length = 1 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.zero (j : ℕ) : WordRep (ι := ι) j (fun _ => 0) := ⟨fun _ => 0, fun _ => by simp⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.add {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y + G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  exact ⟨fun w => c w + d w, fun Y => by beta_reduce; rw [hc, hd, Finset.sum_add_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.neg {j : ℕ} {F : Finset ι → ℂ} (hF : WordRep j F) : WordRep j (fun Y => -F Y) := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨fun w => -c w, fun Y => by beta_reduce; rw [hc, Finset.sum_neg_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.sub {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y - G Y) := by
  have := hF.add hG.neg; simpa [sub_eq_add_neg] using this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.mul {i j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep i F) (hG : WordRep j G) :
    WordRep (i + j) (fun Y => F Y * G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  refine ⟨fun w => c (fun l => w (Fin.castAdd j l)) * d (fun l => w (Fin.natAdd i l)), fun Y => ?_⟩
  beta_reduce
  rw [hc, hd, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ => Fin.append p.1 p.2)
    (fun w _ => ((fun l => w (Fin.castAdd j l)), (fun l => w (Fin.natAdd i l)))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro l
    refine Fin.addCases (fun a => ?_) (fun b => ?_) l
    · rw [Fin.append_left]; exact hp.1 a
    · rw [Fin.append_right]; exact hp.2 b
  · intro w hw
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hw ⊢
    exact ⟨fun l => hw _, fun l => hw _⟩
  · intro p _
    ext l <;> simp
  · intro w _
    exact Fin.append_castAdd_natAdd
  · intro p _
    simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
@[simp] lemma toFinset_snoc (l : List V) (f : V) : (l ++ [f]).toFinset = insert f l.toFinset := by
  ext x; simp [or_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma applySuper_gibbs (β : ℝ) (lam : HIdx n k → ℂ) (X : Op (Qubits n)) :
    applySuper (gibbsChannel β lam) X = X.trace • WolfAreaLaw.thermalState β (hamOp lam) := by
  funext i j
  simp only [applySuper, gibbsChannel, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
  rw [mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single r]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_mem18 (s : MState) (a : ℕ) : (setpc s a).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_intMem18 (s : MState) (a : ℕ) : (setpc s a).intMem = s.intMem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_durations18 (s : MState) (a : ℕ) : (setpc s a).durations = s.durations := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Supplement
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement.H513 Matrix
variable {n k : ℕ}
lemma hamOp_conjTranspose (lam : HIdx n k → ℂ) (hlam : ∀ P, (lam P).re = 0) :
    (hamOp lam)ᴴ = hamOp lam := by
  rw [hamOp_eq, conjTranspose_smul, hamA_conjTranspose lam hlam, smul_neg, ← neg_smul]
  congr 1
  simp [Complex.ext_iff]
end LindbladStructLearn.Supplement
namespace LindbladStructLearn.Supplement
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement.H513 Matrix
variable {n k : ℕ}
lemma complex_inv_nonneg {t : ℂ} (ht : 0 ≤ t) : 0 ≤ t⁻¹ := by
  rw [Complex.nonneg_iff] at ht ⊢
  obtain ⟨h1, h2⟩ := ht
  have e : t = (t.re : ℂ) := Complex.ext rfl (by simp [← h2])
  rw [e, ← Complex.ofReal_inv]
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨inv_nonneg.2 h1, by simp⟩
end LindbladStructLearn.Supplement
namespace LindbladStructLearn.Supplement
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement.H513 Matrix
variable {n k : ℕ}
lemma thermal_density (β : ℝ) (lam : HIdx n k → ℂ) (hlam : ∀ P, (lam P).re = 0) :
    (WolfAreaLaw.thermalState β (hamOp lam)).PosSemidef ∧
      (WolfAreaLaw.thermalState β (hamOp lam)).trace = 1 := by
  set A : Op (Qubits n) := -(β : ℂ) • hamOp lam with hAdef
  have hA : Aᴴ = A := by
    rw [hAdef, conjTranspose_smul, hamOp_conjTranspose lam hlam]
    congr 1; simp [Complex.ext_iff]
  set B : Op (Qubits n) := NormedSpace.exp ((1 / 2 : ℂ) • A) with hBdef
  have hB : Bᴴ = B := by
    rw [hBdef, ← Matrix.exp_conjTranspose, conjTranspose_smul, hA]
    congr 2; simp [Complex.ext_iff]
  have hE : NormedSpace.exp A = Bᴴ * B := by
    rw [hB, hBdef, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    norm_num
  have hpsd : (NormedSpace.exp A).PosSemidef := hE ▸ posSemidef_conjTranspose_mul_self B
  have hB0 : B ≠ 0 := by
    intro h
    have := Matrix.exp_add_of_commute ((1 / 2 : ℂ) • A) (-((1 / 2 : ℂ) • A))
      (Commute.neg_right (Commute.refl _))
    rw [add_neg_cancel, NormedSpace.exp_zero, ← hBdef, h, zero_mul] at this
    exact one_ne_zero this
  have htr : (NormedSpace.exp A).trace ≠ 0 := by
    rw [hE]; intro h; exact hB0 (trace_conjTranspose_mul_self_eq_zero_iff.1 h)
  have e : WolfAreaLaw.thermalState β (hamOp lam) = (NormedSpace.exp A).trace⁻¹ • NormedSpace.exp A := rfl
  rw [e]
  refine ⟨hpsd.smul (complex_inv_nonneg hpsd.trace_nonneg), ?_⟩
  rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ htr]
end LindbladStructLearn.Supplement
namespace LindbladStructLearn.Supplement
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement.H513 Matrix
variable {n k : ℕ}
theorem gibbsChannel_isChannel (β : ℝ) (lam : HIdx n k → ℂ) (hlam : ∀ P, (lam P).re = 0) :
    IsChannel (gibbsChannel β lam) := by
  obtain ⟨hpsd, htr⟩ := thermal_density β lam hlam
  set σ := WolfAreaLaw.thermalState β (hamOp lam) with hσ
  refine ⟨?_, fun X => by rw [Gibbs.applySuper_gibbs, ← hσ, trace_smul, htr, smul_eq_mul, mul_one]⟩
  obtain ⟨D, hD⟩ := CPT.psd_factor σ hpsd
  set C := Dᴴ with hC
  have hσC : σ = C * Cᴴ := by rw [hD, hC, conjTranspose_conjTranspose]
  let K : Qubits n → Qubits n → Op (Qubits n) := fun a b i r => C i a * (if r = b then 1 else 0)
  let Kc : Qubits n → Qubits n → Op (Qubits n) := fun a b s j => star (C j a) * (if s = b then 1 else 0)
  have hKc : ∀ a b, Kc a b = (K a b)ᴴ := by
    intro a b; funext s j
    show Kc a b s j = star (K a b j s)
    simp only [Kc, K, star_mul']
    split_ifs <;> simp
  have hsum : gibbsChannel β lam = ∑ a, ∑ b, leftRight (K a b) (Kc a b) := by
    funext ij rs
    obtain ⟨i, j⟩ := ij
    obtain ⟨r, s⟩ := rs
    simp only [Matrix.sum_apply, leftRight, K, Kc]
    show σ i j * (if r = s then 1 else 0) = _
    rw [hσC, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single r]
    · by_cases h : r = s
      · subst h; simp [conjTranspose_apply]
      · simp [h, Ne.symm h]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [hsum]
  exact CPT.isCP_sum _ _ fun a _ => CPT.isCP_sum _ _ fun b _ => by rw [hKc]; exact CPT.isCP_conj _
end LindbladStructLearn.Supplement

namespace LindbladStructLearn.Supplement
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement.H513 Matrix
theorem _root_.solution :
    ∀ {n : ℕ} {k : ℕ} (β : ℝ) (lam : HIdx n k → ℂ) (hlam : ∀ P, (lam P).re = 0),
    IsChannel (gibbsChannel β lam) :=
  @LindbladStructLearn.Supplement.gibbsChannel_isChannel
end LindbladStructLearn.Supplement
