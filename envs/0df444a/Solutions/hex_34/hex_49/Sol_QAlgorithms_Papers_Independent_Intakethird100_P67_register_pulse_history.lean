-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P67.register_pulse_history
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T05:56:29.069565+00:00
-- url     : https://prove2.me/submissions/b1ff919e-1478-45eb-bc83-c3558c687043
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_da.hex_84.Thm_QAlgorithms_Papers_Independent_Intakethird100_P67_local_history_wiring
import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Intakethird100.P67
open scoped Kronecker ComplexConjugate
noncomputable section
namespace Fresh
variable {I H D R A W Z : Type} [Fintype I] [Fintype H] [Fintype D] [Fintype R]
  [Fintype A] [Fintype W] [Fintype Z]
abbrev M (X : Type) := Matrix X X ℂ
def push {X Y : Type} [Fintype X] (B : Matrix Y X ℂ) (ρ : M X) := B * ρ * Bᴴ
variable [DecidableEq D]
abbrev Hist (R : Type) (i : ℕ) := Fin i → R
def K (J : Matrix (D × R) D ℂ) (b : R) := J.submatrix (fun x => (x,b)) id
def path (J : ℕ → Matrix (D × R) D ℂ) : (i : ℕ) → Hist R i → M D
  | 0, _ => 1
  | i+1, h => K (J i) (h 0) * path J i (fun j => h j.succ)
def mixed (J : ℕ → Matrix (D × R) D ℂ) (ρ : M D) (i : ℕ) :=
  ∑ h, push (path J i h) ρ
lemma splitHist {X : Type} [AddCommMonoid X] {i : ℕ} (f : Hist R (i+1) → X) :
    ∑ h, f h = ∑ b : R, ∑ h : Hist R i, f (Fin.cons b h) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (i+1) => R)) f,Fintype.sum_prod_type]
  rfl
omit [Fintype W] [DecidableEq D] in
lemma push_mul (B : Matrix W A ℂ) (C : Matrix A D ℂ) (ρ : M D) :
    push (B * C) ρ = push B (push C ρ) := by
  simp only [push,conjTranspose_mul,Matrix.mul_assoc]
lemma mixed_zero (J : ℕ → Matrix (D × R) D ℂ) (ρ : M D) : mixed J ρ 0 = ρ := by
  simp [mixed,path,push]
lemma mixed_step (J : ℕ → Matrix (D × R) D ℂ) (ρ : M D) (i : ℕ) :
    mixed J ρ (i+1) = traceRight (push (J i) (mixed J ρ i)) := by
  have h (B : M D) : traceRight (push (J i) B) = ∑ b, push (K (J i) b) B := by
    ext x y
    simp [push,K,traceRight,Matrix.sum_apply,Matrix.mul_apply]
  rw [h]
  unfold mixed
  rw [splitHist]
  simp only [path,Fin.cons_zero,Fin.cons_succ,push_mul]
  simp only [push,Matrix.mul_sum,Matrix.sum_mul]
variable {L : ℕ}
def seqOp {X : Type} [Fintype X] [DecidableEq X] (G : ℕ → M X) (l : ℕ) := (List.range l).foldl (fun V i => G i * V) 1
lemma seqSucc {X : Type} [Fintype X] [DecidableEq X] (G : ℕ → M X) (l : ℕ) : seqOp G (l+1) = G l * seqOp G l := by simp [seqOp,List.range_succ]
lemma unfoldCircuit [DecidableEq W] (J : ℕ → Matrix (D × R) D ℂ)
    (E : (i : ℕ) → Hist R i → Matrix W D ℂ) (G : ℕ → M W)
    (he : ∀ i < L, ∀ h, G i * E i h =
      ∑ b : R, E (i+1) (Fin.cons b h) * K (J i) b) :
    seqOp G L * E 0 default =
      ∑ h, E L h * path J L h := by
  induction L with
  | zero => simp [path,seqOp]
  | succ i ih =>
    rw [seqSucc,Matrix.mul_assoc,
      ih (fun j hj => he j (by omega)),Matrix.mul_sum,splitHist,Finset.sum_comm (f:=fun b h => E (i+1) (Fin.cons b h) * path J (i+1) (Fin.cons b h))]
    apply Finset.sum_congr rfl
    intro h _
    rw [← Matrix.mul_assoc,he i (by omega),Matrix.sum_mul]
    simp only [path,Fin.cons_zero,Fin.cons_succ,Matrix.mul_assoc]
section Terminal
omit [DecidableEq D]
def rows (f : A → W) (B : Matrix W D ℂ) := B.submatrix f id
omit [Fintype A] [Fintype W] in
lemma rows_mul (f : A → W) (B : Matrix W D ℂ) (C : M D) :
    rows f (B * C) = rows f B * C := by
  ext; simp [rows,Matrix.mul_apply]
omit [Fintype W] in
lemma rows_push (f g : A → W) (B : Matrix W D ℂ) (ρ : M D) :
    ∑ a, push B ρ (f a) (g a) = (rows f B * ρ * (rows g B)ᴴ).trace := by
  simp [push,rows,Matrix.trace,Matrix.mul_apply]
omit [Fintype D] [Fintype W] [Fintype A] in
lemma rows_sum {H : Type} [Fintype H] (f : A → W) (B : H → Matrix W D ℂ) :
    rows f (∑ i, B i) = ∑ i, rows f (B i) := by
  ext; simp [rows,Matrix.sum_apply]
omit [Fintype W] in
lemma marginal [DecidableEq H] [DecidableEq Z] [DecidableEq I]
    (e : I × A ≃ W) (E : Z → Matrix W (I × H) ℂ) (U : Z → Matrix A H ℂ)
    (hu : ∀ a b, (U a)ᴴ * U b = if a = b then 1 else 0)
    (he : ∀ h x, rows (fun a => e (x,a)) (E h) =
      U h * rows (fun b => (x,b)) (1 : M (I × H)))
    (B : Z → M (I × H)) (ρ : M (I × H)) (x y : I) :
    ∑ a, push (∑ h, E h * B h) ρ (e (x,a)) (e (y,a)) =
      traceRight (∑ h, push (B h) ρ) x y := by
  have hs (i : I) : rows (fun a => e (i,a)) (∑ h, E h * B h) =
      ∑ h, U h * rows (fun b => (i,b)) (B h) := by
    rw [rows_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [rows_mul,he,Matrix.mul_assoc,← rows_mul,Matrix.one_mul]
  rw [rows_push,hs,hs]
  simp only [Matrix.conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,
    traceRight,Matrix.of_apply,Matrix.sum_apply]
  rw [Finset.sum_comm (f:=fun b h => push (B h) ρ (x,b) (y,b))]
  apply Finset.sum_congr rfl
  intro h _
  rw [rows_push]
  rw [Finset.sum_eq_single h]
  · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.trace_mul_cycle]
    simp only [← Matrix.mul_assoc,hu,if_true,Matrix.one_mul]
  · intro k _ hk
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.trace_mul_cycle]
    simp only [← Matrix.mul_assoc,hu,if_neg (Ne.symm hk),Matrix.zero_mul,Matrix.trace_zero]
  simp
end Terminal

lemma portSum {n N s : ℕ} (e : Qubits n × Qubits s ≃ Qubits N)
    (p : Fin n → Fin N) (hp : ∀ x a l, e (x,a) (p l) = x l)
    (hoff : ∀ x y a b, (∀ q, q ∉ Set.range p → e (x,a) q = e (y,b) q) ↔ a=b)
    (ρ : M (Qubits N)) (i j : Qubits n) :
    (∑ x : Qubits N, ∑ y : Qubits N,
      if (∀ l, x (p l) = i l ∧ y (p l) = j l) ∧
        (∀ q, q ∉ Set.range p → x q = y q) then ρ x y else 0) =
      ∑ a, ρ (e (i,a)) (e (j,a)) := by
  have hh (x y : Qubits n) : (∀ l, x l = i l ∧ y l = j l) ↔ x=i ∧ y=j :=
    ⟨fun h => ⟨funext fun l => (h l).1,funext fun l => (h l).2⟩,by rintro ⟨rfl,rfl⟩;simp⟩
  rw [← e.sum_comp]
  simp_rw [← e.sum_comp (fun y => _)]
  simp only [Fintype.sum_prod_type,hp,hoff,hh,and_assoc,ite_and]
  simp [Finset.sum_ite_irrel]

section Ideal
omit [DecidableEq D]
variable [DecidableEq I] [DecidableEq H]
omit [DecidableEq H] in
lemma liftTrace (G : M H) (X : M (H × I)) :
    traceRight (push (G ⊗ₖ (1 : M I)) X) = push G (traceRight X) := by
  ext x y
  simp [push,traceRight,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    Finset.mul_sum,Finset.sum_mul,apply_ite (starRingEnd ℂ)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
def flip : (I × H) × I → (I × H) × I := fun x => ((x.2,x.1.2),x.1.1)
omit [Fintype H] [DecidableEq I] [DecidableEq H] in
lemma reset (X : M (I × H)) (Y : M I) :
    traceRight ((X ⊗ₖ Y).submatrix flip flip) = Y ⊗ₖ traceLeft X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [traceRight,traceLeft,flip,Finset.mul_sum,mul_comm]
lemma converted (e : A ≃ W) (B ρ : M W) :
    (push B ρ).submatrix e e = push (B.submatrix e e) (ρ.submatrix e e) := by
  unfold push
  rw [conjTranspose_submatrix,submatrix_mul_equiv _ _ _ e,submatrix_mul_equiv _ _ _ e]
omit [DecidableEq H] in
lemma idealMarginal (w : H × I ≃ R) (ρ Y : M I) (σ : M R) (τ : M H)
    (B : M (I × R)) (F G : M (I × H))
    (hs : σ.submatrix w w = τ ⊗ₖ Y)
    (hb : let e := fun x : (I × H) × I => (x.1.1,w (x.1.2,x.2))
          B.submatrix e e = (G ⊗ₖ (1 : M I)) * (F ⊗ₖ (1 : M I)).submatrix flip id) :
    traceRight (push B (ρ ⊗ₖ σ)) = traceRight (push G (Y ⊗ₖ traceLeft (push F (ρ ⊗ₖ τ)))) := by
  let e := (Equiv.prodAssoc I H I).trans (Equiv.prodCongr (Equiv.refl I) w)
  have htr (X : M (I × R)) : traceRight X = traceRight (traceRight (X.submatrix e e)) := by
    ext i j
    simp only [traceRight,Matrix.of_apply,← w.sum_comp (fun r => X (i,r) (j,r)),Fintype.sum_prod_type]
    rfl
  have hρ : (ρ ⊗ₖ σ).submatrix e e = (ρ ⊗ₖ τ) ⊗ₖ Y := by
    ext ⟨⟨i,h⟩,a⟩ ⟨⟨j,k⟩,b⟩
    change ρ i j * σ.submatrix w w (h,a) (k,b) = ρ i j * τ h k * Y a b
    rw [hs,kroneckerMap_apply,mul_assoc]
  have hf (C X : M ((I × H) × I)) : push (C.submatrix flip id) X = (push C X).submatrix flip flip := by
    ext; simp [push,Matrix.mul_apply]
  have hB : B.submatrix e e = _ := hb
  rw [htr,converted,hρ,hB,push_mul,liftTrace,hf]
  have ht : push (F ⊗ₖ (1 : M I)) ((ρ ⊗ₖ τ) ⊗ₖ Y) = push F (ρ ⊗ₖ τ) ⊗ₖ Y := by
    unfold push
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one]
  rw [ht,reset]
end Ideal
lemma physical [DecidableEq W] (E : (i : ℕ) → Hist R i → Matrix W D ℂ)
    (J : ℕ → Matrix (D × R) D ℂ) (G : ℕ → M W) (prep A : M W) (X : M W) (ρ : M D)
    (ha : A = seqOp G L * prep)
    (hp : ∀ d, push prep X = push (E 0 d) ρ)
    (he : ∀ i < L, ∀ h, G i * E i h =
      ∑ b : R, E (i+1) (Fin.cons b h) * K (J i) b) :
    push A X = push (∑ h, E L h * path J L h) ρ := by
  rw [ha,push_mul,hp default,← push_mul,unfoldCircuit J E G he]
end Fresh
open Fresh
set_option maxHeartbeats 1800000 in
theorem solution :
    ∃ (B : ℝ) (F : EmulatorFamily), 0 < B ∧
    ∀ (n k : ℕ), 2 ≤ k → ∀ (a : Fin k) (T m : ℕ), 1 ≤ m → ∀ h : Fin T → Fin k,
      let cost := B * (4 * (T : ℝ) + 1) * m
      let L := (4*T+1)*m
      let C := F n k a T m h
      ∃ plan : List (ℕ × Matrix (Qubits C.N) (Qubits C.N) ℂ),
      (∀ g ∈ plan,
        (g.1 = 1 ∧ ∃ e : ElementaryGate C.N, g.2 = elementaryMatrix e) ∨
        (g.1 = 2*n+1 ∧ ∃ (θ : ℝ) (w : (Bool ⊕ (Fin n × Bool)) ↪ Fin C.N)
          (p : Qubits C.N → Qubits C.N),
          (∀ y, p y (w (.inl false)) = !(y (w (.inl false))) ∧
            p y (w (.inl true)) = y (w (.inl true)) ∧
            (∀ i b, p y (w (.inr (i,b))) = if y (w (.inl true)) then
              y (w (.inr (i,!b))) else y (w (.inr (i,b)))) ∧
            (∀ q, q ∉ Set.range w → p y q = y q)) ∧
          g.2 = (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) •
            Matrix.of (fun x y => if x = p y then 1 else 0))) ∧
      (C.copies : ℝ) ≤ cost ∧
      ((plan.map Prod.fst).sum : ℕ) ≤ cost * n ∧
      ∀ (phi : Fin k → EuclideanSpace ℂ (Qubits n)), (∀ j, IsState (phi j)) →
      ∀ U : Matrix.unitaryGroup (Qubits n) ℂ,
      let u := (U : Matrix (Qubits n) (Qubits n) ℂ)
      let W := erasureGate phi a
      ∃ r : ℕ,
      let D := Qubits n × Qubits r
      ∃ (σ : Matrix (Qubits r) (Qubits r) ℂ)
        (B' : ℕ → Matrix D D ℂ)
        (S : ℕ → Matrix (D × Qubits n) (D × Qubits n) ℂ),
      let z : D → D × Qubits n := fun x => (x,fun _ => false)
      let P := fun i => (S i).submatrix z z
      let θ := Real.pi / m
      let V := fun i => B' i * (1 + ((Real.cos θ : ℂ) + Complex.I * Real.sin θ - 1) • P i)
      let J := fun i => ((B' i ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ)) *
        ((Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • S i)).submatrix id z
      IsDensityMatrix σ ∧
      (∀ i < L, B' i ∈ unitary _ ∧ (S i)ᴴ = S i ∧ S i * S i = 1 ∧ P i * P i = P i) ∧
      ∀ rho : Matrix (Qubits n) (Qubits n) ℂ, IsDensityMatrix rho →
      ∃ X Y : ℕ → Matrix D D ℂ,
        X 0 = rho ⊗ₖ σ ∧ Y 0 = X 0 ∧
        (∀ i < L, X (i+1) = traceRight (J i * X i * (J i)ᴴ) ∧
          Y (i+1) = densityConjugation (V i) (Y i)) ∧
        traceRight (X L) = (let A := (plan.map Prod.snd).foldl (fun V G => G * V) 1
          let R := densityConjugation A (C.initial (inputOutputRecords phi u) rho)
          fun i j => ∑ x : Qubits C.N, ∑ y : Qubits C.N,
            if (∀ l, x (C.ports (.inl l)) = i l ∧ y (C.ports (.inl l)) = j l) ∧
              (∀ q, q ∉ Set.range (fun l => C.ports (.inl l)) → x q = y q) then R x y else 0) ∧
        traceRight (Y L) = traceRight (densityConjugation
          (historyUnitary (transportedGate u W) h)ᴴ
          (pureDensity (act u (phi a)) ⊗ₖ traceLeft (densityConjugation (historyUnitary W h)
            (rho ⊗ₖ pureDensity (minusRegister T))))) := by
  classical
  obtain ⟨B,F,hB,hF⟩ := local_history_wiring
  refine ⟨B,F,hB,?_⟩
  intro n k hk a T m hm h cost L C
  obtain ⟨plan,hg,hc,hw,prep,G,hplan,hs⟩ := hF n k hk a T m hm h
  refine ⟨plan,hg,hc,hw,?_⟩
  intro phi hphi U u W
  obtain ⟨r,σ,B',S,hσ,hS,w,E,s,e,R,hinit,hprod,hprep,hstep,hport,hoff,hr,he⟩ := hs phi hphi U
  refine ⟨r,?_⟩
  intro D
  refine ⟨σ,B',S,?_⟩
  intro z P θ V J
  refine ⟨hσ,hS,?_⟩
  intro rho hrho
  let X0 := rho ⊗ₖ σ
  refine ⟨mixed J X0,fun i => push (seqOp V i) X0,mixed_zero _ _,?_,?_,?_,?_⟩
  · rw [mixed_zero]
    simp [push,seqOp]
  · intro i _
    refine ⟨mixed_step J X0 i,?_⟩
    dsimp only
    rw [seqSucc,push_mul]
    rfl
  · let A := (plan.map Prod.snd).foldl (fun V g => g * V) 1
    let input := C.initial (inputOutputRecords phi u) rho
    have hout := physical (L:=L) E J G prep A input X0 hplan (fun d => by rw [Subsingleton.elim d (default : Fin 0 → Qubits n)]; exact hprep rho hrho) hstep
    ext i j
    exact (marginal e (E L) R hr he (path J L) X0 i j).symm.trans
      ((congrArg (fun M => ∑ b, M (e (i,b)) (e (j,b))) hout.symm).trans
        (portSum e (fun l => C.ports (.inl l)) hport hoff (push A input) i j).symm)
  exact idealMarginal w rho (pureDensity (act u (phi a))) σ (pureDensity (minusRegister T))
    (seqOp V L) (historyUnitary W h) (historyUnitary (transportedGate u W) h)ᴴ hinit hprod
