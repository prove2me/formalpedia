-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P67.physical_swap_schedule
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T17:36:17.426505+00:00
-- url     : https://prove2.me/submissions/5d41e663-3525-48c5-84ab-e822c9bcc3ae

import Theorems.hex_ba.hex_c0.Thm_QAlgorithms_Papers_Independent_Intakethird100_P67_fresh_copy_command_circuit
import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67
open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P67 Matrix
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator Kronecker InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
omit [DecidableEq I] in
private lemma wire_mul {T : ℕ} (V W : Matrix (I × Bool) (I × Bool) ℂ) (j : Fin T) :
    onAncilla (V * W) j = onAncilla V j * onAncilla W j := by
  let B := {l : Fin T // l ≠ j} → Bool
  let e : I × Qubits T ≃ (I × Bool) × B :=
    (Equiv.prodCongr (Equiv.refl I) (Equiv.piSplitAt j (fun _ => Bool))).trans
      (Equiv.prodAssoc I Bool B).symm
  have he (G : Matrix (I × Bool) (I × Bool) ℂ) :
      onAncilla G j = (G ⊗ₖ (1 : Matrix B B ℂ)).submatrix e e := by
    ext ⟨i,x⟩ ⟨k,y⟩
    change (if ∀ l, l ≠ j → x l = y l then G (i,x j) (k,y j) else 0) =
      G (i,x j) (k,y j) * (1 : Matrix B B ℂ) (fun l => x l.val) (fun l => y l.val)
    simp [Matrix.one_apply, funext_iff, Subtype.forall]
  rw [he,he,he,submatrix_mul_equiv,← mul_kronecker_mul,one_mul]
omit [DecidableEq I] in
private lemma act_eq (v : EuclideanSpace ℂ I) (U : Matrix I I ℂ) :
    densityConjugation U (pureDensity v) = pureDensity (act U v) := by
  ext i j
  simp [densityConjugation,Matrix.mul_apply,pureDensity,act,Matrix.mulVec,dotProduct,
    Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
namespace Schedule
abbrev M (X : Type*) := Matrix X X ℂ
variable {T : ℕ}
def H : M (I × Bool) := (1 : M I) ⊗ₖ QAlgorithms.hadamard
def R (v : EuclideanSpace ℂ I) := systemControlled (sampleReflection v)
lemma hermR (v : EuclideanSpace ℂ I) : (R v)ᴴ = R v := by
  have h : (sampleReflection v)ᴴ = sampleReflection v := by
    unfold sampleReflection
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_smul,
      show (pureDensity v)ᴴ = pureDensity v from (pureDensity_posSemidef v).isHermitian]
    simp
  ext ⟨i,b⟩ ⟨j,d⟩
  cases b <;> cases d <;> simp [R,systemControlled,controlled,Matrix.one_apply]
  · simp [eq_comm]
  exact congrArg (fun A => A i j) h
omit [Fintype I] in
lemma hermH : (H (I:=I))ᴴ = H := by
  have h : QAlgorithms.hadamardᴴ = QAlgorithms.hadamard := by
    ext i j
    cases i <;> cases j <;> simp [QAlgorithms.hadamard]
  rw [H,conjTranspose_kronecker,conjTranspose_one,h]
lemma covR (U : M I) (hu : U ∈ unitary _) (v : EuclideanSpace ℂ I) :
    (U ⊗ₖ (1 : M Bool)) * R v = R (act U v) * (U ⊗ₖ (1 : M Bool)) := by
  have h : U * sampleReflection v = sampleReflection (act U v) * U := by
    simp only [sampleReflection,← act_eq,densityConjugation,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_assoc,show Uᴴ * U = 1 from hu.1]
  ext ⟨i,b⟩ ⟨j,d⟩
  cases b <;> cases d <;> simp [R,systemControlled,controlled,Matrix.mul_apply,
    Fintype.sum_prod_type,Matrix.one_apply]
  exact congrArg (fun A => A i j) h
omit [Fintype K] [DecidableEq K] in
lemma cov (U : M I) (hu : U ∈ unitary _) (phi : K → EuclideanSpace ℂ I) (a k : K) :
    (transportedGate U (erasureGate phi a) k)ᴴ =
      R (act U (phi a)) * H * R (act U (phi k)) := by
  let X := U ⊗ₖ (1 : M Bool)
  have hx : X * Xᴴ = 1 := (Matrix.kronecker_mem_unitary hu (one_mem _)).2
  have hh : X * H = H * X := by
    unfold X H
    simp only [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have hr := covR U hu
  change (X * (R (phi k) * H * R (phi a)) * Xᴴ)ᴴ = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hr,Matrix.mul_assoc _ X H,hh,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ X (R _),hr,← Matrix.mul_assoc,
    Matrix.mul_assoc _ X Xᴴ,hx,Matrix.mul_one,conjTranspose_mul,conjTranspose_mul,
    hermR,hermR,hermH,← Matrix.mul_assoc]
variable {X Y D : Type*} [Fintype D] [DecidableEq D]
def run (g : X → M D) (l : List X) := l.foldl (fun V i => g i * V) 1
lemma aux (g : X → M D) (l : List X) (A : M D) :
    l.foldl (fun V i => g i * V) A = run g l * A := by
  unfold run
  induction l generalizing A with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons,Matrix.mul_one]
    rw [ih (g x * A),ih (g x),Matrix.mul_assoc]
@[simp] lemma nil (g : X → M D) : run g [] = 1 := rfl
lemma app (g : X → M D) (l k : List X) : run g (l++k) = run g k * run g l := by
  unfold run
  rw [List.foldl_append,aux]
  rfl
@[simp] lemma cons (g : X → M D) (l : List X) (x : X) : run g (x::l) = run g l * g x := by
  change run g ([x]++l) = _
  rw [app]
  simp [run]
lemma reverse (g : X → M D) (l : List X) :
    run (fun x => (g x)ᴴ) l.reverse = (run g l)ᴴ := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.reverse_cons,app,ih]
lemma flat (g : X → M D) (f : Y → List X) (l : List Y) :
    run g (l.flatMap f) = run (fun i => run g (f i)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [app,ih]
lemma liftRun (g : X → M D) (l : List X) :
    run (fun i => g i ⊗ₖ (1 : M I)) l = run g l ⊗ₖ (1 : M I) := by
  induction l with
  | nil => simp
  | cons x l ih => rw [cons,cons,ih,← mul_kronecker_mul,Matrix.one_mul]
lemma indexed (g : X → M D) (l : List X) (z : X) :
    run (fun i : ℕ => g (l[i]?.getD z)) (List.range l.length) = run g l := by
  have he : (List.range l.length).map (fun i => l[i]?.getD z) = l := by
    apply List.ext_getElem
    · simp
    intro i h h'
    simp [h']
  unfold run
  conv_rhs => rw [← he,List.foldl_map]
abbrev Cmd (T : ℕ) (K : Type*) := Option (Fin T × Bool × K × Bool)
def before (a : K) (h : Fin T → K) (i : Fin T) : List (Cmd T K) :=
  [some (i,false,a,true), some (i,false,h i,false)]
def back (a : K) (h : Fin T → K) (i : Fin T) : List (Cmd T K) :=
  [some (i,true,h i,true), some (i,true,a,false)]
def sched (a : K) (h : Fin T → K) : List (Cmd T K) :=
  (List.finRange T).flatMap (before a h) ++ [none] ++
    (List.finRange T).reverse.flatMap (back a h)
omit [Fintype K] [DecidableEq K] in
lemma count (a : K) (h : Fin T → K) : (sched a h).length = 4*T+1 := by
  have b (l : List (Fin T)) : (l.flatMap (before a h)).length = 2*l.length ∧
      (l.flatMap (back a h)).length = 2*l.length := by
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.flatMap_cons,List.length_append,ih.1,ih.2,List.length_cons]; simp [before,back]; omega
  rw [sched,List.length_append,List.length_append,(b _).1,(b _).2]
  simp; omega
def flip (x : (I × Qubits T) × I) := ((x.2,x.1.2),x.1.1)
def gate (phi : K → EuclideanSpace ℂ I) (U : M I) : Cmd T K → M ((I × Qubits T) × I)
  | none => (1 : M ((I × Qubits T) × I)).submatrix flip id
  | some (i,b,k,h) =>
    let V := R (if b then act U (phi k) else phi k)
    onAncilla (if h then H * V else V) i ⊗ₖ (1 : M I)
omit [DecidableEq I] [Fintype I] in
lemma wireH (V : M (I × Bool)) (i : Fin T) :
    onAncilla Vᴴ i = (onAncilla V i)ᴴ := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp [onAncilla,apply_ite star,eq_comm]
omit [Fintype K] [DecidableEq K] in
lemma hist (W : K → M (I × Bool)) (h : Fin T → K) :
    run (fun i => onAncilla (W (h i)) i) (List.finRange T) = historyUnitary W h := by
  unfold run historyUnitary
  rw [List.ofFn_eq_map,List.foldl_map]
omit [Fintype K] [DecidableEq K] in
lemma exact_schedule (phi : K → EuclideanSpace ℂ I) (U : M I) (hu : U ∈ unitary _)
    (a : K) (h : Fin T → K) :
    run (gate phi U) (sched a h) =
      ((historyUnitary (transportedGate U (erasureGate phi a)) h)ᴴ ⊗ₖ (1 : M I)) *
        (historyUnitary (erasureGate phi a) h ⊗ₖ (1 : M I)).submatrix flip id := by
  let f := fun i => onAncilla (erasureGate phi a (h i)) i
  let g := fun i => onAncilla (transportedGate U (erasureGate phi a) (h i)) i
  have hf : (fun i => run (gate phi U) (before a h i)) =
      (fun i => f i ⊗ₖ (1 : M I)) := by
    funext i
    simp only [before,cons,nil,Matrix.one_mul,gate,if_true,Bool.false_eq_true,if_false,
      ← mul_kronecker_mul,Matrix.one_mul,← wire_mul,← Matrix.mul_assoc]
    rfl
  have hg : (fun i => run (gate phi U) (back a h i)) =
      (fun i => (g i)ᴴ ⊗ₖ (1 : M I)) := by
    funext i
    simp only [back,cons,nil,Matrix.one_mul,gate,if_true,Bool.false_eq_true,if_false,
      ← mul_kronecker_mul,Matrix.one_mul,← wire_mul,← Matrix.mul_assoc,g,← wireH,cov U hu]
  rw [sched,app,app,flat,flat,hf,hg,liftRun,liftRun,reverse,cons,nil,Matrix.one_mul]
  unfold f g
  rw [hist,hist]
  congr 1
  let Z := historyUnitary (erasureGate phi a) h ⊗ₖ (1 : M I)
  exact (submatrix_mul_equiv (1 : M ((I × Qubits T) × I)) Z flip (Equiv.refl _) id).trans
    (by rw [Matrix.one_mul])
variable {Y0 : Type*} [Fintype Y0] [DecidableEq Y0]
lemma mapped (e : D ≃ Y0) (l : List X) (g : X → M Y0) (f : X → M D)
    (h : ∀ x, (g x).submatrix e e = f x) :
    (run g l).submatrix e e = run f l := by
  induction l with
  | nil => simp [submatrix_one_equiv]
  | cons x l ih => rw [cons,cons,← submatrix_mul_equiv _ _ _ e,ih,h]
def refMat (v : EuclideanSpace ℂ I) (c : Y0 → Bool) : M (I × Y0) :=
  Matrix.of fun x y => if x.2 = y.2 then
    if c x.2 then sampleReflection v x.1 y.1 else (1 : M I) x.1 y.1 else 0
def pack (w : Qubits T × I ≃ Y0) : (I × Qubits T) × I ≃ I × Y0 :=
  (Equiv.prodAssoc I (Qubits T) I).trans (Equiv.prodCongr (Equiv.refl I) w)
omit [Fintype Y0] [Fintype I] in
lemma ref_eq (w : Qubits T × I ≃ Y0) (v : EuclideanSpace ℂ I) (c : Y0 → Bool)
    (j : Fin T) (hc : ∀ x b, c (w (x,b)) = x j) :
    (refMat v c).submatrix (pack w) (pack w) = onAncilla (R v) j ⊗ₖ (1 : M I) := by
  ext ⟨⟨i,x⟩,a⟩ ⟨⟨k,y⟩,b⟩
  change refMat v c (i,w (x,a)) (k,w (y,b)) =
    onAncilla (R v) j (i,x) (k,y) * (1 : M I) a b
  by_cases h : x=y
  · subst y
    cases hj : x j <;> simp [refMat,hc,onAncilla,R,systemControlled,controlled,
      Matrix.one_apply,hj,w.injective.eq_iff]
  by_cases h' : ∀ l, l ≠ j → x l = y l
  · have hn : x j ≠ y j := fun e => h (funext fun l => by
      by_cases hl : l = j
      · rwa [hl]
      exact h' l hl)
    simp [refMat,onAncilla,R,systemControlled,controlled,h,hn,w.injective.eq_iff]
  simp [refMat,onAncilla,h',h,w.injective.eq_iff]
omit [Fintype K] [DecidableEq K] in
lemma command (w : Qubits T × I ≃ Y0) (phi : K → EuclideanSpace ℂ I) (U : M I)
    (v : EuclideanSpace ℂ I) (c : Y0 → Bool) (post : M (I × Y0)) (cmd : Cmd T K)
    (hc : match cmd with
        | none => (∀ y, c y = false) ∧
            post.submatrix (pack w) (pack w) = (1 : M ((I × Qubits T) × I)).submatrix flip id
        | some (i,b,l,t) =>
            (∀ x y, c (w (x,y)) = x i) ∧
            v = (if b then act U (phi l) else phi l) ∧
            post.submatrix (pack w) (pack w) = (if t then
              onAncilla H i ⊗ₖ (1 : M I) else 1)) :
    (post * refMat v c).submatrix (pack w) (pack w) = gate phi U cmd := by
  rw [← submatrix_mul_equiv _ _ _ (pack w)]
  rcases cmd with _ | ⟨i,b,k,t⟩
  · obtain ⟨h,hp⟩ := hc
    have hi : refMat v c = 1 := by
      ext ⟨x,a⟩ ⟨y,b⟩
      by_cases e : a = b <;> simp [refMat,h,Matrix.one_apply,e]
    rw [hi,submatrix_one_equiv,Matrix.mul_one,hp]
    rfl
  obtain ⟨h,rfl,hp⟩ := hc
  rw [hp,ref_eq w _ c i h]
  cases t
  · simp [gate]
  simp only [gate,if_true,← mul_kronecker_mul,Matrix.one_mul,wire_mul]

lemma flatten (start : List (ℕ × M D)) (steps : ℕ → List (ℕ × M D)) (L : ℕ) :
    ((start ++ (List.range L).flatMap steps).map Prod.snd).foldl (fun V g => g*V) 1 =
    (List.range L).foldl (fun V i => ((steps i).map Prod.snd).foldl (fun W g => g*W) 1 * V)
      1 * (start.map Prod.snd).foldl (fun V g => g*V) 1 := by
  simp only [List.foldl_map]
  exact (app Prod.snd start ((List.range L).flatMap steps)).trans (by rw [flat];rfl)
lemma lengths (f : ℕ → List X) (l : List ℕ) (h : ∀ i ∈ l, (f i).length ≤ 5) :
    (l.flatMap f).length ≤ 5 * l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hi := h i (by simp)
    specialize ih fun j hj => h j (by simp [hj])
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega
lemma bound (n : ℕ) (l : List (ℕ × X)) (h : ∀ i ∈ l, i.1 ≤ 2*n+1) :
    (l.map Prod.fst).sum ≤ l.length * (2*n+1) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hi := h i (by simp)
    specialize ih fun j hj => h j (by simp [hj])
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega
lemma budget {n T m : ℕ} (hm : 1 ≤ m)
    (start : List (ℕ × X)) (steps : ℕ → List (ℕ × X)) :
    let L := (4*T+1)*m
    let plan := start ++ (List.range L).flatMap steps
    start.length ≤ T+1 → (∀ i < L, (steps i).length ≤ 5) →
    (n=0 → plan=[]) → (∀ g ∈ plan, g.1 ≤ 2*n+1) →
    (L+1 ≤ 18*L ∧ (plan.map Prod.fst).sum ≤ 18*L*n) := by
  intro L plan hp hs hz hg
  have ht : 4*T+1 ≤ L := Nat.le_mul_of_pos_right _ hm
  refine ⟨by omega,?_⟩
  by_cases h : n=0
  · simp [hz h]
  have hl := lengths steps (List.range L) (by simpa using hs)
  rw [List.length_range] at hl
  have ha : plan.length ≤ 6*L := by unfold plan; rw [List.length_append]; omega
  calc
    _ ≤ plan.length * (2*n+1) := bound n plan hg
    _ ≤ 6*L * (3*n) := Nat.mul_le_mul ha (by omega)
    _ = _ := by ring
end Schedule
open Schedule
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
      ∃ (prep : Matrix (Qubits C.N) (Qubits C.N) ℂ)
        (G : ℕ → Matrix (Qubits C.N) (Qubits C.N) ℂ),
      (plan.map Prod.snd).foldl (fun V g => g * V) 1 =
        (List.range L).foldl (fun V i => G i * V) 1 * prep ∧
      ∀ (phi : Fin k → EuclideanSpace ℂ (Qubits n)), (∀ j, IsState (phi j)) →
      ∀ U : Matrix.unitaryGroup (Qubits n) ℂ,
      let u := (U : Matrix (Qubits n) (Qubits n) ℂ)
      let W := erasureGate phi a
      ∃ r : ℕ,
      let D := Qubits n × Qubits r
      ∃ (σ : Matrix (Qubits r) (Qubits r) ℂ)
        (post : ℕ → Matrix D D ℂ)
        (c : ℕ → Qubits r → Bool) (v : ℕ → EuclideanSpace ℂ (Qubits n)),
      let θ := Real.pi / m
      let F0 := fun j => Matrix.diagonal (fun x : D => if c j x.2 then (1 : ℂ) else -1)
      let Refl := fun j => Matrix.of fun x y : D => if x.2 = y.2 then
        if c j x.2 then sampleReflection (v j) x.1 y.1 else
          (1 : Matrix (Qubits n) (Qubits n) ℂ) x.1 y.1 else 0
      let Swap := fun j => Matrix.of fun x y : D × Qubits n =>
        if x = (if c j y.1.2 then ((y.2,y.1.2),y.1.1) else y) then (1 : ℂ) else 0
      let Ins := fun j => Matrix.of fun (x : D × Qubits n) (y : D) =>
        if x.1 = y then v j x.2 else 0
      let B0 := fun i : ℕ => if i % m + 1 = m then post (i/m) * F0 (i/m) else 1
      let J := fun i => (((B0 i) ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ)) *
        ((Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • Swap (i/m))) * Ins (i/m)
      IsDensityMatrix σ ∧
      (∀ j, post j ∈ unitary _ ∧ IsState (v j)) ∧
      ∃ (w : Qubits T × Qubits n ≃ Qubits r)
        (E : (i : ℕ) → (Fin i → Qubits n) → Matrix (Qubits C.N) D ℂ)
        (s : ℕ) (e : Qubits n × Qubits s ≃ Qubits C.N)
        (R : (Fin L → Qubits n) → Matrix (Qubits s) (Qubits r) ℂ),
      let p := fun l => C.ports (.inl l)
      let f := fun x : (Qubits n × Qubits T) × Qubits n => (x.1.1,w (x.1.2,x.2))
      let flip := fun x : (Qubits n × Qubits T) × Qubits n => ((x.2,x.1.2),x.1.1)
      let Id := (1 : Matrix (Qubits n) (Qubits n) ℂ)
      σ.submatrix w w = pureDensity (minusRegister T) ⊗ₖ pureDensity (act u (phi a)) ∧
      ((List.range (4*T+1)).foldl (fun A j => (post j * Refl j) * A) 1).submatrix f f =
        ((historyUnitary (transportedGate u W) h)ᴴ ⊗ₖ Id) *
        (historyUnitary W h ⊗ₖ Id).submatrix flip id ∧
      (∀ rho : Matrix (Qubits n) (Qubits n) ℂ, IsDensityMatrix rho →
        densityConjugation prep (C.initial (inputOutputRecords phi u) rho) =
          E 0 default * (rho ⊗ₖ σ) * (E 0 default)ᴴ) ∧
      (∀ i < L, ∀ d, G i * E i d =
        ∑ b : Qubits n, E (i+1) (Fin.cons b d) * (J i).submatrix (fun x => (x,b)) id) ∧
      (∀ x a l, e (x,a) (p l) = x l) ∧
      (∀ x y a b, (∀ q, q ∉ Set.range p → e (x,a) q = e (y,b) q) ↔ a=b) ∧
      (∀ a b, (R a)ᴴ * R b = if a = b then 1 else 0) ∧
      (∀ d x, (E L d).submatrix (fun a => e (x,a)) id =
        R d * (1 : Matrix D D ℂ).submatrix (fun b => (x,b)) id) := by
  classical
  obtain ⟨F,hF⟩ := fresh_copy_command_circuit
  refine ⟨18,fun n k a T m h => F n k a T m (sched a h),by norm_num,?_⟩
  intro n k hk a T m hm h cost L C
  have hf := hF n k a T m hm (sched a h)
  dsimp only at hf
  rw [count] at hf
  obtain ⟨start,steps,hg,hc,hstart,hsteps,hz,hdata⟩ := hf
  let plan := start ++ (List.range L).flatMap steps
  have hw : ∀ g ∈ plan, g.1 ≤ 2*n+1 := by
    intro g hmem
    rcases hg g hmem with ⟨he,_⟩|⟨he,_⟩ <;> omega
  obtain ⟨hcopy,hweight⟩ := budget hm start steps hstart hsteps hz hw
  refine ⟨plan,hg,?_,?_,_,_,flatten start steps L,?_⟩
  · change ((F n k a T m (sched a h)).copies : ℝ) ≤ _
    rw [hc]
    unfold cost
    rw [mul_assoc]
    exact_mod_cast hcopy
  · unfold cost
    rw [mul_assoc (18 : ℝ) _ (m : ℝ)]
    exact_mod_cast hweight
  intro phi hphi U u W
  obtain ⟨r,σ,post,c,v,hσ,hv,w,E,s,e,R0,hi,hop,hp,hs,hport,hoff,hr,he⟩ := hdata phi hphi U
  refine ⟨r,?_⟩
  intro D
  refine ⟨σ,post,c,v,?_⟩
  intro θ F0 Refl Swap Ins B0 J
  refine ⟨hσ,hv,w,E,s,e,R0,?_⟩
  intro p f flip Id
  refine ⟨hi,?_,hp,hs,hport,hoff,hr,he⟩
  let cmd := fun i : ℕ => (sched a h)[i]?.getD none
  have hop' (i : ℕ) : (post i * Refl i).submatrix (pack w) (pack w) = gate phi u (cmd i) :=
    command w phi u (v i) (c i) (post i) (cmd i) (by
      have hi := hop i
      unfold cmd
      cases eq : (sched a h)[i]?.getD none with
      | none => rw [eq] at hi; exact hi
      | some x => rcases x with ⟨j,b,k,t⟩; rw [eq] at hi; exact hi)
  have hlist := indexed (gate phi u) (sched a h) none
  rw [count] at hlist
  exact (mapped (pack w) (List.range (4*T+1)) (fun i => post i * Refl i)
    (fun i => gate phi u (cmd i)) hop').trans
    (hlist.trans (exact_schedule phi u U.property a h))
