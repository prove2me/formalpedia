-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P17.invariant_form_dimensions
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T08:42:38.461574+00:00
-- url     : https://prove2.me/submissions/2e6b86eb-643d-4c8d-a287-93f35ad32f79

import Definitions.hex_e8.hex_f6.Def_QAlgorithms_Papers_Independent_Gap48_P17

open QAlgorithms.Papers.Independent.Gap48.P17
open scoped BigOperators
open LinearMap

noncomputable section

local instance bilinearGroup (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    AddCommGroup (LinearMap.BilinForm K V) := LinearMap.addCommGroup

private abbrev coord {K : Type*} [Field K] {d : ℕ} (i : Fin d) : Fin d → K :=
  Pi.single i 1

private theorem coord_expand {K : Type*} [Field K] {d : ℕ} (x : Fin d → K) :
    ∑ i, x i • coord i = x := by
  simpa only [coord, ← Pi.single_smul, smul_eq_mul, mul_one] using Finset.univ_sum_single x

private abbrev cvec {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {g : Matrix (Fin d) (Fin d) K} {S : Type*} [AddCommGroup S] [Module K S]
    (rho : SpinRepresentation g S) (i : Fin d) := cliffordVectorAction rho (coord i)

private theorem cliffordQ_eval {K : Type*} [Field K] {d : ℕ}
    (g : Matrix (Fin d) (Fin d) K) (x : Fin d → K) :
    cliffordQ g x = ((-g).toBilin' x) x := rfl

private theorem cvec_sq {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {g : Matrix (Fin d) (Fin d) K} {S : Type*} [AddCommGroup S] [Module K S]
    (rho : SpinRepresentation g S) (i : Fin d) :
    cvec rho i * cvec rho i = (-g i i) • (1 : Module.End K S) := by
  change rho.action (CliffordAlgebra.ι _ _) * rho.action (CliffordAlgebra.ι _ _) = _
  rw [← map_mul, CliffordAlgebra.ι_sq_scalar, AlgHom.commutes, cliffordQ_eval,
    Matrix.toBilin'_single, Matrix.neg_apply, Algebra.algebraMap_eq_smul_one]

private theorem cvec_anticomm {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {g : Matrix (Fin d) (Fin d) K} {S : Type*} [AddCommGroup S] [Module K S]
    (rho : SpinRepresentation g S) {i j : Fin d} (hij : g i j = 0) (hji : g j i = 0) :
    cvec rho i * cvec rho j = -(cvec rho j * cvec rho i) := by
  have h : (cliffordQ g).IsOrtho (coord i) (coord j) := by
    rw [QuadraticMap.isOrtho_def]
    simp only [cliffordQ_eval, map_add, LinearMap.add_apply, Matrix.toBilin'_single, Matrix.neg_apply, hij, hji, neg_zero, add_zero, zero_add]
  simpa only [cvec, cliffordVectorAction, comp_apply, AlgHom.toLinearMap_apply, map_mul, map_neg] using
    congrArg rho.action (CliffordAlgebra.ι_mul_ι_comm_of_isOrtho h)

private theorem sv_expand {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {g : Matrix (Fin d) (Fin d) K} {S : Type*} [AddCommGroup S] [Module K S]
    (rho : SpinRepresentation g S) (x : Fin d → K) :
    cliffordVectorAction rho x = ∑ i, x i • cvec rho i := by
  conv_lhs => rw [← coord_expand x]
  simp only [map_sum, map_smul, cvec]

section Criteria

variable {K : Type*} [Field K] [CharZero K] {d : ℕ}
variable {g : Matrix (Fin d) (Fin d) K} {S : Type*} [AddCommGroup S] [Module K S]
variable (rho : SpinRepresentation g S)

private theorem invariant_iff_pairs (hg : ∀ i j, i ≠ j → g i j = 0)
    (b : LinearMap.BilinForm K S) : b ∈ invariantForms rho ↔
      ∀ i j : Fin d, i ≠ j → ∀ x y,
        b ((cvec rho i * cvec rho j) x) y + b x ((cvec rho i * cvec rho j) y) = 0 := by
  change (∀ u v x y, b (spinGenerator rho u v x) y + b x (spinGenerator rho u v y) = 0) ↔ _
  have hgen (i j : Fin d) (hij : i ≠ j) :
      spinGenerator rho (coord i) (coord j) = (2 : K)⁻¹ • (cvec rho i * cvec rho j) := by
    have h := cvec_anticomm rho (hg j i hij.symm) (hg i j hij)
    change (1 / 4 : K) • (cvec rho i * cvec rho j - cvec rho j * cvec rho i) = _
    rw [h, sub_neg_eq_add,
      ← two_smul K, smul_smul]
    congr 1
    norm_num
  constructor
  · intro hb i j hij x y
    have h := hb (coord i) (coord j) x y
    rw [hgen i j hij, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, map_smul,
      smul_eq_mul, smul_eq_mul, ← mul_add] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (by norm_num))
  · intro hb u v x y
    have hsum : spinGenerator rho u v = ∑ i, ∑ j, u i • v j • spinGenerator rho (coord i) (coord j) := by
      simp only [spinGenerator, sv_expand rho u, sv_expand rho v, Finset.sum_mul, Finset.mul_sum,
        smul_mul_assoc, mul_smul_comm, Finset.smul_sum]
      rw [Finset.sum_comm (f := fun j i => v j • u i • (cvec rho i * cvec rho j))]
      simp only [← Finset.sum_sub_distrib, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [cvec, smul_sub, smul_comm (1 / 4 : K) (u i), smul_comm (1 / 4 : K) (v j),
        smul_comm (v j) (u i)]
    rw [hsum]
    simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul, ← Finset.sum_add_distrib, ← smul_add]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : i = j
    · subst j
      simp [spinGenerator]
    · rw [hgen i j hij]
      simp only [LinearMap.smul_apply, map_smul, ← smul_add, hb i j hij, smul_zero]

private theorem schur_iff_pairs (A : Module.End K S) : A ∈ schurAlgebra rho ↔
    ∀ i j : Fin d, Commute (cvec rho i * cvec rho j) A := by
  rw [schurAlgebra, Subalgebra.mem_centralizer_iff]
  constructor
  · intro h i j
    let a : CliffordAlgebra.even (cliffordQ g) := ⟨_, CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero (cliffordQ g) (coord i) (coord j)⟩
    simpa only [commute_iff_eq, cvec, cliffordVectorAction, comp_apply, AlgHom.toLinearMap_apply,
      ← map_mul] using h (rho.action a.val) ⟨a, rfl⟩
  · rintro h _ ⟨a, rfl⟩
    change Commute (rho.action a.val) A
    induction a.val, a.property using CliffordAlgebra.even_induction (cliffordQ g) with
    | algebraMap r =>
      rw [AlgHom.commutes]
      exact Algebra.commutes r A
    | add x y hx hy ihx ihy =>
      rw [map_add]
      exact ihx.add_left ihy
    | ι_mul_ι_mul u v x hx ih =>
      rw [map_mul, map_mul]
      refine Commute.mul_left ?_ ih
      change Commute (cliffordVectorAction rho u * cliffordVectorAction rho v) A
      rw [sv_expand rho u, sv_expand rho v]
      simp only [Finset.sum_mul_sum, smul_mul_assoc, mul_smul_comm]
      exact Commute.sum_left _ _ _ (fun i _ => Commute.sum_left _ _ _ (fun j _ =>
        ((h i j).smul_left _).smul_left _))

private theorem commutes_clifford (A : Module.End K S)
    (hA : ∀ i : Fin d, Commute (cvec rho i) A) :
    ∀ a : CliffordAlgebra (cliffordQ g), Commute (rho.action a) A := by
  intro a
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact Algebra.commutes r A
  | ι v =>
    change Commute (cliffordVectorAction rho v) A
    rw [sv_expand]
    exact Commute.sum_left _ _ _ (fun i _ => (hA i).smul_left _)
  | mul a b ha hb =>
    rw [map_mul]
    exact ha.mul_left hb
  | add a b ha hb =>
    rw [map_add]
    exact ha.add_left hb

end Criteria

section Projections

variable {K W : Type*} [Field K] [CharZero K] [AddCommGroup W] [Module K W]

private def fixedMaps (L : List (Module.End K W)) : Submodule K W where
  carrier := {w | ∀ T ∈ L, T w = w}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun hx hy T hT => by rw [map_add, hx T hT, hy T hT]
  smul_mem' := fun a w hw T hT => by rw [map_smul, hw T hT]

private def average (L : List (Module.End K W)) : Module.End K W :=
  (2 : K)⁻¹ ^ L.length • (L.map fun T => 1 + T).prod

omit [CharZero K] in
private theorem average_nil : average (K := K) (W := W) [] = 1 := by simp [average]

omit [CharZero K] in
private theorem average_cons (T : Module.End K W) (L : List (Module.End K W)) :
    average (T :: L) = (2 : K)⁻¹ • ((1 + T) * average L) := by
  simp only [average, List.length_cons, List.map_cons, List.prod_cons, pow_succ',
    mul_smul_comm, smul_smul]

private theorem average_commutes (T : Module.End K W) (L : List (Module.End K W))
    (h : ∀ U ∈ L, Commute T U) : Commute T (average L) := by
  induction L with
  | nil => simpa only [average_nil] using Commute.one_right T
  | cons U L ih =>
    rw [average_cons]
    exact ((Commute.one_right T |>.add_right (h U (by simp))).mul_right
      (ih (fun V hV => h V (by simp [hV])))).smul_right _

private theorem average_isProj (L : List (Module.End K W)) (hc : L.Pairwise Commute)
    (hs : ∀ T ∈ L, T * T = 1) : IsProj (fixedMaps L) (average L) := by
  constructor
  · intro w
    induction L with
    | nil => simp [fixedMaps]
    | cons T L ih =>
      rw [List.pairwise_cons] at hc
      have hw : ∀ U ∈ L, U (average L w) = average L w :=
        ih hc.2 (fun U hU => hs U (by simp [hU]))
      intro U hU
      rw [average_cons, LinearMap.smul_apply, Module.End.mul_apply]
      rcases List.mem_cons.mp hU with rfl | hU
      · have hTw : U (U (average L w)) = average L w :=
          DFunLike.congr_fun (hs U (by simp)) (average L w)
        rw [map_smul, LinearMap.add_apply, Module.End.one_apply, map_add, hTw, add_comm]
      · have hc' := DFunLike.congr_fun (hc.1 U hU).eq (average L w)
        change T (U (average L w)) = U (T (average L w)) at hc'
        rw [map_smul, LinearMap.add_apply, Module.End.one_apply, map_add, ← hc', hw U hU]
  · intro w hw
    induction L with
    | nil => simp [average_nil]
    | cons T L ih =>
      change ∀ U ∈ T :: L, U w = w at hw
      rw [average_cons, LinearMap.smul_apply, Module.End.mul_apply,
        ih (List.pairwise_cons.mp hc).2 (fun U hU => hs U (by simp [hU]))
          (fun U hU => hw U (by simp [hU])), LinearMap.add_apply, Module.End.one_apply,
        hw T (by simp), ← two_smul K, smul_smul,
        inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0), one_smul]

omit [CharZero K] in
private theorem prod_one_add_eq_sublists (L : List (Module.End K W)) :
    (L.map fun T => 1 + T).prod = (L.sublists'.map List.prod).sum := by
  induction L with
  | nil => simp
  | cons T L ih =>
    simp only [List.map_cons, List.prod_cons, List.sublists'_cons, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, one_add_mul, ih]
    congr 1
    exact map_list_sum (LinearMap.mul K (Module.End K W) T) (L.sublists'.map List.prod) |>.trans (by
      simp only [List.map_map, Function.comp_def, LinearMap.mul_apply'])

private theorem average_sum (L : List (Module.End K W)) :
    average L = (2 : K)⁻¹ ^ L.length • (L.sublists'.map List.prod).sum := by
  rw [average, prod_one_add_eq_sublists]

end Projections

section MatrixTrace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private def sandwich (L R : Module.End K V) : Module.End K (Module.End K V) :=
  (LinearMap.mul K _ L).comp ((LinearMap.mul K _).flip R)

private theorem sandwich_apply (L R f : Module.End K V) : sandwich L R f = L * f * R := by
  simp [sandwich, mul_assoc]

private def pull (A B : Module.End K V) : Module.End K (LinearMap.BilinForm K V) where
  toFun b := LinearMap.compl₂ (LinearMap.comp b A) B
  map_add' b c := by ext x y; rfl
  map_smul' k b := by ext x y; rfl

private theorem pull_apply (A B : Module.End K V) (b : LinearMap.BilinForm K V) (x y : V) :
    pull A B b x y = b (A x) (B y) := rfl

private def swapForm : Module.End K (LinearMap.BilinForm K V) where
  toFun := LinearMap.flip
  map_add' b c := by ext x y; rfl
  map_smul' k b := by ext x y; rfl

private theorem swapForm_apply (b : LinearMap.BilinForm K V) (x y : V) :
    swapForm b x y = b y x := rfl

variable [FiniteDimensional K V]

private theorem trace_pull (A B : Module.End K V) :
    trace K _ (pull A B) = trace K V A * trace K V B := by
  classical
  let b := Module.finBasis K V
  let D := (Matrix.stdBasis K (Fin (Module.finrank K V)) (Fin (Module.finrank K V))).map
    (Matrix.toBilin b)
  rw [trace_eq_matrix_trace K D, trace_eq_matrix_trace K b, trace_eq_matrix_trace K b,
    Matrix.trace, Matrix.trace, Matrix.trace, Finset.sum_mul_sum]
  simp only [Matrix.diag]
  rw [← Fintype.sum_prod_type (f := fun ij => (LinearMap.toMatrix b b _) ij.1 ij.1 * (LinearMap.toMatrix b b _) ij.2 ij.2)]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ _
  have repr_apply (f : LinearMap.BilinForm K V) : D.repr f (i,j) = f (b i) (b j) := by
    rw [Module.Basis.map_repr, ← LinearMap.BilinForm.toMatrix_apply]
    rfl
  simp only [toMatrix_apply, repr_apply, pull_apply, D, Module.Basis.map_apply,
    Matrix.stdBasis_eq_single, Matrix.toBilin_apply]
  simp [Matrix.single_apply, ite_and, Finset.sum_ite_eq]

private theorem trace_pull_swap (A : Module.End K V) :
    trace K _ (swapForm * pull A A) = trace K V (A * A) := by
  classical
  let b := Module.finBasis K V
  let D := (Matrix.stdBasis K (Fin (Module.finrank K V)) (Fin (Module.finrank K V))).map
    (Matrix.toBilin b)
  rw [trace_eq_matrix_trace K D, trace_eq_matrix_trace K b, Matrix.trace, Matrix.trace]
  rw [LinearMap.toMatrix_mul b]
  simp only [Matrix.diag]
  change _ = ∑ i, (LinearMap.toMatrix b b A * LinearMap.toMatrix b b A) i i
  simp only [Matrix.mul_apply]
  rw [← Fintype.sum_prod_type (f := fun ij => toMatrix b b A ij.1 ij.2 * toMatrix b b A ij.2 ij.1)]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ _
  have repr_apply (f : LinearMap.BilinForm K V) : D.repr f (i,j) = f (b i) (b j) := by
    rw [Module.Basis.map_repr, ← LinearMap.BilinForm.toMatrix_apply]
    rfl
  simp only [toMatrix_apply, repr_apply, Module.End.mul_apply, swapForm_apply, pull_apply, D,
    Module.Basis.map_apply, Matrix.stdBasis_eq_single, Matrix.toBilin_apply]
  simp [Matrix.single_apply, ite_and, Finset.sum_ite_eq]

private theorem trace_sandwich (L R : Module.End K V) :
    trace K _ (sandwich L R) = trace K V L * trace K V R := by
  classical
  let b := Module.finBasis K V
  let D := (Matrix.stdBasis K (Fin (Module.finrank K V)) (Fin (Module.finrank K V))).map
    (LinearMap.toMatrix b b).symm
  rw [trace_eq_matrix_trace K D, trace_eq_matrix_trace K b, trace_eq_matrix_trace K b,
    Matrix.trace, Matrix.trace, Matrix.trace, Finset.sum_mul_sum]
  simp only [Matrix.diag]
  rw [← Fintype.sum_prod_type (f := fun ij => (LinearMap.toMatrix b b _) ij.1 ij.1 * (LinearMap.toMatrix b b _) ij.2 ij.2)]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  have repr_apply (f : Module.End K V) : D.repr f (i,j) = toMatrix b b f i j := by
    rw [Module.Basis.map_repr]
    rfl
  simp only [toMatrix_apply D, repr_apply, sandwich_apply, D, Module.Basis.map_apply,
    Matrix.stdBasis_eq_single]
  rw [LinearMap.toMatrix_mul b, LinearMap.toMatrix_mul b]
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

end MatrixTrace

section SignedOperators

variable {K V I : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

private structure SignedOperators (K V I : Type*) [Field K] [AddCommGroup V] [Module K V] where
  a : I → Module.End K V
  ε : I → K
  sign : ∀ i, ε i * ε i = 1
  square : ∀ i, a i * a i = ε i • 1
  anti : ∀ i j, i ≠ j → a i * a j = -(a j * a i)

private def SignedOperators.unit (C : SignedOperators K V I) (i : I) : (Module.End K V)ˣ where
  val := C.a i
  inv := C.ε i • C.a i
  val_inv := by rw [mul_smul_comm, C.square, smul_smul, C.sign, one_smul]
  inv_val := by rw [smul_mul_assoc, C.square, smul_smul, C.sign, one_smul]

private theorem SignedOperators.anti_trace [FiniteDimensional K V] (C : SignedOperators K V I)
    (i : I) (A : Module.End K V) (h : C.a i * A = -(A * C.a i)) : trace K V A = 0 := by
  have hc : (↑(C.unit i) : Module.End K V) * A * ↑((C.unit i)⁻¹) = -A := by
    change C.a i * A * ↑((C.unit i)⁻¹) = -A
    rw [h, neg_mul, mul_assoc, show C.a i * ↑((C.unit i)⁻¹) = 1 from Units.mul_inv (C.unit i), mul_one]
  have ht := trace_conj (R := K) A (C.unit i)
  rw [hc, map_neg] at ht
  linear_combination -ht / 2

omit [CharZero K] in
private theorem SignedOperators.move {D : Type*} (_C : SignedOperators K V I)
    (B : Module.End K V) (b : D → Module.End K V) (l : List D)
    (h : ∀ i ∈ l, B * b i = -(b i * B)) :
    B * (l.map b).prod = (-1 : K) ^ l.length • ((l.map b).prod * B) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    rw [← mul_assoc, h i (by simp), neg_mul, mul_assoc,
      ih (fun j hj => h j (by simp [hj])), mul_smul_comm]
    simp only [neg_smul, neg_one_mul, mul_assoc]

private theorem SignedOperators.move_outside (C : SignedOperators K V I) (i : I)
    (l : List I) (h : i ∉ l) :
    C.a i * (l.map C.a).prod = (-1 : K) ^ l.length • ((l.map C.a).prod * C.a i) := by
  exact C.move (C.a i) C.a l (fun j hj => C.anti i j (fun e => h (e ▸ hj)))

private theorem SignedOperators.move_inside (C : SignedOperators K V I) (i : I)
    (l : List I) (hd : l.Nodup) (h : i ∈ l) :
    C.a i * (l.map C.a).prod = (-1 : K) ^ (l.length - 1) • ((l.map C.a).prod * C.a i) := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    rw [List.nodup_cons] at hd
    rcases List.mem_cons.mp h with rfl | hl
    · simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel]
      calc
        C.a i * (C.a i * (l.map C.a).prod) =
            C.a i * ((-1 : K) ^ l.length • ((l.map C.a).prod * C.a i)) := by
              rw [← C.move_outside i l hd.1]
        _ = _ := by rw [mul_smul_comm, mul_assoc]
    · have hne : i ≠ j := fun e => hd.1 (e ▸ hl)
      have hn : l.length - 1 + 1 = l.length := by
        have := List.length_pos_of_mem hl
        omega
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel]
      rw [← hn]
      rw [← mul_assoc, C.anti i j hne, neg_mul, mul_assoc, ih hd.2 hl,
        mul_smul_comm, pow_succ']
      simp only [neg_smul, neg_one_mul, mul_assoc]

private theorem SignedOperators.nonempty_even_trace [FiniteDimensional K V]
    (C : SignedOperators K V I) (l : List I) (hd : l.Nodup) (he : Even l.length)
    (hne : l ≠ []) : trace K V (l.map C.a).prod = 0 := by
  obtain ⟨i, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  apply C.anti_trace i
  rw [C.move_inside i (i :: t) hd (by simp)]
  have ho : Odd ((i :: t).length - 1) := by
    obtain ⟨m, hm⟩ := he
    refine ⟨m - 1, ?_⟩
    simp only [List.length_cons] at hm ⊢
    omega
  rw [ho.neg_one_pow, neg_one_smul]

private theorem SignedOperators.odd_trace_of_outside [FiniteDimensional K V]
    (C : SignedOperators K V I) (l : List I) (ho : Odd l.length)
    (i : I) (hi : i ∉ l) : trace K V (l.map C.a).prod = 0 := by
  apply C.anti_trace i
  rw [C.move_outside i l hi, ho.neg_one_pow, neg_one_smul]

end SignedOperators

section SignedAverages

variable {K V I : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

omit [CharZero K] in
private theorem pull_mul (A B C D : Module.End K V) :
    pull A B * pull C D = pull (C * A) (D * B) := by
  apply LinearMap.ext
  intro b
  ext x y
  rfl

omit [CharZero K] in
private theorem pull_one : pull (1 : Module.End K V) 1 = 1 := by
  apply LinearMap.ext
  intro b
  ext x y
  rfl

omit [CharZero K] in
private theorem pull_scaled (r s : K) (A B : Module.End K V) :
    pull (r • A) (s • B) = (r * s) • pull A B := by
  apply LinearMap.ext
  intro b
  ext x y
  simp only [pull_apply, LinearMap.smul_apply, map_smul, smul_smul, mul_comm r s]

omit [CharZero K] in
private theorem sandwich_mul (A B C D : Module.End K V) :
    sandwich A B * sandwich C D = sandwich (A * C) (D * B) := by
  ext f x
  simp only [Module.End.mul_apply, sandwich_apply, mul_assoc]

omit [CharZero K] in
private theorem sandwich_one : sandwich (1 : Module.End K V) 1 = 1 := by
  ext f x
  simp [sandwich_apply]

omit [CharZero K] in
private theorem sandwich_scaled (r s : K) (A B : Module.End K V) :
    sandwich (r • A) (s • B) = (r * s) • sandwich A B := by
  apply LinearMap.ext
  intro f
  simp only [sandwich_apply, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm r s]

private def SignedOperators.pullback (C : SignedOperators K V I) (i : I) := pull (C.a i) (C.a i)

private def SignedOperators.conjugation (C : SignedOperators K V I) (i : I) :=
  C.ε i • sandwich (C.a i) (C.a i)

private theorem SignedOperators.pullback_sq (C : SignedOperators K V I) (i : I) :
    C.pullback i * C.pullback i = 1 := by
  rw [SignedOperators.pullback, pull_mul, C.square, pull_scaled, C.sign, one_smul, pull_one]

private theorem SignedOperators.pullback_commute (C : SignedOperators K V I) (i j : I) :
    Commute (C.pullback i) (C.pullback j) := by
  classical
  by_cases h : i = j
  · subst j
    exact Commute.refl _
  · rw [commute_iff_eq, SignedOperators.pullback, SignedOperators.pullback, pull_mul, pull_mul,
      C.anti i j h, ← neg_one_smul K (C.a j * C.a i), pull_scaled, neg_mul_neg, one_mul, one_smul]

private theorem SignedOperators.conjugation_sq (C : SignedOperators K V I) (i : I) :
    C.conjugation i * C.conjugation i = 1 := by
  rw [SignedOperators.conjugation, smul_mul_smul_comm, C.sign, one_smul,
    sandwich_mul, C.square, sandwich_scaled, C.sign, one_smul, sandwich_one]

private theorem SignedOperators.conjugation_commute (C : SignedOperators K V I) (i j : I) :
    Commute (C.conjugation i) (C.conjugation j) := by
  classical
  by_cases h : i = j
  · subst j
    exact Commute.refl _
  · rw [commute_iff_eq, SignedOperators.conjugation, SignedOperators.conjugation,
      smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (C.ε i) (C.ε j),
      sandwich_mul, sandwich_mul, C.anti i j h]
    apply congrArg ((C.ε j * C.ε i) • ·)
    let A := C.a j * C.a i
    change sandwich (-A) A = sandwich A (-A)
    calc
      sandwich (-A) A = (-1 : K) • sandwich A A := by
        simpa only [neg_one_smul, one_smul, mul_one] using sandwich_scaled (-1 : K) 1 A A
      _ = sandwich A (-A) := by
        simpa only [neg_one_smul, one_smul, one_mul] using (sandwich_scaled (1 : K) (-1) A A).symm

omit [CharZero K] in
private theorem SignedOperators.conj_fixed (C : SignedOperators K V I) (i : I) (f : Module.End K V) :
    C.conjugation i f = f ↔ Commute (C.a i) f := by
  have hunit : C.a i * (C.ε i • C.a i) = 1 := Units.mul_inv (C.unit i)
  have hunit' : (C.ε i • C.a i) * C.a i = 1 := Units.inv_mul (C.unit i)
  change (C.ε i • sandwich (C.a i) (C.a i)) f = f ↔ _
  rw [LinearMap.smul_apply, sandwich_apply, ← mul_smul_comm]
  constructor
  · intro h
    have hh := congrArg (· * C.a i) h
    rwa [mul_assoc (C.a i * f), hunit', mul_one] at hh
  · intro h
    rw [h.eq, mul_assoc, hunit, mul_one]

omit [CharZero K] in
private theorem SignedOperators.pull_skew (C : SignedOperators K V I) (i : I)
    (b : LinearMap.BilinForm K V) :
    (-C.ε i • C.pullback i) b = b ↔ ∀ x y, b (C.a i x) y + b x (C.a i y) = 0 := by
  have hs (x : V) : C.a i (C.a i x) = C.ε i • x := by
    simpa only [Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply] using
      DFunLike.congr_fun (C.square i) x
  have ht (x y : V) : ((-C.ε i • C.pullback i) b) x y = -C.ε i * b (C.a i x) (C.a i y) := rfl
  constructor
  · intro h x y
    have hh := congrArg (fun (f : LinearMap.BilinForm K V) => f x (C.a i y)) h
    rw [ht, hs, map_smul, smul_eq_mul, ← mul_assoc, neg_mul, C.sign, neg_one_mul] at hh
    linear_combination -hh
  · intro h
    ext x y
    rw [ht]
    have hh := h x (C.a i y)
    rw [hs, map_smul, smul_eq_mul] at hh
    linear_combination -C.ε i * hh + (congrArg (· * b x y) (C.sign i))

private theorem reverse_prod_pull (A : I → Module.End K V) (l : List I) :
    (l.map fun i => pull (A i) (A i)).prod =
      pull ((l.reverse.map A).prod) ((l.reverse.map A).prod) := by
  induction l with
  | nil => simpa using (pull_one (K := K) (V := V)).symm
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, pull_mul]
    simp [List.reverse_cons, List.prod_append]

private theorem prod_scaled_sandwich (A : I → Module.End K V) (ε : I → K) (l : List I) :
    (l.map fun i => ε i • sandwich (A i) (A i)).prod =
      (l.map ε).prod • sandwich (l.map A).prod (l.reverse.map A).prod := by
  induction l with
  | nil => simpa using (sandwich_one (K := K) (V := V)).symm
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm, sandwich_mul]
    simp [List.reverse_cons, List.prod_append]

private theorem prod_scaled_pull (A : I → Module.End K V) (ε : I → K) (l : List I) :
    (l.map fun i => ε i • pull (A i) (A i)).prod =
      (l.map ε).prod • pull (l.reverse.map A).prod (l.reverse.map A).prod := by
  induction l with
  | nil => simpa using (pull_one (K := K) (V := V)).symm
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm, pull_mul]
    simp [List.reverse_cons, List.prod_append]

end SignedAverages

section PairProjection
variable {K W I : Type*} [Field K] [CharZero K] [AddCommGroup W] [Module K W]

private def pairFixed (T : I → Module.End K W) (l : List I) : Submodule K W :=
  fixedMaps (l.flatMap fun i => l.map fun j => T i * T j)

omit [CharZero K] in
private theorem pairFixed_mem (T : I → Module.End K W) (l : List I) (w : W) :
    w ∈ pairFixed T l ↔ ∀ i ∈ l, ∀ j ∈ l, (T i * T j) w = w := by
  change (∀ U ∈ l.flatMap (fun i => l.map fun j => T i * T j), U w = w) ↔ _
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · intro h i hi j hj
    exact h _ ⟨i, hi, j, hj, rfl⟩
  · rintro h _ ⟨i, hi, j, hj, rfl⟩
    exact h i hi j hj

private theorem average_map_isProj (T : I → Module.End K W) (l : List I)
    (hc : ∀ i j, Commute (T i) (T j)) (hs : ∀ i, T i * T i = 1) :
    IsProj (fixedMaps (l.map T)) (average (l.map T)) := by
  apply average_isProj
  · rw [List.pairwise_map]
    induction l with
    | nil => exact List.Pairwise.nil
    | cons i l ih => exact List.pairwise_cons.mpr ⟨fun j _ => hc i j, ih⟩
  · intro U hU
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hU
    exact hs i

private theorem average_map_mem (T : I → Module.End K W) (l : List I)
    (hc : ∀ i j, Commute (T i) (T j)) (hs : ∀ i, T i * T i = 1)
    (w : W) (j : I) (hj : j ∈ l) : T j (average (l.map T) w) = average (l.map T) w :=
  (average_map_isProj T l hc hs).map_mem w _ (List.mem_map_of_mem hj)

private theorem pairAverage_isProj (T : I → Module.End K W) (l : List I) (hl : l ≠ [])
    (hc : ∀ i j, Commute (T i) (T j)) (hs : ∀ i, T i * T i = 1) :
    IsProj (pairFixed T l) (average (l.map T) + average (l.map fun i => -T i)) := by
  have hc' (i j : I) : Commute (-T i) (-T j) := (hc i j).neg_left.neg_right
  have hs' (i : I) : -T i * -T i = 1 := by rw [neg_mul_neg, hs]
  let P := average (l.map T)
  let N := average (l.map fun i => -T i)
  have hp (w : W) (i : I) (hi : i ∈ l) : T i (P w) = P w :=
    average_map_mem T l hc hs w i hi
  have hn (w : W) (i : I) (hi : i ∈ l) : T i (N w) = -(N w) := by
    have h := average_map_mem (fun j => -T j) l hc' hs' w i hi
    rw [LinearMap.neg_apply, neg_eq_iff_eq_neg] at h
    exact h
  constructor
  · intro w
    rw [pairFixed_mem]
    intro i hi j hj
    change (T i * T j) (P w + N w) = _
    rw [Module.End.mul_apply, map_add, hp w j hj, hn w j hj, map_add, hp w i hi,
      map_neg, hn w i hi, neg_neg]
    rfl
  · intro w hw
    obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil l hl
    have hpair := (pairFixed_mem T l w).mp hw
    have hsame (i : I) (hi : i ∈ l) : T i w = T k w := by
      have h := congrArg (T i) (hpair i hi k hk)
      change T i (T i (T k w)) = T i w at h
      exact h.symm.trans (DFunLike.congr_fun (hs i) (T k w))
    let u := (2 : K)⁻¹ • (w + T k w)
    let v := (2 : K)⁻¹ • (w - T k w)
    have huv : u + v = w := by
      rw [← smul_add]
      rw [show w + T k w + (w - T k w) = w + w by abel, ← two_smul K, smul_smul,
        inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0), one_smul]
    have hu : u ∈ fixedMaps (l.map T) := by
      intro U hU
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hU
      change T i ((2 : K)⁻¹ • (w + T k w)) = u
      rw [map_smul, map_add, hsame i hi, show T i (T k w) = w from hpair i hi k hk, add_comm]
    have hv : v ∈ fixedMaps (l.map fun i => -T i) := by
      intro U hU
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hU
      change (-T i) ((2 : K)⁻¹ • (w - T k w)) = v
      rw [LinearMap.neg_apply, map_smul, map_sub, hsame i hi,
        show T i (T k w) = w from hpair i hi k hk, ← smul_neg, neg_sub]
    have hNu : N u = 0 := by
      have h := hn u k hk
      have hC : Commute (T k) N := average_commutes _ _ (fun U hU => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hU
        exact (hc k j).neg_right)
      have h' : T k (N u) = N u := (DFunLike.congr_fun hC.eq u).trans
        (congrArg N (hu _ (List.mem_map_of_mem hk)))
      have hz : (2 : K) • N u = 0 := by
        rw [two_smul, ← neg_eq_iff_add_eq_zero]
        exact h.symm.trans h'
      exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
    have hPv : P v = 0 := by
      have h := hp v k hk
      have hC : Commute (T k) P := average_commutes _ _ (fun U hU => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hU
        exact hc k j)
      have hkv : T k v = -v := by
        have hh := hv _ (List.mem_map_of_mem hk)
        simpa only [LinearMap.neg_apply, neg_eq_iff_eq_neg] using hh
      have h' : T k (P v) = -(P v) := by
        rw [show T k (P v) = P (T k v) from DFunLike.congr_fun hC.eq v, hkv, map_neg]
      have hz : (2 : K) • P v = 0 := by
        rw [two_smul, ← neg_eq_iff_add_eq_zero]
        exact h'.symm.trans h
      exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
    rw [← huv, map_add, LinearMap.add_apply, LinearMap.add_apply,
      (average_map_isProj T l hc hs).map_id u hu,
      (average_map_isProj _ l hc' hs').map_id v hv, hNu, hPv, add_zero, zero_add]

private theorem trace_average [FiniteDimensional K W] (T : I → Module.End K W) (l : List I) :
    trace K W (average (l.map T)) = (2 : K)⁻¹ ^ l.length *
      (l.sublists'.map fun t => trace K W (t.map T).prod).sum := by
  rw [average_sum, List.length_map, map_smul, map_list_sum, List.sublists'_map]
  simp [List.map_map, Function.comp_def]

private theorem trace_pairAverage [FiniteDimensional K W] (T : I → Module.End K W) (l : List I) :
    trace K W (average (l.map T) + average (l.map fun i => -T i)) = (2 : K)⁻¹ ^ l.length *
      (l.sublists'.map fun t => (1 + (-1 : K) ^ t.length) * trace K W (t.map T).prod).sum := by
  have aux (t : List I) : (t.map fun i => -T i).prod = (-1 : K) ^ t.length • (t.map T).prod := by
    induction t with
    | nil => simp
    | cons i t ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ',
        mul_smul_comm, neg_mul, neg_smul, smul_neg, one_mul]
  rw [map_add, trace_average, trace_average, ← mul_add]
  congr 1
  simp only [aux, map_smul, smul_eq_mul, add_mul, one_mul]
  generalize l.sublists' = L
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    ring

end PairProjection

section EvenTrace

variable {K V I : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]

omit [CharZero K] in
private theorem sum_single_list {J : Type*} (l : List J) (hl : l.Nodup) (j : J) (hj : j ∈ l)
    (f : J → K) (hz : ∀ k ∈ l, k ≠ j → f k = 0) : (l.map f).sum = f j := by
  induction l with
  | nil => simp at hj
  | cons k l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hj with rfl | h
    · have hzero : (l.map f).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        exact hz i (by simp [hi]) (fun e => hl.1 (e ▸ hi))
      rw [hzero, add_zero]
    · rw [hz k (by simp) (fun e => hl.1 (e.symm ▸ h)), zero_add,
        ih hl.2 h (fun i hi => hz i (by simp [hi]))]

private theorem trace_even_pull (C : SignedOperators K V I) (l : List I)
    (hl : l.Nodup) (s : I → K) :
    trace K (LinearMap.BilinForm K V)
      (average (K := K) (W := LinearMap.BilinForm K V) (l.map fun i => s i • C.pullback i) +
        average (K := K) (W := LinearMap.BilinForm K V) (l.map fun i => -(s i • C.pullback i))) =
      (2 : K)⁻¹ ^ l.length * (2 * (Module.finrank K V : K)^2) := by
  rw [trace_pairAverage]
  congr 1
  let f := fun t : List I => (1 + (-1 : K) ^ t.length) *
    trace K (LinearMap.BilinForm K V) (t.map fun i => s i • C.pullback i).prod
  change (l.sublists'.map f).sum = _
  rw [sum_single_list _ (List.nodup_sublists'.mpr hl) [] (List.mem_sublists'.mpr (List.nil_sublist _))]
  · simp [f, trace_one, ← pull_one, trace_pull, pow_two, two_mul]; ring
  · intro t ht htne
    dsimp only [f]
    rcases Nat.even_or_odd t.length with he | ho
    · have hd := (List.mem_sublists'.mp ht).nodup hl
      rw [show (t.map fun i => s i • C.pullback i).prod = _ from prod_scaled_pull C.a s t,
        map_smul, trace_pull, C.nonempty_even_trace t.reverse (by simpa using hd)
          (by simpa using he) (by simpa using htne)]
      simp
    · rw [ho.neg_one_pow, add_neg_cancel, zero_mul]

private theorem trace_even_conj (C : SignedOperators K V I) (l : List I)
    (hl : l.Nodup) :
    trace K (Module.End K V)
      (average (l.map C.conjugation) + average (l.map fun i => -C.conjugation i)) =
      (2 : K)⁻¹ ^ l.length * (2 * (Module.finrank K V : K)^2) := by
  rw [trace_pairAverage]
  congr 1
  let f := fun t : List I => (1 + (-1 : K) ^ t.length) *
    trace K (Module.End K V) (t.map C.conjugation).prod
  change (l.sublists'.map f).sum = _
  rw [sum_single_list _ (List.nodup_sublists'.mpr hl) [] (List.mem_sublists'.mpr (List.nil_sublist _))]
  · simp [f, ← sandwich_one, trace_sandwich, trace_one, pow_two, two_mul]; ring
  · intro t ht htne
    dsimp only [f]
    rcases Nat.even_or_odd t.length with he | ho
    · have hd := (List.mem_sublists'.mp ht).nodup hl
      rw [show (t.map C.conjugation).prod = _ from prod_scaled_sandwich C.a C.ε t,
        map_smul, trace_sandwich, C.nonempty_even_trace t hd he htne]
      simp
    · rw [ho.neg_one_pow, add_neg_cancel, zero_mul]

end EvenTrace

section SpinTrace
variable {K S : Type*} [Field K] [CharZero K] [AddCommGroup S] [Module K S]
variable [FiniteDimensional K S] {d : ℕ} {g : Matrix (Fin d) (Fin d) K}

private def signedCvec (rho : SpinRepresentation g S) (hg : ∀ i j, i ≠ j → g i j = 0)
    (hs : ∀ i, g i i * g i i = 1) : SignedOperators K S (Fin d) where
  a := cvec rho
  ε i := -g i i
  sign i := by rw [neg_mul_neg, hs]
  square := cvec_sq rho
  anti i j hij := cvec_anticomm rho (hg i j hij) (hg j i hij.symm)

omit [FiniteDimensional K S] in
private theorem pull_pair_fixed (C : SignedOperators K S (Fin d)) (i j : Fin d) (h : i ≠ j)
    (b : LinearMap.BilinForm K S) :
    ((-C.ε i • C.pullback i) * (-C.ε j • C.pullback j)) b = b ↔
    ∀ x y, b ((C.a i * C.a j) x) y + b x ((C.a i * C.a j) y) = 0 := by
  let A := C.a i * C.a j
  let r := C.ε i * C.ε j
  have hr : (-r) * (-r) = 1 := by
    dsimp [r]
    rw [neg_mul_neg, mul_mul_mul_comm, C.sign, C.sign, mul_one]
  have ha : A * A = (-r) • 1 := by
    dsimp only [A, r]
    rw [mul_assoc, ← mul_assoc (C.a j), C.anti j i h.symm, neg_mul, mul_assoc (C.a i),
      mul_neg, ← mul_assoc, C.square, C.square, smul_mul_smul_comm, mul_one, neg_smul]
  let D : SignedOperators K S Unit :=
    ⟨fun _ => A, fun _ => -r, fun _ => hr, fun _ => ha, fun u v huv => (huv (Subsingleton.elim u v)).elim⟩
  have heq : (-C.ε i • C.pullback i) * (-C.ε j • C.pullback j) =
      -D.ε () • D.pullback () := by
    rw [smul_mul_smul_comm, neg_mul_neg, SignedOperators.pullback, SignedOperators.pullback, pull_mul]
    change r • pull (C.a j * C.a i) (C.a j * C.a i) = - -r • pull A A
    rw [C.anti j i h.symm, ← neg_one_smul K A, pull_scaled, neg_mul_neg, one_mul, one_smul, neg_neg]
  rw [heq]
  exact D.pull_skew () b

end SpinTrace

section SpinDimension
variable {K S : Type*} [Field K] [CharZero K] [AddCommGroup S] [Module K S]
variable [FiniteDimensional K S] {d : ℕ} {g : Matrix (Fin d) (Fin d) K}

omit [CharZero K] [FiniteDimensional K S] in
private theorem pair_conj_fixed {I : Type*} (C : SignedOperators K S I) (i j : I)
    (f : Module.End K S) : (C.conjugation i * C.conjugation j) f = f ↔
      Commute (C.a i * C.a j) f := by
  let A := C.unit i * C.unit j
  have hleft (f' : Module.End K S) : C.conjugation i f' = ↑(C.unit i) * f' * ↑((C.unit i)⁻¹) := by
    simp only [SignedOperators.conjugation, LinearMap.smul_apply, sandwich_apply]
    change C.ε i • (C.a i * f' * C.a i) = C.a i * f' * (C.ε i • C.a i)
    rw [mul_smul_comm]
  have h : (C.conjugation i * C.conjugation j) f = (A : Module.End K S) * f * ↑A⁻¹ := by
    have hright : C.conjugation j f = ↑(C.unit j) * f * ↑((C.unit j)⁻¹) := by
      simp only [SignedOperators.conjugation, LinearMap.smul_apply, sandwich_apply]
      change C.ε j • (C.a j * f * C.a j) = C.a j * f * (C.ε j • C.a j)
      rw [mul_smul_comm]
    simp only [Module.End.mul_apply, hleft, hright, A, mul_inv_rev, Units.val_mul, mul_assoc]
  rw [h]
  change (A : Module.End K S) * f * ↑A⁻¹ = f ↔ Commute (A : Module.End K S) f
  constructor
  · intro he
    have hh := congrArg (· * (A : Module.End K S)) he
    rwa [mul_assoc ((A : Module.End K S) * f), Units.inv_mul, mul_one] at hh
  · intro hc
    rw [hc.eq, mul_assoc, Units.mul_inv, mul_one]

private theorem spin_dim_relation (rho : SpinRepresentation g S) (hd : 0 < d)
    (hg : ∀ i j, i ≠ j → g i j = 0) (hs : ∀ i, g i i * g i i = 1) :
    Module.finrank K (invariantForms rho) = Module.finrank K (schurAlgebra rho) ∧
    2 ^ (d - 1) * Module.finrank K (invariantForms rho) = (Module.finrank K S)^2 := by
  let C := signedCvec rho hg hs
  let T : Fin d → Module.End K (LinearMap.BilinForm K S) := fun i => -C.ε i • C.pullback i
  let l := List.finRange d
  have hne : l ≠ [] := by
    intro h
    have hh := congrArg List.length h
    exact hd.ne' (by simpa [l] using hh)
  have ht (i : Fin d) : T i * T i = 1 := by
    dsimp only [T]
    rw [smul_mul_smul_comm, neg_mul_neg, C.sign, one_smul, C.pullback_sq]
  have hforms : invariantForms rho = pairFixed (K := K) (W := LinearMap.BilinForm K S) T l := by
    ext b
    rw [invariant_iff_pairs rho hg, pairFixed_mem]
    simp only [l, List.mem_finRange, forall_const]
    constructor
    · intro h i j
      by_cases hij : i = j
      · subst j
        rw [ht, Module.End.one_apply]
      · exact (pull_pair_fixed C i j hij b).mpr (h i j hij)
    · intro h i j hij
      exact (pull_pair_fixed C i j hij b).mp (h i j)
  have hr := (pairAverage_isProj (K := K) (W := LinearMap.BilinForm K S) T l hne (fun i j =>
    ((C.pullback_commute i j).smul_left _).smul_right _) ht).trace
  have ht' := trace_even_pull C l (List.nodup_finRange d) (fun i => -C.ε i)
  change trace K _ (average (K := K) (W := LinearMap.BilinForm K S) (l.map T) +
    average (K := K) (W := LinearMap.BilinForm K S) (l.map fun i => -T i)) = _ at ht'
  rw [← hforms, ht', List.length_finRange] at hr
  have hschur : (schurAlgebra rho).toSubmodule = pairFixed C.conjugation l := by
    ext A
    change A ∈ schurAlgebra rho ↔ A ∈ pairFixed C.conjugation l
    rw [schur_iff_pairs rho, pairFixed_mem]
    simp only [l, List.mem_finRange, forall_const, pair_conj_fixed]
    rfl
  have hc := (pairAverage_isProj C.conjugation l hne C.conjugation_commute C.conjugation_sq).trace
  rw [← hschur, trace_even_conj C l (List.nodup_finRange d), List.length_finRange] at hc
  refine ⟨?_, ?_⟩
  · exact_mod_cast hr.symm.trans hc
  · have hn : (2 : K) ≠ 0 := by norm_num
    have h := congrArg (· * (2 : K) ^ (d - 1)) hr
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    have hpow : (2 : K)⁻¹ ^ e.succ * (2 * (Module.finrank K S : K)^2) * (2 : K)^e =
        (Module.finrank K S : K)^2 := by
      rw [pow_succ, inv_pow]
      field_simp
    rw [Nat.succ_sub_one, hpow] at h
    exact_mod_cast (h.trans (mul_comm _ _)).symm

end SpinDimension

section FullTrace

variable {K S : Type*} [Field K] [CharZero K] [AddCommGroup S] [Module K S]
variable {d : ℕ} {g : Matrix (Fin d) (Fin d) K}

private theorem eigenspace_top_of_commutes (rho : SpinRepresentation g S)
    (A : Module.End K S) (hA : ∀ i : Fin d, Commute (cvec rho i) A) {r : K}
    (hr : A.HasEigenvalue r) : A = r • 1 := by
  have h := commutes_clifford rho A hA
  have hstable : SpinStable (Set.range rho.action) (A.eigenspace r) := by
    rintro _ ⟨a, rfl⟩ x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have hh := DFunLike.congr_fun (h a).eq x
    change rho.action a (A x) = A (rho.action a x) at hh
    rw [hx, map_smul] at hh
    exact hh.symm
  have htop := (rho.irreducible.2 _ hstable).resolve_left hr
  apply LinearMap.ext
  intro x
  have hx : x ∈ A.eigenspace r := by rw [htop]; trivial
  exact Module.End.mem_eigenspace_iff.mp hx

private theorem volume_scalar_over_closed [IsAlgClosed K] [FiniteDimensional K S] (rho : SpinRepresentation g S)
    (A : Module.End K S) (hA : ∀ i : Fin d, Commute (cvec rho i) A) : ∃ r : K, A = r • 1 := by
  let _ := rho.irreducible.1
  obtain ⟨r, hr⟩ := A.exists_eigenvalue
  exact ⟨r, eigenspace_top_of_commutes rho A hA hr⟩

omit [CharZero K] in
private theorem square_reverse {I : Type*} (C : SignedOperators K S I) (l : List I) :
    (l.map C.a).prod * (l.reverse.map C.a).prod = (l.map C.ε).prod • 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_nil, List.prod_nil, mul_one]
    rw [mul_assoc (C.a i), ← mul_assoc ((l.map C.a).prod),
      ih, smul_mul_assoc, one_mul, mul_smul_comm, C.square, smul_smul, mul_comm]

private theorem trace_of_only_full_and_empty (d : ℕ) (hd : 0 < d)
    (f : List (Fin d) → K) (hz : ∀ t, t.Sublist (List.finRange d) → t ≠ [] → t ≠ List.finRange d → f t = 0) :
    ((List.finRange d).sublists'.map f).sum = f [] + f (List.finRange d) := by
  classical
  let l := List.finRange d
  have hn : l ≠ [] := fun e => hd.ne' (by simpa [l] using congrArg List.length e)
  let e := fun t : List (Fin d) => if t = [] then f [] else 0
  let v := fun t : List (Fin d) => if t = l then f l else 0
  have he : (l.sublists'.map e).sum = f [] := by
    rw [sum_single_list _ (List.nodup_sublists'.mpr (List.nodup_finRange d)) [] (List.mem_sublists'.mpr (List.nil_sublist _))]
    · simp [e]
    · intro t _ ht
      simp [e, ht]
  have hv : (l.sublists'.map v).sum = f l := by
    rw [sum_single_list _ (List.nodup_sublists'.mpr (List.nodup_finRange d)) l (List.mem_sublists'.mpr (List.Sublist.refl _))]
    · simp [v]
    · intro t _ ht
      simp [v, ht]
  change (l.sublists'.map f).sum = _
  rw [show l.sublists'.map f = l.sublists'.map (fun t => e t + v t) by
    apply List.map_congr_left
    intro t ht
    by_cases h : t = []
    · subst t
      simp [e, v, Ne.symm hn]
    · by_cases h' : t = l
      · subst t
        simp [e, v, hn]
      · simp [e, v, h, h', hz t (List.mem_sublists'.mp ht) h h']]
  rw [List.sum_map_add, he, hv]

private theorem trace_clifford_proper [FiniteDimensional K S] (C : SignedOperators K S (Fin d))
    (t : List (Fin d)) (ht : t.Sublist (List.finRange d)) (hne : t ≠ []) (hfull : t ≠ List.finRange d) :
    trace K S (t.map C.a).prod = 0 := by
  rcases Nat.even_or_odd t.length with he | ho
  · exact C.nonempty_even_trace t (ht.nodup (List.nodup_finRange d)) he hne
  · have hex : ∃ i : Fin d, i ∉ t := by
      classical
      by_contra! hn
      apply hfull
      apply ht.eq_of_length_le
      have ht' : t.toFinset = Finset.univ := by ext i; simp [hn i]
      have hcard := congrArg Finset.card ht'
      simpa [List.toFinset_card_of_nodup (ht.nodup (List.nodup_finRange d))] using hcard.ge
    obtain ⟨i, hi⟩ := hex
    exact C.odd_trace_of_outside t ho i hi

private theorem fullComm_finrank_closed [IsAlgClosed K] [FiniteDimensional K S] (rho : SpinRepresentation g S)
    (C : SignedOperators K S (Fin d)) (hC : C.a = cvec rho) :
    Module.finrank K (fixedMaps ((List.finRange d).map C.conjugation)) = 1 := by
  let _ := rho.irreducible.1
  have hspan : fixedMaps ((List.finRange d).map C.conjugation) =
      Submodule.span K ({(1 : Module.End K S)} : Set (Module.End K S)) := by
    ext f
    change (∀ T ∈ (List.finRange d).map C.conjugation, T f = f) ↔ _
    simp only [List.mem_map, List.mem_finRange, true_and, Submodule.mem_span_singleton]
    constructor
    · intro hf
      have hComm i : Commute (cvec rho i) f := hC ▸
        (C.conj_fixed i f).mp (hf _ ⟨i, rfl⟩)
      obtain ⟨r, rfl⟩ := volume_scalar_over_closed rho f hComm
      exact ⟨r, rfl⟩
    · rintro ⟨r, rfl⟩ _ ⟨i, rfl⟩
      exact (C.conj_fixed i _).mpr ((Commute.one_right _).smul_right r)
  rw [hspan]
  exact finrank_span_singleton (by exact one_ne_zero)

end FullTrace

section ComplexDimension

variable {S : Type*} [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S] {d : ℕ}

private theorem complex_dims (rho : SpinRepresentation (1 : Matrix (Fin d) (Fin d) ℂ) S)
    (hd : 0 < d) : Module.finrank ℂ (invariantForms rho) = Module.finrank ℂ (schurAlgebra rho) ∧
      Module.finrank ℂ (invariantForms rho) = if Even d then 2 else 1 := by
  classical
  let hg : ∀ i j : Fin d, i ≠ j → (1 : Matrix (Fin d) (Fin d) ℂ) i j = 0 :=
    fun i j h => Matrix.one_apply_ne h
  let hs : ∀ i : Fin d, (1 : Matrix (Fin d) (Fin d) ℂ) i i *
      (1 : Matrix (Fin d) (Fin d) ℂ) i i = 1 := fun i => by simp
  let C := signedCvec rho hg hs
  let l := List.finRange d
  let N : ℂ := Module.finrank ℂ S
  have hdim := spin_dim_relation rho hd hg hs
  refine ⟨hdim.1, ?_⟩
  let f : List (Fin d) → ℂ := fun t => trace ℂ (Module.End ℂ S) (t.map C.conjugation).prod
  have hf (t : List (Fin d)) : f t = (t.map C.ε).prod * trace ℂ S (t.map C.a).prod *
      trace ℂ S (t.reverse.map C.a).prod := by
    dsimp only [f]
    rw [show (t.map C.conjugation).prod = _ from prod_scaled_sandwich C.a C.ε t,
      map_smul, trace_sandwich, smul_eq_mul, mul_assoc]
  have hnil : f [] = N^2 := by
    rw [hf]
    simp [N, pow_two, trace_one]
  have hl : f l = if Even d then 0 else N^2 := by
    rcases Nat.even_or_odd d with he | ho
    · rw [if_pos he, hf, C.nonempty_even_trace l (List.nodup_finRange d) (by simpa [l])
        (fun e => hd.ne' (by simpa [l] using congrArg List.length e)), mul_zero, zero_mul]
    · have hnot : ¬ Even d := by rintro ⟨k, hk⟩; obtain ⟨m, hm⟩ := ho; omega
      rw [if_neg hnot, hf]
      let A := (l.map C.a).prod
      let B := (l.reverse.map C.a).prod
      have he' : Even (l.length - 1) := by
        obtain ⟨n, hn⟩ := ho
        refine ⟨n, ?_⟩
        simp only [l, List.length_finRange]
        omega
      have hc (i : Fin d) : Commute (cvec rho i) A := by
        change C.a i * A = A * C.a i
        rw [C.move_inside i l (List.nodup_finRange d) (by simp [l]), he'.neg_one_pow, one_smul]
      obtain ⟨r, hr⟩ := volume_scalar_over_closed rho A hc
      have hsign : ∀ t : List (Fin d), (t.map C.ε).prod * (t.map C.ε).prod = 1 := by
        intro t
        induction t with
        | nil => simp
        | cons i t ih =>
          simp only [List.map_cons, List.prod_cons]
          rw [mul_mul_mul_comm, C.sign, ih, one_mul]
      have ht := square_reverse C l
      change A * B = _ at ht
      rw [hr, smul_mul_assoc, one_mul] at ht
      have ht' := congrArg (trace ℂ S) ht
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, trace_one] at ht'
      change (l.map C.ε).prod * trace ℂ S A * trace ℂ S B = N^2
      rw [hr, map_smul, smul_eq_mul, trace_one]
      change (l.map C.ε).prod * (r * N) * trace ℂ S B = N^2
      calc
        _ = (l.map C.ε).prod * N * (r * trace ℂ S B) := by ring
        _ = _ := by rw [ht']; linear_combination N^2 * hsign l
  have hproj := (average_map_isProj C.conjugation l C.conjugation_commute C.conjugation_sq).trace
  rw [fullComm_finrank_closed rho C rfl, Nat.cast_one, trace_average] at hproj
  change (2 : ℂ)⁻¹ ^ l.length * (l.sublists'.map f).sum = 1 at hproj
  rw [trace_of_only_full_and_empty d hd f (fun t ht hne hnot => by
    rw [hf, trace_clifford_proper C t ht hne hnot, mul_zero, zero_mul]), hnil, hl] at hproj
  have hproj' : N^2 + (if Even d then 0 else N^2) = (2 : ℂ)^d := by
    have h := congrArg ((2 : ℂ)^d * ·) hproj
    simp only [l, List.length_finRange, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)), one_mul, mul_one] at h
    exact h
  have htwo : (2 : ℂ) ^ d = 2 * (2 : ℂ) ^ (d-1) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    simp [pow_succ']
  have hspin : (2 : ℂ) ^ (d-1) * (Module.finrank ℂ (invariantForms rho) : ℂ) = N^2 := by
    dsimp [N]
    exact_mod_cast hdim.2
  by_cases he : Even d
  · rw [if_pos he]
    rw [if_pos he, add_zero, ← hspin, htwo, mul_comm (2 : ℂ)] at hproj'
    exact_mod_cast (mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)) hproj')
  · rw [if_neg he]
    rw [if_neg he, ← two_mul, htwo] at hproj'
    have h := mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hproj'
    rw [h] at hspin
    have hEq : (Module.finrank ℂ (invariantForms rho) : ℂ) = 1 :=
      mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)) (hspin.trans (mul_one _).symm)
    exact_mod_cast hEq

end ComplexDimension

section RealAveraging

variable {S I : Type*} [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]

private abbrev realForm (S : Type*) [AddCommGroup S] [Module ℝ S] := LinearMap.BilinForm ℝ S

private def startForm : realForm S := Matrix.toBilin (Module.finBasis ℝ S) 1

private theorem startForm_apply (x y : S) :
    startForm x y = ∑ i, (Module.finBasis ℝ S).repr x i * (Module.finBasis ℝ S).repr y i := by
  classical
  simp [startForm, Matrix.toBilin_apply, Matrix.one_apply, mul_ite, ite_mul]

private theorem startForm_symm (x y : S) : startForm x y = startForm y x := by
  simp only [startForm_apply, mul_comm]

private theorem startForm_nonneg (x : S) : 0 ≤ startForm x x := by
  rw [startForm_apply]
  exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

private theorem startForm_pos (x : S) (hx : x ≠ 0) : 0 < startForm x x := by
  rw [startForm_apply]
  let b := Module.finBasis ℝ S
  have hi : ∃ i, b.repr x i ≠ 0 := by
    by_contra! h
    apply hx
    exact b.repr.injective (by ext i; simp [h i])
  obtain ⟨i, hi⟩ := hi
  exact lt_of_lt_of_le (mul_self_pos.mpr hi) (Finset.single_le_sum
    (f := fun j => b.repr x j * b.repr x j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))

private def avgForm (C : SignedOperators ℝ S I) (l : List I) : realForm S :=
  average (l.map C.pullback) startForm

private theorem avgForm_fixed (C : SignedOperators ℝ S I) (l : List I) (i : I) (hi : i ∈ l)
    (x y : S) : avgForm C l (C.a i x) (C.a i y) = avgForm C l x y := by
  have h := average_map_mem C.pullback l C.pullback_commute C.pullback_sq startForm i hi
  exact congrArg (fun (b : realForm S) => b x y) h

private theorem avgForm_formula (C : SignedOperators ℝ S I) (l : List I) (x y : S) :
    avgForm C l x y = (2 : ℝ)⁻¹ ^ l.length *
      (l.sublists'.map fun t => startForm ((t.reverse.map C.a).prod x) ((t.reverse.map C.a).prod y)).sum := by
  simp only [avgForm, average_sum, List.length_map, List.sublists'_map, List.map_map,
    Function.comp_def, LinearMap.smul_apply, smul_eq_mul]
  congr 1
  generalize l.sublists' = L
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, ih]
    rw [show (t.map C.pullback).prod = _ from reverse_prod_pull C.a t, pull_apply]

private theorem avgForm_symm (C : SignedOperators ℝ S I) (l : List I) (x y : S) :
    avgForm C l x y = avgForm C l y x := by
  rw [avgForm_formula, avgForm_formula]
  congr 1
  congr 1
  exact List.map_congr_left (fun t _ => startForm_symm _ _)

private theorem avgForm_pos (C : SignedOperators ℝ S I) (l : List I) (x : S) (hx : x ≠ 0) :
    0 < avgForm C l x x := by
  rw [avgForm_formula]
  apply mul_pos (pow_pos (by norm_num) _)
  apply lt_of_lt_of_le (startForm_pos x hx)
  apply List.single_le_sum
  · intro r hr
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr
    exact startForm_nonneg _
  · exact List.mem_map.mpr ⟨[], List.mem_sublists'.mpr (List.nil_sublist _), rfl⟩

@[instance_reducible]
private def bilinearCore (B : realForm S) (hS : ∀ x y, B x y = B y x)
    (hP : ∀ x ≠ 0, 0 < B x x) : InnerProductSpace.Core ℝ S where
  inner x y := B x y
  conj_inner_symm x y := by simpa using hS y x
  re_inner_nonneg x := by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hP x hx).le
  add_left x y z := by rw [map_add, LinearMap.add_apply]
  smul_left x y r := by rw [map_smul, LinearMap.smul_apply]; rfl
  definite x hx := by by_contra hn; exact (hP x hn).ne' hx

private theorem symmetric_exists_eigenvalue [Nontrivial S] (B : realForm S)
    (hS : ∀ x y, B x y = B y x) (hP : ∀ x ≠ 0, 0 < B x x) (A : Module.End ℝ S)
    (hA : ∀ x y, B (A x) y = B x (A y)) : ∃ r : ℝ, A.HasEigenvalue r := by
  let core : InnerProductSpace.Core ℝ S := bilinearCore B hS hP
  let _ : NormedAddCommGroup S := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ S :=
    { core.toCore, (InnerProductSpace.Core.toNormedSpace : NormedSpace ℝ S) with
      norm_sq_eq_re_inner := fun x => Real.sq_sqrt (core.re_inner_nonneg x) }
  have ha : A.IsSymmetric := hA
  have hn : 0 < Module.finrank ℝ S := Module.finrank_pos
  exact ⟨_, ha.hasEigenvalue_eigenvalues rfl ⟨0, hn⟩⟩

private theorem trace_zero_of_form_diag (B : realForm S)
    (hS : ∀ x y, B x y = B y x) (hP : ∀ x ≠ 0, 0 < B x x) (A : Module.End ℝ S)
    (hA : ∀ x, B (A x) x = 0) : trace ℝ S A = 0 := by
  let core : InnerProductSpace.Core ℝ S := bilinearCore B hS hP
  let _ : NormedAddCommGroup S := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ S :=
    { core.toCore, (InnerProductSpace.Core.toNormedSpace : NormedSpace ℝ S) with
      norm_sq_eq_re_inner := fun x => Real.sq_sqrt (core.re_inner_nonneg x) }
  let b := stdOrthonormalBasis ℝ S
  rw [trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  apply Finset.sum_eq_zero
  intro i _
  simp only [Matrix.diag, toMatrix_apply, OrthonormalBasis.coe_toBasis]
  have h := b.repr_apply_apply (A (b i)) i
  change b.toBasis.repr (A (b i)) i = B (b i) (A (b i)) at h
  exact h.trans ((hS _ _).trans (hA _))

end RealAveraging

section RealEquation
variable {S : Type*} [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S] {d : ℕ}
variable {g : Matrix (Fin d) (Fin d) ℝ}

private def fullSymm (C : SignedOperators ℝ S (Fin d)) : Submodule ℝ (realForm S) :=
  fixedMaps (swapForm :: (List.finRange d).map C.pullback)

omit [FiniteDimensional ℝ S] in
private theorem fullSymm_mem (C : SignedOperators ℝ S (Fin d)) (B : realForm S) :
    B ∈ fullSymm C ↔ (∀ x y, B x y = B y x) ∧ (∀ i x y, B (C.a i x) (C.a i y) = B x y) := by
  change (∀ T ∈ swapForm :: (List.finRange d).map C.pullback, T B = B) ↔ _
  constructor
  · intro h
    refine ⟨fun x y => ?_, fun i x y => ?_⟩
    · exact congrArg (fun (b : realForm S) => b y x) (h swapForm (by simp))
    · exact congrArg (fun (b : realForm S) => b x y) (h (C.pullback i) (by simp [List.mem_map]))
  · rintro ⟨hs, hi⟩ T hT
    rcases List.mem_cons.mp hT with rfl | hT
    · ext x y
      exact hs y x
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hT
      ext x y
      exact hi i x y

private theorem real_symm_finrank (rho : SpinRepresentation g S)
    (C : SignedOperators ℝ S (Fin d)) (hC : C.a = cvec rho) : Module.finrank ℝ (fullSymm C) = 1 := by
  let _ := rho.irreducible.1
  let l := List.finRange d
  let B := avgForm C l
  have hsym := avgForm_symm C l
  have hpos := avgForm_pos C l
  have hpres i := avgForm_fixed C l i (by simp [l])
  have hB : B ∈ fullSymm C := (fullSymm_mem C B).mpr ⟨hsym, hpres⟩
  have hnd : B.Nondegenerate := ⟨fun x hx => by by_contra hn; exact (hpos x hn).ne' (hx x),
    fun x hx => by by_contra hn; exact (hpos x hn).ne' (hx x)⟩
  have hne : B ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    intro h
    have hp := hpos x hx
    change 0 < B x x at hp
    rw [h] at hp
    simp at hp
  have hspan : fullSymm C = Submodule.span ℝ ({B} : Set (realForm S)) := by
    ext b
    rw [Submodule.mem_span_singleton]
    constructor
    · intro hb
      obtain ⟨hbs, hbp⟩ := (fullSymm_mem C b).mp hb
      let A : Module.End ℝ S := LinearMap.comp (B.toDual hnd).symm.toLinearMap b
      have ha (x y : S) : B (A x) y = b x y := by
        change B ((B.toDual hnd).symm (b x)) y = _
        rw [← LinearMap.BilinForm.toDual_def hnd, LinearEquiv.apply_symm_apply]
      have has (x y : S) : B (A x) y = B x (A y) := by rw [ha, hsym x (A y), ha, hbs]
      have hac (i : Fin d) : Commute (cvec rho i) A := by
        rw [← hC]
        apply LinearMap.ext
        intro x
        apply (B.toDual hnd).injective
        apply LinearMap.ext
        intro y
        simp only [LinearMap.BilinForm.toDual_def, Module.End.mul_apply]
        obtain ⟨z, rfl⟩ : ∃ z, C.a i z = y :=
          ⟨(↑((C.unit i)⁻¹) : Module.End ℝ S) y, DFunLike.congr_fun (Units.mul_inv (C.unit i)) y⟩
        rw [hpres, ha, ha, hbp]
      obtain ⟨r, hr⟩ := symmetric_exists_eigenvalue B hsym hpos A has
      have h := eigenspace_top_of_commutes rho A hac hr
      refine ⟨r, ?_⟩
      ext x y
      rw [← ha, h]
      simp
    · rintro ⟨r, rfl⟩
      exact (fullSymm C).smul_mem r hB
  rw [hspan]
  exact finrank_span_singleton hne

omit [FiniteDimensional ℝ S] in
private theorem swapForm_sq : (swapForm : Module.End ℝ (realForm S)) * swapForm = 1 := by
  apply LinearMap.ext
  intro b
  ext x y
  rfl

omit [FiniteDimensional ℝ S] in
private theorem swapForm_commute (A : Module.End ℝ S) : Commute swapForm (pull A A) := by
  apply LinearMap.ext
  intro b
  ext x y
  rfl

private theorem volume_preserves_avg (C : SignedOperators ℝ S (Fin d)) (t : List (Fin d))
    (ht : t ⊆ List.finRange d) (x y : S) :
    let A := (t.map C.a).prod
    avgForm C (List.finRange d) (A x) (A y) = avgForm C (List.finRange d) x y := by
  induction t with
  | nil => simp
  | cons i t ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [avgForm_fixed _ _ _ (ht (by simp)), ih (fun j hj => ht (by simp [hj]))]

private theorem reverse_sign {K : Type*} [Field K] [CharZero K]
    {V I : Type*} [AddCommGroup V] [Module K V] (C : SignedOperators K V I)
    (l : List I) (hn : l.Nodup) :
    (l.reverse.map C.a).prod = (-1 : K) ^ (l.length / 2) • (l.map C.a).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at hn
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, List.length_cons, ih hn.2, smul_mul_assoc]
    have hm := C.move_outside i l hn.1
    have hsq : (-1 : K)^l.length * (-1 : K)^l.length = 1 := by rw [← mul_pow]; simp
    have hmove : (l.map C.a).prod * C.a i = (-1 : K)^l.length • (C.a i * (l.map C.a).prod) := by
      rw [hm, smul_smul, hsq, one_smul]
    rw [hmove, smul_smul, ← pow_add, neg_one_pow_eq_pow_mod_two (l.length / 2 + l.length),
      neg_one_pow_eq_pow_mod_two ((l.length + 1) / 2)]
    have hmod : (l.length / 2 + l.length) % 2 = ((l.length + 1) / 2) % 2 := by
      have hn : l.length % 2 ≤ 1 := by omega
      rcases Nat.eq_zero_or_pos (l.length % 2) with hh | hh <;> omega
    rw [hmod]

private theorem monomial_square {K : Type*} [Field K] [CharZero K]
    {V I : Type*} [AddCommGroup V] [Module K V] (C : SignedOperators K V I)
    (l : List I) (hn : l.Nodup) :
    (l.map C.a).prod * (l.map C.a).prod =
      ((-1 : K) ^ (l.length / 2) * (l.map C.ε).prod) • 1 := by
  have h := square_reverse C l
  rw [reverse_sign C l hn, mul_smul_comm] at h
  have hh := congrArg (((-1 : K) ^ (l.length / 2)) • ·) h
  rw [smul_smul, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] at hh
  exact hh

private theorem weight_sign {K : Type*} [Field K] {V I : Type*} [AddCommGroup V] [Module K V]
    (C : SignedOperators K V I) (l : List I) :
    ((-1 : K)^ (l.length / 2) * (l.map C.ε).prod) ^ 2 = 1 := by
  rw [mul_pow, ← pow_mul, Nat.mul_comm (l.length / 2) 2, pow_mul, show (-1 : K)^2 = 1 by ring, one_pow, one_mul, pow_two,
    ← List.prod_map_mul]
  simp [C.sign]

private def weight {I : Type*} (ε : I → ℝ) (t : List I) : ℝ :=
  (-1) ^ (t.length / 2) * (t.map ε).prod

private theorem fullSymm_trace_equation (rho : SpinRepresentation g S) (hd : 0 < d)
    (C : SignedOperators ℝ S (Fin d)) (hC : C.a = cvec rho) :
    let l := List.finRange d
    let N : ℝ := Module.finrank ℝ S
    let G := (l.sublists'.map (weight C.ε)).sum
    let k : ℝ := if Odd d ∧ weight C.ε l = 1 then 2 else 1
    k * N^2 + G * N = 2^(d+1) := by
  classical
  let _ := rho.irreducible.1
  dsimp only
  let l := List.finRange d
  let N : ℝ := Module.finrank ℝ S
  let G := (l.sublists'.map (weight C.ε)).sum
  let A := (l.map C.a).prod
  let k : ℝ := if Odd d ∧ weight C.ε l = 1 then 2 else 1
  change k * N^2 + G * N = 2^(d+1)
  let B := avgForm C l
  have hB := avgForm_symm C l
  have hP := avgForm_pos C l
  have hA (x y : S) : B (A x) (A y) = B x y := volume_preserves_avg C l (fun _ h => h) x y
  have hsq := monomial_square C l (List.nodup_finRange d)
  change A * A = weight C.ε l • 1 at hsq
  have hsq' (x : S) : A (A x) = weight C.ε l • x := DFunLike.congr_fun hsq x
  have hvolume : (trace ℝ S A)^2 = if Odd d ∧ weight C.ε l = 1 then N^2 else 0 := by
    rcases Nat.even_or_odd d with he | ho
    · have hnot : ¬ Odd d := by rw [Nat.even_iff] at he; rw [Nat.odd_iff]; omega
      rw [if_neg (fun h => hnot h.1), C.nonempty_even_trace l (List.nodup_finRange d)
        (by simpa [l]) (fun e => hd.ne' (by simpa [l] using congrArg List.length e)), zero_pow (by decide)]
    · by_cases hw : weight C.ε l = 1
      · rw [if_pos ⟨ho, hw⟩]
        have hSymm (x y : S) : B (A x) y = B x (A y) := by
          simpa [hsq' y, hw] using hA x (A y)
        have hcm (i : Fin d) : Commute (cvec rho i) A := by
          rw [← hC]
          have hpar : Even (l.length - 1) := by
            obtain ⟨m, hm⟩ := ho
            exact ⟨m, by simp [l]; omega⟩
          rw [commute_iff_eq, C.move_inside i l (List.nodup_finRange d) (by simp [l]), hpar.neg_one_pow, one_smul]
        obtain ⟨r, hr⟩ := symmetric_exists_eigenvalue B hB hP A hSymm
        have hscalar := eigenspace_top_of_commutes rho A hcm hr
        have hR : r^2 = 1 := by
          obtain ⟨x, hx⟩ := exists_ne (0 : S)
          have h := hsq' x
          simp only [hscalar, LinearMap.smul_apply, Module.End.one_apply, ← mul_smul, ← pow_two, hw] at h
          exact (smul_left_injective ℝ hx) h
        rw [hscalar, map_smul, smul_eq_mul, trace_one, mul_pow, hR, one_mul]
      · have hw' : weight C.ε l = -1 := by
          have h := weight_sign C l
          change weight C.ε l ^ 2 = 1 at h
          rcases sq_eq_one_iff.mp h with h' | h' <;> tauto
        rw [if_neg (fun h => hw h.2), trace_zero_of_form_diag B hB hP A, zero_pow (by decide)]
        intro x
        have h := hA x (A x)
        rw [hsq', hw', neg_one_smul, map_neg, hB x (A x)] at h
        linear_combination -h / 2
  have hPj : IsProj (fullSymm C) (average (swapForm :: l.map C.pullback)) := by
    apply average_isProj
    · rw [List.pairwise_cons]
      exact ⟨fun T ht => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht; exact swapForm_commute _,
        List.pairwise_map.mpr (by
          suffices ∀ t : List (Fin d), t.Pairwise (fun i j => Commute (C.pullback i) (C.pullback j)) from this l
          intro t
          induction t with
          | nil => exact List.Pairwise.nil
          | cons i t ih => exact List.pairwise_cons.mpr ⟨fun j _ => C.pullback_commute i j, ih⟩)⟩
    · intro T ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact swapForm_sq
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
        exact C.pullback_sq i
  let _ : AddCommGroup ↥(fullSymm C) := (fullSymm C).addCommGroup
  let _ : AddCommGroup ↥(LinearMap.ker (average (swapForm :: l.map C.pullback))) :=
    (LinearMap.ker (average (swapForm :: l.map C.pullback))).addCommGroup
  have hp := hPj.trace
  rw [real_symm_finrank rho C hC, Nat.cast_one, average_cons, map_smul, smul_eq_mul,
    add_mul, one_mul, map_add, trace_average] at hp
  have hf : ∀ t ∈ l.sublists',
      trace ℝ (realForm S) (t.map C.pullback).prod = (trace ℝ S (t.reverse.map C.a).prod)^2 := by
    intro t _
    rw [show (t.map C.pullback).prod = _ from reverse_prod_pull C.a t, trace_pull, pow_two]
  have hsum : (l.sublists'.map fun t => trace ℝ (realForm S) (t.map C.pullback).prod).sum = k * N^2 := by
    rw [trace_of_only_full_and_empty d hd _ (fun t ht hn hnot => by
      rw [hf _ (List.mem_sublists'.mpr ht), reverse_sign C t (ht.nodup (List.nodup_finRange d)),
        map_smul, trace_clifford_proper C t ht hn hnot]
      simp)]
    rw [hf [] (List.mem_sublists'.mpr (List.nil_sublist _)),
      hf l (List.mem_sublists'.mpr (List.Sublist.refl _))]
    simp only [List.reverse_nil, List.map_nil, List.prod_nil, trace_one]
    rw [reverse_sign C l (List.nodup_finRange d), map_smul, smul_eq_mul, mul_pow,
      ← pow_mul, Nat.mul_comm (l.length / 2) 2, pow_mul, show (-1 : ℝ)^2 = 1 by norm_num,
      one_pow, one_mul, hvolume]
    change N^2 + (if Odd d ∧ weight C.ε l = 1 then N^2 else 0) = k * N^2
    by_cases h : Odd d ∧ weight C.ε l = 1 <;> simp [k, h, two_mul]
  have hswap : trace ℝ (realForm S) (swapForm * average (l.map C.pullback)) =
      (2 : ℝ)⁻¹ ^ l.length * (G * N) := by
    have hlmul (f : Module.End ℝ (realForm S)) : LinearMap.mul ℝ _ swapForm f = swapForm * f := rfl
    have he := congrArg (fun T : Module.End ℝ (realForm S) =>
      trace ℝ (realForm S) (swapForm * T)) (average_sum (l.map C.pullback))
    rw [he, ← hlmul, map_smul, map_smul, smul_eq_mul, List.length_map, map_list_sum,
      map_list_sum, List.sublists'_map]
    simp only [List.map_map, Function.comp_def, hlmul]
    congr 1
    rw [show G * N = (l.sublists'.map fun t => weight C.ε t * N).sum from
      (List.sum_map_mul_right l.sublists' (weight C.ε) N).symm]
    congr 1
    apply List.map_congr_left
    intro t ht
    have h := (List.mem_sublists'.mp ht).nodup (List.nodup_finRange d)
    rw [show (t.map C.pullback).prod = _ from reverse_prod_pull C.a t,
      trace_pull_swap, monomial_square C t.reverse (by simpa using h), map_smul,
      smul_eq_mul, trace_one]
    rw [List.length_reverse, List.map_reverse (f := C.ε), List.prod_reverse]
    rfl
  rw [hsum, hswap, ← mul_add, ← mul_assoc, ← pow_succ', List.length_finRange, inv_pow] at hp
  have h := congrArg ((2 : ℝ) ^ (d + 1) * ·) hp
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), one_mul, mul_one] at h
  exact h

end RealEquation

section GaussSum

private def gaussianMinus : GaussianInt := ⟨1, -1⟩
private def gaussianPlus : GaussianInt := ⟨1, 1⟩
private def gaussianSignature (p q : ℕ) : GaussianInt := gaussianMinus ^ p * gaussianPlus ^ q

private def signVector (p q : ℕ) (i : Fin (p + q)) : ℝ := if i.val < p then -1 else 1

private theorem signature_diag (p q : ℕ) (i : Fin (p + q)) :
    -signatureMatrix p q i i = signVector p q i := by
  by_cases hi : i.val < p <;> simp [signatureMatrix, signVector, hi]

private theorem list_sign_factors {R : Type*} [Monoid R] (a b : R) (p q : ℕ) :
    ((List.finRange (p + q)).map fun (i : Fin (p + q)) => if i.val < p then a else b).prod = a ^ p * b ^ q := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.succ_add, List.finRange_succ]
    simp only [List.map_cons, Fin.val_zero, Nat.zero_lt_succ, if_true, List.map_map,
      Function.comp_def, Fin.val_succ, Nat.succ_lt_succ_iff, List.prod_cons, ih, pow_succ', mul_assoc]

private theorem full_weight (p q : ℕ) :
    weight (signVector p q) (List.finRange (p+q)) = (-1 : ℝ) ^ ((p+q)/2 + p) := by
  unfold weight signVector
  rw [List.length_finRange, list_sign_factors, one_pow, mul_one, pow_add]

private theorem product_sublists {R I : Type*} [CommRing R] (f : I → R) (l : List I) :
    (l.sublists'.map fun t => (t.map f).prod).sum = (l.map fun i => 1 + f i).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.sublists'_cons, List.map_append, List.map_map, List.sum_append, Function.comp_def,
      List.map_cons, List.prod_cons, List.sum_map_mul_left, ih, add_mul, one_mul]

private theorem complex_phase (n : ℕ) (x : ℝ) :
    (Complex.I ^ n * (x : ℂ)).re + (Complex.I ^ n * (x : ℂ)).im = (-1 : ℝ)^(n/2) * x := by
  have h : n = 2*(n/2) + n%2 := by omega
  have hI : Complex.I ^ n = ((-1 : ℝ)^(n/2) : ℂ) * Complex.I^(n%2) := by
    conv_lhs => rw [h, pow_add, pow_mul, Complex.I_sq]
    push_cast
    rfl
  rw [hI, ← Complex.ofReal_pow]
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hn with h0 | h1
  · simp only [h0, pow_zero, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im, add_zero]
  · simp only [h1, pow_one, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, sub_zero, zero_add, zero_sub, neg_zero, add_zero]

private theorem gauss_sum_formula (p q : ℕ) :
    ((List.finRange (p+q)).sublists'.map (weight (signVector p q))).sum =
      ((gaussianSignature p q).re : ℝ) + ((gaussianSignature p q).im : ℝ) := by
  let l := List.finRange (p + q)
  let ε := signVector p q
  let f : Fin (p+q) → ℂ := fun i => Complex.I * (ε i : ℂ)
  let phase : ℂ →+ ℝ := Complex.reAddGroupHom + Complex.imAddGroupHom
  have hterm (t : List (Fin (p+q))) : phase (t.map f).prod = weight ε t := by
    have hf : (t.map f).prod = Complex.I ^ t.length * ((t.map ε).prod : ℂ) := by
      induction t with
      | nil => simp
      | cons i t ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, f, ih, pow_succ', Complex.ofReal_mul]
        ring
    rw [hf]
    exact complex_phase t.length (t.map ε).prod
  change (l.sublists'.map (weight ε)).sum = _
  rw [show l.sublists'.map (weight ε) = (l.sublists'.map (fun t => (t.map f).prod)).map phase from by
    simp only [List.map_map, Function.comp_def, hterm]]
  rw [← map_list_sum, product_sublists]
  have hprod : (l.map fun i => 1 + f i).prod = GaussianInt.toComplex (gaussianSignature p q) := by
    have hmap : l.map (fun i => 1 + f i) = l.map (fun (i : Fin (p + q)) => if i.val < p then
        GaussianInt.toComplex gaussianMinus else GaussianInt.toComplex gaussianPlus) := by
      apply List.map_congr_left
      intro i _
      by_cases hi : (i : ℕ) < p <;>
        simp [f, ε, signVector, hi, gaussianMinus, gaussianPlus, GaussianInt.toComplex_def']
    rw [hmap, list_sign_factors, gaussianSignature, map_mul, map_pow, map_pow]
  rw [hprod]
  change (GaussianInt.toComplex (gaussianSignature p q)).re +
    (GaussianInt.toComplex (gaussianSignature p q)).im = _
  simp only [← GaussianInt.intCast_re, ← GaussianInt.intCast_im]

end GaussSum

section RealTable

private def baseCandidate (p q : ℕ) : ℕ :=
  (if ((p : ℤ) - q) % 8 = 0 ∨ ((p : ℤ) - q) % 8 = 6 ∨ ((p : ℤ) - q) % 8 = 7
    then 1 else 2) * 2 ^ ((p+q)/2)

private def realCoeff (p q : ℕ) : ℕ :=
  if (p + q) % 2 = 1 ∧ ((p + q) / 2 + p) % 2 = 0 then 2 else 1

private theorem realCoeff_pos (p q : ℕ) : 0 < realCoeff p q := by
  unfold realCoeff
  split <;> decide

private theorem baseCandidate_pos (p q : ℕ) : 0 < baseCandidate p q := by
  unfold baseCandidate
  split <;> positivity

private theorem base_table (p q : ℕ) (hp : p < 8) (hq : q < 8) :
    (realCoeff p q : ℤ) * (baseCandidate p q : ℤ)^2 +
      ((gaussianSignature p q).re + (gaussianSignature p q).im) * (baseCandidate p q : ℤ) = 2^(p+q+1) ∧
    2 * baseCandidate p q ^ 2 = 2 ^ (p+q) * realFormDimensionTable ((p : ℤ) - q) := by
  interval_cases p <;> interval_cases q <;> decide

private theorem gaussian_period (p q : ℕ) :
    gaussianSignature p q = (16 : GaussianInt) ^ (p/8 + q/8) * gaussianSignature (p%8) (q%8) := by
  have h₁ : gaussianMinus ^ 8 = 16 := by decide
  have h₂ : gaussianPlus ^ 8 = 16 := by decide
  unfold gaussianSignature
  have hp : p = p % 8 + 8 * (p / 8) := by omega
  have hq : q = q % 8 + 8 * (q / 8) := by omega
  conv_lhs => rw [hp, hq, pow_add, pow_add, pow_mul, pow_mul, h₁, h₂]
  rw [pow_add]
  ac_rfl

private theorem gauss_real_period (p q : ℕ) :
    ((gaussianSignature p q).re : ℝ) + ((gaussianSignature p q).im : ℝ) =
      16 ^ (p/8+q/8) * (((gaussianSignature (p%8) (q%8)).re : ℝ) +
        ((gaussianSignature (p%8) (q%8)).im : ℝ)) := by
  rw [gaussian_period]
  let m : ℤ := (16 : ℤ) ^ (p/8+q/8)
  have hm : (16 : GaussianInt) ^ (p/8+q/8) = (m : GaussianInt) := by
    dsimp [m]
    push_cast
    rfl
  calc
    _ = ((↑m * gaussianSignature (p%8) (q%8) : GaussianInt).re : ℝ) +
        ((↑m * gaussianSignature (p%8) (q%8) : GaussianInt).im : ℝ) :=
      congrArg (fun z : GaussianInt => ((z * gaussianSignature (p%8) (q%8)).re : ℝ) +
        ((z * gaussianSignature (p%8) (q%8)).im : ℝ)) hm
    _ = _ := by
      rw [Zsqrtd.re_smul, Zsqrtd.im_smul, Int.cast_mul, Int.cast_mul]
      simp only [m, Int.cast_pow, Int.cast_ofNat, mul_add]

private theorem coeff_period (p q : ℕ) : realCoeff p q = realCoeff (p%8) (q%8) := by
  unfold realCoeff
  have hsum : p + q = p%8 + q%8 + 8*(p/8+q/8) := by omega
  have hp : p = p%8 + 8*(p/8) := by omega
  have h₁ : (p+q)%2 = (p%8+q%8)%2 := by omega
  have h₂ : ((p+q)/2 + p)%2 = ((p%8+q%8)/2 + p%8)%2 := by omega
  rw [h₁, h₂]

private theorem dimTable_residues (p q : ℕ) :
    realFormDimensionTable ((p : ℤ) - q) = realFormDimensionTable (((p%8 : ℕ) : ℤ) - ((q%8 : ℕ) : ℤ)) := by
  unfold realFormDimensionTable
  simp only [Int.natCast_emod]
  change _ = (match ((p : ℤ) % 8 - (q : ℤ) % 8) % 8 with
    | 1 => 4 | 2 => 8 | 3 => 4 | 4 => 8 | 5 => 4 | 6 => 2 | 7 => 1 | _ => 2)
  rw [← Int.sub_emod]
  rfl

private theorem real_equality_of_pos_quadratic {k g n m r : ℝ} (hk : 0 < k) (hn : 0 < n)
    (hm : 0 < m) (hr : 0 < r) (hnr : k*n^2 + g*n = r) (hmr : k*m^2 + g*m = r) : n = m := by
  have h : (n-m) * (k*n + k*m + g) = 0 := by linear_combination hnr - hmr
  have hg : 0 < k*m + g := by
    have hp : 0 < m * (k*m + g) := by nlinarith only [hmr, hr]
    exact pos_of_mul_pos_right hp hm.le
  have hplus : 0 < k*n + k*m + g := by linarith [mul_pos hk hn]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hplus.ne')

private theorem real_size (p q : ℕ) (N : ℕ) (hN : 0 < N)
    (h : (realCoeff p q : ℝ) * (N : ℝ)^2 +
      (((gaussianSignature p q).re : ℝ) + ((gaussianSignature p q).im : ℝ)) * N = 2^(p+q+1)) :
    2 * N^2 = 2^(p+q) * realFormDimensionTable ((p : ℤ) - q) := by
  let a := p % 8
  let b := q % 8
  let j := p/8 + q/8
  let M := baseCandidate a b
  let D := realFormDimensionTable ((p : ℤ)-q)
  have hdim : p+q = a+b+8*j := by dsimp [a,b,j]; omega
  obtain ⟨hc, hn⟩ := base_table a b (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have hc' : (realCoeff a b : ℝ) * (M : ℝ)^2 +
      (((gaussianSignature a b).re : ℝ) + ((gaussianSignature a b).im : ℝ)) * M = 2^(a+b+1) := by
    dsimp only [M]
    exact_mod_cast hc
  have hpwr (e : ℕ) : (2 : ℝ)^(e + 8*j) = (16 : ℝ)^(2*j) * 2^e := by
    rw [pow_add, pow_mul, pow_mul, mul_comm]
    norm_num
  have hsum : p+q+1 = a+b+1+8*j := by omega
  have hscale : (realCoeff p q : ℝ) * ((16 : ℝ)^j * (M : ℝ))^2 +
      (((gaussianSignature p q).re : ℝ) + ((gaussianSignature p q).im : ℝ)) * ((16 : ℝ)^j * (M : ℝ)) =
        2^(p+q+1) := by
    rw [coeff_period p q, gauss_real_period p q, hsum, hpwr]
    rw [pow_mul', ← hc']
    ring
  have hM : (0 : ℝ) < M := by exact_mod_cast baseCandidate_pos a b
  have hcoeff : (0 : ℝ) < realCoeff p q := by exact_mod_cast realCoeff_pos p q
  have hn' : (N : ℝ) = (16 : ℝ)^j * (M : ℝ) :=
    real_equality_of_pos_quadratic hcoeff (by exact_mod_cast hN) (by positivity) (by positivity) h hscale
  have hnR : (2 : ℝ) * (M : ℝ)^2 = 2^(a+b) * (D : ℝ) := by
    dsimp only [M, D]
    rw [dimTable_residues p q]
    exact_mod_cast hn
  have hr : (2 : ℝ) * (N : ℝ)^2 = 2^(p+q) * (D : ℝ) := by
    rw [hn', hdim, hpwr, pow_mul']
    linear_combination ((16 : ℝ)^j)^2 * hnR
  dsimp only [D] at hr
  exact_mod_cast hr

end RealTable

private theorem real_dims (p q : ℕ) (hd : 0 < p+q) {S : Type*} [AddCommGroup S]
    [Module ℝ S] [FiniteDimensional ℝ S] (rho : SpinRepresentation (signatureMatrix p q) S) :
    Module.finrank ℝ (invariantForms rho) = Module.finrank ℝ (schurAlgebra rho) ∧
    Module.finrank ℝ (invariantForms rho) = realFormDimensionTable ((p : ℤ) - q) := by
  classical
  let _ := rho.irreducible.1
  let hg : ∀ i j, i ≠ j → signatureMatrix p q i j = 0 := fun i j h => by
    simp [signatureMatrix, Matrix.diagonal_apply_ne _ h]
  let hs : ∀ i, signatureMatrix p q i i * signatureMatrix p q i i = 1 := fun i => by
    by_cases hi : i.val < p <;> simp [signatureMatrix, hi]
  let C := signedCvec rho hg hs
  have hdim := spin_dim_relation rho hd hg hs
  refine ⟨hdim.1, ?_⟩
  have hε : C.ε = signVector p q := funext (signature_diag p q)
  have h := fullSymm_trace_equation rho hd C rfl
  dsimp only at h
  rw [hε, gauss_sum_formula, full_weight, neg_one_pow_eq_pow_mod_two] at h
  have hpar : ((-1 : ℝ) ^ (((p+q)/2 + p) % 2) = 1) ↔ ((p+q)/2 + p) % 2 = 0 := by
    have hor : ((p+q)/2 + p) % 2 = 0 ∨ ((p+q)/2 + p) % 2 = 1 := by omega
    rcases hor with h0 | h1
    · simp [h0]
    · norm_num [h1]
  have hc : (realCoeff p q : ℝ) =
      (if (p + q) % 2 = 1 ∧ ((p + q)/2+p) % 2 = 0 then 2 else 1) := by
    unfold realCoeff
    split <;> norm_num
  have hcon : (Odd (p + q) ∧ (-1 : ℝ)^(((p+q)/2+p)%2) = 1) ↔
      (p+q)%2 = 1 ∧ ((p+q)/2+p)%2 = 0 := and_congr Nat.odd_iff hpar
  have hcoeff : (if Odd (p + q) ∧ (-1 : ℝ)^(((p+q)/2+p)%2) = 1 then 2 else 1) =
      (realCoeff p q : ℝ) := by
    rw [hc]
    by_cases he : (p+q)%2 = 1 ∧ ((p+q)/2+p)%2 = 0
    · rw [if_pos he, if_pos (hcon.mpr he)]
    · rw [if_neg he, if_neg (mt hcon.mp he)]
  rw [hcoeff] at h
  have hN := real_size p q (Module.finrank ℝ S) Module.finrank_pos h
  have hpow : 2^(p+q) = 2 * 2^(p+q-1) := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [hn, Nat.succ_sub_one, pow_succ']
  rw [← hdim.2, hpow, mul_assoc] at hN
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(p+q-1))
    (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hN)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Invariant bilinear-form dimensions on real and complex irreducible spinors. -/
theorem solution :
    (∀ (p q : ℕ), 0 < p + q →
      ∀ (S : Type) [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
        (rho : SpinRepresentation (signatureMatrix p q) S),
        Module.finrank ℝ (invariantForms rho) = Module.finrank ℝ (schurAlgebra rho) ∧
        Module.finrank ℝ (invariantForms rho) = realFormDimensionTable ((p : ℤ) - q)) ∧
    (∀ s : ℤ, realFormDimensionTable (s + 8) = realFormDimensionTable s) ∧
    (∀ p q k : ℕ, p ≤ 8 * k → q ≤ 8 * k →
      realFormDimensionTable ((p : ℤ) - q) =
        realFormDimensionTable (((8 * k - q : ℕ) : ℤ) - (8 * k - p : ℕ))) ∧
    (∀ (d : ℕ), 0 < d →
      ∀ (S : Type) [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
        (rho : SpinRepresentation (1 : Matrix (Fin d) (Fin d) ℂ) S),
        Module.finrank ℂ (invariantForms rho) = Module.finrank ℂ (schurAlgebra rho) ∧
        Module.finrank ℂ (invariantForms rho) = if Even d then 2 else 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q h S _ _ _ rho
    exact real_dims p q h rho
  · intro s
    unfold realFormDimensionTable
    have h : (s + 8) % 8 = s % 8 := by omega
    rw [h]
  · intro p q k hp hq
    congr 1
    rw [Nat.cast_sub hq, Nat.cast_sub hp]
    ring
  · intro d h S _ _ _ rho
    exact complex_dims rho h
