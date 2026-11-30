-- Prove2me | solution 1 for GL2QFT.Circuits.nonHardRouting_uniform
-- status  : ACCEPTED   (disprove)
-- author  : @marozols
-- created : 2026-11-30T02:08:06.182187+00:00
-- url     : https://prove2.me/submissions/0d44f551-b47d-4632-a256-bc7e3feb26b9

import Definitions.hex_97.hex_09.Def_GL2QFT_Circuits_NonHardStages

noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Supplement.TotalA QAlgorithms QAlgorithms.Complexity Polynomial
namespace RoutingCollision

-- Gate unitarity and padding injectivity from dmitry’s Apache-2.0 hard-routing proof, submission
-- 54e9b60b-acf3-44fc-8f11-dac787a84d34.
lemma circUnitary_nil {n : ℕ} : circUnitary ([] : List (Instr n)) = 1 := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_append {n : ℕ} (c₁ c₂ : List (Instr n)) :
    circUnitary (c₁ ++ c₂) = circUnitary c₂ * circUnitary c₁ := by
  simp [circUnitary, Circuit.unitary, List.map_append, List.reverse_append, List.prod_append]

lemma embedOp_one {k n : ℕ} (w : Fin k ↪ Fin n) :
    embedOp (1 : Matrix (Qubits k) (Qubits k) ℂ) w = 1 := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.one_apply]
  by_cases hyz : y = z
  · subst hyz; simp
  · rw [if_neg hyz]
    split_ifs with h1 h2
    · exfalso; apply hyz; funext a
      by_cases ha : ∃ i, w i = a
      · rcases ha with ⟨i, rfl⟩; exact congrFun h2 i
      · exact h1 a (fun ⟨i, hi⟩ => ha ⟨i, hi⟩)
    · rfl
    · rfl

lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    let agree (u : Qubits n) : Prop := ∀ a : Fin n, a ∉ Set.range w → y a = u a
    let mkU (v : Qubits k) : Qubits n := fun a => if h : ∃ i, w i = a then v h.choose else y a
    have hmkU_w : ∀ v i, mkU v (w i) = v i := by
      intro v i
      have hex : ∃ j, w j = w i := ⟨i, rfl⟩
      simp only [mkU, dif_pos hex]
      congr 1
      exact w.injective hex.choose_spec
    have hmkU_off : ∀ v, agree (mkU v) := by
      intro v a ha
      have hneg : ¬ ∃ i, w i = a := by simpa [Set.mem_range] using ha
      simp only [mkU, dif_neg hneg]
    have hmkU_id : ∀ u, agree u → mkU (fun i => u (w i)) = u := by
      intro u hu
      funext a
      by_cases hex : ∃ i, w i = a
      · rcases hex with ⟨i, rfl⟩; exact hmkU_w (fun i => u (w i)) i
      · simp only [mkU, dif_neg hex]; exact hu a (fun ⟨i, hi⟩ => hex ⟨i, hi⟩)
    have hsum1 : (∑ u : Qubits n,
          (if agree u then A (y ∘ w) (u ∘ w) else 0) *
          (if ∀ a, a ∉ Set.range w → u a = z a then B (u ∘ w) (z ∘ w) else 0)) =
        ∑ u ∈ Finset.univ.filter agree, A (y ∘ w) (u ∘ w) * B (u ∘ w) (z ∘ w) := by
      have hrew : (∑ u : Qubits n,
            (if agree u then A (y ∘ w) (u ∘ w) else 0) *
            (if ∀ a, a ∉ Set.range w → u a = z a then B (u ∘ w) (z ∘ w) else 0)) =
          ∑ u : Qubits n, if agree u then A (y ∘ w) (u ∘ w) * B (u ∘ w) (z ∘ w) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hua : agree u
        · have huz : ∀ a, a ∉ Set.range w → u a = z a := fun a ha => (hua a ha).symm.trans (hyz a ha)
          rw [if_pos hua, if_pos huz, if_pos hua]
        · rw [if_neg hua, zero_mul, if_neg hua]
      rw [hrew, ← Finset.sum_filter]
    rw [hsum1]
    refine Finset.sum_nbij' mkU (fun (u : Qubits n) (i : Fin k) => u (w i)) ?_ ?_ ?_ ?_ ?_
    · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmkU_off v⟩
    · intro u _; exact Finset.mem_univ _
    · intro v _; funext i; exact hmkU_w v i
    · intro u hu; exact hmkU_id u (Finset.mem_filter.mp hu).2
    · intro v _
      have hcomp : mkU v ∘ w = v := by funext i; exact hmkU_w v i
      rw [hcomp]
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with h1 h2
    · exfalso; exact hyz fun a ha => (h1 a ha).trans (h2 a ha)
    · simp
    · simp
    · simp

lemma embedOp_conjTranspose {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    (embedOp M w).conjTranspose = embedOp M.conjTranspose w := by
  ext y z
  simp only [Matrix.conjTranspose_apply, embedOp, Matrix.of_apply]
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → z a = y a
  · have h' : ∀ a : Fin n, a ∉ Set.range w → y a = z a := fun a ha => (h a ha).symm
    rw [if_pos h, if_pos h']
  · have h' : ¬ (∀ a : Fin n, a ∉ Set.range w → y a = z a) := fun h1 => h fun a ha => (h1 a ha).symm
    rw [if_neg h, if_neg h', star_zero]

lemma embedOp_iso {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    (hM : M.conjTranspose * M = 1) :
    (embedOp M w).conjTranspose * embedOp M w = 1 := by
  rw [embedOp_conjTranspose, ← embedOp_mul, hM, embedOp_one]

lemma submatrix1_iso (M : Matrix Bool Bool ℂ) (hM : M.conjTranspose * M = 1) :
    (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)).conjTranspose *
      (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) = 1 := by
  ext y z
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply]
  let e1 : Qubits 1 ≃ Bool :=
    ⟨fun q => q 0, fun b _ => b, fun q => funext fun a => by fin_cases a; rfl, fun _ => rfl⟩
  have hm := congrFun (congrFun hM (y 0)) (z 0)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hm
  rw [Fintype.sum_equiv e1 (fun q => star (M (q 0) (y 0)) * M (q 0) (z 0))
    (fun b => star (M b (y 0)) * M b (z 0)) (fun _ => rfl), hm]
  by_cases hyz : y = z
  · subst hyz; simp
  · have hne : y 0 ≠ z 0 := fun h => hyz (funext fun a => by fin_cases a; exact h)
    simp [hyz, hne]

lemma hadamard_unitary : hadamard.conjTranspose * hadamard = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hadamard, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_bool]
  have hsq : star ((Complex.ofReal (Real.sqrt 2))⁻¹ : ℂ) * ((Complex.ofReal (Real.sqrt 2))⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [RCLike.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  cases a <;> cases b <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    Bool.and_true, Bool.and_false, star_neg, neg_mul, mul_neg, neg_neg]
  · rw [hsq]; norm_num
  · ring
  · ring
  · rw [hsq]; norm_num

lemma phaseS_unitary : phaseS.conjTranspose * phaseS = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, phaseS, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Fintype.sum_bool]
  cases a <;> cases b <;> simp [Complex.I_mul_I]

lemma gateT_unitary : gateT.conjTranspose * gateT = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gateT, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Fintype.sum_bool]
  cases a <;> cases b <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, one_mul,
    star_one, mul_zero, add_zero] <;> try (first | rfl | norm_num)
  rw [← Complex.exp_conj]
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, ← Complex.exp_add]
  have h0 : -Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 = 0 := by ring
  rw [h0, Complex.exp_zero]

lemma pauliX_unitary : pauliX.conjTranspose * pauliX = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauliX, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_bool]
  cases a <;> cases b <;> simp

lemma cnot_unitary :
    (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1))).conjTranspose *
      (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1))) = 1 := by
  ext y z
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply, cnot, Matrix.of_apply]
  let e2 : Qubits 2 ≃ Bool × Bool :=
    ⟨fun q => (q 0, q 1), fun p a => if a = 0 then p.1 else p.2,
      fun q => funext fun a => by fin_cases a <;> rfl,
      fun p => by ext <;> rfl⟩
  rw [Fintype.sum_equiv e2
    (fun q => star (if q 0 = y 0 ∧ q 1 = xor (y 1) (y 0) then (1 : ℂ) else 0) *
      (if q 0 = z 0 ∧ q 1 = xor (z 1) (z 0) then (1 : ℂ) else 0))
    (fun p => star (if p.1 = y 0 ∧ p.2 = xor (y 1) (y 0) then (1 : ℂ) else 0) *
      (if p.1 = z 0 ∧ p.2 = xor (z 1) (z 0) then (1 : ℂ) else 0))
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  by_cases hyz : y = z
  · subst hyz; cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp [hy0, hy1]
  · have hne : y 0 ≠ z 0 ∨ y 1 ≠ z 1 := by
      by_contra h; push Not at h
      apply hyz; funext a; fin_cases a <;> simp [h.1, h.2]
    rw [if_neg hyz]
    cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hz0 : z 0 <;> cases hz1 : z 1 <;> simp_all

lemma instrApp_iso {n : ℕ} (ins : Instr n) :
    (embedOp (instrApp ins).gate.mat (instrApp ins).wires).conjTranspose *
      embedOp (instrApp ins).gate.mat (instrApp ins).wires = 1 := by
  cases ins with
  | h i => exact embedOp_iso _ _ (submatrix1_iso hadamard hadamard_unitary)
  | s i => exact embedOp_iso _ _ (submatrix1_iso phaseS phaseS_unitary)
  | t i => exact embedOp_iso _ _ (submatrix1_iso gateT gateT_unitary)
  | x i => exact embedOp_iso _ _ (submatrix1_iso pauliX pauliX_unitary)
  | cnot i j hij => exact embedOp_iso _ _ cnot_unitary

lemma circUnitary_iso {n : ℕ} (c : List (Instr n)) :
    (circUnitary c).conjTranspose * circUnitary c = 1 := by
  induction c with
  | nil => simp [circUnitary_nil]
  | cons g gs ih =>
    have hcons : g :: gs = [g] ++ gs := rfl
    rw [hcons, circUnitary_append, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (circUnitary gs).conjTranspose (circUnitary gs), ih, Matrix.one_mul]
    have hg : circUnitary [g] = embedOp (instrApp g).gate.mat (instrApp g).wires := by
      simp [circUnitary, Circuit.unitary]
    rw [hg]
    exact instrApp_iso g

lemma padTo_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (padTo n (m := m)) := by
  intro a b hab
  funext i
  have hi := congrFun hab ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  simpa [padTo, i.isLt] using hi

private theorem fieldData_three : ∃ D : FieldData, D.q = 3 := by
  let f : (ZMod 3)[X] := X
  have hf : f.Monic := monic_X
  have hi : Irreducible f := irreducible_X
  have hdeg : f.natDegree = 1 := natDegree_X
  have : Fact (Irreducible f) := ⟨hi⟩
  let K := AdjoinRoot f
  have : Module.Finite (ZMod 3) K := (AdjoinRoot.powerBasis' hf).finite
  have : Finite K := Module.finite_of_finite (ZMod 3)
  let : Fintype K := Fintype.ofFinite _
  have hc : Fintype.card K = 3 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card,
      (AdjoinRoot.powerBasis' hf).finrank, AdjoinRoot.powerBasis'_dim, hdeg, pow_one]
  have : CharP K 3 := (Algebra.charP_iff (ZMod 3) K 3).mp inferInstance
  let E := FiniteField.Extension K 3 2
  let B := Field.powerBasisOfFiniteOfSeparable K E
  let F := minpoly K B.gen
  have hF : F.Monic := minpoly.monic B.isIntegral_gen
  have hI : Irreducible F := minpoly.irreducible B.isIntegral_gen
  have hN : F.natDegree = 2 := by
    rw [show F.natDegree = B.dim from B.natDegree_minpoly, ← B.finrank]
    exact FiniteField.finrank_extension K 3 2
  have : Fact (Irreducible F) := ⟨hI⟩
  let L := AdjoinRoot F
  have : Module.Finite K L := (AdjoinRoot.powerBasis' hF).finite
  have : Finite L := Module.finite_of_finite K
  let : Fintype L := Fintype.ofFinite _
  have hL : Fintype.card L = 3 ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := K), hc, (AdjoinRoot.powerBasis' hF).finrank,
      AdjoinRoot.powerBasis'_dim, hN]
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Lˣ)
  refine ⟨⟨3, Nat.prime_three, 1, by decide, f, hf, hi, hdeg, F, hF, hI, hN, (u : L), ?_⟩, rfl⟩
  rw [orderOf_units, hu, Nat.card_eq_fintype_card, Fintype.card_units, hL]
  norm_num

private theorem norm_action_eq {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (M : Matrix Y X ℂ) (h : M.conjTranspose * M = 1) (ψ : EuclideanSpace ℂ X) :
    ‖WithLp.toLp 2 (M.mulVec ψ.ofLp)‖ = ‖ψ‖ := by
  let T := M.toEuclideanLin
  have ht : T.adjoint (T ψ) = ψ := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change WithLp.toLp 2 (M.conjTranspose.mulVec (M.mulVec ψ.ofLp)) = ψ
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hi := LinearMap.adjoint_inner_left T ψ (T ψ)
  rw [ht, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
  have hn : ‖ψ‖ ^ 2 = ‖T ψ‖ ^ 2 := by exact_mod_cast hi
  change ‖T ψ‖ = ‖ψ‖
  nlinarith [norm_nonneg ψ, norm_nonneg (T ψ)]



private def basisVec {X : Type} [Fintype X] (a : X) : EuclideanSpace ℂ X :=
  WithLp.toLp 2 (fun x => if a=x then 1 else 0)

private theorem basis_image {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y) (a : X) :
    WithLp.toLp 2 ((permMat f).mulVec (basisVec a).ofLp) = basisVec (f a) := by
  apply WithLp.ofLp_injective
  funext y
  simp [Matrix.mulVec, dotProduct, basisVec, permMat, eq_comm]

private theorem embed_basis {X : Type} [Fintype X] {n : ℕ} (code : X → Qubits n) (a : X) :
    embedVec code (basisVec a) = basisVec (code a) := by
  apply WithLp.ofLp_injective
  funext y
  change (∑ x, if code x = y then (if a=x then (1 : ℂ) else 0) else 0) = _
  rw [Finset.sum_eq_single a]
  · simp [basisVec]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

private theorem embed_sub {X : Type} [Fintype X] {n : ℕ} (code : X → Qubits n)
    (u v : EuclideanSpace ℂ X) : embedVec code (u-v) = embedVec code u - embedVec code v := by
  apply WithLp.ofLp_injective
  funext y
  change (∑ x, if code x = y then u x - v x else 0) = (∑ x, if code x=y then u x else 0) - ∑ x, if code x=y then v x else 0
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

private theorem dist_basis {X : Type} [Fintype X] {a b : X} (hne : a≠b) :
    ‖basisVec a - basisVec b‖ ^ 2 = 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hh : ∀ i : X, ‖(basisVec a - basisVec b) i‖ ^ 2 =
      (if a=i then (1 : ℝ) else 0) + (if b=i then 1 else 0) := by
    intro i
    by_cases h1 : a=i <;> by_cases h2 : b=i <;> simp_all [basisVec]
  simp_rw [hh]
  rw [Finset.sum_add_distrib]
  simp
  norm_num

private theorem forbids_collision {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (code : X → Qubits n) (out : Y → Qubits n) (f : X → Y) (a b : X)
    (hc : code a ≠ code b) (hf : f a = f b) (c : List (Instr n)) :
    ¬ Implements (circUnitary c) code out (permMat f) (1/2) := by
  intro h
  let v := basisVec a - basisVec b
  have hout : WithLp.toLp 2 ((permMat f).mulVec v.ofLp) = 0 := by
    change WithLp.toLp 2 ((permMat f).mulVec ((basisVec a).ofLp - (basisVec b).ofLp)) = 0
    rw [Matrix.mulVec_sub, WithLp.toLp_sub, basis_image, basis_image, hf, sub_self]
  have hi := h v
  rw [hout, show embedVec out 0 = 0 by ext i; simp [embedVec], sub_zero] at hi
  change ‖WithLp.toLp 2 ((circUnitary c).mulVec (embedVec code v).ofLp)‖ ≤ _ at hi
  rw [norm_action_eq _ (circUnitary_iso c), show embedVec code v = _ from embed_sub code _ _,
    embed_basis, embed_basis] at hi
  have hne : a≠b := fun e => hc (congrArg code e)
  have hx := dist_basis hc
  have hy := dist_basis hne
  change ‖basisVec (code a) - basisVec (code b)‖ ≤ 1 / 2 * ‖basisVec a - basisVec b‖ at hi
  nlinarith [norm_nonneg (basisVec (code a) - basisVec (code b)), norm_nonneg (basisVec a - basisVec b),
    sq_nonneg (‖basisVec (code a) - basisVec (code b)‖ - ‖basisVec a - basisVec b‖ / 2)]

private theorem bit_ne (D : FieldData) (x : InRegNonHard D) :
    nonHardMidCode D (x,false) ≠ nonHardMidCode D (x,true) := by
  intro he
  have hbit := congrFun he (Fin.natAdd (10 * D.labW) 0)
  change Fin.append _ (fun _ : Fin 1 => false) (Fin.natAdd _ 0) =
    Fin.append _ (fun _ : Fin 1 => true) (Fin.natAdd _ 0) at hbit
  rw [Fin.append_right, Fin.append_right] at hbit
  contradiction

private theorem shared_row (D : FieldData) (hq : 2 < D.q) :
    ∃ x : InRegNonHard D, nonHardOut D x false = nonHardOut D x true := by
  let l : D.BIrr := .inl (0,1)
  let x : InRegNonHard D := ⟨⟨(l,l,false,l),⟨rfl,rfl⟩⟩,rfl⟩
  have h01 : (0 : D.Lab) ≠ 1 := by
    have : Fact (1 < D.q-1) := ⟨by omega⟩
    exact zero_ne_one
  refine ⟨x, Subtype.ext ?_⟩
  change (_, nonHardOutIrr D 0 1 false, _) = (_, nonHardOutIrr D 0 1 true, _)
  simp only [nonHardOutIrr,if_neg h01]

private theorem no_finish (D : FieldData) (n : ℕ) (hn : 10 * D.labW + 1 ≤ n) (hq : 2 < D.q)
    (c : List (Instr n)) :
    ¬ Implements (circUnitary c) (fun p => padTo n (nonHardMidCode D p))
        (fun y : OutRegNonHard D => padTo n (outCodeA D y.1)) (nonHardFinish D) (1/2) := by
  obtain ⟨x,hx⟩ := shared_row D hq
  have hh := forbids_collision (fun p => padTo n (nonHardMidCode D p))
    (fun y : OutRegNonHard D => padTo n (outCodeA D y.1))
    (fun p : NonHardMid D => nonHardOut D p.1 p.2) (x,false) (x,true)
    ((padTo_injective hn).ne (bit_ne D x)) hx c
  intro h
  apply hh
  have hm : nonHardFinish D = @permMat (NonHardMid D) (OutRegNonHard D) (Classical.decEq _) (fun p => nonHardOut D p.1 p.2) := by
    ext y p
    simp only [nonHardFinish,permMat,Matrix.of_apply]
    split <;> simp_all
  rw [← hm]
  exact h

end RoutingCollision
open RoutingCollision

theorem solution : ¬ (UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D (x : InRegNonHard D) => inCodeA D x.1)
      (fun D => nonHardMidCode D) (fun D => nonHardPrepare D) ∧
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => nonHardMidCode D)
      (fun D (y : OutRegNonHard D) => outCodeA D y.1)
      (fun D => nonHardFinish D)) := by
  rintro ⟨_,wires,circ,_,_,_,_,_,hspec⟩
  obtain ⟨D, hq⟩ := fieldData_three
  have h2 : 2 < D.q := by omega
  obtain ⟨hn,_,hc⟩ := hspec D h2 1
  rw [pow_one] at hc
  exact no_finish D _ hn h2 _ hc
