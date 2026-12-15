-- Prove2me | solution 1 for LindbladQueryOptimal.Simulation.lemma_16
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:30:29.095203+00:00
-- url     : https://prove2.me/submissions/b4da8e92-e668-4ac4-a7c8-21b75ee433d8

import Definitions.hex_1a.hex_b9.Def_LindbladQueryOptimal_Simulation_Histories

set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
open LindbladQueryOptimal.Simulation

attribute [local instance] Classical.propDecidable Classical.decEq

def p16bd {r m : ℕ} {E : Type} (f : Op E) : Op (Valid r m E) :=
  fun x y => if x.val.1 = y.val.1 ∧ x.val.2.1 = y.val.2.1 then f x.val.2.2 y.val.2.2 else 0

lemma p16_mul {r m : ℕ} {E : Type} [Fintype E] (f g : Op E) :
    p16bd (r := r) (m := m) f * p16bd g = p16bd (f * g) := by
  ext x y
  rw [Matrix.mul_apply]
  by_cases hxy : x.val.1 = y.val.1 ∧ x.val.2.1 = y.val.2.1
  · have hv : ∀ w : E, valid ((x.val.1, x.val.2.1, w) : Private r m E) := fun w k hk => x.2 k hk
    let emb : E → Valid r m E := fun w => ⟨(x.val.1, x.val.2.1, w), hv w⟩
    have hinj : Function.Injective emb := by
      intro w w' h
      have := congrArg (fun z : Valid r m E => z.val.2.2) h
      simpa [emb] using this
    symm
    simp only [p16bd, Matrix.mul_apply]
    rw [if_pos hxy]
    apply Fintype.sum_of_injective emb hinj
    · intro z hz
      by_cases hz' : x.val.1 = z.val.1 ∧ x.val.2.1 = z.val.2.1
      · exfalso; apply hz
        refine ⟨z.val.2.2, ?_⟩
        apply Subtype.ext
        simp only [emb]
        obtain ⟨⟨z1, z2, z3⟩, _⟩ := z
        simp only at hz'
        rw [hz'.1, hz'.2]
      · rw [if_neg hz', zero_mul]
    · intro w
      simp only [emb]
      rw [if_pos hxy]; simp
  · simp only [p16bd, hxy, if_false]
    apply Finset.sum_eq_zero
    intro z _
    by_cases h1 : x.val.1 = z.val.1 ∧ x.val.2.1 = z.val.2.1
    · have h2 : ¬ (z.val.1 = y.val.1 ∧ z.val.2.1 = y.val.2.1) := by
        rintro ⟨a1, a2⟩; exact hxy ⟨h1.1.trans a1, h1.2.trans a2⟩
      simp [h2]
    · simp [h1]

lemma p16_one {r m : ℕ} {E : Type} [Fintype E] :
    p16bd (r := r) (m := m) (1 : Op E) = 1 := by
  ext x y
  simp only [p16bd, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    by_cases hxy : x.val.1 = y.val.1 ∧ x.val.2.1 = y.val.2.1
    · rw [if_pos hxy, if_neg]
      intro he; apply h
      obtain ⟨⟨x1, x2, x3⟩, _⟩ := x
      obtain ⟨⟨y1, y2, y3⟩, _⟩ := y
      simp only at hxy he
      apply Subtype.ext
      simp [hxy.1, hxy.2, he]
    · rw [if_neg hxy]

lemma p16_zero {r m : ℕ} {E : Type} :
    p16bd (r := r) (m := m) (0 : Op E) = 0 := by
  ext x y; simp [p16bd]

lemma p16_inj1 {a b : Type} [DecidableEq b] :
    (inj1 : Matrix (Sum a b) b ℂ) = Matrix.fromRows 0 1 := by
  ext (x|x) y <;> simp [inj1, Matrix.one_apply]

lemma p16_facts {a e : Type} [Fintype a] [Fintype e] (O : Op e) (Bout : Matrix e a ℂ)
    (hO1 : Oᴴ * O = 1) (hO2 : O * Oᴴ = 1) (hB : Boutᴴ * Bout = 1) :
    oracleLift O * oracleLift O = 1 ∧
    (V1 Bout * (V1 Bout)ᴴ) * (V1 Bout * (V1 Bout)ᴴ) = V1 Bout * (V1 Bout)ᴴ ∧
    (V1 Bout * (V1 Bout)ᴴ) * (oracleLift O * (V1 Bout * (V1 Bout)ᴴ)) = 0 := by
  have hV1 : V1 Bout = Matrix.fromRows (0 : Matrix e a ℂ) Bout := by
    show (inj1 : Matrix (Sum e e) e ℂ) * Bout = _
    rw [p16_inj1, Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  have hOl : oracleLift O = Matrix.fromBlocks 0 Oᴴ O 0 := rfl
  have p11 : (V1 Bout)ᴴ * V1 Bout = 1 := by
    rw [hV1, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows]; simp [hB]
  have q11 : (V1 Bout)ᴴ * (oracleLift O * V1 Bout) = 0 := by
    rw [hV1, hOl, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hOl, Matrix.fromBlocks_multiply]; simp [hO1, hO2]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (V1 Bout)ᴴ, p11, Matrix.one_mul]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (oracleLift O), ← Matrix.mul_assoc (V1 Bout)ᴴ,
      ← Matrix.mul_assoc (V1 Bout)ᴴ, Matrix.mul_assoc _ (oracleLift O), q11]; simp

theorem solution (n a r : ℕ) (hr : 0 < r) (ha : n ≤ a) (L : Op (Bits n)) (α : ℝ) (O : Op (Bits a))
    (hA : exactAccess L α O (padding n a) (padding n a)) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) :

    let R := singleRotation (padding n a) (padding n a) δ
    let P := singleP (padding n a)
    let U := restrictedOracle (r := r) (m := 1) (oracleLift O)
    let A := privateRotation (r := r) R
    let Q := jumpProjection P
    let B := (Complex.I • (1-Q)) * U
    B^2 = -1 + Q + U * Q * U ∧ annihilate B = 0 ∧
      (∀ Z : Op (Valid r 1 (Sum (Bits a) (Bits a))),
        spectral Z ≤ 1 → spectral (annihilate Z) ≤ 1) := by
  intro R P U A Q B
  obtain ⟨_, ⟨hO1, hO2⟩, _, hBout, _⟩ := hA
  obtain ⟨hOO, hPP, hPOP⟩ := p16_facts O (padding n a) (by convert hO1) (by convert hO2)
    (by convert hBout)
  have hU : U = p16bd (oracleLift O) := rfl
  have hQ : Q = p16bd P := rfl
  have hUU : U * U = 1 := by
    rw [hU, p16_mul, hOO]; convert p16_one (r := r) (m := 1) (E := Sum (Bits a) (Bits a))
  have hQQ : Q * Q = Q := by rw [hQ, p16_mul]; congr 1
  have hQUQ : Q * (U * Q) = 0 := by
    rw [hQ, hU, p16_mul, p16_mul]
    rw [show P * (oracleLift O * P) = 0 from hPOP]; exact p16_zero
  have hUU' : ∀ X : Op (Valid r 1 (Sum (Bits a) (Bits a))), U * (U * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hQQ' : ∀ X : Op (Valid r 1 (Sum (Bits a) (Bits a))), Q * (Q * X) = Q * X := fun X => by
    rw [← Matrix.mul_assoc, hQQ]
  have hQUQ' : ∀ X : Op (Valid r 1 (Sum (Bits a) (Bits a))), Q * (U * (Q * X)) = 0 := fun X => by
    rw [← Matrix.mul_assoc U, ← Matrix.mul_assoc Q, hQUQ, Matrix.zero_mul]
  have hB2 : B^2 = -1 + Q + U * Q * U := by
    show ((Complex.I • (1-Q)) * U)^2 = _
    rw [sq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, hUU, hUU', hQUQ', hQUQ]
    rw [sub_zero, ← smul_sub, smul_smul, Complex.I_mul_I]
    module
  refine ⟨hB2, ?_, ?_⟩
  · have hX : (Q + U * Q * U) * (Q + U * Q * U) = Q + U * Q * U := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hQQ, hQQ', hUU', hQUQ, hQUQ',
        Matrix.mul_zero, add_zero, zero_add]
    unfold annihilate
    rw [show B ^ 4 = B ^ 2 * B ^ 2 by rw [← pow_add], hB2, add_assoc (-1 : Op _) Q]
    generalize Q + U * Q * U = X at hX ⊢
    rw [show -1 + X + (-1 + X) * (-1 + X) = 0 by
      simp only [Matrix.add_mul, Matrix.mul_add, hX, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.one_mul, Matrix.mul_one, neg_neg]; abel, smul_zero]
  · intro Z hZ
    unfold spectral annihilate at *
    have h2 : ‖Z ^ 2‖ ≤ 1 := (norm_pow_le' Z (by norm_num)).trans (pow_le_one₀ (norm_nonneg _) hZ)
    have h4 : ‖Z ^ 4‖ ≤ 1 := (norm_pow_le' Z (by norm_num)).trans (pow_le_one₀ (norm_nonneg _) hZ)
    calc ‖(1/2 : ℂ) • (Z ^ 2 + Z ^ 4)‖ ≤ ‖(1/2 : ℂ)‖ * ‖Z ^ 2 + Z ^ 4‖ := norm_smul_le _ _
      _ ≤ (1/2) * (1 + 1) := by
        rw [show ‖(1/2 : ℂ)‖ = 1/2 by norm_num]
        gcongr
        exact (norm_add_le _ _).trans (by linarith)
      _ = 1 := by norm_num
