-- Prove2me | solution 1 for MixedCloning.Optimal.averageOverlap_le_transposedIntegrals
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:17:50.784082+00:00
-- url     : https://prove2.me/submissions/0be3ae58-d102-444a-b88b-ec1196001979

import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur
import Theorems.hex_bc.hex_c0.Thm_MixedCloning_Optimal_schur_weyl
import Theorems.hex_d7.hex_cf.Thm_MixedCloning_Optimal_q_hom
import Theorems.hex_d5.hex_19.Thm_MixedCloning_Optimal_schurModule_finrank

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace MixedCloning.Optimal.AO
attribute [local instance] Classical.propDecidable Classical.decEq

section blocks
variable {β γ : Type} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
  {s : β → ℕ} {S : β → Type} [∀ L, Fintype (S L)]
  {t : γ → ℕ} {T : γ → Type} [∀ M, Fintype (T M)]

lemma sum_blockDiag (X : ∀ L, Matrix (S L) (S L) ℂ)
    (f : (Σ L, Fin (s L) × S L) → (Σ L, Fin (s L) × S L) → ℂ) :
    ∑ y, ∑ z, f y z * blockDiagonal' (fun L => kronecker (1 : Matrix (Fin (s L)) (Fin (s L)) ℂ) (X L)) y z
      = ∑ L, ∑ a, ∑ i, ∑ i', f ⟨L, (a, i)⟩ ⟨L, (a, i')⟩ * X L i i' := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sigma, Finset.sum_eq_single L]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp [blockDiagonal'_apply_eq, kronecker_apply]
    · intro a' _ ha'; simp [blockDiagonal'_apply_eq, kronecker_apply, one_apply, Ne.symm ha']
    · simp
  · intro L' _ hL'; simp [blockDiagonal'_apply_ne _ _ _ (Ne.symm hL')]
  · simp


lemma trace_sandwich
    (F : Matrix (Σ M, Fin (t M) × T M) (Σ L, Fin (s L) × S L) ℂ)
    (X : ∀ L, Matrix (S L) (S L) ℂ) (Y : ∀ M, Matrix (T M) (T M) ℂ) :
    trace (F * blockDiagonal' (fun L => kronecker (1 : Matrix (Fin (s L)) (Fin (s L)) ℂ) (X L)) * Fᴴ *
      blockDiagonal' (fun M => kronecker (1 : Matrix (Fin (t M)) (Fin (t M)) ℂ) (Y M))) =
    ∑ M, ∑ p, ∑ j', ∑ j, (∑ L, ∑ a, ∑ i, ∑ i',
      F ⟨M, (p, j)⟩ ⟨L, (a, i)⟩ * conj (F ⟨M, (p, j')⟩ ⟨L, (a, i')⟩) * X L i i') * Y M j' j := by
  have h1 : ∀ x w, (F * blockDiagonal' (fun L => kronecker (1 : Matrix (Fin (s L)) (Fin (s L)) ℂ) (X L)) * Fᴴ) x w
      = ∑ L, ∑ a, ∑ i, ∑ i', F x ⟨L, (a, i)⟩ * conj (F w ⟨L, (a, i')⟩) * X L i i' := by
    intro x w
    rw [← sum_blockDiag X (fun y z => F x y * conj (F w z))]
    simp only [mul_apply, conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    simp only [RCLike.star_def]; ring
  rw [trace]
  simp only [diag]
  conv_lhs => arg 2; ext x; rw [Matrix.mul_apply]
  rw [Finset.sum_comm, sum_blockDiag (s := t) (S := T) Y
    (fun w x => (F * blockDiagonal' (fun L => kronecker (1 : Matrix (Fin (s L)) (Fin (s L)) ℂ) (X L)) * Fᴴ) x w)]
  simp only [h1]

/-- Gram factor of one Kraus block. -/
def Gm (F : Matrix (Σ M, Fin (t M) × T M) (Σ L, Fin (s L) × S L) ℂ) (L : β) (M : γ) :
    Matrix (S L × T M) (Fin (t M) × Fin (s L)) ℂ := fun x c => F ⟨M, (c.1, x.2)⟩ ⟨L, (c.2, x.1)⟩

lemma block_eq (F : Matrix (Σ M, Fin (t M) × T M) (Σ L, Fin (s L) × S L) ℂ) (L : β) (M : γ)
    (X : Matrix (S L) (S L) ℂ) (Y : Matrix (T M) (T M) ℂ) :
    ∑ p, ∑ j', ∑ j, (∑ a, ∑ i, ∑ i',
      F ⟨M, (p, j)⟩ ⟨L, (a, i)⟩ * conj (F ⟨M, (p, j')⟩ ⟨L, (a, i')⟩) * X i i') * Y j' j =
    trace (Gm F L M * (Gm F L M)ᴴ * kronecker Xᵀ Y) := by
  simp only [trace, diag, mul_apply, conjTranspose_apply, Matrix.kronecker, kroneckerMap_apply, transpose_apply, Gm,
    Fintype.sum_prod_type, Finset.sum_mul, RCLike.star_def]
  let e : (Fin (t M) × T M × T M × Fin (s L) × S L × S L) ≃
      (S L × T M) × (S L × T M) × (Fin (t M) × Fin (s L)) :=
    { toFun := fun v => ((v.2.2.2.2.1, v.2.2.1), (v.2.2.2.2.2, v.2.1), (v.1, v.2.2.2.1))
      invFun := fun w => (w.2.2.1, w.2.1.2, w.1.2, w.2.2.2, w.1.1, w.2.1.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := Fintype.sum_equiv e
    (fun v => F ⟨M, (v.1, v.2.2.1)⟩ ⟨L, (v.2.2.2.1, v.2.2.2.2.1)⟩ *
      conj (F ⟨M, (v.1, v.2.1)⟩ ⟨L, (v.2.2.2.1, v.2.2.2.2.2)⟩) * X v.2.2.2.2.1 v.2.2.2.2.2 * Y v.2.1 v.2.2.1)
    (fun w => F ⟨M, (w.2.2.1, w.1.2)⟩ ⟨L, (w.2.2.2, w.1.1)⟩ *
      conj (F ⟨M, (w.2.2.1, w.2.1.2)⟩ ⟨L, (w.2.2.2, w.2.1.1)⟩) * (X w.1.1 w.2.1.1 * Y w.2.1.2 w.1.2))
    (fun v => by simp [e]; ring)
  simp only [Fintype.sum_prod_type] at this
  exact this

lemma norm_trace_le {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (G : Matrix ι κ ℂ) (K : Matrix ι ι ℂ) :
    ‖trace (G * Gᴴ * K)‖ ≤ operatorNorm K * ∑ c, ∑ x, ‖G x c‖ ^ 2 := by
  have htr : trace (G * Gᴴ * K) = ∑ c, inner ℂ (WithLp.toLp 2 (fun x => G x c) : EuclideanSpace ℂ ι)
      (Matrix.toEuclideanLin K (WithLp.toLp 2 (fun x => G x c))) := by
    rw [Matrix.mul_assoc, trace_mul_comm, trace]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [diag, mul_apply, conjTranspose_apply, PiLp.inner_apply, RCLike.inner_apply,
      Matrix.toLpLin_toLp, RCLike.star_def]
    simp only [Matrix.toLin'_apply, mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [htr, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  set g : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun x => G x c)
  have hg : ‖g‖ ^ 2 = ∑ x, ‖G x c‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  rw [← hg]
  calc ‖inner ℂ g (Matrix.toEuclideanLin K g)‖ ≤ ‖g‖ * ‖Matrix.toEuclideanLin K g‖ := norm_inner_le_norm _ _
    _ ≤ ‖g‖ * (operatorNorm K * ‖g‖) := by
        gcongr
        exact (Matrix.toEuclideanLin K).toContinuousLinearMap.le_opNorm g
    _ = operatorNorm K * ‖g‖ ^ 2 := by ring

lemma trace_blocks
    (F : Matrix (Σ M, Fin (t M) × T M) (Σ L, Fin (s L) × S L) ℂ)
    (X : ∀ L, Matrix (S L) (S L) ℂ) (Y : ∀ M, Matrix (T M) (T M) ℂ) :
    trace (F * blockDiagonal' (fun L => kronecker (1 : Matrix (Fin (s L)) (Fin (s L)) ℂ) (X L)) * Fᴴ *
      blockDiagonal' (fun M => kronecker (1 : Matrix (Fin (t M)) (Fin (t M)) ℂ) (Y M))) =
    ∑ L, ∑ M, trace (Gm F L M * (Gm F L M)ᴴ * kronecker (X L)ᵀ (Y M)) := by
  rw [trace_sandwich, Finset.sum_comm (s := (Finset.univ : Finset β))]
  refine Finset.sum_congr rfl fun M _ => ?_
  simp only [← block_eq]
  simp only [Finset.sum_mul (s := (Finset.univ : Finset β))]
  exact ((Finset.sum_congr rfl fun p _ => (Finset.sum_congr rfl fun j' _ => Finset.sum_comm).trans
    Finset.sum_comm).trans Finset.sum_comm)

end blocks

section vanish

lemma colAntisym_zero (L : YoungDiagram) (d : ℕ) (w j : Cell L → Fin d) (c1 c2 : Cell L)
    (hne : c1 ≠ c2) (hcol : c1.val.2 = c2.val.2) (hw : w c1 = w c2) :
    ∑ b ∈ Finset.univ.filter (fun p : Equiv.Perm (Cell L) => ∀ c, (p c).val.2 = c.val.2),
      ((((Equiv.Perm.sign b : ℤˣ) : ℤ) : ℂ)) * (if w = j ∘ b.symm then (1 : ℂ) else 0) = 0 := by
  set t : Equiv.Perm (Cell L) := Equiv.swap c1 c2
  have ht : ∀ c, (t c).val.2 = c.val.2 := by
    intro c
    by_cases h1 : c = c1
    · subst h1; simp [t, Equiv.swap_apply_left, hcol]
    by_cases h2 : c = c2
    · subst h2; simp [t, Equiv.swap_apply_right, hcol]
    simp [t, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hwt : w ∘ t = w := by
    funext c
    by_cases h1 : c = c1
    · subst h1; simp [t, hw]
    by_cases h2 : c = c2
    · subst h2; simp [t, hw]
    simp [t, Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [Finset.sum_filter]
  set g : Equiv.Perm (Cell L) → ℂ := fun b => if (∀ c, (b c).val.2 = c.val.2) then
      ((((Equiv.Perm.sign b : ℤˣ) : ℤ) : ℂ)) * (if w = j ∘ b.symm then (1 : ℂ) else 0) else 0
  change ∑ b, g b = 0
  have hneg : ∀ b, g (t * b) = - g b := by
    intro b
    have hmem : (∀ c, ((t * b) c).val.2 = c.val.2) ↔ (∀ c, (b c).val.2 = c.val.2) := by
      simp only [Equiv.Perm.mul_apply, ht]
    have hcond : (w = j ∘ (t * b).symm) ↔ (w = j ∘ b.symm) := by
      constructor
      · intro h
        have h' := congrArg (fun f => f ∘ ⇑t) h
        simp only [hwt] at h'
        rw [h']; funext c; simp [t, Equiv.Perm.mul_def]
      · intro h
        have h' := congrArg (fun f => f ∘ ⇑t) h
        simp only [hwt] at h'
        rw [h']; funext c; simp [t, Equiv.Perm.mul_def]
    have hsign : Equiv.Perm.sign (t * b) = - Equiv.Perm.sign b := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]; simp
    simp only [g, hmem, hcond, hsign]
    split_ifs <;> simp
  have h := Fintype.sum_equiv (Equiv.mulLeft t) (fun b => g (t * b)) g (fun b => rfl)
  simp only [hneg, Finset.sum_neg_distrib] at h
  linear_combination -h / 2

lemma youngOperator_apply (L : YoungDiagram) (d : ℕ) (i j : Cell L → Fin d) :
    youngOperator L d i j =
      ∑ a ∈ Finset.univ.filter (fun p : Equiv.Perm (Cell L) => ∀ c, (p c).val.1 = c.val.1),
        ∑ b ∈ Finset.univ.filter (fun p : Equiv.Perm (Cell L) => ∀ c, (p c).val.2 = c.val.2),
          ((((Equiv.Perm.sign b : ℤˣ) : ℤ) : ℂ)) * (if i ∘ a = j ∘ b.symm then (1 : ℂ) else 0) := by
  simp only [youngOperator, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hiff : (i = j ∘ (a * b).symm) ↔ (i ∘ a = j ∘ b.symm) := by
    constructor
    · intro h; rw [h]; funext c; simp [Equiv.Perm.mul_def]
    · intro h; funext c
      have := congrFun h (a.symm c)
      simpa [Equiv.Perm.mul_def] using this
  simp only [Matrix.smul_apply, cellPermutation, smul_eq_mul, hiff]

lemma youngOperator_eq_zero_of (L : YoungDiagram) (d r : ℕ) (hL : (r, 0) ∈ L.cells)
    (i j : Cell L → Fin d) (hi : ∀ c, d - r ≤ (i c).val) : youngOperator L d i j = 0 := by
  rw [youngOperator_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  -- pigeonhole in column 0
  have hcell : ∀ k : Fin (r+1), ((k : ℕ), 0) ∈ L.cells := fun k =>
    L.up_left_mem (Nat.lt_succ_iff.mp k.2) le_rfl hL
  let f : Fin (r+1) → Fin r := fun k =>
    ⟨(i (a ⟨((k : ℕ), 0), hcell k⟩)).val - (d - r), by
      have h1 := (i (a ⟨((k : ℕ), 0), hcell k⟩)).2
      have h2 := hi (a ⟨((k : ℕ), 0), hcell k⟩)
      omega⟩
  obtain ⟨k1, k2, hk, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hval : (i (a ⟨((k1 : ℕ), 0), hcell k1⟩)) = (i (a ⟨((k2 : ℕ), 0), hcell k2⟩)) := by
    have := congrArg Fin.val hf
    simp only [f] at this
    have h1 := hi (a ⟨((k1 : ℕ), 0), hcell k1⟩)
    have h2 := hi (a ⟨((k2 : ℕ), 0), hcell k2⟩)
    ext; omega
  refine colAntisym_zero L d (i ∘ a) j ⟨((k1 : ℕ), 0), hcell k1⟩ ⟨((k2 : ℕ), 0), hcell k2⟩ ?_ rfl hval
  intro h
  apply hk
  have := congrArg (fun c : Cell L => c.val.1) h
  exact Fin.ext this

lemma cellTensor_base_mul_young (L : YoungDiagram) (d r : ℕ) (hL : (r, 0) ∈ L.cells) :
    cellTensor L (baseProjector d r) * youngOperator L d = 0 := by
  ext i j
  rw [mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = i
  · subst hk
    by_cases hall : ∀ c, d - r ≤ (k c).val
    · rw [youngOperator_eq_zero_of L d r hL k j hall, mul_zero]
    · push Not at hall
      obtain ⟨c, hc⟩ := hall
      rw [cellTensor, Finset.prod_eq_zero (Finset.mem_univ c), zero_mul]
      simp [baseProjector]; omega
  · obtain ⟨c, hc⟩ : ∃ c, i c ≠ k c := by
      by_contra h; push Not at h; exact hk (funext fun c => (h c).symm)
    rw [cellTensor, Finset.prod_eq_zero (Finset.mem_univ c), zero_mul]
    simp [baseProjector, diagonal_apply, hc]

lemma q_base_eq_zero (L : YoungDiagram) (d r : ℕ) (hL : (r, 0) ∈ L.cells) (b : SchurBasis L d) :
    q L b (baseProjector d r) = 0 := by
  have : polynomialRepresentation L (baseProjector d r) = 0 := by
    ext v : 1
    obtain ⟨u, hu⟩ := v.2
    simp only [polynomialRepresentation, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, LinearMap.zero_apply]
    rw [← hu]
    have h0 : Matrix.toEuclideanLin (cellTensor L (baseProjector d r))
        (Matrix.toEuclideanLin (youngOperator L d) u) = 0 := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, cellTensor_base_mul_young L d r hL]
      simp
    rw [h0]; simp
  simp [q, this]

end vanish

section partitions

lemma mem_diagramsInBox {h w : ℕ} {L : YoungDiagram} :
    L ∈ diagramsInBox h w ↔ L.cells ⊆ Finset.range h ×ˢ Finset.range w := by
  unfold diagramsInBox
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨S, hS, hL⟩
    split_ifs at hL with hs
    · rw [Finset.mem_singleton] at hL
      subst hL
      exact Finset.mem_powerset.mp hS
    · simp at hL
  · intro hsub
    refine ⟨L.cells, Finset.mem_powerset.mpr hsub, ?_⟩
    rw [dif_pos L.isLowerSet, Finset.mem_singleton]

lemma partitions_mono {n r d : ℕ} (hrd : r ≤ d) : partitions n r ⊆ partitions n d := by
  intro L hL
  simp only [partitions, Finset.mem_filter, mem_diagramsInBox] at hL ⊢
  refine ⟨hL.1.trans ?_, hL.2⟩
  exact Finset.product_subset_product (Finset.range_subset_range.mpr hrd) le_rfl

lemma cell_of_not_mem {n r d : ℕ} {L : YoungDiagram} (hd : L ∈ partitions n d)
    (hr : L ∉ partitions n r) : (r, 0) ∈ L.cells := by
  by_contra hc
  apply hr
  simp only [partitions, Finset.mem_filter, mem_diagramsInBox] at hd ⊢
  refine ⟨?_, hd.2⟩
  intro x hx
  have hx' := hd.1 hx
  simp only [Finset.mem_product, Finset.mem_range] at hx' ⊢
  refine ⟨?_, hx'.2⟩
  by_contra hlt
  exact hc (L.up_left_mem (not_lt.mp hlt) (Nat.zero_le _) ((YoungDiagram.mem_cells _).mp hx))

end partitions


section main

lemma tensorPower_smul {a : Type} (n : ℕ) (c : ℂ) (X : Op a) :
    tensorPower n (c • X) = c ^ n • tensorPower n X := by
  ext i j; simp [tensorPower, Finset.prod_mul_distrib, Finset.prod_const]

lemma operatorNorm_zero' {a : Type} [Fintype a] [DecidableEq a] : operatorNorm (0 : Op a) = 0 := by
  simp [operatorNorm]

lemma q_rot_eq_zero (L : YoungDiagram) (d r : ℕ) (hL : (r, 0) ∈ L.cells) (b : SchurBasis L d)
    (U : Matrix.unitaryGroup (Fin d) ℂ) : q L b (rotatedProjector r U) = 0 := by
  have h := (q_hom L d b).1
  rw [rotatedProjector, h, h, q_base_eq_zero L d r hL b]; simp

lemma continuous_q_rot (L : YoungDiagram) (d r : ℕ) (b : SchurBasis L d) :
    Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ => q L b (rotatedProjector r U) := by
  have hc := (q_hom L d b).2.2.2
  refine hc.comp ?_
  unfold rotatedProjector
  exact (continuous_subtype_val.matrix_mul continuous_const).matrix_mul
    continuous_subtype_val.matrix_conjTranspose

lemma continuous_kron {X : Type*} [TopologicalSpace X] {a c : Type*} (A : X → Matrix a a ℂ)
    (B : X → Matrix c c ℂ) (hA : Continuous A) (hB : Continuous B) :
    Continuous fun x => kronecker (A x) (B x) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (hA.matrix_elem _ _).mul (hB.matrix_elem _ _)

lemma integral_trace_mul {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {ι : Type} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℂ) (φ : X → Matrix ι ι ℂ) (hφ : Continuous φ) :
    ∫ x, trace (A * φ x) ∂μ = trace (A * ∫ x, φ x ∂μ) := by
  let Lm : Matrix ι ι ℂ →ₗ[ℂ] ℂ := (Matrix.traceLinearMap ι ℂ ℂ).comp (LinearMap.mulLeft ℂ A)
  exact (LinearMap.toContinuousLinearMap Lm).integral_comp_comm
    (hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

lemma transposedIntegral_eq_zero_left {d : ℕ} (r : ℕ) (L M : YoungDiagram) (hL : (r, 0) ∈ L.cells)
    (b : SchurBasis L d) (c : SchurBasis M d) : transposedIntegral r L M b c = 0 := by
  unfold transposedIntegral
  have : (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      kronecker (q L b (rotatedProjector r U))ᵀ (q M c (rotatedProjector r U))) = fun _ => 0 := by
    funext U; rw [q_rot_eq_zero L d r hL b U]; ext x y; simp [Matrix.kronecker, kroneckerMap_apply]
  rw [this, integral_zero]

lemma transposedIntegral_eq_zero_right {d : ℕ} (r : ℕ) (L M : YoungDiagram) (hM : (r, 0) ∈ M.cells)
    (b : SchurBasis L d) (c : SchurBasis M d) : transposedIntegral r L M b c = 0 := by
  unfold transposedIntegral
  have : (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      kronecker (q L b (rotatedProjector r U))ᵀ (q M c (rotatedProjector r U))) = fun _ => 0 := by
    funext U; rw [q_rot_eq_zero M d r hM c U]; ext x y; simp [Matrix.kronecker, kroneckerMap_apply]
  rw [this, integral_zero]

set_option maxHeartbeats 1000000 in
theorem main (d r n m : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d)
    (C : Cloner d n m) (hC : QAlgorithms.IsChannel C)
    (b : (L : YoungDiagram) → SchurBasis L d) :
    averageOverlap d r n m C ≤
      ∑ L ∈ partitions n r, (spechtDim L : ℝ) * schurCount L d / (r : ℝ)^n *
        sSup ((partitions m r).image fun M => operatorNorm (transposedIntegral r L M (b L) (b M))) := by
  obtain ⟨K, E, hK, hCE⟩ := hC
  obtain ⟨Vn, hVn1, hVn2, hVnA⟩ := schur_weyl n d b
  obtain ⟨Vm, hVm1, hVm2, hVmA⟩ := schur_weyl m d b
  set F := fun k => Vm * E k * Vnᴴ with hF
  -- pointwise formula
  have hk : ∀ (k : Fin K) (P : Op (Fin d)),
      trace (E k * tensorPower n P * (E k)ᴴ * tensorPower m P) =
        ∑ L, ∑ M, trace (Gm (F k) L M * (Gm (F k) L M)ᴴ *
          kronecker (q L.val (b L.val) P)ᵀ (q M.val (b M.val) P)) := by
    intro k P
    rw [← trace_blocks, ← hVnA, ← hVmA]
    have e1 : tensorPower n P = Vnᴴ * (Vn * tensorPower n P * Vnᴴ) * Vn := by
      simp only [← Matrix.mul_assoc, hVn2, Matrix.one_mul]
      rw [Matrix.mul_assoc, hVn2, Matrix.mul_one]
    have e2 : tensorPower m P = Vmᴴ * (Vm * tensorPower m P * Vmᴴ) * Vm := by
      simp only [← Matrix.mul_assoc, hVm2, Matrix.one_mul]
      rw [Matrix.mul_assoc, hVm2, Matrix.mul_one]
    conv_lhs => rw [e1, e2]
    simp only [hF, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [trace_mul_comm Vm]
    simp only [Matrix.mul_assoc]
  have hpt : ∀ P : Op (Fin d), overlap d r n m C P = ((r : ℝ) ^ n)⁻¹ *
      (∑ k, ∑ L, ∑ M, trace (Gm (F k) L M * (Gm (F k) L M)ᴴ *
          kronecker (q L.val (b L.val) P)ᵀ (q M.val (b M.val) P))).re := by
    intro P
    unfold overlap projectorState
    rw [hCE, tensorPower_smul]
    simp only [QAlgorithms.krausApply, Finset.sum_mul, trace_sum, Matrix.mul_smul, Matrix.smul_mul,
      trace_smul, hk]
    rw [← Finset.smul_sum, smul_eq_mul,
      show ((r : ℂ)⁻¹) ^ n = (((r : ℝ) ^ n)⁻¹ : ℝ) by push_cast; ring, Complex.re_ofReal_mul]
  have hcont : ∀ (k : Fin K) L M, Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      trace (Gm (F k) L M * (Gm (F k) L M)ᴴ *
        kronecker (q L.val (b L.val) (rotatedProjector r U))ᵀ (q M.val (b M.val) (rotatedProjector r U)))) :=
    fun k L M => (continuous_const.matrix_mul (continuous_kron _ _
      (continuous_q_rot L.val d r (b L.val)).matrix_transpose (continuous_q_rot M.val d r (b M.val)))).matrix_trace
  have hav : averageOverlap d r n m C = ((r : ℝ) ^ n)⁻¹ *
      (∑ k, ∑ L, ∑ M, trace (Gm (F k) L M * (Gm (F k) L M)ᴴ *
          transposedIntegral r L.val M.val (b L.val) (b M.val))).re := by
    unfold averageOverlap
    simp only [hpt]
    rw [integral_const_mul]
    congr 1
    have hint : ∀ (k : Fin K) L M, Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      trace (Gm (F k) L M * (Gm (F k) L M)ᴴ *
        kronecker (q L.val (b L.val) (rotatedProjector r U))ᵀ
          (q M.val (b M.val) (rotatedProjector r U)))) (haar d) :=
      fun k L M => (hcont k L M).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ => ∑ k, ∑ L, ∑ M,
        trace (Gm (F k) L M * (Gm (F k) L M)ᴴ *
          kronecker (q L.val (b L.val) (rotatedProjector r U))ᵀ
            (q M.val (b M.val) (rotatedProjector r U)))) (haar d) :=
      integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun L _ =>
        integrable_finset_sum _ fun M _ => hint k L M
    have := integral_re (𝕜 := ℂ) hint2
    simp only [RCLike.re_to_complex] at this
    rw [this, integral_finset_sum _ fun k _ => integrable_finset_sum _ fun L _ =>
        integrable_finset_sum _ fun M _ => hint k L M]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finset_sum _ fun L _ => integrable_finset_sum _ fun M _ => hint k L M]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [integral_finset_sum _ fun M _ => hint k L M]
    refine Finset.sum_congr rfl fun M _ => ?_
    exact integral_trace_mul _ _ (continuous_kron _ _
      (continuous_q_rot L.val d r (b L.val)).matrix_transpose (continuous_q_rot M.val d r (b M.val)))
  -- Kraus completeness in Schur coordinates
  have hFF : ∑ k, (F k)ᴴ * F k = 1 := by
    have : ∀ k, (F k)ᴴ * F k = Vn * ((E k)ᴴ * E k) * Vnᴴ := by
      intro k
      simp only [hF, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vmᴴ Vm, hVm2, Matrix.one_mul]
    simp only [this]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, show ∑ k, (E k)ᴴ * E k = 1 from hK, Matrix.mul_one, hVn1]
  have hcol : ∀ z, ∑ k, ∑ y, ‖F k y z‖ ^ 2 = 1 := by
    intro z
    have h := congrFun (congrFun hFF z) z
    simp only [Matrix.sum_apply, mul_apply, conjTranspose_apply, one_apply_eq] at h
    have h' : ((∑ k, ∑ y, ‖F k y z‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h]; push_cast
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => ?_
      rw [RCLike.star_def, ← Complex.conj_mul']
    exact_mod_cast h'
  set W : Fin K → {L // L ∈ partitions n d} → {M // M ∈ partitions m d} → ℝ :=
    fun k L M => ∑ c, ∑ x, ‖Gm (F k) L M x c‖ ^ 2 with hW
  have hW0 : ∀ k L M, 0 ≤ W k L M := fun k L M =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hWsum : ∀ L, ∑ M, ∑ k, W k L M = (spechtDim L.val : ℝ) * schurCount L.val d := by
    intro L
    let e : (Σ M : {M // M ∈ partitions m d}, Fin K × ((Fin (spechtDim M.val) × Fin (spechtDim L.val)) ×
        (SchurIndex L.val d × SchurIndex M.val d))) ≃
        (Fin (spechtDim L.val) × SchurIndex L.val d) ×
          (Fin K × (Σ M : {M // M ∈ partitions m d}, Fin (spechtDim M.val) × SchurIndex M.val d)) :=
      { toFun := fun v => ((v.2.2.1.2, v.2.2.2.1), v.2.1, ⟨v.1, (v.2.2.1.1, v.2.2.2.2)⟩)
        invFun := fun w => ⟨w.2.2.1, (w.2.1, (w.2.2.2.1, w.1.1), (w.1.2, w.2.2.2.2))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have he := Fintype.sum_equiv e
      (fun v => ‖F v.2.1 ⟨v.1, (v.2.2.1.1, v.2.2.2.2)⟩ ⟨L, (v.2.2.1.2, v.2.2.2.1)⟩‖ ^ 2)
      (fun w => ‖F w.2.1 w.2.2 ⟨L, w.1⟩‖ ^ 2) (fun v => rfl)
    have hRsum : ∑ w : (Fin (spechtDim L.val) × SchurIndex L.val d) ×
        (Fin K × (Σ M : {M // M ∈ partitions m d}, Fin (spechtDim M.val) × SchurIndex M.val d)),
        ‖F w.2.1 w.2.2 ⟨L, w.1⟩‖ ^ 2 = (spechtDim L.val : ℝ) * Module.finrank ℂ (schurModule L.val d) := by
      simp only [Fintype.sum_prod_type, hcol]
      simp [Finset.card_univ]
    rw [hRsum] at he
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type] at he
    simp only [hW, Gm, Fintype.sum_prod_type]
    rw [he, schurModule_finrank]
  -- the operator-norm bound for each pair of blocks
  obtain ⟨Bt, hBt⟩ : ∃ Bt : {L // L ∈ partitions n d} → ℝ, Bt = fun L => if L.val ∈ partitions n r then
    sSup (((partitions m r).image fun M => operatorNorm (transposedIntegral r L.val M (b L.val) (b M)) :
      Finset ℝ) : Set ℝ) else 0 := ⟨_, rfl⟩
  have hT : ∀ (L : {L // L ∈ partitions n d}) (M : {M // M ∈ partitions m d}), operatorNorm (transposedIntegral r L.val M.val (b L.val) (b M.val)) ≤ Bt L := by
    intro L M
    by_cases hL : L.val ∈ partitions n r
    · simp only [hBt, if_pos hL]
      by_cases hM : M.val ∈ partitions m r
      · exact le_csSup (Finset.bddAbove _) (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hM))
      · rw [transposedIntegral_eq_zero_right r _ _ (cell_of_not_mem M.2 hM), operatorNorm_zero']
        refine Real.sSup_nonneg fun x hx => ?_
        obtain ⟨M', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        exact norm_nonneg _
    · simp only [hBt, if_neg hL]
      rw [transposedIntegral_eq_zero_left r _ _ (cell_of_not_mem L.2 hL), operatorNorm_zero']
  have hb1 : (∑ k, ∑ L, ∑ M, trace (Gm (F k) L M * (Gm (F k) L M)ᴴ *
      transposedIntegral r L.val M.val (b L.val) (b M.val))).re ≤
      ∑ k, ∑ L, ∑ M, operatorNorm (transposedIntegral r L.val M.val (b L.val) (b M.val)) * W k L M := by
    refine (Complex.re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun L _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun M _ => ?_)
    exact norm_trace_le _ _
  have hb2 : ∑ k, ∑ L, ∑ M, operatorNorm (transposedIntegral r L.val M.val (b L.val) (b M.val)) * W k L M
      ≤ ∑ L, Bt L * ((spechtDim L.val : ℝ) * schurCount L.val d) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun L _ => ?_
    rw [← hWsum L, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_le_sum fun M _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hT L M) (hW0 k L M)
  have hfin : ((r : ℝ) ^ n)⁻¹ * ∑ L, Bt L * ((spechtDim L.val : ℝ) * schurCount L.val d) =
      ∑ L ∈ partitions n r, (spechtDim L : ℝ) * schurCount L d / (r : ℝ)^n *
        sSup ((partitions m r).image fun M => operatorNorm (transposedIntegral r L M (b L) (b M))) := by
    rw [Finset.mul_sum, hBt]
    refine (Finset.sum_coe_sort (partitions n d) (fun L => ((r : ℝ) ^ n)⁻¹ * ((if L ∈ partitions n r then
      sSup (((partitions m r).image fun M => operatorNorm (transposedIntegral r L M (b L) (b M)) :
        Finset ℝ) : Set ℝ) else 0) * ((spechtDim L : ℝ) * schurCount L d)))).trans ?_
    have hsub : partitions n d ∩ partitions n r = partitions n r :=
      Finset.inter_eq_right.mpr (partitions_mono hrd)
    rw [Finset.sum_congr rfl (g := fun L => if L ∈ partitions n r then
      (spechtDim L : ℝ) * schurCount L d / (r : ℝ)^n *
        sSup (((partitions m r).image fun M => operatorNorm (transposedIntegral r L M (b L) (b M)) :
          Finset ℝ) : Set ℝ) else 0) ?_, Finset.sum_ite_mem, hsub]
    intro L _
    split_ifs <;> ring
  rw [hav, ← hfin]
  have hpos : (0 : ℝ) ≤ ((r : ℝ) ^ n)⁻¹ := by positivity
  exact mul_le_mul_of_nonneg_left (hb1.trans hb2) hpos

end main

end MixedCloning.Optimal.AO

open MixedCloning.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution (d r n m : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d)
    (C : Cloner d n m) (hC : QAlgorithms.IsChannel C) (hperm : PermInvariant d n m C)
    (b : (L : YoungDiagram) → SchurBasis L d) :
    averageOverlap d r n m C ≤
      ∑ L ∈ partitions n r, (spechtDim L : ℝ) * schurCount L d / (r : ℝ)^n *
        sSup ((partitions m r).image fun M => operatorNorm (transposedIntegral r L M (b L) (b M))) :=
  MixedCloning.Optimal.AO.main d r n m hr hrd C hC b
