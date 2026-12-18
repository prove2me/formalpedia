-- Prove2me | solution 1 for OracleDistill.lemma_48
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:32:21.690822+00:00
-- url     : https://prove2.me/submissions/8db57358-2457-4b06-a5bf-377656e631a2

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2
import Theorems.hex_a9.hex_5b.Thm_OracleDistill_lemma_1
import Theorems.hex_9f.hex_1f.Thm_OracleDistill_lemma_2
import Theorems.hex_91.hex_c6.Thm_OracleDistill_lemma_10
import Theorems.hex_8e.hex_83.Thm_OracleDistill_lemma_15
import Theorems.hex_a2.hex_a5.Thm_OracleDistill_corollary_8_2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false


namespace W42

variable {a b c d ι κ : Type}

theorem krausMap_apply [Fintype a] [Fintype ι] (K : ι → Matrix b a ℂ) (X : Matrix a a ℂ) :
    krausMap K X = ∑ i, K i * X * (K i)ᴴ := rfl

theorem conjChan_apply [Fintype a] (V : Matrix b a ℂ) (X : Matrix a a ℂ) :
    conjChan V X = V * X * Vᴴ := rfl

theorem conjChan_eq_krausMap [Fintype a] (V : Matrix b a ℂ) :
    conjChan V = krausMap (fun _ : Unit => V) := by
  apply LinearMap.ext; intro X
  simp [krausMap_apply, conjChan_apply]

theorem krausMap_comp [Fintype a] [Fintype b] [Fintype ι] [Fintype κ]
    (A : ι → Matrix c b ℂ) (B : κ → Matrix b a ℂ) :
    krausMap A ∘ₗ krausMap B = krausMap (fun p : ι × κ => A p.1 * B p.2) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, krausMap_apply, Fintype.sum_prod_type, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem krausMap_comp_conjChan [Fintype a] [Fintype b] [Fintype ι]
    (A : ι → Matrix c b ℂ) (V : Matrix b a ℂ) :
    krausMap A ∘ₗ conjChan V = krausMap (fun i => A i * V) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, krausMap_apply, conjChan_apply, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

theorem conjChan_comp_krausMap [Fintype a] [Fintype b] [Fintype ι]
    (V : Matrix c b ℂ) (A : ι → Matrix b a ℂ) :
    conjChan V ∘ₗ krausMap A = krausMap (fun i => V * A i) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, krausMap_apply, conjChan_apply, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul]

theorem krausMap_equiv [Fintype a] [Fintype ι] [Fintype κ] (e : ι ≃ κ) (K : κ → Matrix b a ℂ) :
    krausMap (fun i => K (e i)) = krausMap K := by
  apply LinearMap.ext; intro X
  simp only [krausMap_apply]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- permutation matrix of an equivalence -/
noncomputable def permMat (e : a ≃ b) : Matrix b a ℂ := Matrix.of fun y x => if y = e x then 1 else 0

theorem sum_ite_equiv [Fintype a] (e : a ≃ b) (y : b) (f : a → ℂ) :
    (∑ x, if y = e x then f x else 0) = f (e.symm y) := by
  rw [Finset.sum_eq_single (e.symm y)]
  · simp
  · intro x _ hx; rw [if_neg]; rintro rfl; simp at hx
  · simp

theorem permMat_mul_apply [Fintype a] (e : a ≃ b) (X : Matrix a c ℂ) (y : b) (z : c) :
    (permMat e * X) y z = X (e.symm y) z := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  exact sum_ite_equiv e y (fun x => X x z)

theorem mul_permMat_conjTranspose_apply [Fintype a] (e : a ≃ b) (X : Matrix c a ℂ) (z : c) (y : b) :
    (X * (permMat e)ᴴ) z y = X z (e.symm y) := by
  simp only [Matrix.mul_apply, permMat, Matrix.conjTranspose_apply, Matrix.of_apply]
  have : ∀ x, X z x * star (if y = e x then (1 : ℂ) else 0) = if y = e x then X z x else 0 := by
    intro x; split_ifs <;> simp
  simp only [this]
  exact sum_ite_equiv e y (fun x => X z x)

theorem mul_permMat_apply [Fintype a] [Fintype b] (e : a ≃ b) (X : Matrix c b ℂ) (z : c) (x : a) :
    (X * permMat e) z x = X z (e x) := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  simp

theorem reindexChan_eq [Fintype a] [Fintype b] (e : a ≃ b) : reindexChan e = conjChan (permMat e) := by
  apply LinearMap.ext; intro X
  ext y y'
  rw [conjChan_apply, mul_permMat_conjTranspose_apply, permMat_mul_apply]
  rfl

theorem krausMap_single_apply [Fintype a] [DecidableEq a] [Fintype ι] (K : ι → Matrix b a ℂ) (x y : a) (i j : b) :
    krausMap K (Matrix.single x y 1) i j = ∑ p, K p i x * star (K p j y) := by
  simp only [krausMap_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro u _ hu; simp [Ne.symm hu]
    · simp
  · intro u _ hu
    rw [Finset.sum_eq_zero]; · simp
    intro v _; simp [Ne.symm hu]
  · simp

theorem superop_ext [Fintype a] [DecidableEq a] {Φ Ψ : Superop a b}
    (h : ∀ u v : a, Φ (Matrix.single u v 1) = Ψ (Matrix.single u v 1)) : Φ = Ψ := by
  apply LinearMap.ext; intro X
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq => rw [map_add, map_add, hp, hq]
  | h_std_basis i j x =>
    have : Matrix.single i j x = x • Matrix.single i j (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [this, map_smul, map_smul, h]

theorem tensorMap_single_apply [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c]
    (Φ : Superop a b) (Ψ : Superop c d) (u v : a × c) (i j : b × d) :
    tensorMap Φ Ψ (Matrix.single u v 1) i j =
      Φ (Matrix.single u.1 v.1 1) i.1 j.1 * Ψ (Matrix.single u.2 v.2 1) i.2 j.2 := by
  simp only [tensorMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  rw [Finset.sum_eq_single u.1, Finset.sum_eq_single v.1, Finset.sum_eq_single u.2,
    Finset.sum_eq_single v.2]
  · simp
  all_goals first
    | (intro x _ hx; simp [Matrix.single_apply, Prod.ext_iff, hx, Ne.symm hx])
    | (intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [Matrix.single_apply, Prod.ext_iff, hx, Ne.symm hx])
    | (intro x _ hx; apply Finset.sum_eq_zero; intro y _; apply Finset.sum_eq_zero; intro z _;
        simp [Matrix.single_apply, Prod.ext_iff, hx, Ne.symm hx])
    | (intro x _ hx; apply Finset.sum_eq_zero; intro y _; apply Finset.sum_eq_zero; intro z _;
        apply Finset.sum_eq_zero; intro w _; simp [Matrix.single_apply, Prod.ext_iff, hx, Ne.symm hx])
    | simp

theorem piMap_single_apply {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (Φ : ι → Superop α β) (u v : ι → α) (y₁ y₂ : ι → β) :
    piMap Φ (Matrix.single u v 1) y₁ y₂ = ∏ i, Φ i (Matrix.single (u i) (v i) 1) (y₁ i) (y₂ i) := by
  simp only [piMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  rw [Finset.sum_eq_single u, Finset.sum_eq_single v]
  · simp
  · intro x _ hx; simp [Matrix.single_apply, Ne.symm hx]
  · simp
  · intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [Matrix.single_apply, Ne.symm hx]
  · simp

theorem tensorMap_krausMap [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c] [Fintype ι]
    [Fintype κ] (A : ι → Matrix b a ℂ) (B : κ → Matrix d c ℂ) :
    tensorMap (krausMap A) (krausMap B) = krausMap (fun p : ι × κ => A p.1 ⊗ₖ B p.2) := by
  apply superop_ext; intro u v
  ext i j
  rw [tensorMap_single_apply, krausMap_single_apply, krausMap_single_apply, krausMap_single_apply,
    Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [kroneckerMap_apply, star_mul']
  ring

theorem piMap_krausMap {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    [Fintype κ] (K : ι → κ → Matrix β α ℂ) :
    piMap (fun i => krausMap (K i)) =
      krausMap (fun s : ι → κ => Matrix.of fun (y : ι → β) (x : ι → α) => ∏ i, K i (s i) (y i) (x i)) := by
  apply superop_ext; intro u v
  ext y₁ y₂
  rw [piMap_single_apply, krausMap_single_apply]
  simp only [krausMap_single_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [star_prod, ← Finset.prod_mul_distrib]

theorem idS_eq_krausMap [Fintype a] [DecidableEq a] :
    idS a = krausMap (fun _ : Unit => (1 : Matrix a a ℂ)) := by
  apply LinearMap.ext; intro X; simp [krausMap_apply]

theorem tensorMap_id_krausMap [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c] [Fintype ι]
    (B : ι → Matrix d c ℂ) :
    tensorMap (idS a) (krausMap B) = krausMap (fun i => (1 : Matrix a a ℂ) ⊗ₖ B i) := by
  rw [idS_eq_krausMap, tensorMap_krausMap]
  exact (krausMap_equiv (Equiv.punitProd ι).symm (fun p : Unit × ι => (1 : Matrix a a ℂ) ⊗ₖ B p.2)).symm

theorem tensorMap_krausMap_id [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c] [Fintype ι]
    (A : ι → Matrix b a ℂ) :
    tensorMap (krausMap A) (idS c) = krausMap (fun i => A i ⊗ₖ (1 : Matrix c c ℂ)) := by
  rw [idS_eq_krausMap, tensorMap_krausMap]
  exact (krausMap_equiv (Equiv.prodPUnit ι).symm (fun p : ι × Unit => A p.1 ⊗ₖ (1 : Matrix c c ℂ))).symm

theorem krausMap_unique [Fintype a] [Fintype ι] [Unique ι] (K : ι → Matrix b a ℂ) :
    krausMap K = conjChan (K default) := by
  apply LinearMap.ext; intro X
  simp [krausMap_apply, conjChan_apply]

/-! completeness -/

def KComplete [Fintype b] [Fintype ι] [DecidableEq a] (K : ι → Matrix b a ℂ) : Prop :=
  ∑ i, (K i)ᴴ * K i = 1

theorem kc_comp [Fintype b] [Fintype c] [Fintype ι] [Fintype κ] [DecidableEq a] [DecidableEq b]
    (A : ι → Matrix c b ℂ) (B : κ → Matrix b a ℂ) (hA : KComplete A) (hB : KComplete B) :
    KComplete (fun p : ι × κ => A p.1 * B p.2) := by
  unfold KComplete at *
  have key : ∀ y, ∑ x, (B y)ᴴ * (A x)ᴴ * (A x * B y) = (B y)ᴴ * B y := by
    intro y
    calc ∑ x, (B y)ᴴ * (A x)ᴴ * (A x * B y) = (B y)ᴴ * (∑ x, (A x)ᴴ * A x) * B y := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Matrix.mul_assoc]
      _ = (B y)ᴴ * B y := by rw [hA, Matrix.mul_one]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.conjTranspose_mul]
  simp only [key]
  exact hB

theorem kc_comp_isom [Fintype b] [Fintype c] [Fintype ι] [DecidableEq a] [DecidableEq b]
    (A : ι → Matrix c b ℂ) (V : Matrix b a ℂ) (hA : KComplete A) (hV : Vᴴ * V = 1) :
    KComplete (fun i => A i * V) := by
  unfold KComplete at *
  calc ∑ i, (A i * V)ᴴ * (A i * V) = Vᴴ * (∑ i, (A i)ᴴ * A i) * V := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hA, Matrix.mul_one, hV]

theorem kc_isom_comp [Fintype b] [Fintype c] [Fintype ι] [DecidableEq a] [DecidableEq b]
    (V : Matrix c b ℂ) (A : ι → Matrix b a ℂ) (hA : KComplete A) (hV : Vᴴ * V = 1) :
    KComplete (fun i => V * A i) := by
  unfold KComplete at *
  calc ∑ i, (V * A i)ᴴ * (V * A i) = ∑ i, (A i)ᴴ * A i := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
    _ = 1 := hA

theorem kc_kron [Fintype b] [Fintype d] [Fintype ι] [Fintype κ] [DecidableEq a] [DecidableEq c]
    (A : ι → Matrix b a ℂ) (B : κ → Matrix d c ℂ) (hA : KComplete A) (hB : KComplete B) :
    KComplete (fun p : ι × κ => A p.1 ⊗ₖ B p.2) := by
  unfold KComplete at *
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply]
  rw [← Finset.sum_mul_sum]
  have h1 := congrFun (congrFun hA x) x'
  have h2 := congrFun (congrFun hB y) y'
  rw [Matrix.sum_apply] at h1 h2
  rw [h1, h2]
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [hx, hy]

theorem kc_pi {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β]
    [Fintype κ] (K : ι → κ → Matrix β α ℂ) (hK : ∀ i, KComplete (K i)) :
    KComplete (fun s : ι → κ => Matrix.of fun (y : ι → β) (x : ι → α) => ∏ i, K i (s i) (y i) (x i)) := by
  unfold KComplete at *
  ext x x'
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod,
    ← Finset.prod_mul_distrib]
  have h1 : ∀ i, ∑ q, ∑ b, star (K i q b (x i)) * K i q b (x' i) = (1 : Matrix α α ℂ) (x i) (x' i) := by
    intro i
    have := congrFun (congrFun (hK i) (x i)) (x' i)
    rw [Matrix.sum_apply] at this
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
  calc ∑ s : ι → κ, ∑ y : ι → β, ∏ i, star (K i (s i) (y i) (x i)) * K i (s i) (y i) (x' i)
        = ∑ t : ι → κ × β, ∏ i, star (K i (t i).1 (t i).2 (x i)) * K i (t i).1 (t i).2 (x' i) := by
          rw [← Fintype.sum_prod_type']
          exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => κ) (fun _ => β)).symm
            _ _ (fun _ => rfl)
    _ = ∏ i, ∑ p : κ × β, star (K i p.1 p.2 (x i)) * K i p.1 p.2 (x' i) :=
          (Fintype.prod_sum (fun i (p : κ × β) => star (K i p.1 p.2 (x i)) * K i p.1 p.2 (x' i))).symm
    _ = ∏ i, (1 : Matrix α α ℂ) (x i) (x' i) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Fintype.sum_prod_type]; exact h1 i
    _ = (1 : Matrix (ι → α) (ι → α) ℂ) x x' := by
          simp only [Matrix.one_apply]
          rw [Finset.prod_boole]
          simp [funext_iff]

theorem kc_unit_one [DecidableEq a] [Fintype a] : KComplete (fun _ : Unit => (1 : Matrix a a ℂ)) := by
  simp [KComplete]

theorem permMat_isom [Fintype a] [Fintype b] [DecidableEq a] (e : a ≃ b) : (permMat e)ᴴ * permMat e = 1 := by
  ext x x'
  rw [mul_permMat_apply]
  simp only [Matrix.conjTranspose_apply, permMat, Matrix.one_apply, Matrix.of_apply, EmbeddingLike.apply_eq_iff_eq]
  by_cases h : x = x'
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

theorem isChannel_of [Fintype a] [Fintype b] [DecidableEq a] [Fintype ι] (K : ι → Matrix b a ℂ)
    (hK : KComplete K) : IsChannel (krausMap K) := by
  refine ⟨Fintype.card ι, fun i => K ((Fintype.equivFin ι).symm i), ?_, ?_⟩
  · unfold KComplete at hK
    rw [← hK]
    exact Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ (fun _ => rfl)
  · exact (krausMap_equiv (Fintype.equivFin ι).symm K).symm

theorem kc_one_kron [Fintype b] [Fintype c] [Fintype ι] [DecidableEq a] [DecidableEq c]
    (K : ι → Matrix b a ℂ) (hK : KComplete K) :
    KComplete (fun i => (1 : Matrix c c ℂ) ⊗ₖ K i) := by
  unfold KComplete at *
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
    Matrix.one_mul]
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [Matrix.sum_apply]
  simp only [kroneckerMap_apply]
  rw [← Finset.mul_sum]
  have h2 := congrFun (congrFun hK y) y'
  rw [Matrix.sum_apply] at h2
  rw [h2]
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [hx, hy]


theorem conjChan_comp_conjChan {a b c : Type} [Fintype a] [Fintype b] (V : Matrix c b ℂ)
    (W : Matrix b a ℂ) : conjChan V ∘ₗ conjChan W = conjChan (V * W) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, conjChan_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The diagonal matrices form a submodule. -/
def diagSub (α : Type) [Fintype α] [DecidableEq α] : Submodule ℂ (Matrix α α ℂ) where
  carrier := {M | ∀ i j, i ≠ j → M i j = 0}
  add_mem' := by intro A B hA hB i j h; simp [hA i j h, hB i j h]
  zero_mem' := by intro i j h; simp
  smul_mem' := by intro c A hA i j h; simp [hA i j h]

theorem zSpan_diag {n : ℕ} (M : Matrix (Bits n) (Bits n) ℂ) (hM : M ∈ zSpan n n) :
    M = diagonal fun z => M z z := by
  have h : zSpan n n ≤ diagSub (Bits n) := by
    unfold zSpan
    rw [Submodule.span_le]
    rintro M ⟨b, -, rfl⟩
    intro i j hij
    simp [zStr, Matrix.diagonal_apply, hij]
  have hd := h hM
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · rw [hd i j hij, Matrix.diagonal_apply, if_neg hij]

/-- `Λ^{⊗L}` on the query blocks, for a Kraus map `Λ`. -/
theorem layer_kraus {n m L : ℕ} {ι : Type} [Fintype ι]
    (A : ι → Matrix (Bits n × Bits m) (Bits n × Bits m) ℂ) :
    layer (L := L) (krausMap A) = krausMap (fun κ : Fin L → ι =>
      permMat (eBlocks n m L).symm * ((Matrix.of fun (y x : Fin L → Bits n × Bits m) =>
        ∏ l, A (κ l) (y l) (x l)) ⊗ₖ (1 : Matrix (Bits n × Bits m) (Bits n × Bits m) ℂ)) *
        permMat (eBlocks n m L)) := by
  unfold layer
  rw [piMap_krausMap (fun _ : Fin L => A), tensorMap_krausMap_id, reindexChan_eq, reindexChan_eq,
    krausMap_comp_conjChan, conjChan_comp_krausMap]
  congr 1
  funext κ
  rw [Matrix.mul_assoc]

theorem eBlocks_apply {n m L : ℕ} (F : Full n m L) :
    eBlocks n m L F = ((fun l => (F.1.1 l, F.2.1 l)), (F.1.2, F.2.2)) := by
  rcases F with ⟨⟨q, x⟩, ⟨r, y⟩⟩
  simp [eBlocks, Equiv.prodProdProdComm, Equiv.arrowProdEquivProdArrow]

/-- A layer of diagonal block operators is diagonal. -/
theorem layer_diag {n m L : ℕ} {ι : Type} (a : ι → Bits n × Bits m → ℂ) (κ : Fin L → ι) :
    permMat (eBlocks n m L).symm * ((Matrix.of fun (y x : Fin L → Bits n × Bits m) =>
        ∏ l, (diagonal (a (κ l))) (y l) (x l)) ⊗ₖ
          (1 : Matrix (Bits n × Bits m) (Bits n × Bits m) ℂ)) * permMat (eBlocks n m L) =
      diagonal fun F : Full n m L => ∏ l, a (κ l) (F.1.1 l, F.2.1 l) := by
  ext F F'
  rw [mul_permMat_apply, permMat_mul_apply, Equiv.symm_symm, kroneckerMap_apply, Matrix.of_apply,
    eBlocks_apply, eBlocks_apply, Matrix.diagonal_apply]
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : F = F'
  · subst h; simp
  · rw [if_neg h]
    rcases F with ⟨⟨q, x⟩, ⟨r, y⟩⟩
    rcases F' with ⟨⟨q', x'⟩, ⟨r', y'⟩⟩
    by_cases hd : (x, y) = (x', y')
    · rw [if_pos hd, mul_one]
      simp only [Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      have : ∃ l, (q l, r l) ≠ (q' l, r' l) := by
        by_contra hc; push_neg at hc
        apply h
        have hq : q = q' := funext fun l => (Prod.mk.inj (hc l)).1
        have hr : r = r' := funext fun l => (Prod.mk.inj (hc l)).2
        rw [hq, hr]
      obtain ⟨l, hl⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])
    · rw [if_neg hd, mul_zero]

end W42



namespace W42

theorem diag_comm {α : Type} [Fintype α] [DecidableEq α] (d d' : α → ℂ) :
    Commute (diagonal d) (diagonal d') := by
  unfold Commute SemiconjBy
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; ring

theorem had_comm {n m L : ℕ} (d : QI n L → ℂ) :
    Commute (diagonal fun F : Full n m L => d F.1.1) (hadQR (n := n) (m := m) (L := L)) := by
  unfold Commute SemiconjBy
  ext F F'
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  unfold hadQR
  simp only [Matrix.of_apply]
  split_ifs with h
  · rw [h.1]; ring
  · simp

theorem agg_comm {n m L : ℕ} (w : ℝ) (d : QI n L → ℂ) :
    Commute (diagonal fun F : Full n m L => d F.1.1) (aggU (n := n) (m := m) (L := L) w) := by
  unfold aggU aggDiag
  exact ((had_comm d).mul_right (diag_comm _ _)).mul_right (had_comm d)

end W42

namespace W42

variable {α : Type} [Fintype α]

/-- The squared norm `‖x‖²`. -/
noncomputable def nsq (x : α → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

lemma nsq_nonneg (x : α → ℂ) : 0 ≤ nsq x := Finset.sum_nonneg fun i _ => by positivity

lemma vnorm_sq (x : α → ℂ) : vnorm x ^ 2 = nsq x := Real.sq_sqrt (nsq_nonneg x)

lemma nsq_zero : nsq (0 : α → ℂ) = 0 := by simp [nsq]

lemma ip_self (x : α → ℂ) : ip x x = ((nsq x : ℝ) : ℂ) := by
  unfold ip nsq
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, Complex.conj_mul']

lemma ip_conj (x y : α → ℂ) : ip y x = star (ip x y) := by
  unfold ip
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_mul, star_star, mul_comm]

variable {S : Type} [Fintype S] [DecidableEq S]
/-- The trace norm of a Hermitian matrix is the sum of the absolute eigenvalues. -/
lemma traceNorm_herm (Y : Matrix S S ℂ) (hY : Y.IsHermitian) :
    traceNorm Y = ∑ i, |hY.eigenvalues i| := by
  set hB := (posSemidef_conjTranspose_mul_self Y).isHermitian with hBdef
  have hYY : Yᴴ * Y = cfc (fun x : ℝ => x ^ 2) Y := by
    rw [hY.eq]
    rw [cfc_pow (fun x : ℝ => x) 2 Y (ha := hY.isSelfAdjoint), cfc_id' ℝ Y (ha := hY.isSelfAdjoint),
      pow_two]
  have h1 : (Yᴴ * Y).charpoly.roots =
      Multiset.map (fun i => (((hY.eigenvalues i) ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
    rw [hYY, hY.charpoly_cfc_eq, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero _))]
    simp only [Polynomial.roots_X_sub_C]
    exact Multiset.bind_singleton _ _
  have h2 := hB.roots_charpoly_eq_eigenvalues
  rw [h1] at h2
  have h3 : Multiset.map hB.eigenvalues Finset.univ.val =
      Multiset.map (fun i => (hY.eigenvalues i) ^ 2) Finset.univ.val := by
    apply Multiset.map_injective Complex.ofReal_injective
    rw [Multiset.map_map, Multiset.map_map]
    exact h2.symm
  have h5 : traceNorm Y = ∑ i, Real.sqrt (hB.eigenvalues i) := rfl
  rw [h5]
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  have h4 : Multiset.map (fun i => Real.sqrt (hB.eigenvalues i)) Finset.univ.val =
      Multiset.map Real.sqrt (Multiset.map hB.eigenvalues Finset.univ.val) := by
    rw [Multiset.map_map]; rfl
  rw [h4, h3, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro i _
  simp [Real.sqrt_sq_eq_abs]

/-- A matrix of numerical radius at most one (real part). -/
def Contr (M : Matrix S S ℂ) : Prop := ∀ v : S → ℂ, |(ip v (M *ᵥ v)).re| ≤ nsq v

lemma ip_adj' (A : Matrix S S ℂ) (v w : S → ℂ) : ip (A *ᵥ v) w = ip v (Aᴴ *ᵥ w) := by
  unfold ip
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring

lemma spec (Y : Matrix S S ℂ) (hY : Y.IsHermitian) :
    Y = (hY.eigenvectorUnitary : Matrix S S ℂ) * diagonal (fun i => ((hY.eigenvalues i : ℝ) : ℂ)) *
      star (hY.eigenvectorUnitary : Matrix S S ℂ) := by
  conv_lhs => rw [hY.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  rfl

lemma unit_star_mul (Y : Matrix S S ℂ) (hY : Y.IsHermitian) :
    star (hY.eigenvectorUnitary : Matrix S S ℂ) * (hY.eigenvectorUnitary : Matrix S S ℂ) = 1 :=
  Unitary.star_mul_self_of_mem hY.eigenvectorUnitary.2

lemma unit_mul_star (Y : Matrix S S ℂ) (hY : Y.IsHermitian) :
    (hY.eigenvectorUnitary : Matrix S S ℂ) * star (hY.eigenvectorUnitary : Matrix S S ℂ) = 1 :=
  Unitary.mul_star_self_of_mem hY.eigenvectorUnitary.2

/-- Hölder-type bound: `|Re tr(M Y)| ≤ ‖Y‖₁` for a contraction `M`. -/
lemma re_trace_le (Y : Matrix S S ℂ) (hY : Y.IsHermitian) (M : Matrix S S ℂ) (hM : Contr M) :
    |(M * Y).trace.re| ≤ traceNorm Y := by
  set U := (hY.eigenvectorUnitary : Matrix S S ℂ) with hU
  have hUU := unit_star_mul Y hY
  rw [← hU] at hUU
  have hYs := spec Y hY
  rw [← hU] at hYs
  have htr : (M * Y).trace = ∑ i, ip (fun a => U a i) (M *ᵥ fun a => U a i) *
      ((hY.eigenvalues i : ℝ) : ℂ) := by
    nth_rewrite 1 [hYs]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc]
    rw [Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.diag, Matrix.mul_diagonal]
    congr 1
  have hcol : ∀ i, nsq (fun a => U a i) = 1 := by
    intro i
    have h := congrFun (congrFun hUU i) i
    simp only [Matrix.mul_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq] at h
    have h2 : ip (fun a => U a i) (fun a => U a i) = 1 := by
      unfold ip; rw [← h]
    rw [ip_self] at h2
    exact_mod_cast h2
  rw [htr, traceNorm_herm Y hY, Complex.re_sum]
  calc |∑ i, (ip (fun a => U a i) (M *ᵥ fun a => U a i) * ((hY.eigenvalues i : ℝ) : ℂ)).re|
      ≤ ∑ i, |(ip (fun a => U a i) (M *ᵥ fun a => U a i) * ((hY.eigenvalues i : ℝ) : ℂ)).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |hY.eigenvalues i| := by
        apply Finset.sum_le_sum
        intro i _
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, abs_mul]
        have := hM (fun a => U a i)
        rw [hcol i] at this
        nlinarith [abs_nonneg (hY.eigenvalues i)]

/-- The sign of a Hermitian matrix attains the trace norm. -/
lemma exists_sign (Y : Matrix S S ℂ) (hY : Y.IsHermitian) :
    ∃ M : Matrix S S ℂ, Contr M ∧ (M * Y).trace.re = traceNorm Y := by
  set U := (hY.eigenvectorUnitary : Matrix S S ℂ) with hU
  have hUU := unit_star_mul Y hY
  have hUU' := unit_mul_star Y hY
  rw [← hU] at hUU hUU'
  have hYs := spec Y hY
  rw [← hU] at hYs
  let sg : S → ℂ := fun i => if 0 ≤ hY.eigenvalues i then 1 else -1
  refine ⟨U * diagonal sg * star U, ?_, ?_⟩
  · intro v
    have h1 : ip v ((U * diagonal sg * star U) *ᵥ v) =
        ip (star U *ᵥ v) (diagonal sg *ᵥ (star U *ᵥ v)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have key := ip_adj' (Uᴴ) v (diagonal sg *ᵥ (star U *ᵥ v))
      rw [Matrix.conjTranspose_conjTranspose] at key
      rw [← key]
      rfl
    rw [h1]
    set w := star U *ᵥ v with hw
    have h2 : nsq w = nsq v := by
      have := ip_adj' (star U) v w
      have h3 : ip w w = ip v v := by
        rw [hw, ip_adj', Matrix.mulVec_mulVec]
        rw [show (star U)ᴴ = U by rw [star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]]
        rw [hUU', Matrix.one_mulVec]
      rw [ip_self, ip_self] at h3
      exact_mod_cast h3
    rw [← h2]
    unfold ip nsq
    rw [Complex.re_sum]
    calc |∑ i, (star (w i) * (diagonal sg *ᵥ w) i).re|
        ≤ ∑ i, |(star (w i) * (diagonal sg *ᵥ w) i).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ‖w i‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [Matrix.mulVec_diagonal]
          have hn : (star (w i) * (sg i * w i)) = sg i * ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_left_comm, Complex.conj_mul']
            push_cast; ring
          rw [hn]
          simp only [sg]
          have hx : (0 : ℝ) ≤ ‖w i‖ ^ 2 := by positivity
          split_ifs
          · rw [one_mul, Complex.ofReal_re, abs_of_nonneg hx]
          · rw [neg_one_mul, Complex.neg_re, Complex.ofReal_re, abs_neg, abs_of_nonneg hx]
  · have htr : (U * diagonal sg * star U * Y).trace =
        ∑ i, sg i * ((hY.eigenvalues i : ℝ) : ℂ) := by
      conv_lhs => rw [hYs]
      have : U * diagonal sg * star U * (U * diagonal (fun i => ((hY.eigenvalues i : ℝ) : ℂ)) * star U) =
          U * (diagonal sg * diagonal (fun i => ((hY.eigenvalues i : ℝ) : ℂ))) * star U := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
      rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
        Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    rw [htr, traceNorm_herm Y hY, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [sg]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · push_neg at h; simp [abs_of_neg h]

lemma tn_nonneg {β : Type} [Fintype β] [DecidableEq β] (Y : Matrix β β ℂ) : 0 ≤ traceNorm Y :=
  Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _

lemma tn_sub (Y Z : Matrix S S ℂ) (hY : Y.IsHermitian) (hZ : Z.IsHermitian) :
    traceNorm (Y - Z) ≤ traceNorm Y + traceNorm Z := by
  obtain ⟨M, hM, hMe⟩ := exists_sign (Y - Z) (hY.sub hZ)
  rw [← hMe, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have h1 := re_trace_le Y hY M hM
  have h2 := re_trace_le Z hZ M hM
  have h3 := le_abs_self ((M * Y).trace.re)
  have h4 := neg_abs_le ((M * Z).trace.re)
  linarith

lemma tn_add (Y Z : Matrix S S ℂ) (hY : Y.IsHermitian) (hZ : Z.IsHermitian) :
    traceNorm (Y + Z) ≤ traceNorm Y + traceNorm Z := by
  obtain ⟨M, hM, hMe⟩ := exists_sign (Y + Z) (hY.add hZ)
  rw [← hMe, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have h1 := re_trace_le Y hY M hM
  have h2 := re_trace_le Z hZ M hM
  have h3 := le_abs_self ((M * Y).trace.re)
  have h4 := le_abs_self ((M * Z).trace.re)
  linarith

lemma tn_sum_smul {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (D : ι → Matrix α α ℂ) (hD : ∀ i, (D i).IsHermitian) :
    traceNorm (∑ i, ((p i : ℝ) : ℂ) • D i) ≤ ∑ i, p i * traceNorm (D i) := by
  have hH : (∑ i, ((p i : ℝ) : ℂ) • D i).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Matrix.conjTranspose_smul, (hD i).eq, Complex.star_def, Complex.conj_ofReal]
  obtain ⟨M, hM, hMe⟩ := exists_sign _ hH
  rw [← hMe, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_le_sum; intro i _
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (re_trace_le _ (hD i) M hM)) (hp i)

end W42

namespace W42
section dn
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
lemma dnorm_le (Φ : Superop a b) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ (k : ℕ) (ρ : Matrix (a × Fin k) (a × Fin k) ℂ), IsDensity ρ →
      traceNorm (tensorMap Φ (idS (Fin k)) ρ) ≤ c) : dnorm Φ ≤ c := by
  unfold dnorm
  apply Real.sSup_le _ hc
  rintro t ⟨k, ρ, hρ, rfl⟩
  exact h k ρ hρ
end dn
section tensor
variable {a b R : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype R] [DecidableEq R]
lemma tensor_id_apply (Φ : Superop a b) (X : Matrix (a × R) (a × R) ℂ) (i j : b × R) :
    tensorMap Φ (idS R) X i j = ∑ a₁, ∑ a₂, X (a₁, i.2) (a₂, j.2) * Φ (single a₁ a₂ 1) i.1 j.1 := by
  simp only [tensorMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, idS, LinearMap.id_apply]
  apply Finset.sum_congr rfl; intro a₁ _
  apply Finset.sum_congr rfl; intro a₂ _
  rw [Finset.sum_eq_single i.2]
  · rw [Finset.sum_eq_single j.2]
    · simp
    · intro c _ hc; simp [Matrix.single_apply, hc]
    · simp
  · intro c _ hc
    apply Finset.sum_eq_zero; intro c' _
    simp [Matrix.single_apply, hc]
  · simp

lemma tensor_sub2 (Λ₁ Λ₂ : Superop a b) (X : Matrix (a × R) (a × R) ℂ) :
    tensorMap (Λ₁ - Λ₂) (idS R) X = tensorMap Λ₁ (idS R) X - tensorMap Λ₂ (idS R) X := by
  ext i j
  rw [Matrix.sub_apply, tensor_id_apply, tensor_id_apply, tensor_id_apply]
  simp only [LinearMap.sub_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
end tensor

variable {n m L : ℕ}
lemma norm_sgn {k : ℕ} (a z : Bits k) : ‖sgn a z‖ = 1 := by
  simp [sgn]

lemma norm_plus_sq (k : ℕ) (w : Bits k) : ‖plusState k w‖ ^ 2 = (1 / 2 : ℝ) ^ k := by
  simp only [plusState, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow, ← pow_mul]
  rw [mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma sum_plus (k : ℕ) : ∑ _w : Bits k, (1 / 2 : ℝ) ^ k = 1 := by
  rw [Finset.sum_const, Finset.card_univ]
  simp [Fintype.card_fun, Fintype.card_bool]

lemma xorB_xorB (y x : Bits n) : xorB (xorB y x) x = y := by
  funext i
  unfold xorB
  cases y i <;> cases x i <;> rfl

/-- Translation by `x` on bitstrings. -/
def xorEquiv (x : Bits n) : Bits n ≃ Bits n where
  toFun z := xorB z x
  invFun z := xorB z x
  left_inv z := xorB_xorB z x
  right_inv z := xorB_xorB z x

lemma xorB_self (x : Bits n) : xorB x x = zeroB n := by
  funext i
  unfold xorB zeroB
  cases x i <;> rfl

lemma sgn_prod {k : ℕ} (a z : Bits k) :
    sgn a z = ∏ i, (if (a i && z i) = true then (-1 : ℂ) else 1) := by
  unfold sgn dotB
  rw [← Finset.prod_const, Finset.prod_filter]
lemma sgn_xorL {k : ℕ} (a b w : Bits k) : sgn (xorB a b) w = sgn a w * sgn b w := by
  rw [sgn_prod, sgn_prod, sgn_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold xorB
  cases a i <;> cases b i <;> cases w i <;> simp

lemma sgn_comm {k : ℕ} (a w : Bits k) : sgn a w = sgn w a := by
  rw [sgn_prod, sgn_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [Bool.and_comm]

lemma sgn_sq {k : ℕ} (a x : Bits k) : sgn a x * sgn a x = 1 := by
  unfold sgn
  rw [← pow_add, ← two_mul, pow_mul]
  simp

lemma xorB_eq_zero {k : ℕ} (u c : Bits k) : xorB u c = zeroB k ↔ u = c := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    unfold xorB zeroB at this
    cases hu : u i <;> cases hc : c i <;> simp_all
  · rintro rfl
    exact xorB_self u

lemma sum_sgn {k : ℕ} (a : Bits k) :
    ∑ w : Bits k, sgn a w = if a = zeroB k then (2 : ℂ) ^ k else 0 := by
  simp_rw [sgn_prod]
  rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) =>
    if (a i && b) = true then (-1 : ℂ) else 1)]
  have hf : ∀ i, (∑ b : Bool, if (a i && b) = true then (-1 : ℂ) else 1) =
      if a i = true then 0 else 2 := by
    intro i
    cases a i <;> simp [Fintype.sum_bool] <;> norm_num
  simp_rw [hf]
  by_cases ha : a = zeroB k
  · subst ha
    simp [zeroB]
  · rw [if_neg ha]
    obtain ⟨i, hi⟩ : ∃ i, a i = true := by
      by_contra hc
      push_neg at hc
      apply ha
      funext i
      simpa [zeroB] using hc i
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma had_plus {k : ℕ} (u c : Bits k) :
    ∑ w, hadamardN k u w * (sgn c w * plusState k w) = if u = c then 1 else 0 := by
  simp only [hadamardN, plusState]
  have h1 : ∀ w : Bits k, sgn u w / ((Real.sqrt 2 : ℂ)) ^ k *
      (sgn c w * (1 / ((Real.sqrt 2 : ℂ)) ^ k)) = sgn (xorB u c) w / 2 ^ k := by
    intro w
    rw [sgn_xorL, ← sqrt2_sq, ← pow_mul, mul_comm 2 k, pow_mul]
    have : ((Real.sqrt 2 : ℂ)) ^ k ≠ 0 := pow_ne_zero _ (by
      rw [Complex.ofReal_ne_zero]; positivity)
    field_simp
  simp_rw [h1]
  rw [← Finset.sum_div, sum_sgn]
  by_cases huc : u = c
  · rw [if_pos ((xorB_eq_zero u c).mpr huc), if_pos huc]
    field_simp
  · rw [if_neg (fun h => huc ((xorB_eq_zero u c).mp h)), if_neg huc, zero_div]

lemma had_sq {k : ℕ} (u u' : Bits k) :
    ∑ w, hadamardN k u w * hadamardN k w u' = if u = u' then 1 else 0 := by
  rw [← had_plus u u']
  apply Finset.sum_congr rfl
  intro w _
  simp only [hadamardN, plusState]
  rw [sgn_comm w u']
  ring

lemma hadQR_sq : (hadQR : Matrix (Full n m L) (Full n m L) ℂ) * hadQR = 1 := by
  ext F F''
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single F.1]
  · simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single F.2.2]
    · simp only [hadQR, Matrix.of_apply, true_and]
      by_cases hc : F.1 = F''.1 ∧ F.2.2 = F''.2.2
      · simp only [hc, and_self, if_true]
        have hprod : ∑ qr : QR m L, (∏ l, hadamardN m (F.2.1 l) (qr l)) *
            ∏ l, hadamardN m (qr l) (F''.2.1 l) = ∏ l, (if F.2.1 l = F''.2.1 l then 1 else 0) := by
          simp_rw [← Finset.prod_mul_distrib]
          rw [← Fintype.prod_sum (fun (l : Fin L) (w : Bits m) =>
            hadamardN m (F.2.1 l) w * hadamardN m w (F''.2.1 l))]
          simp_rw [had_sq]
        rw [hprod, Finset.prod_boole, Matrix.one_apply]
        by_cases hq : F.2.1 = F''.2.1
        · have hF : F = F'' := Prod.ext hc.1 (Prod.ext hq hc.2)
          simp [hF]
        · have hF : F ≠ F'' := fun h => hq (by rw [h])
          have : ¬ ∀ l, F.2.1 l = F''.2.1 l := fun h => hq (funext h)
          simp [hF, this]
      · have hF : F ≠ F'' := fun h => hc ⟨by rw [h], by rw [h]⟩
        rw [Matrix.one_apply, if_neg hF]
        apply Finset.sum_eq_zero
        intro qr _
        by_cases h1 : F.1 = F''.1
        · have h2 : F.2.2 ≠ F''.2.2 := fun h2 => hc ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro qr _
      simp [hadQR, Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro p _
    simp [hadQR, Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h


/-- The block factors after the Hadamard transform of the response registers. -/
noncomputable def gblk (Θs : Bits n → ℂ) (f : Bits n → Bits m) (x : Bits n) (τl : Bits m)
    (b : Bool) : Bits n × Bits m → ℂ :=
  if b then (fun zu => if zu.1 = x ∧ zu.2 = xorB (f x) τl then Θs (zeroB n) else 0)
  else (fun zu => if zu.1 ≠ x ∧ zu.2 = xorB τl (f zu.1) then Θs (xorB zu.1 x) else 0)

end W42

namespace W42

instance uniqueUnitProd : Unique (Unit × Unit) := { default := ((), ()), uniq := fun _ => rfl }

section gen
variable {a b c d : Type}

lemma expand_apply3 [Fintype a] [DecidableEq a] (Φ : Superop a b) (σ : Matrix a a ℂ) (i j : b) :
    Φ σ i j = ∑ a₁, ∑ a₂, σ a₁ a₂ * Φ (single a₁ a₂ 1) i j := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single σ]
  rw [map_sum, Matrix.sum_apply]
  apply Finset.sum_congr rfl; intro a₁ _
  rw [map_sum, Matrix.sum_apply]
  apply Finset.sum_congr rfl; intro a₂ _
  have : single a₁ a₂ (σ a₁ a₂) = σ a₁ a₂ • single a₁ a₂ (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul, Matrix.smul_apply, smul_eq_mul]

lemma tensorMap_kron [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c]
    (Φ : Superop a b) (Ψ : Superop c d) (A : Matrix a a ℂ) (B : Matrix c c ℂ) :
    tensorMap Φ Ψ (A ⊗ₖ B) = Φ A ⊗ₖ Ψ B := by
  ext i j
  simp only [tensorMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, kroneckerMap_apply]
  rw [expand_apply3 Φ A, expand_apply3 Ψ B]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a₁ _
  apply Finset.sum_congr rfl; intro a₂ _
  apply Finset.sum_congr rfl; intro c₁ _
  apply Finset.sum_congr rfl; intro c₂ _
  ring

lemma single_kron [DecidableEq a] [DecidableEq c] (u v : a × c) :
    (Matrix.single u v (1 : ℂ)) = Matrix.single u.1 v.1 (1 : ℂ) ⊗ₖ Matrix.single u.2 v.2 (1 : ℂ) := by
  ext i j
  rw [kroneckerMap_apply]
  simp only [Matrix.single_apply, Prod.ext_iff]
  by_cases h1 : u.1 = i.1 <;> by_cases h2 : v.1 = j.1 <;> by_cases h3 : u.2 = i.2 <;>
    by_cases h4 : v.2 = j.2 <;> simp [h1, h2, h3, h4]

lemma tensorMap_comp {e f : Type} [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c]
    [Fintype b] [Fintype d] [DecidableEq b] [DecidableEq d]
    (Φ₁ : Superop b e) (Ψ₁ : Superop d f) (Φ₂ : Superop a b) (Ψ₂ : Superop c d) :
    tensorMap Φ₁ Ψ₁ ∘ₗ tensorMap Φ₂ Ψ₂ = tensorMap (Φ₁ ∘ₗ Φ₂) (Ψ₁ ∘ₗ Ψ₂) := by
  apply superop_ext; intro u v
  rw [LinearMap.comp_apply, single_kron, tensorMap_kron, tensorMap_kron, tensorMap_kron]
  rfl

lemma conjChan_kron [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c]
    (A : Matrix b a ℂ) (B : Matrix d c ℂ) :
    conjChan (A ⊗ₖ B) = tensorMap (conjChan A) (conjChan B) := by
  rw [conjChan_eq_krausMap A, conjChan_eq_krausMap B, tensorMap_krausMap, krausMap_unique]

lemma tensor_conj_id {R : Type} [Fintype a] [DecidableEq a] [Fintype R] [DecidableEq R]
    (W : Matrix b a ℂ) :
    tensorMap (conjChan W) (idS R) = conjChan (W ⊗ₖ (1 : Matrix R R ℂ)) := by
  rw [conjChan_eq_krausMap, tensorMap_krausMap_id, krausMap_unique]

lemma tensorMap_id_id [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c] :
    tensorMap (idS a) (idS c) = idS (a × c) := by
  rw [idS_eq_krausMap, idS_eq_krausMap, tensorMap_krausMap, krausMap_unique, idS_eq_krausMap,
    krausMap_unique]
  simp

/-! channels -/

lemma isChannel_conj [Fintype a] [Fintype b] [DecidableEq a] (V : Matrix b a ℂ)
    (hV : Vᴴ * V = 1) : IsChannel (conjChan V) := by
  rw [conjChan_eq_krausMap]
  exact isChannel_of _ (by simp [KComplete, hV])

lemma isChannel_comp' [Fintype a] [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq b]
    {Φ : Superop b c} {Ψ : Superop a b} (hΦ : IsChannel Φ) (hΨ : IsChannel Ψ) :
    IsChannel (Φ ∘ₗ Ψ) := by
  obtain ⟨k, K, hK, rfl⟩ := hΦ
  obtain ⟨k', K', hK', rfl⟩ := hΨ
  rw [krausMap_comp]
  exact isChannel_of _ (kc_comp K K' hK hK')

lemma isChannel_tensor [Fintype a] [Fintype b] [Fintype c] [Fintype d]
    [DecidableEq a] [DecidableEq c] {Φ : Superop a b} {Ψ : Superop c d}
    (hΦ : IsChannel Φ) (hΨ : IsChannel Ψ) : IsChannel (tensorMap Φ Ψ) := by
  obtain ⟨k, K, hK, rfl⟩ := hΦ
  obtain ⟨k', K', hK', rfl⟩ := hΨ
  rw [tensorMap_krausMap]
  exact isChannel_of _ (kc_kron K K' hK hK')

lemma isChannel_idS [Fintype a] [DecidableEq a] : IsChannel (idS a) := by
  rw [idS_eq_krausMap]; exact isChannel_of _ kc_unit_one

lemma isChannel_ptraceLeft [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c] :
    IsChannel (ptraceLeft : Superop (c × a) a) := by
  have h : (ptraceLeft : Superop (c × a) a) = krausMap (fun k : c =>
      (Matrix.of fun (i : a) (p : c × a) => if p = (k, i) then (1 : ℂ) else 0)) := by
    apply LinearMap.ext; intro X; ext i j
    simp only [ptraceLeft, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, krausMap_apply,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_eq_single (k, j)]
    · rw [Finset.sum_eq_single (k, i)]
      · simp
      · intro p _ hp; simp [hp]
      · simp
    · intro p _ hp; simp [hp]
    · simp
  rw [h]
  apply isChannel_of
  unfold KComplete
  ext p p'
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rcases p with ⟨k1, i1⟩
  rcases p' with ⟨k2, i2⟩
  rw [Finset.sum_eq_single k1]
  · rw [Finset.sum_eq_single i1]
    · by_cases h : (k1, i1) = (k2, i2)
      · simp [h]
      · simp only [if_true, star_one, one_mul]
        rw [if_neg h, if_neg (fun h' => h h'.symm)]
    · intro b _ hb; simp [Prod.ext_iff, Ne.symm hb]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero; intro i _
    simp [Prod.ext_iff, Ne.symm hb]
  · simp

end gen

/-! diagonal unitaries -/

lemma diag_unitary {α : Type} [Fintype α] [DecidableEq α] (g : α → ℂ)
    (hg : ∀ i, star (g i) * g i = 1) : (diagonal g)ᴴ * diagonal g = 1 := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1; funext i; exact hg i

lemma star_negOnePow (k : ℕ) : star ((-1 : ℂ) ^ k) * (-1 : ℂ) ^ k = 1 := by
  rw [star_pow, star_neg, star_one, ← mul_pow]; simp

lemma star_sgn_mul {k : ℕ} (a z : Bits k) : star (sgn a z) * sgn a z = 1 :=
  star_negOnePow _

variable {n m L : ℕ}

/-- The diagonal of the layer of Boolean oracles. -/
noncomputable def Lf (f : Bits n → Bits m) : Matrix (Full n m L) (Full n m L) ℂ :=
  diagonal fun F => ∏ l, sgn (f (F.1.1 l)) (F.2.1 l)

lemma layer_bool (f : Bits n → Bits m) :
    layer (L := L) (boolOracle f) = conjChan (Lf (L := L) f) := by
  unfold boolOracle
  rw [conjChan_eq_krausMap, layer_kraus, krausMap_unique]
  congr 1
  exact layer_diag (fun _ : Unit => fun xy : Bits n × Bits m => sgn (f xy.1) xy.2) default

lemma Lf_unitary (f : Bits n → Bits m) : (Lf (L := L) f)ᴴ * Lf f = 1 := by
  apply diag_unitary
  intro F
  rw [star_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun l _ => star_sgn_mul _ _

lemma Lf_sq (f : Bits n → Bits m) : (Lf (L := L) f) * Lf f = 1 := by
  unfold Lf
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext F
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun l _ => sgn_sq _ _

lemma zPat_eq (τ : Fin L → Bits m) : zPat (n := n) τ =
    diagonal fun F : Full n m L => (-1 : ℂ) ^ (∑ l, dotB (τ l) (F.2.1 l)) := rfl

lemma zPat_unitary (τ : Fin L → Bits m) : (zPat (n := n) τ)ᴴ * zPat τ = 1 :=
  diag_unitary _ fun F => star_negOnePow _

lemma boolU_unitary (f : Bits n → Bits m) : (boolOracleU f)ᴴ * boolOracleU f = 1 :=
  diag_unitary _ fun xy => star_sgn_mul _ _

lemma isChannel_bool (f : Bits n → Bits m) : IsChannel (boolOracle f) :=
  isChannel_conj _ (boolU_unitary f)

end W42

namespace W42

section rect
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

lemma ip_adj2 (A : Matrix b a ℂ) (v : a → ℂ) (w : b → ℂ) : ip (A *ᵥ v) w = ip v (Aᴴ *ᵥ w) := by
  unfold ip
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring

lemma nsq_isom (A : Matrix b a ℂ) (hA : Aᴴ * A = 1) (v : a → ℂ) : nsq (A *ᵥ v) = nsq v := by
  have h : ip (A *ᵥ v) (A *ᵥ v) = ip v v := by
    rw [ip_adj2, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  rw [ip_self, ip_self] at h
  exact_mod_cast h

lemma isom_mul {c : Type} [Fintype c] (A : Matrix c b ℂ) (B : Matrix b a ℂ) (hA : Aᴴ * A = 1)
    (hB : Bᴴ * B = 1) : (A * B)ᴴ * (A * B) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul, hB]

lemma isom_kron_one {R : Type} [Fintype R] [DecidableEq R] (W : Matrix b a ℂ) (hW : Wᴴ * W = 1) :
    (W ⊗ₖ (1 : Matrix R R ℂ))ᴴ * (W ⊗ₖ (1 : Matrix R R ℂ)) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hW,
    Matrix.one_mul, Matrix.one_kronecker_one]

lemma conj_proj (A : Matrix b a ℂ) (v : a → ℂ) : A * proj v * Aᴴ = proj (A *ᵥ v) := by
  ext i j
  simp only [proj, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring

lemma proj_herm (v : a → ℂ) : (proj v).IsHermitian := by
  ext i j
  simp [proj, Matrix.conjTranspose_apply, mul_comm]

lemma rho_decomp (ρ : Matrix a a ℂ) (hH : ρ.IsHermitian) :
    ρ = ∑ i, ((hH.eigenvalues i : ℝ) : ℂ) •
      proj (fun x => (hH.eigenvectorUnitary : Matrix a a ℂ) x i) := by
  conv_lhs => rw [spec ρ hH]
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.sum_apply, Matrix.smul_apply, proj,
    smul_eq_mul, star_eq_conjTranspose, Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl; intro i _
  ring

lemma col_unit (ρ : Matrix a a ℂ) (hH : ρ.IsHermitian) (i : a) :
    ∑ x, ‖(hH.eigenvectorUnitary : Matrix a a ℂ) x i‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (unit_star_mul ρ hH) i) i
  simp only [Matrix.mul_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq] at h
  have h2 : ((∑ x, ‖(hH.eigenvectorUnitary : Matrix a a ℂ) x i‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]; push_cast
    apply Finset.sum_congr rfl; intro x _
    rw [Complex.star_def, Complex.conj_mul']
  exact_mod_cast h2

/-- The mixed-state bound: two isometries that are uniformly close on unit vectors. -/
lemma tn_conj_diff_le (A B : Matrix b a ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (c : ℝ)
    (hc : ∀ u : a → ℂ, ∑ i, ‖u i‖ ^ 2 = 1 → vnorm (A *ᵥ u - B *ᵥ u) ≤ c)
    (ρ : Matrix a a ℂ) (hρ : IsDensity ρ) :
    traceNorm (A * ρ * Aᴴ - B * ρ * Bᴴ) ≤ 2 * c := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  have hdec := rho_decomp ρ hH
  have hu0 := col_unit ρ hH
  have htr := hH.trace_eq_sum_eigenvalues
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hρ.1.eigenvalues_nonneg i
  set U := (hH.eigenvectorUnitary : Matrix a a ℂ) with hU
  set lam := hH.eigenvalues with hlam
  have hY : A * ρ * Aᴴ - B * ρ * Bᴴ = ∑ i, ((lam i : ℝ) : ℂ) •
      (proj (A *ᵥ fun x => U x i) - proj (B *ᵥ fun x => U x i)) := by
    rw [hdec]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, conj_proj,
      smul_sub, Finset.sum_sub_distrib]
  rw [hY]
  have hD : ∀ i, (proj (A *ᵥ fun x => U x i) - proj (B *ᵥ fun x => U x i)).IsHermitian :=
    fun i => (proj_herm _).sub (proj_herm _)
  refine le_trans (tn_sum_smul lam hnn _ hD) ?_
  have hsum : ∑ i, lam i = 1 := by
    have h1 := htr
    rw [hρ.2] at h1
    have h2 : ((∑ i, lam i : ℝ) : ℂ) = 1 := by rw [h1]; push_cast; rfl
    exact_mod_cast h2
  have hterm : ∀ i, traceNorm (proj (A *ᵥ fun x => U x i) - proj (B *ᵥ fun x => U x i)) ≤ 2 * c := by
    intro i
    have hu : ∑ x, ‖U x i‖ ^ 2 = 1 := hu0 i
    have hAu : IsUnitVec (A *ᵥ fun x => U x i) := by
      have := nsq_isom A hA (fun x => U x i)
      unfold IsUnitVec; unfold nsq at this; rw [this, hu]
    have hBu : IsUnitVec (B *ᵥ fun x => U x i) := by
      have := nsq_isom B hB (fun x => U x i)
      unfold IsUnitVec; unfold nsq at this; rw [this, hu]
    obtain ⟨h1, h2⟩ := lemma_2 _ _ hAu hBu
    rw [h1]
    have := hc (fun x => U x i) hu
    linarith
  calc ∑ i, lam i * traceNorm (proj (A *ᵥ fun x => U x i) - proj (B *ᵥ fun x => U x i))
      ≤ ∑ i, lam i * (2 * c) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hterm i) (hnn i)
    _ = 2 * c := by rw [← Finset.sum_mul, hsum, one_mul]

end rect

lemma kron_one_mulVec {α β R : Type} [Fintype β] [Fintype R] [DecidableEq R] (W : Matrix α β ℂ)
    (u : β × R → ℂ) (F : α) (κ : R) :
    ((W ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ u) (F, κ) = ∑ xy, W F xy * u (xy, κ) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  apply Finset.sum_congr rfl; intro xy _
  rw [Finset.sum_eq_single κ]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- Disjoint supports: the generic Euclidean bound. -/
lemma bound_disjoint {α β K : Type} [Fintype α] [Fintype β] [Fintype K] [DecidableEq β]
    (D : Matrix α β ℂ) (dat : α → β) (M : ℝ) (hM : 0 ≤ M)
    (hsupp : ∀ F xy, xy ≠ dat F → D F xy = 0)
    (hcol : ∀ xy, ∑ F, ‖D F xy‖ ^ 2 ≤ M ^ 2)
    (u : β × K → ℂ) (hu : ∑ i, ‖u i‖ ^ 2 = 1) :
    ∑ p : α × K, ‖∑ xy, D p.1 xy * u (xy, p.2)‖ ^ 2 ≤ M ^ 2 := by
  have h1 : ∀ p : α × K, ‖∑ xy, D p.1 xy * u (xy, p.2)‖ ^ 2 =
      ∑ xy, ‖D p.1 xy‖ ^ 2 * ‖u (xy, p.2)‖ ^ 2 := by
    intro p
    rw [Finset.sum_eq_single (dat p.1), Finset.sum_eq_single (dat p.1)]
    · rw [norm_mul, mul_pow]
    · intro b _ hb; rw [hsupp p.1 b hb]; simp
    · simp
    · intro b _ hb; rw [hsupp p.1 b hb, zero_mul]
    · simp
  simp_rw [h1]
  rw [Fintype.sum_prod_type]
  calc ∑ F, ∑ κ, ∑ xy, ‖D F xy‖ ^ 2 * ‖u (xy, κ)‖ ^ 2
      = ∑ F, ∑ xy, ∑ κ, ‖D F xy‖ ^ 2 * ‖u (xy, κ)‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro F _; exact Finset.sum_comm
    _ = ∑ xy, ∑ F, ∑ κ, ‖D F xy‖ ^ 2 * ‖u (xy, κ)‖ ^ 2 := Finset.sum_comm
    _ = ∑ xy, (∑ F, ‖D F xy‖ ^ 2) * (∑ κ, ‖u (xy, κ)‖ ^ 2) := by
        apply Finset.sum_congr rfl; intro xy _; rw [Finset.sum_mul_sum]
    _ ≤ ∑ xy, M ^ 2 * (∑ κ, ‖u (xy, κ)‖ ^ 2) := by
        apply Finset.sum_le_sum; intro xy _
        exact mul_le_mul_of_nonneg_right (hcol xy) (Finset.sum_nonneg fun _ _ => by positivity)
    _ = M ^ 2 := by
        rw [← Finset.mul_sum, ← Fintype.sum_prod_type', hu, mul_one]

end W42

namespace W42

variable {n m L : ℕ}

/-! ### The aggregator is unitary -/

lemma star_sgn {k : ℕ} (a z : Bits k) : star (sgn a z) = sgn a z := by
  unfold sgn; rw [star_pow, star_neg, star_one]

lemma star_sqrt2_pow (k : ℕ) : star (((Real.sqrt 2 : ℝ) : ℂ) ^ k) = ((Real.sqrt 2 : ℝ) : ℂ) ^ k := by
  rw [star_pow, Complex.star_def, Complex.conj_ofReal]

lemma hadQR_herm : (hadQR : Matrix (Full n m L) (Full n m L) ℂ)ᴴ = hadQR := by
  ext F F'
  rw [Matrix.conjTranspose_apply]
  unfold hadQR
  simp only [Matrix.of_apply]
  by_cases h : F.1 = F'.1 ∧ F.2.2 = F'.2.2
  · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h, star_prod]
    apply Finset.prod_congr rfl; intro l _
    unfold hadamardN
    rw [star_div₀, star_sgn, star_sqrt2_pow, sgn_comm]
  · rw [if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), if_neg h, star_zero]

lemma aggDiag_herm (w : ℝ) : (aggDiag (n := n) (m := m) (L := L) w)ᴴ = aggDiag w := by
  unfold aggDiag
  rw [Matrix.diagonal_conjTranspose]
  congr 1; funext F
  simp only [Pi.star_apply, star_pow, star_neg, star_one]

lemma aggDiag_sq (w : ℝ) : (aggDiag (n := n) (m := m) (L := L) w) * aggDiag w = 1 := by
  unfold aggDiag
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext F
  rw [← pow_add, ← two_mul, pow_mul]; simp

lemma aggU_herm (w : ℝ) : (aggU (n := n) (m := m) (L := L) w)ᴴ = aggU w := by
  unfold aggU
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hadQR_herm, aggDiag_herm, Matrix.mul_assoc]

lemma aggU_unitary (w : ℝ) : (aggU (n := n) (m := m) (L := L) w)ᴴ * aggU w = 1 := by
  rw [aggU_herm]
  unfold aggU
  calc hadQR * aggDiag w * hadQR * (hadQR * aggDiag w * hadQR)
      = hadQR * aggDiag w * (hadQR * hadQR) * aggDiag w * hadQR := by
        simp only [Matrix.mul_assoc]
    _ = hadQR * (aggDiag w * aggDiag w) * hadQR := by
        rw [hadQR_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [aggDiag_sq, Matrix.mul_one, hadQR_sq]

/-! ### The encoding is an isometry -/

lemma isom_of_form {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (E : Matrix (α × β) β ℂ) (P : β → α → ℂ)
    (hE : ∀ q x'' x, E (q, x'') x = if x'' = x then P x q else 0)
    (hP : ∀ x, ∑ q, ‖P x q‖ ^ 2 = 1) : Eᴴ * E = 1 := by
  ext x x'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, hE]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single x]
  · by_cases hx : x = x'
    · subst hx
      simp only [if_true, Matrix.one_apply_eq]
      have h2 : ((∑ q, ‖P x q‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [hP x]; simp
      rw [← h2]; push_cast
      apply Finset.sum_congr rfl; intro q _
      rw [Complex.star_def, Complex.conj_mul']
    · rw [Matrix.one_apply_ne hx]
      apply Finset.sum_eq_zero; intro q _
      simp [hx]
  · intro b _ hb
    apply Finset.sum_eq_zero; intro q _
    simp [hb]
  · simp

lemma sum_pow_prod {α : Type} [Fintype α] (g : α → ℝ) :
    ∑ q : Fin L → α, ∏ l, g (q l) = (∑ a, g a) ^ L := by
  rw [← Fintype.prod_sum (fun (_ : Fin L) (a : α) => g a), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

lemma encIV_isom (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) : (encIV Θs L)ᴴ * encIV Θs L = 1 := by
  apply isom_of_form (encIV Θs L) (fun x q => ∏ l, queryState Θs x (q l))
  · intro q x'' x; rfl
  · intro x
    simp only [norm_prod, ← Finset.prod_pow]
    rw [sum_pow_prod (fun z => ‖queryState Θs x z‖ ^ 2)]
    have : ∑ z, ‖queryState Θs x z‖ ^ 2 = 1 := by
      unfold queryState
      rw [← hΘ]
      exact Fintype.sum_equiv (xorEquiv x) _ _ (fun z => rfl)
    rw [this, one_pow]

lemma encRV_isom : (encRV m L)ᴴ * encRV m L = 1 := by
  apply isom_of_form (encRV m L) (fun _ q => ∏ l, plusState m (q l))
  · intro q x'' x; rfl
  · intro x
    simp only [norm_prod, ← Finset.prod_pow, norm_plus_sq]
    rw [sum_pow_prod (fun _ => (1 / 2 : ℝ) ^ m), sum_plus, one_pow]

lemma encV_kron (Θs : Bits n → ℂ) : encV (m := m) Θs L = encIV Θs L ⊗ₖ encRV m L := by
  ext F xy; rfl

lemma encV_isom (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) : (encV (m := m) Θs L)ᴴ * encV (m := m) Θs L = 1 := by
  rw [encV_kron, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, encIV_isom Θs hΘ,
    encRV_isom, Matrix.one_kronecker_one]

/-! ### Entries of the actual and reference isometries -/

lemma W0_apply (Θs : Bits n → ℂ) (f : Bits n → Bits m) (τ : Fin L → Bits m) (F : Full n m L)
    (x : Bits n) (y : Bits m) :
    (zPat (n := n) τ * Lf f * encV (m := m) Θs L : Matrix (Full n m L) (Bits n × Bits m) ℂ) F (x, y) =
      aggInput Θs f x y τ F := by
  rw [zPat_eq]; unfold Lf
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul]
  simp only [encV, encIV, encRV, aggInput, Matrix.of_apply, postQuery]
  by_cases h1 : F.1.2 = x <;> by_cases h2 : F.2.2 = y
  · simp only [h1, h2, if_true, and_self]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

lemma Wa_apply (Θs : Bits n → ℂ) (w : ℝ) (f : Bits n → Bits m) (τ : Fin L → Bits m)
    (F : Full n m L) (x : Bits n) (y : Bits m) :
    (aggU w * zPat (n := n) τ * Lf f * encV (m := m) Θs L : Matrix (Full n m L) (Bits n × Bits m) ℂ)
      F (x, y) = (aggU w *ᵥ aggInput Θs f x y τ) F := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (zPat τ), Matrix.mul_apply]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl; intro F' _
  rw [W0_apply]

lemma Wr_apply (Θs : Bits n → ℂ) (f : Bits n → Bits m) (τ : Fin L → Bits m)
    (F : Full n m L) (x : Bits n) (y : Bits m) :
    (zPat (n := n) τ * Lf f * encV (m := m) Θs L * boolOracleU f :
      Matrix (Full n m L) (Bits n × Bits m) ℂ) F (x, y) = sgn (f x) y * aggInput Θs f x y τ F := by
  unfold boolOracleU
  rw [Matrix.mul_diagonal, W0_apply]
  ring

lemma aggU_zero (w : ℝ) (F F' : Full n m L) (h : ¬ (F.1 = F'.1 ∧ F.2.2 = F'.2.2)) :
    aggU w F F' = 0 := by
  unfold aggU
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero; intro G _
  unfold aggDiag
  rw [Matrix.mul_diagonal]
  unfold hadQR
  simp only [Matrix.of_apply]
  by_cases h1 : F.1 = G.1 ∧ F.2.2 = G.2.2
  · have h2 : ¬ (G.1 = F'.1 ∧ G.2.2 = F'.2.2) := fun h2 => h ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    rw [if_neg h2, mul_zero]
  · rw [if_neg h1]; simp

lemma D_zero (Θs : Bits n → ℂ) (w : ℝ) (f : Bits n → Bits m) (τ : Fin L → Bits m)
    (F : Full n m L) (x : Bits n) (y : Bits m) (h : ¬ (F.1.2 = x ∧ F.2.2 = y)) :
    (aggU w *ᵥ aggInput Θs f x y τ) F - sgn (f x) y * aggInput Θs f x y τ F = 0 := by
  have h0 : aggInput Θs f x y τ F = 0 := by unfold aggInput; rw [if_neg h]
  rw [h0, mul_zero, sub_zero]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero; intro F' _
  by_cases hF : F.1 = F'.1 ∧ F.2.2 = F'.2.2
  · have : aggInput Θs f x y τ F' = 0 := by
      unfold aggInput
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply h
      refine ⟨?_, ?_⟩
      · rw [hF.1]; exact h1
      · rw [hF.2]; exact h2
    rw [this, mul_zero]
  · rw [aggU_zero w F F' hF, zero_mul]

/-! ### The response factor drops out -/

lemma ptrace_conj_form {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (V : Matrix (α × β) β ℂ) (g : α → ℂ)
    (hV : ∀ q i y, V (q, i) y = if i = y then g q else 0)
    (hg : ∑ q, ‖g q‖ ^ 2 = 1) :
    (ptraceLeft : Superop (α × β) β) ∘ₗ conjChan V = idS β := by
  apply LinearMap.ext; intro X; ext i j
  simp only [LinearMap.comp_apply, ptraceLeft, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    conjChan_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hV, LinearMap.id_apply]
  have h1 : ∀ q : α, (∑ y', (∑ y, (if i = y then g q else 0) * X y y') *
      star (if j = y' then g q else 0)) = g q * X i j * star (g q) := by
    intro q
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  simp_rw [h1]
  have h2 : ((∑ q, ‖g q‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [hg]; simp
  calc ∑ q, g q * X i j * star (g q) = X i j * ((∑ q, ‖g q‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro q _
        rw [← Complex.conj_mul', ← Complex.star_def]; ring
    _ = X i j := by rw [h2, mul_one]

end W42

namespace W42

variable {n m L : ℕ}

/-- The merged response phase `Z^σ Z^τ` on the query-block response registers. -/
noncomputable def Dq (σ τ : Fin L → Bits m) : Matrix (QR m L × Bits m) (QR m L × Bits m) ℂ :=
  diagonal fun p => (-1 : ℂ) ^ (∑ l, dotB (σ l) (p.1 l)) * (-1 : ℂ) ^ (∑ l, dotB (τ l) (p.1 l))

lemma Zst_encV (Θs : Bits n → ℂ) (σ τ : Fin L → Bits m) :
    (zPat (n := n) σ * zPat τ * encV (m := m) Θs L : Matrix (Full n m L) (Bits n × Bits m) ℂ) =
      encIV Θs L ⊗ₖ (Dq σ τ * encRV m L) := by
  ext F xy
  rw [zPat_eq, zPat_eq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, kroneckerMap_apply, Dq,
    Matrix.diagonal_mul]
  simp only [encV, Matrix.of_apply]
  ring

lemma Lf_conj (f : Bits n → Bits m) (τ : Fin L → Bits m)
    (X : Matrix (Full n m L) (Bits n × Bits m) ℂ) :
    Lf (L := L) f * (zPat (n := n) τ * Lf (L := L) f * X) = zPat (n := n) τ * X := by
  have hc : Lf (L := L) f * zPat (n := n) τ = zPat (n := n) τ * Lf (L := L) f := by
    unfold Lf; rw [zPat_eq]; exact (diag_comm _ _).eq
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc (zPat (n := n) τ), Lf_sq,
    Matrix.mul_one]

noncomputable def WaM (Θs : Bits n → ℂ) (w : ℝ) (f : Bits n → Bits m) (τ : Fin L → Bits m) :
    Matrix (Full n m L) (Bits n × Bits m) ℂ :=
  aggU w * zPat (n := n) τ * Lf (L := L) f * encV (m := m) Θs L

noncomputable def WrM (Θs : Bits n → ℂ) (f : Bits n → Bits m) (τ : Fin L → Bits m) :
    Matrix (Full n m L) (Bits n × Bits m) ℂ :=
  zPat (n := n) τ * Lf (L := L) f * encV (m := m) Θs L * boolOracleU f

lemma WaM_apply (Θs : Bits n → ℂ) (w : ℝ) (f : Bits n → Bits m) (τ : Fin L → Bits m)
    (F : Full n m L) (x : Bits n) (y : Bits m) :
    WaM Θs w f τ F (x, y) = (aggU w *ᵥ aggInput Θs f x y τ) F := Wa_apply Θs w f τ F x y

lemma WrM_apply (Θs : Bits n → ℂ) (f : Bits n → Bits m) (τ : Fin L → Bits m)
    (F : Full n m L) (x : Bits n) (y : Bits m) :
    WrM Θs f τ F (x, y) = sgn (f x) y * aggInput Θs f x y τ F := Wr_apply Θs f τ F x y

lemma WaM_isom (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (w : ℝ) (f : Bits n → Bits m)
    (τ : Fin L → Bits m) : (WaM Θs w f τ)ᴴ * WaM Θs w f τ = 1 :=
  isom_mul _ _ (isom_mul _ _ (isom_mul _ _ (aggU_unitary w) (zPat_unitary τ)) (Lf_unitary f))
    (encV_isom Θs hΘ)

lemma WrM_isom (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (f : Bits n → Bits m)
    (τ : Fin L → Bits m) : (WrM (L := L) Θs f τ)ᴴ * WrM Θs f τ = 1 :=
  isom_mul _ _ (isom_mul _ _ (isom_mul _ _ (zPat_unitary τ) (Lf_unitary f)) (encV_isom Θs hΘ))
    (boolU_unitary f)

lemma genDistilled_eq (Θs : Bits n → ℂ) (w : ℝ) (Etot : Superop (QI n L) (QI n L))
    (Rec : Superop (QI n L × Bits n) (Bits n)) (τ σ : Fin L → Bits m) (f : Bits n → Bits m) :
    genDistilled Θs L w Etot Rec τ σ f =
      (recOD Rec ∘ₗ onQI Etot ∘ₗ conjChan (zPat (n := n) σ) ∘ₗ conjChan (Lf (L := L) f)) ∘ₗ
        conjChan (WaM Θs w f τ) := by
  unfold genDistilled encOD WaM
  rw [layer_bool]
  simp only [LinearMap.comp_assoc, conjChan_comp_conjChan, Matrix.mul_assoc]

lemma stepB (Θs : Bits n → ℂ) (Etot : Superop (QI n L) (QI n L))
    (Rec : Superop (QI n L × Bits n) (Bits n)) (τ σ : Fin L → Bits m) (f : Bits n → Bits m) :
    (recOD Rec ∘ₗ onQI Etot ∘ₗ conjChan (zPat (n := n) σ) ∘ₗ conjChan (Lf (L := L) f)) ∘ₗ
        conjChan (WrM Θs f τ) =
      tensorMap (Rec ∘ₗ tensorMap Etot (idS (Bits n)) ∘ₗ encI Θs L) (idS (Bits m)) ∘ₗ
        boolOracle f := by
  simp only [LinearMap.comp_assoc]
  rw [conjChan_comp_conjChan, conjChan_comp_conjChan]
  have hm : zPat (n := n) σ * (Lf (L := L) f * WrM Θs f τ) =
      (zPat (n := n) σ * zPat (n := n) τ * encV (m := m) Θs L) * boolOracleU f := by
    unfold WrM
    rw [Matrix.mul_assoc (zPat (n := n) τ * Lf (L := L) f) (encV (m := m) Θs L), Lf_conj]
    simp only [Matrix.mul_assoc]
  rw [hm, ← conjChan_comp_conjChan, Zst_encV, conjChan_kron]
  unfold recOD onQI boolOracle
  rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
  congr 1
  rw [tensorMap_comp, tensorMap_comp]
  congr 1
  all_goals try (rw [LinearMap.comp_assoc]; rfl)
  rw [LinearMap.comp_id]
  apply ptrace_conj_form _ (fun q => (-1 : ℂ) ^ (∑ l, dotB (σ l) (q l)) *
    (-1 : ℂ) ^ (∑ l, dotB (τ l) (q l)) * ∏ l, plusState m (q l))
  · intro q i y
    rw [Dq, Matrix.diagonal_mul]
    simp only [encRV, Matrix.of_apply]
    split_ifs <;> ring
  · simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_pow, norm_prod,
      ← Finset.prod_pow, norm_plus_sq]
    rw [sum_pow_prod (fun _ => (1 / 2 : ℝ) ^ m), sum_plus, one_pow]

theorem main13 {n m : ℕ} (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (L : ℕ) (w : ℝ)
    (Etot : Superop (QI n L) (QI n L)) (hE : IsChannel Etot)
    (Rec : Superop (QI n L × Bits n) (Bits n)) (hRec : IsChannel Rec)
    (τ σ : Fin L → Bits m) (f : Bits n → Bits m) :
    dnorm (genDistilled Θs L w Etot Rec τ σ f - boolOracle f) ≤
      2 * (⨆ x : Bits n, ⨆ y : Bits m, epsAgg Θs L w f x y τ) +
        dnorm (Rec ∘ₗ tensorMap Etot (idS (Bits n)) ∘ₗ encI Θs L - idS (Bits n)) := by
  obtain ⟨-, -, -, -, l5, l6, l7⟩ := lemma_1
  set M := ⨆ x : Bits n, ⨆ y : Bits m, epsAgg Θs L w f x y τ with hMdef
  have hle : ∀ x y, epsAgg Θs L w f x y τ ≤ M := by
    intro x y
    have h1 : epsAgg Θs L w f x y τ ≤ ⨆ y', epsAgg Θs L w f x y' τ :=
      le_ciSup (f := fun y' => epsAgg Θs L w f x y' τ) (Set.finite_range _).bddAbove y
    have h2 : (⨆ y', epsAgg Θs L w f x y' τ) ≤ M :=
      le_ciSup (f := fun x' => ⨆ y', epsAgg Θs L w f x' y' τ)
        (Set.finite_range (fun x' => ⨆ y', epsAgg Θs L w f x' y' τ)).bddAbove x
    exact h1.trans h2
  have hM0 : 0 ≤ M := le_trans (Real.sqrt_nonneg _) (hle (fun _ => false) (fun _ => false))
  set R' := Rec ∘ₗ tensorMap Etot (idS (Bits n)) ∘ₗ encI Θs L with hR'def
  set Wa : Matrix (Full n m L) (Bits n × Bits m) ℂ := WaM Θs w f τ with hWa
  set Wr : Matrix (Full n m L) (Bits n × Bits m) ℂ := WrM Θs f τ with hWr
  set Λ := recOD Rec ∘ₗ onQI Etot ∘ₗ conjChan (zPat (n := n) σ) ∘ₗ conjChan (Lf (L := L) f)
    with hΛdef
  have hG : genDistilled Θs L w Etot Rec τ σ f = Λ ∘ₗ conjChan Wa := genDistilled_eq Θs w Etot Rec τ σ f
  have hB : Λ ∘ₗ conjChan Wr = tensorMap R' (idS (Bits m)) ∘ₗ boolOracle f :=
    stepB Θs Etot Rec τ σ f
  have hWa_isom : Waᴴ * Wa = 1 := WaM_isom Θs hΘ w f τ
  have hWr_isom : Wrᴴ * Wr = 1 := WrM_isom Θs hΘ f τ
  have hWaC : IsChannel (conjChan Wa) := isChannel_conj _ hWa_isom
  have hWrC : IsChannel (conjChan Wr) := isChannel_conj _ hWr_isom
  have hΛ : IsChannel Λ := by
    refine isChannel_comp' (isChannel_tensor hRec isChannel_ptraceLeft) ?_
    refine isChannel_comp' (isChannel_tensor (isChannel_tensor hE isChannel_idS) isChannel_idS) ?_
    exact isChannel_comp' (isChannel_conj _ (zPat_unitary σ)) (isChannel_conj _ (Lf_unitary f))
  have hR' : IsChannel R' :=
    isChannel_comp' hRec (isChannel_comp' (isChannel_tensor hE isChannel_idS)
      (isChannel_conj _ (encIV_isom Θs hΘ)))
  have hVb : dnorm (conjChan Wa - conjChan Wr) ≤ 2 * M := by
    apply dnorm_le _ _ (by linarith)
    intro k ρ hρ
    rw [tensor_sub2, tensor_conj_id, tensor_conj_id, conjChan_apply, conjChan_apply]
    apply tn_conj_diff_le _ _ (isom_kron_one Wa hWa_isom) (isom_kron_one Wr hWr_isom) M _ ρ hρ
    intro u hu
    have hsq : ∑ p, ‖((Wa ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u -
        (Wr ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u) p‖ ^ 2 ≤ M ^ 2 := by
      have e : ∀ p : Full n m L × Fin k, ((Wa ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u -
          (Wr ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u) p =
            ∑ xy, (Wa - Wr) p.1 xy * u (xy, p.2) := by
        rintro ⟨F, κ⟩
        rw [Pi.sub_apply, kron_one_mulVec, kron_one_mulVec, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro xy _; rw [Matrix.sub_apply]; ring
      simp_rw [e]
      apply bound_disjoint (Wa - Wr) (fun F => (F.1.2, F.2.2)) M hM0
      · intro F xy hxy
        rw [Matrix.sub_apply]
        obtain ⟨x, y⟩ := xy
        rw [hWa, hWr, WaM_apply, WrM_apply]
        apply D_zero
        rintro ⟨h1, h2⟩; apply hxy; rw [h1, h2]
      · rintro ⟨x, y⟩
        have hcol : ∑ F, ‖(Wa - Wr) F (x, y)‖ ^ 2 = epsAgg Θs L w f x y τ ^ 2 := by
          unfold epsAgg; rw [vnorm_sq]; unfold nsq
          apply Finset.sum_congr rfl; intro F _
          rw [Matrix.sub_apply, hWa, hWr, WaM_apply, WrM_apply]
        rw [hcol]
        have h0 : 0 ≤ epsAgg Θs L w f x y τ := Real.sqrt_nonneg _
        exact pow_le_pow_left₀ h0 (hle x y) 2
      · exact hu
    unfold vnorm
    calc Real.sqrt (∑ p, ‖((Wa ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u -
          (Wr ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u) p‖ ^ 2) ≤ Real.sqrt (M ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = M := Real.sqrt_sq hM0
  have h1 : dnorm (Λ ∘ₗ conjChan Wa - Λ ∘ₗ conjChan Wr) ≤ 2 * M := by
    have := l6 Λ (conjChan Wa) (conjChan Wr) (idS (Bits n × Bits m)) hΛ hWaC hWrC isChannel_idS
    simp only [LinearMap.comp_id] at this
    exact this.trans hVb
  have h2 : dnorm (Λ ∘ₗ conjChan Wr - boolOracle f) ≤ dnorm (R' - idS (Bits n)) := by
    rw [hB]
    have := l6 (idS (Bits n × Bits m)) (tensorMap R' (idS (Bits m)))
      (tensorMap (idS (Bits n)) (idS (Bits m))) (boolOracle f) isChannel_idS
      (isChannel_tensor hR' isChannel_idS) (isChannel_tensor isChannel_idS isChannel_idS)
      (isChannel_bool f)
    rw [l7 R' (idS (Bits n)) (Bits m) hR' isChannel_idS, tensorMap_id_id] at this
    simpa only [LinearMap.id_comp] using this
  calc dnorm (genDistilled Θs L w Etot Rec τ σ f - boolOracle f)
      = dnorm (Λ ∘ₗ conjChan Wa - boolOracle f) := by rw [hG]
    _ ≤ dnorm (Λ ∘ₗ conjChan Wa - Λ ∘ₗ conjChan Wr) + dnorm (Λ ∘ₗ conjChan Wr - boolOracle f) :=
        l5 _ _ _ (isChannel_comp' hΛ hWaC) (isChannel_comp' hΛ hWrC) (isChannel_bool f)
    _ ≤ 2 * M + dnorm (R' - idS (Bits n)) := add_le_add h1 h2

end W42

namespace W42

variable {n m : ℕ}

/-! ### Theorem 1a: glue -/

lemma zStr_zero (k : ℕ) : zStr (zeroB k) = 1 := by
  unfold zStr sgn dotB zeroB
  rw [← Matrix.diagonal_one]
  congr 1; funext z
  simp

lemma unit_of_EOC (Θs : Bits n → ℂ) (r : ℕ) (h : EOC Θs r) : IsUnitVec Θs := by
  have h0 : weight (zeroB n) ≤ r := by
    unfold weight zeroB; simp
  have := h (zeroB n) (zeroB n) h0 h0
  rw [if_pos rfl, zStr_zero, Matrix.one_mul, Matrix.one_mulVec, ip_self] at this
  unfold IsUnitVec
  have h2 : nsq Θs = 1 := by exact_mod_cast this
  exact h2

lemma weight_le (k : ℕ) (b : Bits k) : weight b ≤ k := by
  unfold weight
  calc (Finset.univ.filter fun i => b i = true).card ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = k := by simp

lemma zSpan_le_full {k w : ℕ} : zSpan k w ≤ zSpan k k := by
  unfold zSpan
  apply Submodule.span_mono
  rintro M ⟨b, hb, rfl⟩
  exact ⟨b, weight_le k b, rfl⟩

lemma zSpan_mono {k w w' : ℕ} (h : w ≤ w') : zSpan k w ≤ zSpan k w' := by
  unfold zSpan
  apply Submodule.span_mono
  rintro M ⟨b, hb, rfl⟩
  exact ⟨b, hb.trans h, rfl⟩

lemma weight_xor_le {k : ℕ} (a b : Bits k) : weight (xorB a b) ≤ weight a + weight b := by
  unfold weight xorB
  calc (Finset.univ.filter fun i => xor (a i) (b i) = true).card
      ≤ ((Finset.univ.filter fun i => a i = true) ∪ (Finset.univ.filter fun i => b i = true)).card := by
        apply Finset.card_le_card
        intro i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        cases a i <;> cases b i <;> simp
    _ ≤ _ := Finset.card_union_le _ _

lemma zStr_mul {k : ℕ} (a b : Bits k) : zStr a * zStr b = zStr (xorB a b) := by
  unfold zStr
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext z
  rw [sgn_xorL]

lemma zSpan_mul {k w : ℕ} {A B : Matrix (Bits k) (Bits k) ℂ} (hA : A ∈ zSpan k w)
    (hB : B ∈ zSpan k w) : A * B ∈ zSpan k (2 * w) := by
  have hle : zSpan k w * zSpan k w ≤ zSpan k (2 * w) := by
    unfold zSpan
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro M ⟨s, ⟨a, ha, rfl⟩, t, ⟨b, hb, rfl⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨xorB a b, ?_, (zStr_mul a b)⟩
    have := weight_xor_le a b
    omega
  exact hle (Submodule.mul_mem_mul hA hB)

lemma zSpan_range (k w : ℕ) : zSpan k w =
    Submodule.span ℂ (Set.range fun b : {b : Bits k // weight b ≤ w} => zStr b.1) := by
  unfold zSpan
  congr 1
  ext M
  constructor
  · rintro ⟨b, hb, rfl⟩; exact ⟨⟨b, hb⟩, rfl⟩
  · rintro ⟨⟨b, hb⟩, rfl⟩; exact ⟨b, hb, rfl⟩

lemma piMat_mem {L r : ℕ} (M : Fin L → Matrix (Bits n) (Bits n) ℂ) (hM : ∀ l, M l ∈ zSpan n r) :
    piMat M ∈ errSpan n L r := by
  have hc : ∀ l, ∃ c : {b : Bits n // weight b ≤ r} → ℂ, ∑ b, c b • zStr b.1 = M l := by
    intro l
    have := hM l
    rw [zSpan_range] at this
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp this
  choose c hc using hc
  have hexp : piMat M = ∑ s : Fin L → {b : Bits n // weight b ≤ r},
      (∏ l, c l (s l)) • piMat (fun l => zStr (s l).1) := by
    ext q q'
    simp only [piMat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [← hc]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl; intro s _
    rw [Finset.prod_mul_distrib]
  rw [hexp]
  apply Submodule.sum_mem; intro s _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨fun l => (s l).1, fun l => (s l).2, rfl⟩

lemma isChannel_piMap {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    {Φ : Superop α α} (h : IsChannel Φ) : IsChannel (piMap fun _ : ι => Φ) := by
  obtain ⟨k, K, hK, rfl⟩ := h
  rw [piMap_krausMap (fun _ : ι => K)]
  exact isChannel_of _ (kc_pi _ (fun _ => hK))

lemma tensorMap_zero_left {a b R : Type} [Fintype a] [DecidableEq a] [Fintype R] [DecidableEq R]
    (X : Matrix (a × R) (a × R) ℂ) : tensorMap (0 : Superop a b) (idS R) X = 0 := by
  ext i j
  simp [tensorMap]

lemma traceNorm_zero' {S : Type} [Fintype S] [DecidableEq S] : traceNorm (0 : Matrix S S ℂ) = 0 := by
  rw [traceNorm_herm 0 Matrix.isHermitian_zero]
  have h := (Matrix.isHermitian_zero : (0 : Matrix S S ℂ).IsHermitian).eigenvalues_eq_zero_iff.mpr rfl
  simp [h]

lemma dnorm_self {a : Type} [Fintype a] [DecidableEq a] (Φ : Superop a a) : dnorm (Φ - Φ) ≤ 0 := by
  apply dnorm_le _ _ le_rfl
  intro k ρ hρ
  rw [sub_self, tensorMap_zero_left, traceNorm_zero']

end W42

namespace W42

variable {n : ℕ}

/-! ### The sequential recovery is a channel -/

lemma proj_idem {α : Type} [Fintype α] (v : α → ℂ) (hv : nsq v = 1) : proj v * proj v = proj v := by
  ext i j
  simp only [proj, Matrix.mul_apply]
  have : ∑ k, v i * star (v k) * (v k * star (v j)) = v i * star (v j) * ((nsq v : ℝ) : ℂ) := by
    rw [← ip_self]; unfold ip; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  rw [this, hv]; simp

lemma zStr_unitary {k : ℕ} (e : Bits k) : (zStr e)ᴴ * zStr e = 1 :=
  diag_unitary _ fun z => star_sgn_mul _ _

lemma testProj_herm (Θs : Bits n → ℂ) (e : Bits n) : (testProj Θs e)ᴴ = testProj Θs e :=
  (proj_herm _).eq

lemma testProj_idem (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (e : Bits n) :
    testProj Θs e * testProj Θs e = testProj Θs e := by
  unfold testProj
  apply proj_idem
  rw [nsq_isom _ (zStr_unitary e)]
  exact hΘ

lemma rejProd_succ' (Θ : Bits n → ℂ) (ord : List (Bits n)) (k : ℕ) (hk : k < ord.length) :
    rejProd Θ (ord.take (k + 1)) = (1 - testProj Θ ord[k]) * rejProd Θ (ord.take k) := by
  unfold rejProd
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one]

lemma measOp_complete (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (ord : List (Bits n)) :
    ∑ o : Option (Fin ord.length), (measOp Θs ord o)ᴴ * measOp Θs ord o = 1 := by
  have hstep : ∀ k (hk : k < ord.length),
      (rejProd Θs (ord.take k))ᴴ * testProj Θs ord[k] * rejProd Θs (ord.take k) =
        (rejProd Θs (ord.take k))ᴴ * rejProd Θs (ord.take k) -
          (rejProd Θs (ord.take (k + 1)))ᴴ * rejProd Θs (ord.take (k + 1)) := by
    intro k hk
    rw [rejProd_succ' Θs ord k hk]
    set R := rejProd Θs (ord.take k)
    set P := testProj Θs ord[k]
    have hPh : Pᴴ = P := testProj_herm Θs _
    have hP : P * P = P := testProj_idem Θs hΘ _
    have h1 : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh, sub_mul, mul_sub, mul_sub,
        one_mul, mul_one, one_mul, hP]
      abel
    rw [Matrix.conjTranspose_mul]
    calc Rᴴ * P * R = Rᴴ * R - Rᴴ * (1 - P) * R := by noncomm_ring
      _ = Rᴴ * R - Rᴴ * ((1 - P)ᴴ * (1 - P)) * R := by rw [h1]
      _ = Rᴴ * R - Rᴴ * (1 - P)ᴴ * ((1 - P) * R) := by simp only [Matrix.mul_assoc]
  rw [Fintype.sum_option]
  have h1 : ∀ k : Fin ord.length, (measOp Θs ord (some k))ᴴ * measOp Θs ord (some k) =
      (rejProd Θs (ord.take k.val))ᴴ * rejProd Θs (ord.take k.val) -
        (rejProd Θs (ord.take (k.val + 1)))ᴴ * rejProd Θs (ord.take (k.val + 1)) := by
    intro k
    rw [← hstep k.val k.isLt]
    simp only [measOp, List.get_eq_getElem, Matrix.conjTranspose_mul, testProj_herm]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (testProj Θs ord[k.val]),
      testProj_idem Θs hΘ, ← Matrix.mul_assoc]
  rw [Finset.sum_congr rfl (fun k _ => h1 k)]
  rw [Fin.sum_univ_eq_sum_range (fun k => (rejProd Θs (ord.take k))ᴴ * rejProd Θs (ord.take k) -
    (rejProd Θs (ord.take (k + 1)))ᴴ * rejProd Θs (ord.take (k + 1))) ord.length]
  rw [Finset.sum_range_sub']
  simp only [measOp, List.take_length, List.take_zero]
  simp [rejProd]

/-- The encoding CNOT network as a permutation. -/
def encEquiv (n L : ℕ) : (QI n L × Bits n) ≃ (QI n L × Bits n) where
  toFun qx := (fun l => xorB (qx.1 l) qx.2, qx.2)
  invFun qx := (fun l => xorB (qx.1 l) qx.2, qx.2)
  left_inv qx := by
    rcases qx with ⟨q, x⟩
    simp only [Prod.mk.injEq, and_true]
    funext l; exact xorB_xorB (q l) x
  right_inv qx := by
    rcases qx with ⟨q, x⟩
    simp only [Prod.mk.injEq, and_true]
    funext l; exact xorB_xorB (q l) x

lemma uEncAll_eq (L : ℕ) : uEncAll n L = permMat (encEquiv n L) := by
  ext qx' qx
  simp only [uEncAll, permMat, Matrix.of_apply, encEquiv, Equiv.coe_fn_mk]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    rcases qx' with ⟨q', x'⟩
    simp only [Prod.mk.injEq]
    exact ⟨funext h2, h1⟩
  · intro h
    rw [h]
    exact ⟨rfl, fun l => rfl⟩

lemma uEncAll_unitary (L : ℕ) : (uEncAll n L)ᴴᴴ * (uEncAll n L)ᴴ = 1 := by
  rw [Matrix.conjTranspose_conjTranspose, uEncAll_eq]
  exact mul_eq_one_comm.mp (permMat_isom _)

lemma kc_kron_one {α β R : Type} [Fintype α] [Fintype β] [Fintype R] [DecidableEq α]
    [DecidableEq R] {ι : Type} [Fintype ι] (A : ι → Matrix β α ℂ) (hA : KComplete A) :
    KComplete (fun i => A i ⊗ₖ (1 : Matrix R R ℂ)) := by
  unfold KComplete at *
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]
  ext ⟨x, c⟩ ⟨y, d⟩
  rw [Matrix.sum_apply]
  simp only [kroneckerMap_apply]
  rw [← Finset.sum_mul, ← Matrix.sum_apply, hA]
  by_cases hxy : x = y <;> by_cases hcd : c = d <;> simp [Matrix.one_apply, hxy, hcd]

lemma kc_conj {ι α β γ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] (V : ι → Matrix γ γ ℂ) (A : ι → Matrix γ β ℂ) (W : Matrix β α ℂ)
    (hV : ∀ i, (V i)ᴴ * V i = 1) (hA : KComplete A) (hW : Wᴴ * W = 1) :
    KComplete (fun i => V i * A i * W) := by
  unfold KComplete at *
  have h1 : ∀ i, (V i * A i * W)ᴴ * (V i * A i * W) = Wᴴ * ((A i)ᴴ * A i) * W := by
    intro i
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V i)ᴴ (V i), hV i, Matrix.one_mul]
  simp_rw [h1]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hA, Matrix.mul_one, hW]

lemma isChannel_seqRec (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (ord : List (Bits n)) (L : ℕ) :
    IsChannel (seqRec Θs ord L) := by
  unfold seqRec
  refine isChannel_comp' isChannel_ptraceLeft (isChannel_of _ ?_)
  have hpi : KComplete (fun o : Fin L → Option (Fin ord.length) =>
      piMat (fun l => measOp Θs ord (o l))) :=
    kc_pi (fun _ : Fin L => measOp Θs ord) (fun _ => measOp_complete Θs hΘ ord)
  have hA := kc_kron_one (R := Bits n) _ hpi
  have hU := uEncAll_unitary (n := n) L
  have hV : ∀ o : Fin L → Option (Fin ord.length),
      ((1 : Matrix (QI n L) (QI n L) ℂ) ⊗ₖ zStr (xorAll fun l => accepted ord (o l)))ᴴ *
        ((1 : Matrix (QI n L) (QI n L) ℂ) ⊗ₖ zStr (xorAll fun l => accepted ord (o l))) = 1 := by
    intro o
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, zStr_unitary, Matrix.one_kronecker_one]
  exact kc_conj _ _ _ hV hA hU

end W42

namespace W42

section lin
variable {a b c d : Type}

lemma sum_comp' {ι : Type} [Fintype ι] (f : ι → Superop b c) (g : Superop a b) :
    (∑ i, f i) ∘ₗ g = ∑ i, f i ∘ₗ g := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, LinearMap.sum_apply]

lemma comp_sum' {ι : Type} [Fintype ι] (g : Superop b c) (f : ι → Superop a b) :
    g ∘ₗ (∑ i, f i) = ∑ i, g ∘ₗ f i := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]

lemma smul_comp' (s : ℂ) (f : Superop b c) (g : Superop a b) : (s • f) ∘ₗ g = s • (f ∘ₗ g) := by
  apply LinearMap.ext; intro X; simp

lemma comp_smul' (s : ℂ) (g : Superop b c) (f : Superop a b) : g ∘ₗ (s • f) = s • (g ∘ₗ f) := by
  apply LinearMap.ext; intro X; simp

lemma tensorMap_sum_left {ι : Type} [Fintype ι] [Fintype a] [Fintype c] [DecidableEq a]
    [DecidableEq c] (w : ι → ℂ) (Φ : ι → Superop a b) (Ψ : Superop c d) :
    tensorMap (∑ i, w i • Φ i) Ψ = ∑ i, w i • tensorMap (Φ i) Ψ := by
  apply superop_ext; intro u v; ext i j
  rw [tensorMap_single_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, tensorMap_single_apply, Finset.sum_mul, mul_assoc]

lemma tensorMap_sum_right {ι : Type} [Fintype ι] [Fintype a] [Fintype c] [DecidableEq a]
    [DecidableEq c] (w : ι → ℂ) (Φ : Superop a b) (Ψ : ι → Superop c d) :
    tensorMap Φ (∑ i, w i • Ψ i) = ∑ i, w i • tensorMap Φ (Ψ i) := by
  apply superop_ext; intro u v; ext i j
  rw [tensorMap_single_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, tensorMap_single_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _; ring

end lin

section pi
variable {ι α β γ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

lemma piMap_sum {κ : Type} [Fintype κ] (c : ι → κ → ℂ) (Φ : ι → κ → Superop α β) :
    piMap (fun i => ∑ k, c i k • Φ i k) =
      ∑ s : ι → κ, (∏ i, c i (s i)) • piMap (fun i => Φ i (s i)) := by
  apply superop_ext; intro u v; ext y₁ y₂
  rw [piMap_single_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, piMap_single_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.prod_mul_distrib]

lemma piMap_prod_apply (A : ι → Superop α β) (M : ι → Matrix α α ℂ) :
    piMap A (Matrix.of fun x₁ x₂ => ∏ i, M i (x₁ i) (x₂ i)) =
      Matrix.of fun y₁ y₂ => ∏ i, A i (M i) (y₁ i) (y₂ i) := by
  ext y₁ y₂
  simp only [piMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  simp_rw [expand_apply3 (A _) (M _)]
  rw [Fintype.prod_sum (fun i a => ∑ b, M i a b * A i (single a b 1) (y₁ i) (y₂ i))]
  apply Finset.sum_congr rfl; intro x₁ _
  rw [Fintype.prod_sum (fun i b => M i (x₁ i) b * A i (single (x₁ i) b 1) (y₁ i) (y₂ i))]
  apply Finset.sum_congr rfl; intro x₂ _
  rw [Finset.prod_mul_distrib]

lemma piMap_comp [Fintype β] [DecidableEq β] (A : ι → Superop β γ) (B : ι → Superop α β) :
    piMap (fun i => A i ∘ₗ B i) = piMap A ∘ₗ piMap B := by
  apply superop_ext; intro u v
  rw [LinearMap.comp_apply]
  have h1 : piMap B (single u v 1) =
      Matrix.of fun y₁ y₂ => ∏ i, B i (single (u i) (v i) 1) (y₁ i) (y₂ i) := by
    ext y₁ y₂; rw [piMap_single_apply]; rfl
  rw [h1, piMap_prod_apply]
  ext y₁ y₂
  rw [piMap_single_apply]
  rfl

end pi

/-! ### Dephasing channels as mixtures of Z strings -/

noncomputable def Pb (b : Bool) : Matrix Bool Bool ℂ := if b then pZ else 1

noncomputable def cb (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

noncomputable def pq {k : ℕ} (p : ℝ) (t : Bits k) : ℝ := ∏ i, cb p (t i)

lemma conjChan_one' {a : Type} [Fintype a] [DecidableEq a] : conjChan (1 : Matrix a a ℂ) = idS a := by
  apply LinearMap.ext; intro X; simp [conjChan_apply]

lemma dephase_sum (p : ℝ) : dephase p = ∑ b : Bool, ((cb p b : ℝ) : ℂ) • conjChan (Pb b) := by
  unfold dephase
  rw [Fintype.sum_bool]
  simp only [cb, Pb, if_true, Bool.false_eq_true, if_false, conjChan_one']
  rw [add_comm]

lemma piMat_Pb {k : ℕ} (t : Bits k) :
    (Matrix.of fun (y x : Bits k) => ∏ i, Pb (t i) (y i) (x i)) = zStr t := by
  ext y x
  simp only [Matrix.of_apply, zStr, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; rw [if_pos rfl, sgn_prod]
    apply Finset.prod_congr rfl; intro i _
    cases t i <;> cases y i <;> simp [Pb, pZ]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases t i <;> simp [Pb, pZ, hi, Matrix.one_apply]

lemma piMap_conj_Pb {k : ℕ} (t : Bits k) :
    piMap (fun i : Fin k => conjChan (Pb (t i))) = conjChan (zStr t) := by
  have : (fun i : Fin k => conjChan (Pb (t i))) =
      fun i => krausMap (fun _ : Unit => Pb (t i)) := by
    funext i; exact conjChan_eq_krausMap _
  rw [this, piMap_krausMap (fun i : Fin k => fun _ : Unit => Pb (t i)), krausMap_unique]
  congr 1
  exact piMat_Pb t

lemma piMap_dephase {k : ℕ} (p : ℝ) :
    piMap (fun _ : Fin k => dephase p) = ∑ t : Bits k, ((pq p t : ℝ) : ℂ) • conjChan (zStr t) := by
  have : (fun _ : Fin k => dephase p) =
      fun _ : Fin k => ∑ b : Bool, ((cb p b : ℝ) : ℂ) • conjChan (Pb b) := by
    funext i; exact dephase_sum p
  rw [this, piMap_sum (fun (_ : Fin k) (b : Bool) => ((cb p b : ℝ) : ℂ))
    (fun (_ : Fin k) (b : Bool) => conjChan (Pb b))]
  apply Finset.sum_congr rfl; intro t _
  rw [piMap_conj_Pb]
  congr 1
  simp only [pq]; push_cast; rfl

lemma pq_nonneg {k : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : Bits k) : 0 ≤ pq p t :=
  Finset.prod_nonneg fun i _ => by unfold cb; split_ifs <;> linarith

lemma sum_pq {k : ℕ} (p : ℝ) : ∑ t : Bits k, pq p t = 1 := by
  unfold pq
  rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) => cb p b)]
  simp [cb, Fintype.sum_bool]

lemma mix_krausMap {k : ℕ} (c : Bits k → ℝ) (hc : ∀ t, 0 ≤ c t) :
    ∑ t : Bits k, ((c t : ℝ) : ℂ) • conjChan (zStr t) =
      krausMap (fun t => ((Real.sqrt (c t) : ℝ) : ℂ) • zStr t) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, conjChan_apply, krausMap_apply,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  apply Finset.sum_congr rfl; intro t _
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hc t)]

lemma kc_mix {k : ℕ} (c : Bits k → ℝ) (hc : ∀ t, 0 ≤ c t) (hs : ∑ t, c t = 1) :
    KComplete (fun t : Bits k => ((Real.sqrt (c t) : ℝ) : ℂ) • zStr t) := by
  unfold KComplete
  have h1 : ∀ t : Bits k, (((Real.sqrt (c t) : ℝ) : ℂ) • zStr t)ᴴ * (((Real.sqrt (c t) : ℝ) : ℂ) • zStr t) =
      ((c t : ℝ) : ℂ) • (1 : Matrix (Bits k) (Bits k) ℂ) := by
    intro t
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, zStr_unitary, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hc t)]
  simp_rw [h1]
  rw [← Finset.sum_smul]
  have : (∑ t, ((c t : ℝ) : ℂ)) = 1 := by rw [← Complex.ofReal_sum, hs]; simp
  rw [this, one_smul]

lemma pZ_sq : pZ * pZ = 1 := by
  ext i j
  cases i <;> cases j <;> simp [pZ, Matrix.mul_apply, Fintype.sum_bool]

lemma pZ_herm : pZᴴ = pZ := by
  ext i j
  cases i <;> cases j <;> simp [pZ, Matrix.conjTranspose_apply]

lemma dephase_comp (p : ℝ) : dephase p ∘ₗ dephase p = dephase (2 * p * (1 - p)) := by
  apply LinearMap.ext; intro X
  simp only [dephase, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_add, map_smul, conjChan_apply]
  have hZ : pZ * (pZ * X * pZᴴ) * pZᴴ = X := by
    rw [pZ_herm]
    calc pZ * (pZ * X * pZ) * pZ = (pZ * pZ) * X * (pZ * pZ) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [pZ_sq, Matrix.one_mul, Matrix.mul_one]
  simp only [smul_add, smul_smul]
  rw [hZ]
  have e1 : ((1 - p : ℝ) : ℂ) * ((1 - p : ℝ) : ℂ) + ((p : ℝ) : ℂ) * ((p : ℝ) : ℂ) =
      ((1 - 2 * p * (1 - p) : ℝ) : ℂ) := by push_cast; ring
  have e2 : ((1 - p : ℝ) : ℂ) * ((p : ℝ) : ℂ) + ((p : ℝ) : ℂ) * ((1 - p : ℝ) : ℂ) =
      ((2 * p * (1 - p) : ℝ) : ℂ) := by push_cast; ring
  rw [← e1, ← e2, add_smul, add_smul]
  abel

end W42

namespace W42

variable {n m L : ℕ}

/-- The response `Z` string on the oracle register. -/
noncomputable def Zm (t : Bits m) : Matrix (Bits n × Bits m) (Bits n × Bits m) ℂ :=
  diagonal fun xy => sgn t xy.2

lemma one_kron_zStr (t : Bits m) :
    (1 : Matrix (Bits n) (Bits n) ℂ) ⊗ₖ zStr t = Zm (n := n) t := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [Zm, zStr, kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [hx, hy]

lemma tensor_id_zStr (t : Bits m) :
    tensorMap (idS (Bits n)) (conjChan (zStr t)) = conjChan (Zm (n := n) t) := by
  rw [← conjChan_one', ← conjChan_kron, one_kron_zStr]

lemma iidDeph_mix (pt : ℝ) (f : Bits n → Bits m) :
    iidDephOracle pt f = ∑ t : Bits m, ((pq pt t : ℝ) : ℂ) •
      (conjChan (Zm (n := n) t) ∘ₗ idxNoisyOracle (piMap fun _ : Fin n => dephase pt) f) := by
  unfold iidDephOracle iidOn idxNoisyOracle
  rw [piMap_dephase (k := m) pt, tensorMap_sum_right, sum_comp']
  apply Finset.sum_congr rfl; intro t _
  rw [smul_comp', ← tensor_id_zStr, ← LinearMap.comp_assoc, tensorMap_comp]
  rfl

/-- A layer with a possibly different channel on each block. -/
noncomputable def layerF (Φ : Fin L → Superop (Bits n × Bits m) (Bits n × Bits m)) :
    Superop (Full n m L) (Full n m L) :=
  reindexChan (eBlocks n m L).symm ∘ₗ tensorMap (piMap Φ) (idS (Bits n × Bits m)) ∘ₗ
    reindexChan (eBlocks n m L)

lemma layer_eq_F (Λ : Superop (Bits n × Bits m) (Bits n × Bits m)) :
    layer (L := L) Λ = layerF (fun _ => Λ) := rfl

lemma layerF_sum {κ : Type} [Fintype κ] (c : κ → ℂ)
    (Φ : κ → Superop (Bits n × Bits m) (Bits n × Bits m)) :
    layerF (L := L) (fun _ => ∑ k, c k • Φ k) =
      ∑ s : Fin L → κ, (∏ l, c (s l)) • layerF (fun l => Φ (s l)) := by
  unfold layerF
  rw [piMap_sum (fun _ k => c k) (fun _ k => Φ k), tensorMap_sum_left, sum_comp', comp_sum']
  apply Finset.sum_congr rfl; intro s _
  rw [smul_comp', comp_smul']

lemma reindex_inv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) :
    reindexChan e ∘ₗ reindexChan e.symm = idS β := by
  apply LinearMap.ext; intro X; ext i j; simp [reindexChan]

lemma layerF_comp (A : Fin L → Superop (Bits n × Bits m) (Bits n × Bits m))
    (B : Superop (Bits n × Bits m) (Bits n × Bits m)) :
    layerF (fun l => A l ∘ₗ B) = layerF A ∘ₗ layer B := by
  unfold layerF layer
  have h := piMap_comp A (fun _ : Fin L => B)
  rw [h]
  have h2 : tensorMap (piMap A ∘ₗ piMap (fun _ : Fin L => B)) (idS (Bits n × Bits m)) =
      tensorMap (piMap A) (idS (Bits n × Bits m)) ∘ₗ
        tensorMap (piMap fun _ : Fin L => B) (idS (Bits n × Bits m)) := by
    rw [tensorMap_comp]; rfl
  rw [h2]
  simp only [LinearMap.comp_assoc]
  rw [← LinearMap.comp_assoc _ (reindexChan (eBlocks n m L).symm) (reindexChan (eBlocks n m L)),
    reindex_inv, LinearMap.id_comp]

lemma zPat_prod (τ : Fin L → Bits m) :
    zPat (n := n) τ = diagonal fun F : Full n m L => ∏ l, sgn (τ l) (F.2.1 l) := by
  rw [zPat_eq]
  congr 1; funext F
  unfold sgn
  rw [Finset.prod_pow_eq_pow_sum]

lemma layerF_zPat (τ : Fin L → Bits m) :
    layerF (n := n) (fun l => conjChan (Zm (n := n) (τ l))) = conjChan (zPat τ) := by
  unfold layerF
  have : (fun l => conjChan (Zm (n := n) (τ l))) =
      fun l => krausMap (fun _ : Unit => Zm (n := n) (τ l)) := by
    funext l; exact conjChan_eq_krausMap _
  rw [this, piMap_krausMap (fun l : Fin L => fun _ : Unit => Zm (n := n) (τ l)),
    tensorMap_krausMap_id, reindexChan_eq, reindexChan_eq, krausMap_comp_conjChan,
    conjChan_comp_krausMap, krausMap_unique, zPat_prod]
  congr 1
  rw [← Matrix.mul_assoc]
  exact layer_diag (fun t : Bits m => fun xy : Bits n × Bits m => sgn t xy.2) τ

lemma layer_mix (pt : ℝ) (f : Bits n → Bits m) :
    layer (L := L) (iidDephOracle pt f) = ∑ τ : Fin L → Bits m,
      ((∏ l, pq pt (τ l) : ℝ) : ℂ) •
        (conjChan (zPat τ) ∘ₗ layer (idxNoisyOracle (piMap fun _ : Fin n => dephase pt) f)) := by
  rw [iidDeph_mix, layer_eq_F, layerF_sum]
  apply Finset.sum_congr rfl; intro τ _
  rw [layerF_comp, layerF_zPat]
  congr 1
  push_cast; rfl

lemma zPat_zero : zPat (n := n) (m := m) (L := L) 0 = 1 := by
  rw [zPat_eq, ← Matrix.diagonal_one]
  congr 1; funext F
  simp [dotB]

lemma double_mix {ι : Type} [Fintype ι] {A B B' C D D' E F : Type} (X : Superop E F)
    (S1 : ι → Superop D' E) (S2 : Superop D D') (Y : Superop C D) (T1 : ι → Superop B' C)
    (T2 : Superop B B') (Z : Superop A B) (a : ι → ℂ) :
    X ∘ₗ (∑ σ, a σ • (S1 σ ∘ₗ S2)) ∘ₗ Y ∘ₗ (∑ τ, a τ • (T1 τ ∘ₗ T2)) ∘ₗ Z =
      ∑ τ, ∑ σ, (a τ * a σ) • (X ∘ₗ S1 σ ∘ₗ S2 ∘ₗ Y ∘ₗ T1 τ ∘ₗ T2 ∘ₗ Z) := by
  apply LinearMap.ext; intro M
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul]

lemma stage2_mix (Θs : Bits n → ℂ) (w : ℝ) (Rec : Superop (QI n L × Bits n) (Bits n)) (pt : ℝ)
    (f : Bits n → Bits m) :
    stage2 Θs L w Rec (iidDephOracle pt f) 0 0 = ∑ τ : Fin L → Bits m, ∑ σ : Fin L → Bits m,
      (((∏ l, pq pt (τ l) : ℝ) : ℂ) * ((∏ l, pq pt (σ l) : ℝ) : ℂ)) •
        stage2 Θs L w Rec (idxNoisyOracle (piMap fun _ : Fin n => dephase pt) f) τ σ := by
  have h0 : stage2 Θs L w Rec (iidDephOracle pt f) 0 0 = recOD Rec ∘ₗ conjChan (zPat 0) ∘ₗ
      layer (iidDephOracle pt f) ∘ₗ conjChan (aggU w) ∘ₗ conjChan (zPat 0) ∘ₗ
        layer (iidDephOracle pt f) ∘ₗ encOD Θs L := rfl
  rw [h0, layer_mix, zPat_zero, conjChan_one']
  simp only [LinearMap.id_comp]
  exact double_mix _ _ _ _ _ _ _ _

end W42

namespace W42

variable {n m : ℕ}

lemma isChannel_genDistilled (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (L : ℕ) (w : ℝ)
    (Etot : Superop (QI n L) (QI n L)) (hE : IsChannel Etot)
    (Rec : Superop (QI n L × Bits n) (Bits n)) (hRec : IsChannel Rec)
    (τ σ : Fin L → Bits m) (f : Bits n → Bits m) :
    IsChannel (genDistilled Θs L w Etot Rec τ σ f) := by
  rw [genDistilled_eq]
  refine isChannel_comp' ?_ (isChannel_conj _ (WaM_isom Θs hΘ w f τ))
  refine isChannel_comp' (isChannel_tensor hRec isChannel_ptraceLeft) ?_
  refine isChannel_comp' (isChannel_tensor (isChannel_tensor hE isChannel_idS) isChannel_idS) ?_
  exact isChannel_comp' (isChannel_conj _ (zPat_unitary σ)) (isChannel_conj _ (Lf_unitary f))

lemma pq_eq (p : ℝ) (t : Bits m) : pq p t = p ^ weight t * (1 - p) ^ (m - weight t) := by
  unfold pq cb weight
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun i => t i = true)
  rw [Finset.card_univ, Fintype.card_fin] at h
  congr 2
  omega

lemma patProb_eq {L : ℕ} (pt : ℝ) (τ : Fin L → Bits m) : patProb pt τ = ∏ l, pq pt (τ l) := by
  simp only [pq_eq]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  unfold patProb patWeight
  congr 2
  have hle : ∀ l, weight (τ l) ≤ m := fun l => weight_le m (τ l)
  have h : ∑ l, (m - weight (τ l)) + ∑ l, weight (τ l) = L * m := by
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun l _ => Nat.sub_add_cancel (hle l))]
    simp
  omega

lemma sum_ptau {L : ℕ} (pt : ℝ) : ∑ τ : Fin L → Bits m, ∏ l, pq pt (τ l) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin L) (t : Bits m) => pq pt t)]
  simp [sum_pq]

lemma pfail_nonneg (Θs : Bits n → ℂ) (ord : List (Bits n)) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ pfail Θs ord p := by
  unfold pfail misProb
  apply Finset.sum_nonneg; intro e _
  apply mul_nonneg (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.2 h1) _))
  apply Finset.sum_nonneg; intro o _
  split_ifs
  · exact le_refl _
  · positivity

theorem main18 {n m : ℕ} (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (rseq L : ℕ) (hrseq : rseq ≤ n)
    (ord : List (Bits n)) (hord : AdmissibleOrder n rseq ord) (pt : ℝ) (hpt0 : 0 ≤ pt)
    (hpt1 : pt ≤ 1) (w : ℝ) (f : Bits n → Bits m) :
    dnorm (stage2 Θs L w (seqRec Θs ord L) (iidDephOracle pt f) 0 0 - boolOracle f) ≤
      2 * (⨆ x : Bits n, ⨆ y : Bits m, ⨆ τ : {τ : Fin L → Bits m // IsTypical pt τ},
          epsAgg Θs L w f x y τ.1) +
        2 * L * pfail Θs ord (2 * pt * (1 - pt)) + 2 * patyp m L pt := by
  obtain ⟨-, -, l3, l4, -, -, -⟩ := lemma_1
  have hRec : IsChannel (seqRec Θs ord L) := isChannel_seqRec Θs hΘ ord L
  have hEIk : (piMap fun _ : Fin n => dephase pt) =
      krausMap (fun t : Bits n => ((Real.sqrt (pq pt t) : ℝ) : ℂ) • zStr t) := by
    rw [piMap_dephase, mix_krausMap _ (pq_nonneg pt hpt0 hpt1)]
  have hkc := kc_mix (fun t : Bits n => pq pt t) (pq_nonneg pt hpt0 hpt1) (sum_pq pt)
  have hEIc : IsChannel (piMap fun _ : Fin n => dephase pt) := by
    rw [hEIk]; exact isChannel_of _ hkc
  have hK : (piMap fun _ : Fin n => dephase pt) = krausMap (fun i : Fin (Fintype.card (Bits n)) =>
      ((Real.sqrt (pq pt ((Fintype.equivFin (Bits n)).symm i)) : ℝ) : ℂ) •
        zStr ((Fintype.equivFin (Bits n)).symm i)) := by
    rw [hEIk]
    exact (krausMap_equiv (Fintype.equivFin (Bits n)).symm
      (fun t : Bits n => ((Real.sqrt (pq pt t) : ℝ) : ℂ) • zStr t)).symm
  have hKZ : ∀ i : Fin (Fintype.card (Bits n)),
      ((Real.sqrt (pq pt ((Fintype.equivFin (Bits n)).symm i)) : ℝ) : ℂ) •
        zStr ((Fintype.equivFin (Bits n)).symm i) ∈ zSpan n n :=
    fun i => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, weight_le n _, rfl⟩)
  have hcomp : ∀ τ σ : Fin L → Bits m,
      stage2 Θs L w (seqRec Θs ord L) (idxNoisyOracle (piMap fun _ : Fin n => dephase pt) f) τ σ =
        genDistilled Θs L w (piMap fun _ : Fin L => (piMap fun _ : Fin n => dephase pt) ∘ₗ
          (piMap fun _ : Fin n => dephase pt)) (seqRec Θs ord L) τ σ f :=
    fun τ σ => lemma_10 Θs L w (seqRec Θs ord L) _ hEIc _ _ hK hKZ f τ σ
  have hEtot : (piMap fun _ : Fin L => (piMap fun _ : Fin n => dephase pt) ∘ₗ
      (piMap fun _ : Fin n => dephase pt)) =
      piMap fun _ : Fin L => piMap fun _ : Fin n => dephase (2 * pt * (1 - pt)) := by
    congr 1; funext l
    rw [← piMap_comp]
    congr 1; funext i; exact dephase_comp pt
  have hEtotC : IsChannel (piMap fun _ : Fin L => (piMap fun _ : Fin n => dephase pt) ∘ₗ
      (piMap fun _ : Fin n => dephase pt)) := isChannel_piMap (isChannel_comp' hEIc hEIc)
  have hpeff0 : 0 ≤ 2 * pt * (1 - pt) := by nlinarith
  have hpeff1 : 2 * pt * (1 - pt) ≤ 1 := by nlinarith
  have hrecerr : dnorm (seqRec Θs ord L ∘ₗ tensorMap (piMap fun _ : Fin L =>
      (piMap fun _ : Fin n => dephase pt) ∘ₗ (piMap fun _ : Fin n => dephase pt)) (idS (Bits n)) ∘ₗ
        encI Θs L - idS (Bits n)) ≤ 2 * L * pfail Θs ord (2 * pt * (1 - pt)) := by
    rw [hEtot]; exact lemma_15 Θs hΘ rseq L hrseq ord hord _ hpeff0 hpeff1
  have hCchan : ∀ τ σ : Fin L → Bits m, IsChannel
      (stage2 Θs L w (seqRec Θs ord L) (idxNoisyOracle (piMap fun _ : Fin n => dephase pt) f) τ σ) := by
    intro τ σ; rw [hcomp]; exact isChannel_genDistilled Θs hΘ L w _ hEtotC _ hRec τ σ f
  set S := ⨆ x : Bits n, ⨆ y : Bits m, ⨆ τ : {τ : Fin L → Bits m // IsTypical pt τ},
    epsAgg Θs L w f x y τ.1 with hS
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun x => Real.iSup_nonneg fun y =>
    Real.iSup_nonneg fun τ => Real.sqrt_nonneg _
  have hpf0 := pfail_nonneg Θs ord _ hpeff0 hpeff1
  set X := 2 * S + 2 * L * pfail Θs ord (2 * pt * (1 - pt)) with hX
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hbound : ∀ τ σ : Fin L → Bits m, dnorm (stage2 Θs L w (seqRec Θs ord L)
      (idxNoisyOracle (piMap fun _ : Fin n => dephase pt) f) τ σ - boolOracle f) ≤
        if IsTypical pt τ then X else 2 := by
    intro τ σ
    split_ifs with hτ
    · rw [hcomp]
      have h13 := main13 Θs hΘ L w _ hEtotC _ hRec τ σ f
      have hsup : (⨆ x : Bits n, ⨆ y : Bits m, epsAgg Θs L w f x y τ) ≤ S := by
        apply ciSup_le; intro x; apply ciSup_le; intro y
        calc epsAgg Θs L w f x y τ
            ≤ ⨆ τ' : {τ : Fin L → Bits m // IsTypical pt τ}, epsAgg Θs L w f x y τ'.1 :=
              le_ciSup (f := fun τ' : {τ : Fin L → Bits m // IsTypical pt τ} =>
                epsAgg Θs L w f x y τ'.1) (Set.finite_range _).bddAbove ⟨τ, hτ⟩
          _ ≤ ⨆ y', ⨆ τ' : {τ : Fin L → Bits m // IsTypical pt τ}, epsAgg Θs L w f x y' τ'.1 :=
              le_ciSup (f := fun y' => ⨆ τ' : {τ : Fin L → Bits m // IsTypical pt τ},
                epsAgg Θs L w f x y' τ'.1) (Set.finite_range _).bddAbove y
          _ ≤ S := le_ciSup (f := fun x' => ⨆ y', ⨆ τ' : {τ : Fin L → Bits m // IsTypical pt τ},
                epsAgg Θs L w f x' y' τ'.1) (Set.finite_range _).bddAbove x
      rw [hX]
      linarith
    · exact l3 _ _ (hCchan τ σ) (isChannel_bool f)
  have hmix : stage2 Θs L w (seqRec Θs ord L) (iidDephOracle pt f) 0 0 =
      ∑ p : (Fin L → Bits m) × (Fin L → Bits m),
        (((∏ l, pq pt (p.1 l)) * (∏ l, pq pt (p.2 l)) : ℝ) : ℂ) •
          stage2 Θs L w (seqRec Θs ord L) (idxNoisyOracle (piMap fun _ : Fin n => dephase pt) f)
            p.1 p.2 := by
    rw [stage2_mix, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro τ _
    apply Finset.sum_congr rfl; intro σ _
    congr 1; push_cast; rfl
  rw [hmix]
  have hnn : ∀ p : (Fin L → Bits m) × (Fin L → Bits m),
      0 ≤ (∏ l, pq pt (p.1 l)) * (∏ l, pq pt (p.2 l)) := fun p =>
    mul_nonneg (Finset.prod_nonneg fun l _ => pq_nonneg pt hpt0 hpt1 _)
      (Finset.prod_nonneg fun l _ => pq_nonneg pt hpt0 hpt1 _)
  have hsum1 : ∑ p : (Fin L → Bits m) × (Fin L → Bits m),
      (∏ l, pq pt (p.1 l)) * (∏ l, pq pt (p.2 l)) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_ptau, mul_one]
    exact sum_ptau pt
  refine (l4 _ _ (boolOracle f) hnn hsum1 (fun p => hCchan p.1 p.2) (isChannel_bool f)).trans ?_
  have hpt : ∀ τ : Fin L → Bits m, 0 ≤ ∏ l, pq pt (τ l) :=
    fun τ => Finset.prod_nonneg fun l _ => pq_nonneg pt hpt0 hpt1 _
  calc ∑ p : (Fin L → Bits m) × (Fin L → Bits m), (∏ l, pq pt (p.1 l)) * (∏ l, pq pt (p.2 l)) *
        dnorm (stage2 Θs L w (seqRec Θs ord L) (idxNoisyOracle (piMap fun _ : Fin n => dephase pt) f)
          p.1 p.2 - boolOracle f)
      ≤ ∑ p : (Fin L → Bits m) × (Fin L → Bits m), (∏ l, pq pt (p.1 l)) * (∏ l, pq pt (p.2 l)) *
          (if IsTypical pt p.1 then X else 2) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hbound p.1 p.2) (hnn p)
    _ = ∑ τ : Fin L → Bits m, (∏ l, pq pt (τ l)) * (if IsTypical pt τ then X else 2) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro τ _
        have : ∑ σ : Fin L → Bits m, (∏ l, pq pt (τ l)) * (∏ l, pq pt (σ l)) *
            (if IsTypical pt τ then X else 2) =
            (∏ l, pq pt (τ l)) * (if IsTypical pt τ then X else 2) *
              ∑ σ : Fin L → Bits m, ∏ l, pq pt (σ l) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _; ring
        rw [this, sum_ptau, mul_one]
    _ ≤ ∑ τ : Fin L → Bits m, ((∏ l, pq pt (τ l)) * X +
          2 * (if IsTypical pt τ then 0 else patProb pt τ)) := by
        apply Finset.sum_le_sum; intro τ _
        rw [patProb_eq]
        have h1 := hpt τ
        have h2 : 0 ≤ (∏ l, pq pt (τ l)) * X := mul_nonneg h1 hX0
        split_ifs <;> linarith
    _ = X + 2 * patyp m L pt := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_ptau, one_mul, ← Finset.mul_sum]
        rfl
    _ = 2 * S + 2 * L * pfail Θs ord (2 * pt * (1 - pt)) + 2 * patyp m L pt := by rw [hX]

end W42
namespace W42

theorem repRecKraus_apply' (s : Fin 4) (b : Bool) (blk : Blk) :
    repRecKraus s b blk = if blkFlip s blk = ((b, b), b) then 1 else 0 := by
  rcases blk with ⟨⟨x, y⟩, z⟩
  fin_cases s <;> cases b <;> cases x <;> cases y <;> cases z <;>
    simp [repRecKraus, repV, blkX, blkFlip, Matrix.mul_apply, Fintype.sum_prod_type]

theorem kc_rep : KComplete repRecKraus := by
  unfold KComplete
  ext ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, repRecKraus_apply', Fin.sum_univ_four,
    Fintype.sum_bool]
  cases x <;> cases y <;> cases z <;> cases x' <;> cases y' <;> cases z' <;>
    simp [blkFlip, Matrix.one_apply]

/-- `Rec_rep^{⊗k}` Kraus operators -/
noncomputable def Dk (k : ℕ) (s : Fin k → Fin 4) : Matrix (Bits k) (Fin k → Blk) ℂ :=
  Matrix.of fun y x => ∏ i, repRecKraus (s i) (y i) (x i)

/-- `V^{⊗k}` -/
noncomputable def Vk (k : ℕ) : Matrix (Fin k → Blk) (Bits k) ℂ :=
  Matrix.of fun y x => ∏ i, repV (y i) (x i)

def cw {k : ℕ} (x : Bits k) : Fin k → Blk := fun l => ((x l, x l), x l)

theorem Vk_apply (k : ℕ) (y : Fin k → Blk) (x : Bits k) : Vk k y x = if y = cw x then 1 else 0 := by
  simp only [Vk, Matrix.of_apply, repV]
  rw [Finset.prod_boole]
  simp [funext_iff, cw]

theorem recPow_eq (k : ℕ) : recPow k = krausMap (Dk k) := by
  unfold recPow
  exact piMap_krausMap (fun _ : Fin k => repRecKraus)

theorem encPow_eq (k : ℕ) : encPow k = conjChan (Vk k) := by
  unfold encPow
  rw [show (fun _ : Fin k => conjChan repV) = fun _ => krausMap (fun _ : Unit => repV) from
    funext fun _ => conjChan_eq_krausMap _]
  rw [piMap_krausMap (fun (_ : Fin k) (_ : Unit) => repV), krausMap_unique]
  rfl

theorem mul_Vk_apply {c : Type} (k : ℕ) (Q : Matrix c (Fin k → Blk) ℂ) (z : c) (x : Bits k) :
    (Q * Vk k) z x = Q z (cw x) := by
  simp only [Matrix.mul_apply, Vk_apply, mul_ite, mul_one, mul_zero]
  simp

theorem Vk_isom (k : ℕ) : (Vk k)ᴴ * Vk k = 1 := by
  ext x x'
  rw [mul_Vk_apply]
  simp only [Matrix.conjTranspose_apply, Vk_apply, Matrix.one_apply]
  by_cases h : x = x'
  · subst h; simp
  · have : ¬ cw x' = cw x := by
      intro h'; apply h; funext l; have := congrFun h' l; simp [cw] at this; exact this.symm
    rw [if_neg this, if_neg h, star_zero]


end W42

namespace W42

variable {n m : ℕ}

/-! ### Stage 1 is a contraction in diamond norm -/

lemma isChannel_recPow (k : ℕ) : IsChannel (recPow k) := by
  rw [recPow_eq]; exact isChannel_of _ (kc_pi (fun _ : Fin k => repRecKraus) (fun _ => kc_rep))

lemma isChannel_encPow (k : ℕ) : IsChannel (encPow k) := by
  rw [encPow_eq]; exact isChannel_conj _ (Vk_isom k)

lemma isChannel_reindex {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) : IsChannel (reindexChan e) := by
  rw [reindexChan_eq]; exact isChannel_conj _ (permMat_isom e)

lemma reindex_kron_comm {α β : Type} (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    reindexChan (Equiv.prodComm α β) (A ⊗ₖ B) = B ⊗ₖ A := by
  ext ⟨b, a⟩ ⟨b', a'⟩
  simp [reindexChan, kroneckerMap_apply, mul_comm]

lemma tensorMap_id_left_eq {X Y Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Λ : Superop Y Y') :
    tensorMap (idS X) Λ = reindexChan (Equiv.prodComm Y' X) ∘ₗ tensorMap Λ (idS X) ∘ₗ
      reindexChan (Equiv.prodComm X Y) := by
  apply superop_ext; intro u v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, single_kron, reindex_kron_comm, tensorMap_kron,
    tensorMap_kron, reindex_kron_comm]

lemma dnorm_tensor_id_left {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty X] (Λ₁ Λ₂ : Superop Y Y) (h1 : IsChannel Λ₁) (h2 : IsChannel Λ₂) :
    dnorm (tensorMap (idS X) Λ₁ - tensorMap (idS X) Λ₂) ≤ dnorm (Λ₁ - Λ₂) := by
  obtain ⟨-, -, -, -, -, l6, l7⟩ := lemma_1
  rw [tensorMap_id_left_eq, tensorMap_id_left_eq]
  refine (l6 _ _ _ _ (isChannel_reindex _) (isChannel_tensor h1 isChannel_idS)
    (isChannel_tensor h2 isChannel_idS) (isChannel_reindex _)).trans ?_
  rw [l7 Λ₁ Λ₂ X h1 h2]

lemma dnorm_stage1All (Λ₁ Λ₂ : Superop (Bits n × Bits m) (Bits n × Bits m))
    (h1 : IsChannel Λ₁) (h2 : IsChannel Λ₂) :
    dnorm (stage1All n m Λ₁ - stage1All n m Λ₂) ≤ dnorm (Λ₁ - Λ₂) := by
  obtain ⟨-, -, -, -, -, l6, -⟩ := lemma_1
  have e : ∀ Λ : Superop (Bits n × Bits m) (Bits n × Bits m), stage1All n m Λ =
      (tensorMap (recPow n) (recPow m) ∘ₗ reindexChan (eAll n m).symm) ∘ₗ
        tensorMap (idS ((Fin n → Bool × Bool) × (Fin m → Bool × Bool))) Λ ∘ₗ
          (reindexChan (eAll n m) ∘ₗ tensorMap (encPow n) (encPow m)) := fun Λ => rfl
  rw [e, e]
  refine (l6 _ _ _ _
    (isChannel_comp' (isChannel_tensor (isChannel_recPow n) (isChannel_recPow m))
      (isChannel_reindex _))
    (isChannel_tensor isChannel_idS h1) (isChannel_tensor isChannel_idS h2)
    (isChannel_comp' (isChannel_reindex _)
      (isChannel_tensor (isChannel_encPow n) (isChannel_encPow m)))).trans ?_
  exact dnorm_tensor_id_left Λ₁ Λ₂ h1 h2

/-! ### Mixtures of unitary channels -/

lemma herm_conj {α β : Type} [Fintype α] (A : Matrix β α ℂ) (ρ : Matrix α α ℂ)
    (hρ : ρ.IsHermitian) : (A * ρ * Aᴴ).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρ.eq,
    Matrix.mul_assoc]

lemma dnorm_conj_mix {ι α β : Type} [Fintype ι] [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (A B : ι → Matrix β α ℂ)
    (hA : ∀ i, (A i)ᴴ * A i = 1) (hB : ∀ i, (B i)ᴴ * B i = 1) (c : ι → ℝ) (hc0 : ∀ i, 0 ≤ c i)
    (hc : ∀ i (k : ℕ) (u : α × Fin k → ℂ), ∑ j, ‖u j‖ ^ 2 = 1 →
      vnorm ((A i ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u -
        (B i ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u) ≤ c i) :
    dnorm (∑ i, ((w i : ℝ) : ℂ) • conjChan (A i) - ∑ i, ((w i : ℝ) : ℂ) • conjChan (B i)) ≤
      ∑ i, w i * (2 * c i) := by
  apply dnorm_le _ _ (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by linarith [hc0 i]))
  intro k ρ hρ
  have hY : tensorMap (∑ i, ((w i : ℝ) : ℂ) • conjChan (A i) - ∑ i, ((w i : ℝ) : ℂ) • conjChan (B i))
      (idS (Fin k)) ρ = ∑ i, ((w i : ℝ) : ℂ) •
        ((A i ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * ρ * (A i ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ -
          (B i ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * ρ * (B i ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ) := by
    rw [tensor_sub2, tensorMap_sum_left, tensorMap_sum_left]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, tensor_conj_id, conjChan_apply]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [smul_sub]
  rw [hY]
  have hH : ∀ i, ((A i ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * ρ * (A i ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ -
      (B i ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * ρ *
        (B i ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ).IsHermitian :=
    fun i => (herm_conj _ _ hρ.1.isHermitian).sub (herm_conj _ _ hρ.1.isHermitian)
  refine le_trans (tn_sum_smul w hw _ hH) ?_
  apply Finset.sum_le_sum; intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  exact tn_conj_diff_le _ _ (isom_kron_one _ (hA i)) (isom_kron_one _ (hB i)) (c i)
    (fun u hu => hc i k u hu) ρ hρ

end W42

namespace W42

variable {n m : ℕ}

/-! ### Single-qubit Paulis -/

noncomputable def P1 (a : Fin 4) : Matrix Bool Bool ℂ :=
  if a = 0 then 1 else if a = 1 then pX else if a = 2 then pY else pZ

noncomputable def w1 (p : ℝ) (a : Fin 4) : ℝ := if a = 0 then 1 - p else p / 3

def isX (a : Fin 4) : Bool := decide (a = 1 ∨ a = 2)

noncomputable def c1 (a : Fin 4) (x : Bool) : ℂ :=
  if a = 2 then (if x then -Complex.I else Complex.I) else if a = 3 then (if x then -1 else 1) else 1

lemma P1_apply (a : Fin 4) (y x : Bool) : P1 a y x = if y = xor x (isX a) then c1 a x else 0 := by
  fin_cases a <;> cases y <;> cases x <;> simp [P1, pX, pY, pZ, c1, isX]

lemma norm_c1 (a : Fin 4) (x : Bool) : ‖c1 a x‖ = 1 := by
  fin_cases a <;> cases x <;> simp [c1]

lemma depol_sum (p : ℝ) : depol p = ∑ a : Fin 4, ((w1 p a : ℝ) : ℂ) • conjChan (P1 a) := by
  unfold depol
  rw [Fin.sum_univ_four]
  simp only [w1, P1, conjChan_one']
  simp only [Fin.isValue, if_true, show ¬ ((1 : Fin 4) = 0) from by decide,
    show ¬ ((2 : Fin 4) = 0) from by decide, show ¬ ((3 : Fin 4) = 0) from by decide,
    show ¬ ((2 : Fin 4) = 1) from by decide, show ¬ ((3 : Fin 4) = 1) from by decide,
    show ¬ ((3 : Fin 4) = 2) from by decide, if_false]
  have h1 : conjChan (1 : Matrix Bool Bool ℂ) = idS Bool := by
    apply LinearMap.ext; intro X; simp [conjChan_apply]
  rw [h1, smul_add, smul_add]
  abel

lemma depol_comp (p : ℝ) : depol p ∘ₗ depol p = depol (2 * p - 4 * p ^ 2 / 3) := by
  apply LinearMap.ext; intro X
  ext i j
  cases i <;> cases j <;>
  simp [depol, conjChan, Matrix.mul_apply, pX, pY, pZ, Matrix.conjTranspose_apply] <;>
  ring_nf <;> simp [Complex.I_sq] <;> ring_nf

lemma sum_w1 (p : ℝ) : ∑ a : Fin 4, w1 p a = 1 := by
  rw [Fin.sum_univ_four]; simp [w1]; ring

lemma sum_w1_noX (p : ℝ) : ∑ a : Fin 4, (if isX a = true then 0 else w1 p a) = 1 - 2 * p / 3 := by
  rw [Fin.sum_univ_four]; simp [w1, isX]; ring

lemma w1_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : Fin 4) : 0 ≤ w1 p a := by
  unfold w1; split_ifs <;> linarith

/-! ### Pauli strings -/

lemma piMap_conj {k : ℕ} (M : Fin k → Matrix Bool Bool ℂ) :
    piMap (fun i => conjChan (M i)) =
      conjChan (Matrix.of fun (y x : Bits k) => ∏ i, M i (y i) (x i)) := by
  have : (fun i : Fin k => conjChan (M i)) = fun i => krausMap (fun _ : Unit => M i) := by
    funext i; exact conjChan_eq_krausMap _
  rw [this, piMap_krausMap (fun i : Fin k => fun _ : Unit => M i), krausMap_unique]

noncomputable def PSm {k : ℕ} (s : Fin k → Fin 4) : Matrix (Bits k) (Bits k) ℂ :=
  Matrix.of fun y x => ∏ i, P1 (s i) (y i) (x i)

lemma piMap_depol {k : ℕ} (p : ℝ) :
    piMap (fun _ : Fin k => depol p) =
      ∑ s : Fin k → Fin 4, ((∏ i, w1 p (s i) : ℝ) : ℂ) • conjChan (PSm s) := by
  have : (fun _ : Fin k => depol p) =
      fun _ : Fin k => ∑ a : Fin 4, ((w1 p a : ℝ) : ℂ) • conjChan (P1 a) := by
    funext i; exact depol_sum p
  rw [this, piMap_sum (fun (_ : Fin k) (a : Fin 4) => ((w1 p a : ℝ) : ℂ))
    (fun (_ : Fin k) (a : Fin 4) => conjChan (P1 a))]
  apply Finset.sum_congr rfl; intro s _
  rw [piMap_conj (fun i => P1 (s i))]
  congr 1
  push_cast; rfl

noncomputable def wS (p : ℝ) (s : (Fin n → Fin 4) × (Fin m → Fin 4)) : ℝ :=
  (∏ i, w1 p (s.1 i)) * (∏ j, w1 p (s.2 j))

noncomputable def PS2 (s : (Fin n → Fin 4) × (Fin m → Fin 4)) :
    Matrix (Bits n × Bits m) (Bits n × Bits m) ℂ := PSm s.1 ⊗ₖ PSm s.2

lemma iidOn_depol (p : ℝ) : iidOn (depol p) n m =
    ∑ s : (Fin n → Fin 4) × (Fin m → Fin 4), ((wS p s : ℝ) : ℂ) • conjChan (PS2 s) := by
  unfold iidOn
  rw [piMap_depol (k := n), piMap_depol (k := m), tensorMap_sum_left, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro sI _
  rw [tensorMap_sum_right, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro sR _
  rw [smul_smul, PS2, conjChan_kron, wS]
  congr 1
  push_cast; ring

lemma iidOn_comp (A B : Superop Bool Bool) :
    iidOn A n m ∘ₗ iidOn B n m = iidOn (A ∘ₗ B) n m := by
  unfold iidOn
  rw [tensorMap_comp, ← piMap_comp, ← piMap_comp]

/-! ### Monomial structure of Pauli strings -/

def flipF {k : ℕ} (s : Fin k → Fin 4) (x : Bits k) : Bits k := fun i => xor (x i) (isX (s i))

lemma flipF_flipF {k : ℕ} (s : Fin k → Fin 4) (x : Bits k) : flipF s (flipF s x) = x := by
  funext i; simp [flipF]

def flipE {k : ℕ} (s : Fin k → Fin 4) : Bits k ≃ Bits k :=
  ⟨flipF s, flipF s, flipF_flipF s, flipF_flipF s⟩

noncomputable def cS {k : ℕ} (s : Fin k → Fin 4) (x : Bits k) : ℂ := ∏ i, c1 (s i) (x i)

lemma norm_cS {k : ℕ} (s : Fin k → Fin 4) (x : Bits k) : ‖cS s x‖ = 1 := by
  unfold cS; rw [norm_prod]; exact Finset.prod_eq_one fun i _ => norm_c1 _ _

lemma PSm_apply {k : ℕ} (s : Fin k → Fin 4) (y x : Bits k) :
    PSm s y x = if y = flipE s x then cS s x else 0 := by
  simp only [PSm, Matrix.of_apply, P1_apply]
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, true_implies]
  congr 1
  apply propext
  constructor
  · intro h; funext i; exact h i
  · intro h i; rw [h]; rfl

lemma PS2_apply (s : (Fin n → Fin 4) × (Fin m → Fin 4)) (y x : Bits n × Bits m) :
    PS2 s y x = if y = (Equiv.prodCongr (flipE s.1) (flipE s.2)) x then
      cS s.1 x.1 * cS s.2 x.2 else 0 := by
  unfold PS2
  rw [kroneckerMap_apply, PSm_apply, PSm_apply]
  rcases y with ⟨y1, y2⟩
  rcases x with ⟨x1, x2⟩
  simp only [Equiv.prodCongr_apply, Prod.map, Prod.mk.injEq]
  by_cases h1 : y1 = flipE s.1 x1 <;> by_cases h2 : y2 = flipE s.2 x2 <;> simp [h1, h2]

end W42

namespace W42

variable {n m : ℕ}

/-! ### Monomial matrices -/

lemma monomial_unitary {α : Type} [Fintype α] [DecidableEq α] (π : α ≃ α) (c : α → ℂ)
    (hc : ∀ x, ‖c x‖ = 1) (P : Matrix α α ℂ) (hP : ∀ y x, P y x = if y = π x then c x else 0) :
    Pᴴ * P = 1 := by
  ext x x'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hP, Matrix.one_apply]
  rw [Finset.sum_eq_single (π x)]
  · by_cases h : x = x'
    · subst h
      simp only [if_true]
      rw [Complex.star_def, Complex.conj_mul', hc]; simp
    · have : π x ≠ π x' := fun h' => h (π.injective h')
      simp [this, h]
  · intro b _ hb; simp [hb]
  · simp

lemma monomial_comm_bound {α R : Type} [Fintype α] [DecidableEq α] [Fintype R] [DecidableEq R]
    (π : α ≃ α) (c : α → ℂ) (hc : ∀ x, ‖c x‖ = 1) (P : Matrix α α ℂ)
    (hP : ∀ y x, P y x = if y = π x then c x else 0) (o : α → ℂ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ x, ‖o (π x) - o x‖ ≤ M) (u : α × R → ℂ) (hu : ∑ i, ‖u i‖ ^ 2 = 1) :
    vnorm (((diagonal o * P) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ u -
      ((P * diagonal o) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ u) ≤ M := by
  have hentry : ∀ y κ, (((diagonal o * P) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ u -
      ((P * diagonal o) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ u) (y, κ) =
        c (π.symm y) * (o y - o (π.symm y)) * u (π.symm y, κ) := by
    intro y κ
    rw [Pi.sub_apply, kron_one_mulVec, kron_one_mulVec, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single (π.symm y)]
    · simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, hP, Equiv.apply_symm_apply, if_true]
      ring
    · intro x _ hx
      have : y ≠ π x := fun h => hx (by rw [h, Equiv.symm_apply_apply])
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, hP, if_neg this]
      ring
    · simp
  unfold vnorm
  rw [← Real.sqrt_sq hM0]
  apply Real.sqrt_le_sqrt
  rw [Fintype.sum_prod_type]
  simp_rw [hentry]
  calc ∑ y, ∑ κ, ‖c (π.symm y) * (o y - o (π.symm y)) * u (π.symm y, κ)‖ ^ 2
      ≤ ∑ y, ∑ κ, M ^ 2 * ‖u (π.symm y, κ)‖ ^ 2 := by
        apply Finset.sum_le_sum; intro y _
        apply Finset.sum_le_sum; intro κ _
        rw [norm_mul, norm_mul, hc, one_mul, mul_pow]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have := hM (π.symm y)
        rw [Equiv.apply_symm_apply] at this
        exact pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = M ^ 2 * ∑ x, ∑ κ, ‖u (x, κ)‖ ^ 2 := by
        rw [Finset.mul_sum]
        rw [← Equiv.sum_comp π.symm.symm]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.mul_sum]
        simp
    _ = M ^ 2 := by rw [← Fintype.sum_prod_type', hu, mul_one]

/-! ### The fractional oracle -/

noncomputable def oF (f : Bits n → Bits m) (θ : ℝ) (xy : Bits n × Bits m) : ℂ :=
  Complex.exp (-(θ : ℂ) * Complex.I * (dotB (f xy.1) xy.2 : ℂ))

lemma fracU_eq (f : Bits n → Bits m) (θ : ℝ) : fracOracleU f θ = diagonal (oF f θ) := rfl

lemma oF_eq (f : Bits n → Bits m) (θ : ℝ) (z : Bits n × Bits m) :
    oF f θ z = Complex.exp (((-θ * (dotB (f z.1) z.2 : ℝ) : ℝ) : ℂ) * Complex.I) := by
  unfold oF; congr 1; push_cast; ring

lemma norm_oF (f : Bits n → Bits m) (θ : ℝ) (z : Bits n × Bits m) : ‖oF f θ z‖ = 1 := by
  rw [oF_eq]; exact Complex.norm_exp_ofReal_mul_I _

lemma dotB_le {k : ℕ} (a z : Bits k) : dotB a z ≤ k := by
  unfold dotB
  calc (Finset.univ.filter fun i => (a i && z i) = true).card ≤ Finset.univ.card :=
        Finset.card_filter_le _ _
    _ = k := by simp

lemma oF_diff (f : Bits n → Bits m) (θ : ℝ) (hθ : 0 ≤ θ) (y x : Bits n × Bits m) :
    ‖oF f θ y - oF f θ x‖ ≤ θ * m := by
  rw [oF_eq, oF_eq]
  set a : ℝ := -θ * (dotB (f y.1) y.2 : ℝ)
  set b : ℝ := -θ * (dotB (f x.1) x.2 : ℝ)
  have e : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs]
  have hy := dotB_le (f y.1) y.2
  have hx := dotB_le (f x.1) x.2
  have : a - b = θ * ((dotB (f x.1) x.2 : ℝ) - (dotB (f y.1) y.2 : ℝ)) := by
    simp only [a, b]; ring
  rw [this, abs_mul, abs_of_nonneg hθ]
  apply mul_le_mul_of_nonneg_left _ hθ
  rw [abs_le]
  have hy' : (dotB (f y.1) y.2 : ℝ) ≤ m := by exact_mod_cast hy
  have hx' : (dotB (f x.1) x.2 : ℝ) ≤ m := by exact_mod_cast hx
  have hy0 : (0 : ℝ) ≤ (dotB (f y.1) y.2 : ℝ) := Nat.cast_nonneg _
  have hx0 : (0 : ℝ) ≤ (dotB (f x.1) x.2 : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith

lemma fracU_unitary (f : Bits n → Bits m) (θ : ℝ) :
    (fracOracleU f θ)ᴴ * fracOracleU f θ = 1 := by
  rw [fracU_eq]
  apply diag_unitary
  intro z
  rw [Complex.star_def, Complex.conj_mul', norm_oF]; simp

end W42

namespace W42

variable {n m : ℕ}

/-! ### Weights of Pauli strings with an `X` component -/

def noXY (s : (Fin n → Fin 4) × (Fin m → Fin 4)) : Prop :=
  (∀ i, isX (s.1 i) = false) ∧ (∀ j, isX (s.2 j) = false)

noncomputable def Ms (θ : ℝ) (s : (Fin n → Fin 4) × (Fin m → Fin 4)) : ℝ :=
  if noXY s then 0 else θ * m

lemma flipE_noX {k : ℕ} (s : Fin k → Fin 4) (h : ∀ i, isX (s i) = false) (x : Bits k) :
    flipE s x = x := by
  funext i
  show xor (x i) (isX (s i)) = x i
  rw [h i]; simp

lemma oF_flip_bound (f : Bits n → Bits m) (θ : ℝ) (hθ : 0 ≤ θ)
    (s : (Fin n → Fin 4) × (Fin m → Fin 4)) (x : Bits n × Bits m) :
    ‖oF f θ ((Equiv.prodCongr (flipE s.1) (flipE s.2)) x) - oF f θ x‖ ≤ Ms θ s := by
  unfold Ms
  split_ifs with h
  · rw [Equiv.prodCongr_apply]
    have e1 : flipE s.1 x.1 = x.1 := flipE_noX _ h.1 _
    have e2 : flipE s.2 x.2 = x.2 := flipE_noX _ h.2 _
    simp [Prod.map, e1, e2]
  · exact oF_diff f θ hθ _ _

lemma Ms_nonneg (θ : ℝ) (hθ : 0 ≤ θ) (s : (Fin n → Fin 4) × (Fin m → Fin 4)) : 0 ≤ Ms θ s := by
  unfold Ms; split_ifs
  · exact le_refl _
  · positivity

lemma wS_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : (Fin n → Fin 4) × (Fin m → Fin 4)) :
    0 ≤ wS p s :=
  mul_nonneg (Finset.prod_nonneg fun i _ => w1_nonneg p hp0 hp1 _)
    (Finset.prod_nonneg fun i _ => w1_nonneg p hp0 hp1 _)

lemma sum_prod_w1 (p : ℝ) (k : ℕ) : ∑ s : Fin k → Fin 4, ∏ i, w1 p (s i) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin k) (a : Fin 4) => w1 p a)]
  simp [sum_w1]

lemma sum_wS (p : ℝ) : ∑ s, wS (n := n) (m := m) p s = 1 := by
  unfold wS
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_prod_w1, mul_one]
  exact sum_prod_w1 p n

lemma sum_prod_w1_noX (p : ℝ) (k : ℕ) :
    ∑ s : Fin k → Fin 4, (if (∀ i, isX (s i) = false) then ∏ i, w1 p (s i) else 0) =
      (1 - 2 * p / 3) ^ k := by
  have h : ∀ s : Fin k → Fin 4, (if (∀ i, isX (s i) = false) then ∏ i, w1 p (s i) else 0) =
      ∏ i, (if isX (s i) = true then 0 else w1 p (s i)) := by
    intro s
    have : (fun i => if isX (s i) = true then 0 else w1 p (s i)) =
        fun i => if isX (s i) = false then w1 p (s i) else 0 := by
      funext i; cases isX (s i) <;> simp
    rw [this, Finset.prod_ite_zero]
    simp
  simp_rw [h]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (a : Fin 4) => if isX a = true then 0 else w1 p a)]
  simp [sum_w1_noX]

lemma sum_wS_noXY (p : ℝ) :
    ∑ s, (if noXY s then wS (n := n) (m := m) p s else 0) = (1 - 2 * p / 3) ^ (n + m) := by
  unfold noXY wS
  rw [Fintype.sum_prod_type, pow_add, ← sum_prod_w1_noX p n, ← sum_prod_w1_noX p m,
    Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro sI _
  apply Finset.sum_congr rfl; intro sR _
  by_cases h1 : ∀ i, isX (sI i) = false <;> by_cases h2 : ∀ j, isX (sR j) = false <;>
    simp [h1, h2]

lemma sum_wS_Ms (p θ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : 0 ≤ θ) :
    ∑ s, wS (n := n) (m := m) p s * (2 * Ms θ s) ≤ 4 * m * (n + m) * p * θ / 3 := by
  have h1 : ∑ s, wS (n := n) (m := m) p s * (2 * Ms θ s) =
      2 * θ * m * (1 - ∑ s, (if noXY s then wS (n := n) (m := m) p s else 0)) := by
    rw [← sum_wS (n := n) (m := m) p, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s _
    unfold Ms; split_ifs <;> ring
  rw [h1, sum_wS_noXY]
  have hb := one_add_mul_le_pow (a := -(2 * p / 3)) (by linarith) (n + m)
  have hθm : 0 ≤ 2 * θ * m := by positivity
  push_cast at hb
  rw [show (1 : ℝ) + -(2 * p / 3) = 1 - 2 * p / 3 by ring] at hb
  have hk : 1 - (1 - 2 * p / 3) ^ (n + m) ≤ ((n : ℝ) + m) * (2 * p / 3) := by linarith
  have := mul_le_mul_of_nonneg_left hk hθm
  nlinarith

/-! ### Mixtures of unitaries as Kraus maps -/

lemma mix_kraus_gen {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α] (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (V : ι → Matrix α α ℂ) :
    ∑ i, ((c i : ℝ) : ℂ) • conjChan (V i) = krausMap (fun i => ((Real.sqrt (c i) : ℝ) : ℂ) • V i) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, conjChan_apply, krausMap_apply,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  apply Finset.sum_congr rfl; intro t _
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hc t)]

lemma kc_mix_gen {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α] (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hs : ∑ i, c i = 1) (V : ι → Matrix α α ℂ) (hV : ∀ i, (V i)ᴴ * V i = 1) :
    KComplete (fun i => ((Real.sqrt (c i) : ℝ) : ℂ) • V i) := by
  unfold KComplete
  have h1 : ∀ i, (((Real.sqrt (c i) : ℝ) : ℂ) • V i)ᴴ * (((Real.sqrt (c i) : ℝ) : ℂ) • V i) =
      ((c i : ℝ) : ℂ) • (1 : Matrix α α ℂ) := by
    intro i
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hV i, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hc i)]
  simp_rw [h1]
  rw [← Finset.sum_smul]
  have : (∑ i, ((c i : ℝ) : ℂ)) = 1 := by rw [← Complex.ofReal_sum, hs]; simp
  rw [this, one_smul]

end W42

namespace W42

theorem main48 {n m : ℕ} (f : Bits n → Bits m) (θ pθ : ℝ) (hθ : 0 ≤ θ) (hp0 : 0 ≤ pθ)
    (hp1 : pθ ≤ 1) :
    dnorm (stage1All n m (twoSidedFrac f θ pθ) -
        iidOn (dephase (4 * pθ / 3 * (1 - 2 * pθ / 3))) n m ∘ₗ fracOracle f θ) ≤
      4 * m * (n + m) * pθ * θ / 3 := by
  obtain ⟨-, -, -, -, -, l6, -⟩ := lemma_1
  have hDsum := iidOn_depol (n := n) (m := m) pθ
  have hPS2 : ∀ s : (Fin n → Fin 4) × (Fin m → Fin 4), (PS2 s)ᴴ * PS2 s = 1 := fun s =>
    monomial_unitary _ _ (fun x => by rw [norm_mul, norm_cS, norm_cS, one_mul]) _ (PS2_apply s)
  have hDc : IsChannel (iidOn (depol pθ) n m) := by
    rw [hDsum, mix_kraus_gen _ (wS_nonneg pθ hp0 hp1)]
    exact isChannel_of _ (kc_mix_gen _ (wS_nonneg pθ hp0 hp1) (sum_wS pθ) _ hPS2)
  have hOc : IsChannel (fracOracle f θ) := isChannel_conj _ (fracU_unitary f θ)
  -- the commutator of the oracle with the depolarizing layer
  have hOD : fracOracle f θ ∘ₗ iidOn (depol pθ) n m =
      ∑ s, ((wS pθ s : ℝ) : ℂ) • conjChan (fracOracleU f θ * PS2 s) := by
    rw [hDsum, comp_sum']
    apply Finset.sum_congr rfl; intro s _
    rw [comp_smul', fracOracle, conjChan_comp_conjChan]
  have hDO : iidOn (depol pθ) n m ∘ₗ fracOracle f θ =
      ∑ s, ((wS pθ s : ℝ) : ℂ) • conjChan (PS2 s * fracOracleU f θ) := by
    rw [hDsum, sum_comp']
    apply Finset.sum_congr rfl; intro s _
    rw [smul_comp', fracOracle, conjChan_comp_conjChan]
  have hmix : dnorm (fracOracle f θ ∘ₗ iidOn (depol pθ) n m - iidOn (depol pθ) n m ∘ₗ fracOracle f θ)
      ≤ ∑ s, wS (n := n) (m := m) pθ s * (2 * Ms θ s) := by
    rw [hOD, hDO]
    apply dnorm_conj_mix _ (wS_nonneg pθ hp0 hp1) _ _
      (fun s => isom_mul _ _ (fracU_unitary f θ) (hPS2 s))
      (fun s => isom_mul _ _ (hPS2 s) (fracU_unitary f θ)) _ (Ms_nonneg θ hθ)
    intro s k u hu
    rw [fracU_eq]
    exact monomial_comm_bound _ _ (fun x => by rw [norm_mul, norm_cS, norm_cS, one_mul]) _
      (PS2_apply s) (oF f θ) (Ms θ s) (Ms_nonneg θ hθ s) (oF_flip_bound f θ hθ s) u hu
  -- stage 1 maps the ideal reordering to the target
  have hp''0 : 0 ≤ 2 * pθ - 4 * pθ ^ 2 / 3 := by nlinarith
  have hp''1 : 2 * pθ - 4 * pθ ^ 2 / 3 ≤ 1 := by nlinarith [sq_nonneg (pθ - 3 / 4)]
  have hUmem : fracOracleU f θ ∈ Matrix.unitaryGroup (Bits n × Bits m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    exact fracU_unitary f θ
  have hUdiag : ∀ i j, i ≠ j → fracOracleU f θ i j = 0 := by
    intro i j hij; rw [fracU_eq]; exact Matrix.diagonal_apply_ne _ hij
  have htarget : iidOn (dephase (4 * pθ / 3 * (1 - 2 * pθ / 3))) n m ∘ₗ fracOracle f θ =
      stage1All n m (iidOn (depol pθ) n m ∘ₗ (iidOn (depol pθ) n m ∘ₗ fracOracle f θ)) := by
    rw [← LinearMap.comp_assoc, iidOn_comp, depol_comp]
    unfold fracOracle
    rw [corollary_8_2 n m (fracOracleU f θ) hUmem hUdiag _ hp''0 hp''1]
    congr 3
    ring
  have hTc : IsChannel (iidOn (depol pθ) n m ∘ₗ (iidOn (depol pθ) n m ∘ₗ fracOracle f θ)) :=
    isChannel_comp' hDc (isChannel_comp' hDc hOc)
  have h2Sc : IsChannel (twoSidedFrac f θ pθ) := isChannel_comp' hDc (isChannel_comp' hOc hDc)
  have hstep2 : dnorm (twoSidedFrac f θ pθ -
      iidOn (depol pθ) n m ∘ₗ (iidOn (depol pθ) n m ∘ₗ fracOracle f θ)) ≤
      dnorm (fracOracle f θ ∘ₗ iidOn (depol pθ) n m - iidOn (depol pθ) n m ∘ₗ fracOracle f θ) := by
    have := l6 (iidOn (depol pθ) n m) (fracOracle f θ ∘ₗ iidOn (depol pθ) n m)
      (iidOn (depol pθ) n m ∘ₗ fracOracle f θ) (idS (Bits n × Bits m)) hDc
      (isChannel_comp' hOc hDc) (isChannel_comp' hDc hOc) isChannel_idS
    unfold twoSidedFrac
    simpa only [LinearMap.comp_id] using this
  rw [htarget]
  calc dnorm (stage1All n m (twoSidedFrac f θ pθ) -
        stage1All n m (iidOn (depol pθ) n m ∘ₗ (iidOn (depol pθ) n m ∘ₗ fracOracle f θ)))
      ≤ dnorm (twoSidedFrac f θ pθ -
          iidOn (depol pθ) n m ∘ₗ (iidOn (depol pθ) n m ∘ₗ fracOracle f θ)) :=
        dnorm_stage1All _ _ h2Sc hTc
    _ ≤ _ := hstep2
    _ ≤ _ := hmix
    _ ≤ 4 * m * (n + m) * pθ * θ / 3 := sum_wS_Ms pθ θ hp0 hp1 hθ

end W42

/-- **Lemma 48** (Stage 1 on one two-sided i.i.d.-depolarizing fractional oracle query;
arXiv:2609.31596v1, Lemma 48, p. 98). For every `θ ≥ 0` and `p_θ ∈ [0, 1]`, applying stage 1 to the
two-sided i.i.d.-depolarizing fractional oracle `Õ_f(θ)` (H2) leaves an i.i.d.-dephasing fractional
oracle up to error `δ_frac`:
`‖Rec_rep^{⊗(n+m)} ∘ (Õ_f(θ) ⊗ I) ∘ Enc_rep^{⊗(n+m)} − (D^Z_q)^{⊗(n+m)} ∘ O_f(θ)‖⋄ ≤ δ_frac` (H9),
`δ_frac = 4m(n+m)p_θθ/3`, `q = (4p_θ/3)(1 − 2p_θ/3)` (H10). -/
theorem solution {n m : ℕ} (f : Bits n → Bits m) (θ pθ : ℝ) (hθ : 0 ≤ θ) (hp0 : 0 ≤ pθ)
    (hp1 : pθ ≤ 1) :
    dnorm (stage1All n m (twoSidedFrac f θ pθ) -
        iidOn (dephase (4 * pθ / 3 * (1 - 2 * pθ / 3))) n m ∘ₗ fracOracle f θ) ≤
      4 * m * (n + m) * pθ * θ / 3 :=
  W42.main48 f θ pθ hθ hp0 hp1
