-- Prove2me | solution 1 for RepGQML.commutant_block_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:41:44.228303+00:00
-- url     : https://prove2.me/submissions/6d7996a1-22ad-4ccb-813f-c3ba6d6da763

import Mathlib
import Definitions.hex_13.hex_a3.Def_RepGQML_commutant
import Definitions.hex_fc.hex_a6.Def_RepGQML_groupAlgebra
import Definitions.hex_c6.hex_26.Def_RepGQML_IsIrrepDecomposition

open RepGQML

namespace P2M_043dc715

open scoped TensorProduct

/-- Schur: an equivariant map between inequivalent irreducibles vanishes. -/
lemma schur_zero {G V V' : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
    [Module ℂ V'] (ρ : Representation ℂ G V) (σ : Representation ℂ G V')
    (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible) (hne : ¬ AreEquivalent ρ σ)
    (f : V →ₗ[ℂ] V') (hf : ∀ g v, f (ρ g v) = σ g (f v)) : f = 0 := by
  have := hρ
  have := hσ
  let F : Representation.IntertwiningMap ρ σ := f.intertwiningMap_of_isIntertwiningMap ρ σ hf
  rcases Representation.IsIrreducible.bijective_or_eq_zero F with hb | h0
  · exact absurd ⟨f, fun g => by ext v; exact hf g v, hb⟩ hne
  · have : F.toLinearMap = 0 := by rw [h0]; rfl
    exact this

lemma tensor_decomp {ι V' : Type*} [Fintype ι] [AddCommGroup V'] [Module ℂ V']
    {E : Type*} [AddCommGroup E] [Module ℂ E] (b : Module.Basis ι ℂ E) (y : E ⊗[ℂ] V') :
    y = ∑ i, b i ⊗ₜ ((TensorProduct.lid ℂ V').toLinearMap ∘ₗ
      TensorProduct.map (b.coord i) LinearMap.id) y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul x v =>
    have h : ∀ i, b i ⊗ₜ[ℂ] ((TensorProduct.lid ℂ V').toLinearMap ∘ₗ
        TensorProduct.map (b.coord i) LinearMap.id) (x ⊗ₜ[ℂ] v) = (b.repr x i • b i) ⊗ₜ[ℂ] v := by
      intro i
      rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
        TensorProduct.lid_tmul, LinearMap.id_apply, Module.Basis.coord_apply,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [Finset.sum_congr rfl (fun i _ => h i), ← TensorProduct.sum_tmul, b.sum_repr]
  | add x y hx hy =>
    have h : ∀ i, b i ⊗ₜ[ℂ] ((TensorProduct.lid ℂ V').toLinearMap ∘ₗ
        TensorProduct.map (b.coord i) LinearMap.id) (x + y) =
        b i ⊗ₜ[ℂ] ((TensorProduct.lid ℂ V').toLinearMap ∘ₗ
        TensorProduct.map (b.coord i) LinearMap.id) x +
        b i ⊗ₜ[ℂ] ((TensorProduct.lid ℂ V').toLinearMap ∘ₗ
        TensorProduct.map (b.coord i) LinearMap.id) y := by
      intro i
      rw [map_add, TensorProduct.tmul_add]
    rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, ← hx, ← hy]

lemma coord_comm {ι V' : Type*} [AddCommGroup V'] [Module ℂ V']
    {E : Type*} [AddCommGroup E] [Module ℂ E] (b : Module.Basis ι ℂ E) (i : ι)
    (s : V' →ₗ[ℂ] V') (y : E ⊗[ℂ] V') :
    ((TensorProduct.lid ℂ V').toLinearMap ∘ₗ TensorProduct.map (b.coord i) LinearMap.id)
      (TensorProduct.map LinearMap.id s y) =
    s (((TensorProduct.lid ℂ V').toLinearMap ∘ₗ TensorProduct.map (b.coord i) LinearMap.id) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul x v => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem no_mixing' {G V V' : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
    [Module ℂ V'] (ρ : Representation ℂ G V) (σ : Representation ℂ G V')
    (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible) (hne : ¬ AreEquivalent ρ σ) (m m' : ℕ)
    (T : EuclideanSpace ℂ (Fin m) ⊗[ℂ] V →ₗ[ℂ] EuclideanSpace ℂ (Fin m') ⊗[ℂ] V')
    (hT : ∀ g : G, T ∘ₗ TensorProduct.map LinearMap.id (ρ g) =
      TensorProduct.map LinearMap.id (σ g) ∘ₗ T) :
    T = 0 := by
  let b := (EuclideanSpace.basisFun (Fin m') ℂ).toBasis
  apply TensorProduct.ext'
  intro x v
  rw [LinearMap.zero_apply, tensor_decomp b (T (x ⊗ₜ v))]
  apply Finset.sum_eq_zero
  intro i _
  let L : EuclideanSpace ℂ (Fin m') ⊗[ℂ] V' →ₗ[ℂ] V' :=
    (TensorProduct.lid ℂ V').toLinearMap ∘ₗ TensorProduct.map (b.coord i) LinearMap.id
  let f : V →ₗ[ℂ] V' := L ∘ₗ T ∘ₗ TensorProduct.mk ℂ _ V x
  have hf : ∀ g v, f (ρ g v) = σ g (f v) := by
    intro g w
    have h1 : T (x ⊗ₜ ρ g w) = TensorProduct.map LinearMap.id (σ g) (T (x ⊗ₜ w)) := by
      have := LinearMap.congr_fun (hT g) (x ⊗ₜ w)
      simpa using this
    simp only [f, LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply]
    rw [h1]
    exact coord_comm b i (σ g) _
  have hf0 := schur_zero ρ σ hρ hσ hne f hf
  have : L (T (x ⊗ₜ v)) = 0 := by
    have := LinearMap.congr_fun hf0 v
    simpa [f] using this
  change b i ⊗ₜ L (T (x ⊗ₜ v)) = 0
  rw [this, TensorProduct.tmul_zero]

lemma single_of_supp {ι : Type*} [DecidableEq ι] {M : ι → Type*} [∀ i, Zero (M i)]
    (f : ∀ i, M i) (l : ι) (hf : ∀ j, j ≠ l → f j = 0) : Pi.single l (f l) = f := by
  funext j
  by_cases hj : j = l
  · subst hj; simp
  · rw [Pi.single_eq_of_ne hj, hf j hj]

end P2M_043dc715

open scoped TensorProduct in
theorem solution {G H K : Type*} [Group G] [AddCommGroup H] [Module ℂ H] [Fintype K]
    {U : Representation ℂ G H} {m : K → ℕ} {V : K → Type*} [∀ k, NormedAddCommGroup (V k)]
    [∀ k, InnerProductSpace ℂ (V k)] {ρ : ∀ k, Representation ℂ G (V k)}
    {Φ : H ≃ₗ[ℂ] IrrepSum m V} (hΦ : IsIrrepDecomposition U m V ρ Φ)
    (T : Module.End ℂ H) (hT : T ∈ commutant (groupAlgebra U)) (l : K) (x : H)
    (hx : ∀ j, j ≠ l → Φ x j = 0) (k : K) (hk : k ≠ l) :
    Φ (T x) k = 0 := by
  classical
  have hTU : ∀ g : G, ∀ y : H, T (U g y) = U g (T y) := by
    intro g y
    have hmem : U g ∈ (groupAlgebra U : Set (Module.End ℂ H)) :=
      Algebra.subset_adjoin (Set.mem_range_self g)
    have hc := (Subalgebra.mem_centralizer_iff ℂ).mp hT (U g) hmem
    have := LinearMap.congr_fun hc y
    rw [Module.End.mul_apply, Module.End.mul_apply] at this
    exact this.symm
  obtain ⟨incl, hincl⟩ : ∃ incl : (EuclideanSpace ℂ (Fin (m l)) ⊗[ℂ] V l) →ₗ[ℂ] IrrepSum m V,
      ∀ (y : EuclideanSpace ℂ (Fin (m l)) ⊗[ℂ] V l) (j : K),
        (incl y) j = Pi.single (M := fun j => EuclideanSpace ℂ (Fin (m j)) ⊗[ℂ] V j) l y j :=
    ⟨(WithLp.linearEquiv 2 ℂ (∀ j, EuclideanSpace ℂ (Fin (m j)) ⊗[ℂ] V j)).symm.toLinearMap ∘ₗ
      LinearMap.single ℂ (fun j => EuclideanSpace ℂ (Fin (m j)) ⊗[ℂ] V j) l, fun y j => rfl⟩
  obtain ⟨S, hSapp⟩ : ∃ S : (EuclideanSpace ℂ (Fin (m l)) ⊗[ℂ] V l) →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] V k), ∀ y, S y = Φ (T (Φ.symm (incl y))) k :=
    ⟨(LinearMap.proj k ∘ₗ
      (WithLp.linearEquiv 2 ℂ (∀ j, EuclideanSpace ℂ (Fin (m j)) ⊗[ℂ] V j)).toLinearMap) ∘ₗ
      Φ.toLinearMap ∘ₗ T ∘ₗ Φ.symm.toLinearMap ∘ₗ incl, fun y => rfl⟩
  have h1 : ∀ (g : G) (y : EuclideanSpace ℂ (Fin (m l)) ⊗[ℂ] V l),
      Φ.symm (incl (TensorProduct.map LinearMap.id (ρ l g) y)) = U g (Φ.symm (incl y)) := by
    intro g y
    apply Φ.injective
    rw [LinearEquiv.apply_symm_apply]
    apply PiLp.ext
    intro j
    rw [hΦ.intertwines, LinearEquiv.apply_symm_apply, hincl, hincl]
    by_cases hj : j = l
    · subst hj
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, map_zero]
  have hS : ∀ g : G, S ∘ₗ TensorProduct.map LinearMap.id (ρ l g) =
      TensorProduct.map LinearMap.id (ρ k g) ∘ₗ S := by
    intro g
    apply LinearMap.ext
    intro y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hSapp, hSapp, h1, hTU, hΦ.intertwines]
  have hS0 : S = 0 := P2M_043dc715.no_mixing' (ρ l) (ρ k) (hΦ.irreducible l) (hΦ.irreducible k)
    (hΦ.inequivalent l k (Ne.symm hk)) (m l) (m k) S hS
  have hxincl : Φ.symm (incl (Φ x l)) = x := by
    apply Φ.injective
    rw [LinearEquiv.apply_symm_apply]
    apply PiLp.ext
    intro j
    rw [hincl]
    exact congrFun (P2M_043dc715.single_of_supp (fun j => Φ x j) l (fun j hj => hx j hj)) j
  have := LinearMap.congr_fun hS0 (Φ x l)
  rw [hSapp, hxincl, LinearMap.zero_apply] at this
  exact this
