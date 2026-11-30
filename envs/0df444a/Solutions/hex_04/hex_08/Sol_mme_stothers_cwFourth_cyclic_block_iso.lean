-- Prove2me | solution 1 for mme_stothers_cwFourth_cyclic_block_iso
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-09-02T22:10:31.326657+00:00
-- url     : https://prove2.me/submissions/645984b8-b1cc-4875-94ef-a1844d68d88b

import Mathlib.Tactic
import Definitions.hex_39.hex_bd.Def_mme_stothers_oriented_cyclic_classes
import Definitions.hex_e9.hex_3c.Def_mme_TypeGrading_kron
import Definitions.hex_b4.hex_88.Def_mme_TypeGrading_permutation

open MME PiTensorProduct TensorProduct Module BigOperators

universe u

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

namespace MME.StothersFourth.NumericM5

private theorem piMap_map_apply_fin3
    {K : Type u} [Field K]
    {V W U : Fin 3 → Type u}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
    (f : ∀ i, V i →ₗ[K] W i) (g : ∀ i, W i →ₗ[K] U i)
    (x : PiTensorProduct K V) :
    PiTensorProduct.map g (PiTensorProduct.map f x) =
      PiTensorProduct.map (fun i ↦ (g i).comp (f i)) x := by
  exact (LinearMap.congr_fun
    (PiTensorProduct.map_comp (f := f) (g := g)) x).symm

private noncomputable def cwSwapToBase
    (K : Type u) [Field K] (q : ℕ) :
    ∀ i : Fin 3,
      CWSpace K q (swapFirstTwoPerm.symm i) →ₗ[K] CWSpace K q i :=
  fun ⟨i, hi⟩ ↦ by
    match i, hi with
    | 0, _ =>
        change (Fin (q + 2) → K) →ₗ[K] (Fin (q + 2) → K)
        exact LinearMap.id
    | 1, _ =>
        change (Fin (q + 2) → K) →ₗ[K] (Fin (q + 2) → K)
        exact LinearMap.id
    | 2, _ =>
        change (Fin (q + 2) → K) →ₗ[K] (Fin (q + 2) → K)
        exact LinearMap.id
    | i + 3, h => exact absurd h (by omega)

private noncomputable def cwBaseToSwap
    (K : Type u) [Field K] (q : ℕ) :
    ∀ i : Fin 3,
      CWSpace K q i →ₗ[K] CWSpace K q (swapFirstTwoPerm.symm i) :=
  fun ⟨i, hi⟩ ↦ by
    match i, hi with
    | 0, _ =>
        change (Fin (q + 2) → K) →ₗ[K] (Fin (q + 2) → K)
        exact LinearMap.id
    | 1, _ =>
        change (Fin (q + 2) → K) →ₗ[K] (Fin (q + 2) → K)
        exact LinearMap.id
    | 2, _ =>
        change (Fin (q + 2) → K) →ₗ[K] (Fin (q + 2) → K)
        exact LinearMap.id
    | i + 3, h => exact absurd h (by omega)

private theorem cwSwapToBase_monom
    (K : Type u) [Field K] (q : ℕ) (a b c : Fin (q + 2)) :
    PiTensorProduct.map (cwSwapToBase K q)
      ((PiTensorProduct.reindex K (CWSpace K q) swapFirstTwoPerm)
        (CWMonom K q a b c)) = CWMonom K q b a c := by
  unfold CWMonom
  rw [PiTensorProduct.reindex_tprod, PiTensorProduct.map_tprod]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem cwSwapToBase_tensor
    (K : Type u) [Field K] (q : ℕ) :
    PiTensorProduct.map (cwSwapToBase K q)
      ((PiTensorProduct.reindex K (CWSpace K q) swapFirstTwoPerm)
        (CWTensor K q)) = CWTensor K q := by
  unfold CWTensor
  simp only [map_add, map_sum, cwSwapToBase_monom]
  let O : Fin (q + 2) := ⟨0, by omega⟩
  have hsum :
      (∑ i : Fin q,
        let M : Fin (q + 2) := ⟨i.val + 1, by omega⟩
        CWMonom K q M O M + CWMonom K q O M M +
          CWMonom K q M M O) =
      ∑ i : Fin q,
        let M : Fin (q + 2) := ⟨i.val + 1, by omega⟩
        CWMonom K q O M M + CWMonom K q M O M +
          CWMonom K q M M O := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp
    abel
  rw [hsum]
  abel

private noncomputable def cwSquareSwapToBase
    (K : Type u) [Field K] (q : ℕ) : ∀ i : Fin 3,
    ((TensorObj.kron (CWObj K q) (CWObj K q)).V
      (swapFirstTwoPerm.symm i)) →ₗ[K]
    ((TensorObj.kron (CWObj K q) (CWObj K q)).V i) :=
  fun i ↦ TensorProduct.map
    (cwSwapToBase K q i) (cwSwapToBase K q i)

private noncomputable def cwSquareBaseToSwap
    (K : Type u) [Field K] (q : ℕ) : ∀ i : Fin 3,
    ((TensorObj.kron (CWObj K q) (CWObj K q)).V i) →ₗ[K]
    ((TensorObj.kron (CWObj K q) (CWObj K q)).V
      (swapFirstTwoPerm.symm i)) :=
  fun i ↦ TensorProduct.map
    (cwBaseToSwap K q i) (cwBaseToSwap K q i)

private theorem cwSquareSwapToBase_tensor
    (K : Type u) [Field K] (q : ℕ) :
    PiTensorProduct.map (cwSquareSwapToBase K q)
      ((PiTensorProduct.reindex K
        (TensorObj.kron (CWObj K q) (CWObj K q)).V
        swapFirstTwoPerm)
        (TensorObj.kron (CWObj K q) (CWObj K q)).t) =
      (TensorObj.kron (CWObj K q) (CWObj K q)).t := by
  change PiTensorProduct.map (cwSquareSwapToBase K q)
      ((PiTensorProduct.reindex K
        (fun i ↦ CWSpace K q i ⊗[K] CWSpace K q i)
        swapFirstTwoPerm)
        (interchange (CWTensor K q) (CWTensor K q))) =
      interchange (CWTensor K q) (CWTensor K q)
  rw [reindex_interchange]
  change PiTensorProduct.map
      (fun i ↦ TensorProduct.map
        (cwSwapToBase K q i) (cwSwapToBase K q i))
      (interchange
        ((PiTensorProduct.reindex K (CWSpace K q) swapFirstTwoPerm)
          (CWTensor K q))
        ((PiTensorProduct.reindex K (CWSpace K q) swapFirstTwoPerm)
          (CWTensor K q))) = _
  rw [TensorObj.TypeGrading.kronMap_interchange,
    cwSwapToBase_tensor]

private noncomputable def cwFourthSwapToBase
    (K : Type u) [Field K] (q : ℕ) : ∀ i : Fin 3,
    (cwFourthObj K q).V (swapFirstTwoPerm.symm i) →ₗ[K]
      (cwFourthObj K q).V i :=
  fun i ↦ TensorProduct.map
    (cwSquareSwapToBase K q i) (cwSquareSwapToBase K q i)

private noncomputable def cwFourthBaseToSwap
    (K : Type u) [Field K] (q : ℕ) : ∀ i : Fin 3,
    (cwFourthObj K q).V i →ₗ[K]
      (cwFourthObj K q).V (swapFirstTwoPerm.symm i) :=
  fun i ↦ TensorProduct.map
    (cwSquareBaseToSwap K q i) (cwSquareBaseToSwap K q i)

private theorem cwFourthSwapToBase_tensor
    (K : Type u) [Field K] (q : ℕ) :
    PiTensorProduct.map (cwFourthSwapToBase K q)
      ((PiTensorProduct.reindex K (cwFourthObj K q).V
        swapFirstTwoPerm) (cwFourthObj K q).t) =
      (cwFourthObj K q).t := by
  change PiTensorProduct.map (cwFourthSwapToBase K q)
      ((PiTensorProduct.reindex K
        (fun i ↦
          (TensorObj.kron (CWObj K q) (CWObj K q)).V i ⊗[K]
          (TensorObj.kron (CWObj K q) (CWObj K q)).V i)
        swapFirstTwoPerm)
        (interchange
          (TensorObj.kron (CWObj K q) (CWObj K q)).t
          (TensorObj.kron (CWObj K q) (CWObj K q)).t)) =
      interchange
        (TensorObj.kron (CWObj K q) (CWObj K q)).t
        (TensorObj.kron (CWObj K q) (CWObj K q)).t
  rw [reindex_interchange]
  change PiTensorProduct.map
      (fun i ↦ TensorProduct.map
        (cwSquareSwapToBase K q i) (cwSquareSwapToBase K q i))
      (interchange
        ((PiTensorProduct.reindex K
          (TensorObj.kron (CWObj K q) (CWObj K q)).V
          swapFirstTwoPerm)
          (TensorObj.kron (CWObj K q) (CWObj K q)).t)
        ((PiTensorProduct.reindex K
          (TensorObj.kron (CWObj K q) (CWObj K q)).V
          swapFirstTwoPerm)
          (TensorObj.kron (CWObj K q) (CWObj K q)).t)) = _
  rw [TensorObj.TypeGrading.kronMap_interchange,
    cwSquareSwapToBase_tensor]

private theorem cwSquareSwapToBase_basis
    (K : Type u) [Field K] (q : ℕ) (i : Fin 3)
    (p : Fin (q + 2) × Fin (q + 2)) :
    cwSquareSwapToBase K q i
        (cwSquareCanonicalBasis K q (swapFirstTwoPerm.symm i) p) =
      cwSquareCanonicalBasis K q i p := by
  rcases p with ⟨a, b⟩
  fin_cases i <;>
    simp [swapFirstTwoPerm, cwSquareSwapToBase,
      cwSwapToBase, cwSquareCanonicalBasis] <;>
    exact LinearMap.congr_fun
      (TensorProduct.map_id (R := K)
        (M := Fin (q + 2) → K) (N := Fin (q + 2) → K)) _

private theorem cwSquareBaseToSwap_basis
    (K : Type u) [Field K] (q : ℕ) (i : Fin 3)
    (p : Fin (q + 2) × Fin (q + 2)) :
    cwSquareBaseToSwap K q i (cwSquareCanonicalBasis K q i p) =
      cwSquareCanonicalBasis K q (swapFirstTwoPerm.symm i) p := by
  rcases p with ⟨a, b⟩
  fin_cases i <;>
    simp [swapFirstTwoPerm, cwSquareBaseToSwap,
      cwBaseToSwap, cwSquareCanonicalBasis] <;>
    exact LinearMap.congr_fun
      (TensorProduct.map_id (R := K)
        (M := Fin (q + 2) → K) (N := Fin (q + 2) → K)) _

private theorem cwFourthSwapToBase_basis
    (K : Type u) [Field K] (q : ℕ) (i : Fin 3)
    (p :
      (Fin (q + 2) × Fin (q + 2)) ×
      (Fin (q + 2) × Fin (q + 2))) :
    cwFourthSwapToBase K q i
        (cwFourthCanonicalBasis K q (swapFirstTwoPerm.symm i) p) =
      cwFourthCanonicalBasis K q i p := by
  rcases p with ⟨p, r⟩
  change TensorProduct.map
      (cwSquareSwapToBase K q i) (cwSquareSwapToBase K q i)
      ((Module.Basis.tensorProduct
        (cwSquareCanonicalBasis K q (swapFirstTwoPerm.symm i))
        (cwSquareCanonicalBasis K q (swapFirstTwoPerm.symm i))) (p, r)) = _
  rw [Module.Basis.tensorProduct_apply, TensorProduct.map_tmul,
    cwSquareSwapToBase_basis, cwSquareSwapToBase_basis]
  change
    (cwSquareCanonicalBasis K q i) p ⊗ₜ[K]
        (cwSquareCanonicalBasis K q i) r =
      (Module.Basis.tensorProduct
        (cwSquareCanonicalBasis K q i)
        (cwSquareCanonicalBasis K q i)) (p, r)
  rw [Module.Basis.tensorProduct_apply]

private theorem cwFourthBaseToSwap_basis
    (K : Type u) [Field K] (q : ℕ) (i : Fin 3)
    (p :
      (Fin (q + 2) × Fin (q + 2)) ×
      (Fin (q + 2) × Fin (q + 2))) :
    cwFourthBaseToSwap K q i
        (cwFourthCanonicalBasis K q i p) =
      cwFourthCanonicalBasis K q (swapFirstTwoPerm.symm i) p := by
  rcases p with ⟨p, r⟩
  change TensorProduct.map
      (cwSquareBaseToSwap K q i) (cwSquareBaseToSwap K q i)
      ((Module.Basis.tensorProduct
        (cwSquareCanonicalBasis K q i)
        (cwSquareCanonicalBasis K q i)) (p, r)) = _
  rw [Module.Basis.tensorProduct_apply, TensorProduct.map_tmul,
    cwSquareBaseToSwap_basis, cwSquareBaseToSwap_basis]
  change
    (cwSquareCanonicalBasis K q (swapFirstTwoPerm.symm i)) p ⊗ₜ[K]
        (cwSquareCanonicalBasis K q (swapFirstTwoPerm.symm i)) r =
      (Module.Basis.tensorProduct
        (cwSquareCanonicalBasis K q (swapFirstTwoPerm.symm i))
        (cwSquareCanonicalBasis K q (swapFirstTwoPerm.symm i))) (p, r)
  rw [Module.Basis.tensorProduct_apply]

private theorem cwFourthSwapToBase_mem_grade
    (K : Type u) [Field K] (q : ℕ) (i : Fin 3) (a : Fin 9)
    (x : (cwFourthObj K q).V (swapFirstTwoPerm.symm i))
    (hx : x ∈ (cwFourthCanonicalGrading K q).classOf
      (swapFirstTwoPerm.symm i) a) :
    cwFourthSwapToBase K q i x ∈
      (cwFourthCanonicalGrading K q).classOf i a := by
  change x ∈ cwBasisGrade
      (cwFourthCanonicalBasis K q (swapFirstTwoPerm.symm i))
      (cwFourthPairGrade q) a at hx
  change cwFourthSwapToBase K q i x ∈ cwBasisGrade
      (cwFourthCanonicalBasis K q i) (cwFourthPairGrade q) a
  unfold cwBasisGrade at hx ⊢
  refine Submodule.span_induction
    (p := fun y _ ↦ cwFourthSwapToBase K q i y ∈
      Submodule.span K
        (cwFourthCanonicalBasis K q i ''
          {p | cwFourthPairGrade q p = a}))
    ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with ⟨p, hp, rfl⟩
    rw [cwFourthSwapToBase_basis]
    exact Submodule.subset_span ⟨p, hp, rfl⟩
  · simp
  · intro y z hy hz hy' hz'
    simpa using Submodule.add_mem _ hy' hz'
  · intro c y hy hy'
    simpa using Submodule.smul_mem _ c hy'

private theorem cwFourthBaseToSwap_mem_grade
    (K : Type u) [Field K] (q : ℕ) (i : Fin 3) (a : Fin 9)
    (x : (cwFourthObj K q).V i)
    (hx : x ∈ (cwFourthCanonicalGrading K q).classOf i a) :
    cwFourthBaseToSwap K q i x ∈
      (cwFourthCanonicalGrading K q).classOf
        (swapFirstTwoPerm.symm i) a := by
  change x ∈ cwBasisGrade
      (cwFourthCanonicalBasis K q i) (cwFourthPairGrade q) a at hx
  change cwFourthBaseToSwap K q i x ∈ cwBasisGrade
      (cwFourthCanonicalBasis K q (swapFirstTwoPerm.symm i))
      (cwFourthPairGrade q) a
  unfold cwBasisGrade at hx ⊢
  refine Submodule.span_induction
    (p := fun y _ ↦ cwFourthBaseToSwap K q i y ∈
      Submodule.span K
        (cwFourthCanonicalBasis K q (swapFirstTwoPerm.symm i) ''
          {p | cwFourthPairGrade q p = a}))
    ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with ⟨p, hp, rfl⟩
    rw [cwFourthBaseToSwap_basis]
    exact Submodule.subset_span ⟨p, hp, rfl⟩
  · simp
  · intro y z hy hz hy' hz'
    simpa using Submodule.add_mem _ hy' hz'
  · intro c y hy hy'
    simpa using Submodule.smul_mem _ c hy'

private theorem cwFourthBaseToSwap_comp_swapToBase
    (K : Type u) [Field K] (q : ℕ) (i : Fin 3) :
    (cwFourthBaseToSwap K q i).comp (cwFourthSwapToBase K q i) =
      LinearMap.id := by
  let b := cwFourthCanonicalBasis K q (swapFirstTwoPerm.symm i)
  refine b.ext ?_
  intro p
  change cwFourthBaseToSwap K q i
      (cwFourthSwapToBase K q i (b p)) = b p
  rw [cwFourthSwapToBase_basis, cwFourthBaseToSwap_basis]

private noncomputable def fourthBlockSwapToBase
    {K : Type u} [Field K] (q : ℕ) (ρ : Fin 3 → Fin 9) : ∀ i : Fin 3,
    (cwFourthCanonicalGrading K q).classOf
        (swapFirstTwoPerm.symm i) (ρ (swapFirstTwoPerm.symm i)) →ₗ[K]
      (cwFourthCanonicalGrading K q).classOf i
        (fixedModeRelabel swapFirstTwoPerm ρ i) :=
  fun i ↦ LinearMap.codRestrict _
    ((cwFourthSwapToBase K q i).comp
      ((cwFourthCanonicalGrading K q).classOf
        (swapFirstTwoPerm.symm i) (ρ (swapFirstTwoPerm.symm i))).subtype)
    (fun x ↦ by
      change cwFourthSwapToBase K q i x.1 ∈
        (cwFourthCanonicalGrading K q).classOf i
          (fixedModeRelabel swapFirstTwoPerm ρ i)
      simpa [fixedModeRelabel] using
        (cwFourthSwapToBase_mem_grade K q i
          (ρ (swapFirstTwoPerm.symm i)) x.1 x.2))

private noncomputable def fourthBlockBaseToSwap
    {K : Type u} [Field K] (q : ℕ) (ρ : Fin 3 → Fin 9) : ∀ i : Fin 3,
    (cwFourthCanonicalGrading K q).classOf i
        (fixedModeRelabel swapFirstTwoPerm ρ i) →ₗ[K]
      (cwFourthCanonicalGrading K q).classOf
        (swapFirstTwoPerm.symm i) (ρ (swapFirstTwoPerm.symm i)) :=
  fun i ↦ LinearMap.codRestrict _
    ((cwFourthBaseToSwap K q i).comp
      ((cwFourthCanonicalGrading K q).classOf i
        (fixedModeRelabel swapFirstTwoPerm ρ i)).subtype)
    (fun x ↦ by
      apply cwFourthBaseToSwap_mem_grade K q i
        (ρ (swapFirstTwoPerm.symm i)) x.1
      exact x.2)

private theorem fourthBlockSwapToBase_blockProj
    {K : Type u} [Field K] (q : ℕ) (ρ : Fin 3 → Fin 9)
    (i : Fin 3) :
    (fourthBlockSwapToBase q ρ i).comp
        ((cwFourthCanonicalGrading K q).blockProj
          (swapFirstTwoPerm.symm i) (ρ (swapFirstTwoPerm.symm i))) =
      ((cwFourthCanonicalGrading K q).blockProj i
        (fixedModeRelabel swapFirstTwoPerm ρ i)).comp
        (cwFourthSwapToBase K q i) := by
  let b := cwFourthCanonicalBasis K q (swapFirstTwoPerm.symm i)
  refine b.ext ?_
  intro p
  change fourthBlockSwapToBase q ρ i
        ((cwFourthCanonicalGrading K q).blockProj
          (swapFirstTwoPerm.symm i) (ρ (swapFirstTwoPerm.symm i)) (b p)) =
      (cwFourthCanonicalGrading K q).blockProj i
        (fixedModeRelabel swapFirstTwoPerm ρ i)
        (cwFourthSwapToBase K q i (b p))
  by_cases hp : cwFourthPairGrade q p =
      ρ (swapFirstTwoPerm.symm i)
  · have hs : b p ∈ (cwFourthCanonicalGrading K q).classOf
        (swapFirstTwoPerm.symm i) (ρ (swapFirstTwoPerm.symm i)) :=
      Submodule.subset_span ⟨p, hp, rfl⟩
    have ht0 := cwFourthSwapToBase_mem_grade K q i
      (ρ (swapFirstTwoPerm.symm i)) (b p) hs
    have ht : cwFourthSwapToBase K q i (b p) ∈
        (cwFourthCanonicalGrading K q).classOf i
          (fixedModeRelabel swapFirstTwoPerm ρ i) := by
      simpa [fixedModeRelabel] using ht0
    rw [TensorObj.TypeGrading.blockProj_apply_mem _ _ _ _ hs,
      TensorObj.TypeGrading.blockProj_apply_mem _ _ _ _ ht]
    apply Subtype.ext
    rfl
  · have hpt : cwFourthPairGrade q p ≠
        fixedModeRelabel swapFirstTwoPerm ρ i := by
      simpa [fixedModeRelabel] using hp
    have hs : b p ∈ (cwFourthCanonicalGrading K q).classOf
        (swapFirstTwoPerm.symm i) (cwFourthPairGrade q p) :=
      Submodule.subset_span ⟨p, rfl, rfl⟩
    have ht : cwFourthSwapToBase K q i (b p) ∈
        (cwFourthCanonicalGrading K q).classOf i
          (cwFourthPairGrade q p) :=
      cwFourthSwapToBase_mem_grade K q i
        (cwFourthPairGrade q p) (b p) hs
    rw [TensorObj.TypeGrading.blockProj_apply_mem_ne _ _ _ _
        (Ne.symm hp) _ hs,
      TensorObj.TypeGrading.blockProj_apply_mem_ne _ _ _ _
        (Ne.symm hpt) _ ht]
    exact map_zero _

private theorem fourthBlockSwapToBase_tensor
    {K : Type u} [Field K] (q : ℕ) (ρ : Fin 3 → Fin 9) :
    PiTensorProduct.map (fourthBlockSwapToBase q ρ)
        (TensorObj.permObj swapFirstTwoPerm
          ((cwFourthCanonicalGrading K q).blockSubtensor ρ)).t =
      ((cwFourthCanonicalGrading K q).blockSubtensor
        (fixedModeRelabel swapFirstTwoPerm ρ)).t := by
  change PiTensorProduct.map (fourthBlockSwapToBase q ρ)
      ((PiTensorProduct.reindex K
        (fun i ↦ (cwFourthCanonicalGrading K q).classOf i (ρ i))
        swapFirstTwoPerm)
        ((cwFourthCanonicalGrading K q).blockTensor ρ)) =
      (cwFourthCanonicalGrading K q).blockTensor
        (fixedModeRelabel swapFirstTwoPerm ρ)
  unfold TensorObj.TypeGrading.blockTensor
  rw [← PiTensorProduct.map_reindex
    (f := fun i ↦ (cwFourthCanonicalGrading K q).blockProj i (ρ i))
    swapFirstTwoPerm]
  have hcomp :
      (fun i ↦ (fourthBlockSwapToBase q ρ i).comp
        ((cwFourthCanonicalGrading K q).blockProj
          (swapFirstTwoPerm.symm i) (ρ (swapFirstTwoPerm.symm i)))) =
      (fun i ↦ ((cwFourthCanonicalGrading K q).blockProj i
        (fixedModeRelabel swapFirstTwoPerm ρ i)).comp
          (cwFourthSwapToBase K q i)) := by
    funext i
    exact fourthBlockSwapToBase_blockProj q ρ i
  rw [piMap_map_apply_fin3]
  rw [hcomp]
  rw [← piMap_map_apply_fin3]
  rw [cwFourthSwapToBase_tensor]

private theorem fourthBlockBaseToSwap_comp_swapToBase
    {K : Type u} [Field K] (q : ℕ) (ρ : Fin 3 → Fin 9)
    (i : Fin 3) :
    (fourthBlockBaseToSwap q ρ i).comp
        (fourthBlockSwapToBase q ρ i) =
      (LinearMap.id :
        (cwFourthCanonicalGrading K q).classOf
            (swapFirstTwoPerm.symm i) (ρ (swapFirstTwoPerm.symm i)) →ₗ[K]
          (cwFourthCanonicalGrading K q).classOf
            (swapFirstTwoPerm.symm i) (ρ (swapFirstTwoPerm.symm i))) := by
  ext x
  change cwFourthBaseToSwap K q i
      (cwFourthSwapToBase K q i x.1) = x.1
  exact LinearMap.congr_fun (cwFourthBaseToSwap_comp_swapToBase K q i) x.1

theorem cwFourth_swapped_block_iso
    {K : Type u} [Field K] (q : ℕ) (ρ : Fin 3 → Fin 9) :
    TensorObj.Isomorphic
      ((cwFourthCanonicalGrading K q).blockSubtensor
        (fixedModeRelabel swapFirstTwoPerm ρ))
      (TensorObj.permObj swapFirstTwoPerm
        ((cwFourthCanonicalGrading K q).blockSubtensor ρ)) := by
  constructor
  · exact ⟨fourthBlockSwapToBase q ρ,
      fourthBlockSwapToBase_tensor q ρ⟩
  · refine ⟨fourthBlockBaseToSwap q ρ, ?_⟩
    rw [← fourthBlockSwapToBase_tensor q ρ]
    have hcomp :
        (fun i ↦ (fourthBlockBaseToSwap q ρ i).comp
          (fourthBlockSwapToBase q ρ i)) =
        (fun i ↦ (LinearMap.id :
          (cwFourthCanonicalGrading K q).classOf
              (swapFirstTwoPerm.symm i) (ρ (swapFirstTwoPerm.symm i)) →ₗ[K]
            (cwFourthCanonicalGrading K q).classOf
              (swapFirstTwoPerm.symm i) (ρ (swapFirstTwoPerm.symm i)))) := by
      funext i
      exact fourthBlockBaseToSwap_comp_swapToBase q ρ i
    calc
      PiTensorProduct.map (fourthBlockBaseToSwap q ρ)
          (PiTensorProduct.map (fourthBlockSwapToBase q ρ)
            (TensorObj.permObj swapFirstTwoPerm
              ((cwFourthCanonicalGrading K q).blockSubtensor ρ)).t) =
        PiTensorProduct.map
          (fun i ↦ (fourthBlockBaseToSwap q ρ i).comp
            (fourthBlockSwapToBase q ρ i))
          (TensorObj.permObj swapFirstTwoPerm
            ((cwFourthCanonicalGrading K q).blockSubtensor ρ)).t :=
        piMap_map_apply_fin3
          (fourthBlockSwapToBase (K := K) q ρ)
          (fourthBlockBaseToSwap (K := K) q ρ) _
      _ = _ := by
        rw [hcomp, PiTensorProduct.map_id]
        rfl

/-! The same explicit construction for the cyclic permutation.  This is kept
separate from the transposition above because invariance of the CW tensor uses
cyclic reordering of its three monomial families. -/

private noncomputable def cwCyclicToBase
    (K : Type u) [Field K] (q : ℕ) :
    ∀ i : Fin 3, CWSpace K q (cyclicPerm.symm i) →ₗ[K] CWSpace K q i :=
  fun ⟨i, hi⟩ ↦ by
    match i, hi with
    | 0, _ =>
        change (Fin (q + 2) → K) →ₗ[K] (Fin (q + 2) → K)
        exact LinearMap.id
    | 1, _ =>
        change (Fin (q + 2) → K) →ₗ[K] (Fin (q + 2) → K)
        exact LinearMap.id
    | 2, _ =>
        change (Fin (q + 2) → K) →ₗ[K] (Fin (q + 2) → K)
        exact LinearMap.id
    | i + 3, h => exact absurd h (by omega)

private noncomputable def cwBaseToCyclic
    (K : Type u) [Field K] (q : ℕ) :
    ∀ i : Fin 3, CWSpace K q i →ₗ[K] CWSpace K q (cyclicPerm.symm i) :=
  fun ⟨i, hi⟩ ↦ by
    match i, hi with
    | 0, _ =>
        change (Fin (q + 2) → K) →ₗ[K] (Fin (q + 2) → K)
        exact LinearMap.id
    | 1, _ =>
        change (Fin (q + 2) → K) →ₗ[K] (Fin (q + 2) → K)
        exact LinearMap.id
    | 2, _ =>
        change (Fin (q + 2) → K) →ₗ[K] (Fin (q + 2) → K)
        exact LinearMap.id
    | i + 3, h => exact absurd h (by omega)

private theorem cwCyclicToBase_monom
    (K : Type u) [Field K] (q : ℕ) (a b c : Fin (q + 2)) :
    PiTensorProduct.map (cwCyclicToBase K q)
      ((PiTensorProduct.reindex K (CWSpace K q) cyclicPerm)
        (CWMonom K q a b c)) = CWMonom K q c a b := by
  unfold CWMonom
  rw [PiTensorProduct.reindex_tprod, PiTensorProduct.map_tprod]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem cwCyclicToBase_tensor
    (K : Type u) [Field K] (q : ℕ) :
    PiTensorProduct.map (cwCyclicToBase K q)
      ((PiTensorProduct.reindex K (CWSpace K q) cyclicPerm)
        (CWTensor K q)) = CWTensor K q := by
  unfold CWTensor
  simp only [map_add, map_sum, cwCyclicToBase_monom]
  let O : Fin (q + 2) := ⟨0, by omega⟩
  have hsum :
      (∑ i : Fin q,
        let M : Fin (q + 2) := ⟨i.val + 1, by omega⟩
        CWMonom K q M O M + CWMonom K q M M O +
          CWMonom K q O M M) =
      ∑ i : Fin q,
        let M : Fin (q + 2) := ⟨i.val + 1, by omega⟩
        CWMonom K q O M M + CWMonom K q M O M +
          CWMonom K q M M O := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp
    abel
  rw [hsum]
  abel

private noncomputable def cwSquareCyclicToBase
    (K : Type u) [Field K] (q : ℕ) : ∀ i : Fin 3,
    ((TensorObj.kron (CWObj K q) (CWObj K q)).V
      (cyclicPerm.symm i)) →ₗ[K]
    ((TensorObj.kron (CWObj K q) (CWObj K q)).V i) :=
  fun i ↦ TensorProduct.map
    (cwCyclicToBase K q i) (cwCyclicToBase K q i)

private noncomputable def cwSquareBaseToCyclic
    (K : Type u) [Field K] (q : ℕ) : ∀ i : Fin 3,
    ((TensorObj.kron (CWObj K q) (CWObj K q)).V i) →ₗ[K]
    ((TensorObj.kron (CWObj K q) (CWObj K q)).V
      (cyclicPerm.symm i)) :=
  fun i ↦ TensorProduct.map
    (cwBaseToCyclic K q i) (cwBaseToCyclic K q i)

private theorem cwSquareCyclicToBase_tensor
    (K : Type u) [Field K] (q : ℕ) :
    PiTensorProduct.map (cwSquareCyclicToBase K q)
      ((PiTensorProduct.reindex K
        (TensorObj.kron (CWObj K q) (CWObj K q)).V cyclicPerm)
        (TensorObj.kron (CWObj K q) (CWObj K q)).t) =
      (TensorObj.kron (CWObj K q) (CWObj K q)).t := by
  change PiTensorProduct.map (cwSquareCyclicToBase K q)
      ((PiTensorProduct.reindex K
        (fun i ↦ CWSpace K q i ⊗[K] CWSpace K q i) cyclicPerm)
        (interchange (CWTensor K q) (CWTensor K q))) =
      interchange (CWTensor K q) (CWTensor K q)
  rw [reindex_interchange]
  change PiTensorProduct.map
      (fun i ↦ TensorProduct.map
        (cwCyclicToBase K q i) (cwCyclicToBase K q i))
      (interchange
        ((PiTensorProduct.reindex K (CWSpace K q) cyclicPerm)
          (CWTensor K q))
        ((PiTensorProduct.reindex K (CWSpace K q) cyclicPerm)
          (CWTensor K q))) = _
  rw [TensorObj.TypeGrading.kronMap_interchange,
    cwCyclicToBase_tensor]

private noncomputable def cwFourthCyclicToBase
    (K : Type u) [Field K] (q : ℕ) : ∀ i : Fin 3,
    (cwFourthObj K q).V (cyclicPerm.symm i) →ₗ[K]
      (cwFourthObj K q).V i :=
  fun i ↦ TensorProduct.map
    (cwSquareCyclicToBase K q i) (cwSquareCyclicToBase K q i)

private noncomputable def cwFourthBaseToCyclic
    (K : Type u) [Field K] (q : ℕ) : ∀ i : Fin 3,
    (cwFourthObj K q).V i →ₗ[K]
      (cwFourthObj K q).V (cyclicPerm.symm i) :=
  fun i ↦ TensorProduct.map
    (cwSquareBaseToCyclic K q i) (cwSquareBaseToCyclic K q i)

private theorem cwFourthCyclicToBase_tensor
    (K : Type u) [Field K] (q : ℕ) :
    PiTensorProduct.map (cwFourthCyclicToBase K q)
      ((PiTensorProduct.reindex K (cwFourthObj K q).V cyclicPerm)
        (cwFourthObj K q).t) = (cwFourthObj K q).t := by
  change PiTensorProduct.map (cwFourthCyclicToBase K q)
      ((PiTensorProduct.reindex K
        (fun i ↦
          (TensorObj.kron (CWObj K q) (CWObj K q)).V i ⊗[K]
          (TensorObj.kron (CWObj K q) (CWObj K q)).V i)
        cyclicPerm)
        (interchange
          (TensorObj.kron (CWObj K q) (CWObj K q)).t
          (TensorObj.kron (CWObj K q) (CWObj K q)).t)) =
      interchange
        (TensorObj.kron (CWObj K q) (CWObj K q)).t
        (TensorObj.kron (CWObj K q) (CWObj K q)).t
  rw [reindex_interchange]
  change PiTensorProduct.map
      (fun i ↦ TensorProduct.map
        (cwSquareCyclicToBase K q i) (cwSquareCyclicToBase K q i))
      (interchange
        ((PiTensorProduct.reindex K
          (TensorObj.kron (CWObj K q) (CWObj K q)).V cyclicPerm)
          (TensorObj.kron (CWObj K q) (CWObj K q)).t)
        ((PiTensorProduct.reindex K
          (TensorObj.kron (CWObj K q) (CWObj K q)).V cyclicPerm)
          (TensorObj.kron (CWObj K q) (CWObj K q)).t)) = _
  rw [TensorObj.TypeGrading.kronMap_interchange,
    cwSquareCyclicToBase_tensor]

private theorem cwSquareCyclicToBase_basis
    (K : Type u) [Field K] (q : ℕ) (i : Fin 3)
    (p : Fin (q + 2) × Fin (q + 2)) :
    cwSquareCyclicToBase K q i
        (cwSquareCanonicalBasis K q (cyclicPerm.symm i) p) =
      cwSquareCanonicalBasis K q i p := by
  rcases p with ⟨a, b⟩
  fin_cases i <;>
    simp [cyclicPerm, cwSquareCyclicToBase,
      cwCyclicToBase, cwSquareCanonicalBasis] <;>
    exact LinearMap.congr_fun
      (TensorProduct.map_id (R := K)
        (M := Fin (q + 2) → K) (N := Fin (q + 2) → K)) _

private theorem cwSquareBaseToCyclic_basis
    (K : Type u) [Field K] (q : ℕ) (i : Fin 3)
    (p : Fin (q + 2) × Fin (q + 2)) :
    cwSquareBaseToCyclic K q i (cwSquareCanonicalBasis K q i p) =
      cwSquareCanonicalBasis K q (cyclicPerm.symm i) p := by
  rcases p with ⟨a, b⟩
  fin_cases i <;>
    simp [cyclicPerm, cwSquareBaseToCyclic,
      cwBaseToCyclic, cwSquareCanonicalBasis] <;>
    exact LinearMap.congr_fun
      (TensorProduct.map_id (R := K)
        (M := Fin (q + 2) → K) (N := Fin (q + 2) → K)) _

private theorem cwFourthCyclicToBase_basis
    (K : Type u) [Field K] (q : ℕ) (i : Fin 3)
    (p :
      (Fin (q + 2) × Fin (q + 2)) ×
      (Fin (q + 2) × Fin (q + 2))) :
    cwFourthCyclicToBase K q i
        (cwFourthCanonicalBasis K q (cyclicPerm.symm i) p) =
      cwFourthCanonicalBasis K q i p := by
  rcases p with ⟨p, r⟩
  change TensorProduct.map
      (cwSquareCyclicToBase K q i) (cwSquareCyclicToBase K q i)
      ((Module.Basis.tensorProduct
        (cwSquareCanonicalBasis K q (cyclicPerm.symm i))
        (cwSquareCanonicalBasis K q (cyclicPerm.symm i))) (p, r)) = _
  rw [Module.Basis.tensorProduct_apply, TensorProduct.map_tmul,
    cwSquareCyclicToBase_basis, cwSquareCyclicToBase_basis]
  change
    (cwSquareCanonicalBasis K q i) p ⊗ₜ[K]
        (cwSquareCanonicalBasis K q i) r =
      (Module.Basis.tensorProduct
        (cwSquareCanonicalBasis K q i)
        (cwSquareCanonicalBasis K q i)) (p, r)
  rw [Module.Basis.tensorProduct_apply]

private theorem cwFourthBaseToCyclic_basis
    (K : Type u) [Field K] (q : ℕ) (i : Fin 3)
    (p :
      (Fin (q + 2) × Fin (q + 2)) ×
      (Fin (q + 2) × Fin (q + 2))) :
    cwFourthBaseToCyclic K q i (cwFourthCanonicalBasis K q i p) =
      cwFourthCanonicalBasis K q (cyclicPerm.symm i) p := by
  rcases p with ⟨p, r⟩
  change TensorProduct.map
      (cwSquareBaseToCyclic K q i) (cwSquareBaseToCyclic K q i)
      ((Module.Basis.tensorProduct
        (cwSquareCanonicalBasis K q i)
        (cwSquareCanonicalBasis K q i)) (p, r)) = _
  rw [Module.Basis.tensorProduct_apply, TensorProduct.map_tmul,
    cwSquareBaseToCyclic_basis, cwSquareBaseToCyclic_basis]
  change
    (cwSquareCanonicalBasis K q (cyclicPerm.symm i)) p ⊗ₜ[K]
        (cwSquareCanonicalBasis K q (cyclicPerm.symm i)) r =
      (Module.Basis.tensorProduct
        (cwSquareCanonicalBasis K q (cyclicPerm.symm i))
        (cwSquareCanonicalBasis K q (cyclicPerm.symm i))) (p, r)
  rw [Module.Basis.tensorProduct_apply]

private theorem cwFourthCyclicToBase_mem_grade
    (K : Type u) [Field K] (q : ℕ) (i : Fin 3) (a : Fin 9)
    (x : (cwFourthObj K q).V (cyclicPerm.symm i))
    (hx : x ∈ (cwFourthCanonicalGrading K q).classOf
      (cyclicPerm.symm i) a) :
    cwFourthCyclicToBase K q i x ∈
      (cwFourthCanonicalGrading K q).classOf i a := by
  change x ∈ cwBasisGrade
      (cwFourthCanonicalBasis K q (cyclicPerm.symm i))
      (cwFourthPairGrade q) a at hx
  change cwFourthCyclicToBase K q i x ∈ cwBasisGrade
      (cwFourthCanonicalBasis K q i) (cwFourthPairGrade q) a
  unfold cwBasisGrade at hx ⊢
  refine Submodule.span_induction
    (p := fun y _ ↦ cwFourthCyclicToBase K q i y ∈
      Submodule.span K
        (cwFourthCanonicalBasis K q i ''
          {p | cwFourthPairGrade q p = a}))
    ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with ⟨p, hp, rfl⟩
    rw [cwFourthCyclicToBase_basis]
    exact Submodule.subset_span ⟨p, hp, rfl⟩
  · simp
  · intro y z hy hz hy' hz'
    simpa using Submodule.add_mem _ hy' hz'
  · intro c y hy hy'
    simpa using Submodule.smul_mem _ c hy'

private theorem cwFourthBaseToCyclic_mem_grade
    (K : Type u) [Field K] (q : ℕ) (i : Fin 3) (a : Fin 9)
    (x : (cwFourthObj K q).V i)
    (hx : x ∈ (cwFourthCanonicalGrading K q).classOf i a) :
    cwFourthBaseToCyclic K q i x ∈
      (cwFourthCanonicalGrading K q).classOf (cyclicPerm.symm i) a := by
  change x ∈ cwBasisGrade
      (cwFourthCanonicalBasis K q i) (cwFourthPairGrade q) a at hx
  change cwFourthBaseToCyclic K q i x ∈ cwBasisGrade
      (cwFourthCanonicalBasis K q (cyclicPerm.symm i))
      (cwFourthPairGrade q) a
  unfold cwBasisGrade at hx ⊢
  refine Submodule.span_induction
    (p := fun y _ ↦ cwFourthBaseToCyclic K q i y ∈
      Submodule.span K
        (cwFourthCanonicalBasis K q (cyclicPerm.symm i) ''
          {p | cwFourthPairGrade q p = a}))
    ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with ⟨p, hp, rfl⟩
    rw [cwFourthBaseToCyclic_basis]
    exact Submodule.subset_span ⟨p, hp, rfl⟩
  · simp
  · intro y z hy hz hy' hz'
    simpa using Submodule.add_mem _ hy' hz'
  · intro c y hy hy'
    simpa using Submodule.smul_mem _ c hy'

private theorem cwFourthBaseToCyclic_comp_cyclicToBase
    (K : Type u) [Field K] (q : ℕ) (i : Fin 3) :
    (cwFourthBaseToCyclic K q i).comp (cwFourthCyclicToBase K q i) =
      LinearMap.id := by
  let b := cwFourthCanonicalBasis K q (cyclicPerm.symm i)
  refine b.ext ?_
  intro p
  change cwFourthBaseToCyclic K q i
      (cwFourthCyclicToBase K q i (b p)) = b p
  rw [cwFourthCyclicToBase_basis, cwFourthBaseToCyclic_basis]

private noncomputable def fourthBlockCyclicToBase
    {K : Type u} [Field K] (q : ℕ) (ρ : Fin 3 → Fin 9) : ∀ i : Fin 3,
    (cwFourthCanonicalGrading K q).classOf
        (cyclicPerm.symm i) (ρ (cyclicPerm.symm i)) →ₗ[K]
      (cwFourthCanonicalGrading K q).classOf i
        (fixedModeRelabel cyclicPerm ρ i) :=
  fun i ↦ LinearMap.codRestrict _
    ((cwFourthCyclicToBase K q i).comp
      ((cwFourthCanonicalGrading K q).classOf
        (cyclicPerm.symm i) (ρ (cyclicPerm.symm i))).subtype)
    (fun x ↦ by
      change cwFourthCyclicToBase K q i x.1 ∈
        (cwFourthCanonicalGrading K q).classOf i
          (fixedModeRelabel cyclicPerm ρ i)
      simpa [fixedModeRelabel] using
        (cwFourthCyclicToBase_mem_grade K q i
          (ρ (cyclicPerm.symm i)) x.1 x.2))

private noncomputable def fourthBlockBaseToCyclic
    {K : Type u} [Field K] (q : ℕ) (ρ : Fin 3 → Fin 9) : ∀ i : Fin 3,
    (cwFourthCanonicalGrading K q).classOf i
        (fixedModeRelabel cyclicPerm ρ i) →ₗ[K]
      (cwFourthCanonicalGrading K q).classOf
        (cyclicPerm.symm i) (ρ (cyclicPerm.symm i)) :=
  fun i ↦ LinearMap.codRestrict _
    ((cwFourthBaseToCyclic K q i).comp
      ((cwFourthCanonicalGrading K q).classOf i
        (fixedModeRelabel cyclicPerm ρ i)).subtype)
    (fun x ↦ by
      apply cwFourthBaseToCyclic_mem_grade K q i
        (ρ (cyclicPerm.symm i)) x.1
      exact x.2)

private theorem fourthBlockCyclicToBase_blockProj
    {K : Type u} [Field K] (q : ℕ) (ρ : Fin 3 → Fin 9)
    (i : Fin 3) :
    (fourthBlockCyclicToBase q ρ i).comp
        ((cwFourthCanonicalGrading K q).blockProj
          (cyclicPerm.symm i) (ρ (cyclicPerm.symm i))) =
      ((cwFourthCanonicalGrading K q).blockProj i
        (fixedModeRelabel cyclicPerm ρ i)).comp
        (cwFourthCyclicToBase K q i) := by
  let b := cwFourthCanonicalBasis K q (cyclicPerm.symm i)
  refine b.ext ?_
  intro p
  change fourthBlockCyclicToBase q ρ i
        ((cwFourthCanonicalGrading K q).blockProj
          (cyclicPerm.symm i) (ρ (cyclicPerm.symm i)) (b p)) =
      (cwFourthCanonicalGrading K q).blockProj i
        (fixedModeRelabel cyclicPerm ρ i)
        (cwFourthCyclicToBase K q i (b p))
  by_cases hp : cwFourthPairGrade q p = ρ (cyclicPerm.symm i)
  · have hs : b p ∈ (cwFourthCanonicalGrading K q).classOf
        (cyclicPerm.symm i) (ρ (cyclicPerm.symm i)) :=
      Submodule.subset_span ⟨p, hp, rfl⟩
    have ht0 := cwFourthCyclicToBase_mem_grade K q i
      (ρ (cyclicPerm.symm i)) (b p) hs
    have ht : cwFourthCyclicToBase K q i (b p) ∈
        (cwFourthCanonicalGrading K q).classOf i
          (fixedModeRelabel cyclicPerm ρ i) := by
      simpa [fixedModeRelabel] using ht0
    rw [TensorObj.TypeGrading.blockProj_apply_mem _ _ _ _ hs,
      TensorObj.TypeGrading.blockProj_apply_mem _ _ _ _ ht]
    apply Subtype.ext
    rfl
  · have hpt : cwFourthPairGrade q p ≠
        fixedModeRelabel cyclicPerm ρ i := by
      simpa [fixedModeRelabel] using hp
    have hs : b p ∈ (cwFourthCanonicalGrading K q).classOf
        (cyclicPerm.symm i) (cwFourthPairGrade q p) :=
      Submodule.subset_span ⟨p, rfl, rfl⟩
    have ht : cwFourthCyclicToBase K q i (b p) ∈
        (cwFourthCanonicalGrading K q).classOf i
          (cwFourthPairGrade q p) :=
      cwFourthCyclicToBase_mem_grade K q i
        (cwFourthPairGrade q p) (b p) hs
    rw [TensorObj.TypeGrading.blockProj_apply_mem_ne _ _ _ _
        (Ne.symm hp) _ hs,
      TensorObj.TypeGrading.blockProj_apply_mem_ne _ _ _ _
        (Ne.symm hpt) _ ht]
    exact map_zero _

private theorem fourthBlockCyclicToBase_tensor
    {K : Type u} [Field K] (q : ℕ) (ρ : Fin 3 → Fin 9) :
    PiTensorProduct.map (fourthBlockCyclicToBase q ρ)
        (TensorObj.permObj cyclicPerm
          ((cwFourthCanonicalGrading K q).blockSubtensor ρ)).t =
      ((cwFourthCanonicalGrading K q).blockSubtensor
        (fixedModeRelabel cyclicPerm ρ)).t := by
  change PiTensorProduct.map (fourthBlockCyclicToBase q ρ)
      ((PiTensorProduct.reindex K
        (fun i ↦ (cwFourthCanonicalGrading K q).classOf i (ρ i))
        cyclicPerm)
        ((cwFourthCanonicalGrading K q).blockTensor ρ)) =
      (cwFourthCanonicalGrading K q).blockTensor
        (fixedModeRelabel cyclicPerm ρ)
  unfold TensorObj.TypeGrading.blockTensor
  rw [← PiTensorProduct.map_reindex
    (f := fun i ↦ (cwFourthCanonicalGrading K q).blockProj i (ρ i))
    cyclicPerm]
  have hcomp :
      (fun i ↦ (fourthBlockCyclicToBase q ρ i).comp
        ((cwFourthCanonicalGrading K q).blockProj
          (cyclicPerm.symm i) (ρ (cyclicPerm.symm i)))) =
      (fun i ↦ ((cwFourthCanonicalGrading K q).blockProj i
        (fixedModeRelabel cyclicPerm ρ i)).comp
          (cwFourthCyclicToBase K q i)) := by
    funext i
    exact fourthBlockCyclicToBase_blockProj q ρ i
  rw [piMap_map_apply_fin3]
  rw [hcomp]
  rw [← piMap_map_apply_fin3]
  rw [cwFourthCyclicToBase_tensor]

private theorem fourthBlockBaseToCyclic_comp_cyclicToBase
    {K : Type u} [Field K] (q : ℕ) (ρ : Fin 3 → Fin 9)
    (i : Fin 3) :
    (fourthBlockBaseToCyclic q ρ i).comp
        (fourthBlockCyclicToBase q ρ i) =
      (LinearMap.id :
        (cwFourthCanonicalGrading K q).classOf
            (cyclicPerm.symm i) (ρ (cyclicPerm.symm i)) →ₗ[K]
          (cwFourthCanonicalGrading K q).classOf
            (cyclicPerm.symm i) (ρ (cyclicPerm.symm i))) := by
  ext x
  change cwFourthBaseToCyclic K q i
      (cwFourthCyclicToBase K q i x.1) = x.1
  exact LinearMap.congr_fun
    (cwFourthBaseToCyclic_comp_cyclicToBase K q i) x.1

theorem cwFourth_cyclic_block_iso
    {K : Type u} [Field K] (q : ℕ) (ρ : Fin 3 → Fin 9) :
    TensorObj.Isomorphic
      ((cwFourthCanonicalGrading K q).blockSubtensor
        (fixedModeRelabel cyclicPerm ρ))
      (TensorObj.permObj cyclicPerm
        ((cwFourthCanonicalGrading K q).blockSubtensor ρ)) := by
  constructor
  · exact ⟨fourthBlockCyclicToBase q ρ,
      fourthBlockCyclicToBase_tensor q ρ⟩
  · refine ⟨fourthBlockBaseToCyclic q ρ, ?_⟩
    rw [← fourthBlockCyclicToBase_tensor q ρ]
    have hcomp :
        (fun i ↦ (fourthBlockBaseToCyclic q ρ i).comp
          (fourthBlockCyclicToBase q ρ i)) =
        (fun i ↦ (LinearMap.id :
          (cwFourthCanonicalGrading K q).classOf
              (cyclicPerm.symm i) (ρ (cyclicPerm.symm i)) →ₗ[K]
            (cwFourthCanonicalGrading K q).classOf
              (cyclicPerm.symm i) (ρ (cyclicPerm.symm i)))) := by
      funext i
      exact fourthBlockBaseToCyclic_comp_cyclicToBase q ρ i
    calc
      PiTensorProduct.map (fourthBlockBaseToCyclic q ρ)
          (PiTensorProduct.map (fourthBlockCyclicToBase q ρ)
            (TensorObj.permObj cyclicPerm
              ((cwFourthCanonicalGrading K q).blockSubtensor ρ)).t) =
        PiTensorProduct.map
          (fun i ↦ (fourthBlockBaseToCyclic q ρ i).comp
            (fourthBlockCyclicToBase q ρ i))
          (TensorObj.permObj cyclicPerm
            ((cwFourthCanonicalGrading K q).blockSubtensor ρ)).t :=
        piMap_map_apply_fin3
          (fourthBlockCyclicToBase (K := K) q ρ)
          (fourthBlockBaseToCyclic (K := K) q ρ) _
      _ = _ := by
        rw [hcomp, PiTensorProduct.map_id]
        rfl

end MME.StothersFourth.NumericM5

theorem swap_solution_local
    {K : Type u} [Field K] (q : ℕ) (ρ : Fin 3 → Fin 9) :
    TensorObj.Isomorphic
      ((MME.StothersFourth.cwFourthCanonicalGrading K q).blockSubtensor
        (MME.StothersFourth.fixedModeRelabel swapFirstTwoPerm ρ))
      (TensorObj.permObj swapFirstTwoPerm
        ((MME.StothersFourth.cwFourthCanonicalGrading K q).blockSubtensor
          ρ)) := by
  exact MME.StothersFourth.NumericM5.cwFourth_swapped_block_iso q ρ

theorem solution
    {K : Type u} [Field K] (q : ℕ) (ρ : Fin 3 → Fin 9) :
    TensorObj.Isomorphic
      ((MME.StothersFourth.cwFourthCanonicalGrading K q).blockSubtensor
        (MME.StothersFourth.fixedModeRelabel cyclicPerm ρ))
      (TensorObj.permObj cyclicPerm
        ((MME.StothersFourth.cwFourthCanonicalGrading K q).blockSubtensor
          ρ)) := by
  exact MME.StothersFourth.NumericM5.cwFourth_cyclic_block_iso q ρ
