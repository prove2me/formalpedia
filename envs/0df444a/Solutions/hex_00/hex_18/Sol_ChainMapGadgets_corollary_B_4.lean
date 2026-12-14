-- Prove2me | solution 1 for ChainMapGadgets.corollary_B_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:22:44.827383+00:00
-- url     : https://prove2.me/submissions/e60488eb-42e5-4d0c-b75c-7fe8e340b9a3

import Mathlib
import Definitions.hex_ee.hex_80.Def_ChainMapGadgets_Vectorisation

set_option autoImplicit false

open Matrix

open ChainMapGadgets

namespace P2M_001818d8

open scoped Kronecker

/-- A vector lies in the column space of `M` iff it is orthogonal to a spanning family of
`ker Mᵀ` (here: the columns of `U`). -/
lemma mem_range_iff {K : Type*} [Field K] {m p k : ℕ} (M : Matrix (Fin m) (Fin p) K)
    (U : Matrix (Fin m) (Fin k) K)
    (hU : Submodule.span K (Set.range fun j : Fin k => fun i : Fin m => U i j) =
      LinearMap.ker (mulVecLin Mᵀ))
    (w : Fin m → K) :
    w ∈ LinearMap.range (mulVecLin M) ↔ Uᵀ *ᵥ w = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    have hMU : Mᵀ * U = 0 := by
      ext i j
      have hj : (fun i => U i j) ∈ LinearMap.ker (mulVecLin Mᵀ) :=
        hU ▸ Submodule.subset_span ⟨j, rfl⟩
      rw [LinearMap.mem_ker, mulVecLin_apply] at hj
      have := congrFun hj i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    have hUM : Uᵀ * M = 0 := by
      rw [← transpose_transpose (Uᵀ * M), transpose_mul, transpose_transpose, hMU,
        transpose_zero]
    rw [mulVecLin_apply, mulVec_mulVec, hUM, zero_mulVec]
  · intro hw
    by_contra hnot
    obtain ⟨f, hfw, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    set u : Fin m → K := fun i => f (fun j => if i = j then 1 else 0) with hu_def
    have hfu : ∀ x, f x = u ⬝ᵥ x := by
      intro x
      rw [LinearMap.pi_apply_eq_sum_univ f x, dotProduct]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [smul_eq_mul, mul_comm]
    have hf0 : ∀ x ∈ LinearMap.range (mulVecLin M), f x = 0 := by
      intro x hx
      have hle := (LinearMap.le_ker_iff_map (f := f) (p := LinearMap.range (mulVecLin M))).2 hf
      exact LinearMap.mem_ker.1 (hle hx)
    have hu : u ∈ LinearMap.ker (mulVecLin Mᵀ) := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      ext j
      have h1 := hf0 (M *ᵥ Pi.single j 1) ⟨Pi.single j 1, rfl⟩
      rw [hfu, dotProduct_mulVec, dotProduct_single, mul_one] at h1
      rw [mulVec_transpose]
      exact h1
    rw [← hU] at hu
    have key : ∀ y ∈ Submodule.span K (Set.range fun j : Fin k => fun i : Fin m => U i j),
        y ⬝ᵥ w = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        have := congrFun hw j
        simpa [mulVec, dotProduct] using this
      | zero => simp
      | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
      | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
    exact hfw (by rw [hfu]; exact key u hu)

/-- Matrix version: `M * Y = X` is solvable iff `Uᵀ * X = 0`, where the columns of `U` span
`ker Mᵀ`. -/
lemma exists_mul_eq_iff {K : Type*} [Field K] {m p q k : ℕ} (M : Matrix (Fin m) (Fin p) K)
    (U : Matrix (Fin m) (Fin k) K)
    (hU : Submodule.span K (Set.range fun j : Fin k => fun i : Fin m => U i j) =
      LinearMap.ker (mulVecLin Mᵀ))
    (X : Matrix (Fin m) (Fin q) K) :
    (∃ Y : Matrix (Fin p) (Fin q) K, M * Y = X) ↔ Uᵀ * X = 0 := by
  constructor
  · rintro ⟨Y, rfl⟩
    ext l j
    have hcol : (fun i => (M * Y) i j) ∈ LinearMap.range (mulVecLin M) :=
      ⟨fun i => Y i j, by ext i; simp [mulVec, dotProduct, Matrix.mul_apply]⟩
    have := congrFun ((mem_range_iff M U hU _).1 hcol) l
    simpa [mulVec, dotProduct, Matrix.mul_apply] using this
  · intro h
    have hcol : ∀ j : Fin q, (fun i => X i j) ∈ LinearMap.range (mulVecLin M) := by
      intro j
      rw [mem_range_iff M U hU]
      ext l
      have := congrFun (congrFun h l) j
      simpa [mulVec, dotProduct, Matrix.mul_apply] using this
    choose v hv using hcol
    refine ⟨Matrix.of fun i j => v j i, ?_⟩
    ext i j
    have := congrFun (hv j) i
    simpa [mulVecLin_apply, mulVec, dotProduct, Matrix.mul_apply] using this

/-- `P vec(γ₁) = (vec (H_Xᴬ γ₁ N_B), vec (U_Aᵀ γ₁ H_Zᴮᵀ))`. -/
lemma matP_mulVec_vec (B A : CSSCode) {kN kU : ℕ} (NB : Matrix (Fin B.n) (Fin kN) (ZMod 2))
    (UA : Matrix (Fin A.n) (Fin kU) (ZMod 2)) (γ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) :
    matP B A NB UA *ᵥ vec γ1 = Sum.elim (vec (A.HX * γ1 * NB)) (vec (UAᵀ * γ1 * B.HZᵀ)) := by
  unfold matP
  rw [fromRows_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec, transpose_transpose]

/-- Membership in `Hom₁(B, A)` in terms of the two kernel conditions. -/
lemma mem_hom1_iff (B A : CSSCode) {kN kU : ℕ} (NB : Matrix (Fin B.n) (Fin kN) (ZMod 2))
    (UA : Matrix (Fin A.n) (Fin kU) (ZMod 2))
    (hNB : IsColumnBasis (LinearMap.ker (mulVecLin B.HX)) NB)
    (hUA : IsColumnBasis (LinearMap.ker (mulVecLin (A.HZᵀ)ᵀ)) UA)
    (γ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) :
    γ1 ∈ Hom1 B A ↔ matP B A NB UA *ᵥ vec γ1 = 0 := by
  have h2 : (∃ γ2 : Matrix (Fin A.rZ) (Fin B.rZ) (ZMod 2), A.HZᵀ * γ2 = γ1 * B.HZᵀ) ↔
      UAᵀ * γ1 * B.HZᵀ = 0 := by
    rw [exists_mul_eq_iff (A.HZᵀ) UA hUA.2, Matrix.mul_assoc]
  have h0 : (∃ γ0 : Matrix (Fin A.rX) (Fin B.rX) (ZMod 2), A.HX * γ1 = γ0 * B.HX) ↔
      A.HX * γ1 * NB = 0 := by
    have hNB' : Submodule.span (ZMod 2) (Set.range fun j : Fin kN => fun i : Fin B.n => NB i j) =
        LinearMap.ker (mulVecLin (B.HXᵀ)ᵀ) := by
      rw [transpose_transpose]; exact hNB.2
    have := exists_mul_eq_iff (B.HXᵀ) NB hNB' (A.HX * γ1)ᵀ
    constructor
    · rintro ⟨γ0, hγ0⟩
      have h' : NBᵀ * (A.HX * γ1)ᵀ = 0 := this.1 ⟨γ0ᵀ, by rw [hγ0, transpose_mul]⟩
      rw [← transpose_transpose (A.HX * γ1 * NB), transpose_mul, h', transpose_zero]
    · intro h
      obtain ⟨Y, hY⟩ := this.2 (by rw [← transpose_mul, h, transpose_zero])
      refine ⟨Yᵀ, ?_⟩
      rw [← transpose_transpose (A.HX * γ1), ← hY, transpose_mul, transpose_transpose]
  have hmem : γ1 ∈ Hom1 B A ↔
      (∃ γ2 : Matrix (Fin A.rZ) (Fin B.rZ) (ZMod 2), A.HZᵀ * γ2 = γ1 * B.HZᵀ) ∧
      (∃ γ0 : Matrix (Fin A.rX) (Fin B.rX) (ZMod 2), A.HX * γ1 = γ0 * B.HX) := by
    unfold Hom1
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨⟨γ2, γ1', γ0⟩, ⟨hc1, hc2⟩, rfl⟩
      exact ⟨⟨γ2, hc1⟩, ⟨γ0, hc2⟩⟩
    · rintro ⟨⟨γ2, hc1⟩, ⟨γ0, hc2⟩⟩
      exact ⟨⟨γ2, γ1, γ0⟩, ⟨hc1, hc2⟩, rfl⟩
  rw [hmem, h2, h0, matP_mulVec_vec, ← Sum.elim_zero_zero, Sum.elim_eq_iff, vec_eq_zero_iff,
    vec_eq_zero_iff, and_comm]

/-- Corollary 3.2 (vectorisation of `Hom₁`), general form; Corollary B.4 is its instance at `B^∨`. -/
theorem main (A B : CSSCode) {kN kU : ℕ} (NB : Matrix (Fin B.n) (Fin kN) (ZMod 2))
    (UA : Matrix (Fin A.n) (Fin kU) (ZMod 2))
    (hNB : IsColumnBasis (LinearMap.ker (mulVecLin B.HX)) NB)
    (hUA : IsColumnBasis (LinearMap.ker (mulVecLin (A.HZᵀ)ᵀ)) UA) :
    ∃ e : Hom1 B A ≃ₗ[ZMod 2] LinearMap.ker (mulVecLin (matP B A NB UA)),
      ∀ γ1 : Hom1 B A,
        (e γ1 : Fin B.n × Fin A.n → ZMod 2) = vec (γ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) := by
  let L : Matrix (Fin A.n) (Fin B.n) (ZMod 2) →ₗ[ZMod 2] (Fin B.n × Fin A.n → ZMod 2) :=
    { toFun := vec
      map_add' := vec_add
      map_smul' := fun c x => vec_smul c x }
  have hmem : ∀ γ1 : Hom1 B A, L γ1 ∈ LinearMap.ker (mulVecLin (matP B A NB UA)) := by
    intro γ1
    rw [LinearMap.mem_ker, mulVecLin_apply]
    exact (mem_hom1_iff B A NB UA hNB hUA γ1).1 γ1.2
  let f : Hom1 B A →ₗ[ZMod 2] LinearMap.ker (mulVecLin (matP B A NB UA)) :=
    (L.comp (Hom1 B A).subtype).codRestrict _ hmem
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      have h : vec (x : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) = vec y := congrArg Subtype.val hxy
      exact Subtype.ext (vec_inj.1 h)
    · rintro ⟨v, hv⟩
      let γ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2) := Matrix.of fun i j => v (j, i)
      have hγv : vec γ1 = v := by
        ext ⟨j, i⟩; rfl
      have hγ : γ1 ∈ Hom1 B A := by
        rw [mem_hom1_iff B A NB UA hNB hUA, hγv]
        rw [LinearMap.mem_ker, mulVecLin_apply] at hv
        exact hv
      exact ⟨⟨γ1, hγ⟩, Subtype.ext hγv⟩
  exact ⟨LinearEquiv.ofBijective f hbij, fun γ1 => rfl⟩

end P2M_001818d8

theorem solution (A B : CSSCode) {kN kU : ℕ} (NvB : Matrix (Fin B.n) (Fin kN) (ZMod 2))
    (UA : Matrix (Fin A.n) (Fin kU) (ZMod 2))
    (hNvB : IsColumnBasis (LinearMap.ker (mulVecLin (B.HZᵀ)ᵀ)) NvB)
    (hUA : IsColumnBasis (LinearMap.ker (mulVecLin (A.HZᵀ)ᵀ)) UA) :
    ∃ e : Diag1 B A ≃ₗ[ZMod 2] LinearMap.ker (mulVecLin (matPCZ B A NvB UA)),
      ∀ ζ1 : Diag1 B A,
        (e ζ1 : Fin B.n × Fin A.n → ZMod 2) = vec (ζ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) := by
  have hN : IsColumnBasis (LinearMap.ker (mulVecLin B.dual.HX)) NvB := by
    have h : B.dual.HX = (B.HZᵀ)ᵀ := (transpose_transpose B.HZ).symm
    rw [h]
    exact hNvB
  exact P2M_001818d8.main A B.dual NvB UA hN hUA
