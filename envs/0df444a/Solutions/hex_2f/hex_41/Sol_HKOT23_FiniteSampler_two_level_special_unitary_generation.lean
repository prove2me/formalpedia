-- Prove2me | solution 1 for HKOT23.FiniteSampler.two_level_special_unitary_generation
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T11:25:55.066126+00:00
-- url     : https://prove2.me/submissions/4ec6f883-b8ab-4fc1-945a-6415b5666f39

import Mathlib
import Theorems.hex_94.hex_72.Thm_HKOT23_FiniteSampler_givens_first_column
import Theorems.hex_a6.hex_7c.Thm_HKOT23_FiniteSampler_fixed_column_compression
import Theorems.hex_0e.hex_30.Thm_HKOT23_FiniteSampler_reassociate_two_level_blocks

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

open Matrix HKOT23.FiniteSampler

private abbrev SU (I : Type*) [Fintype I] [DecidableEq I] := Matrix.specialUnitaryGroup I ℂ

private def reindexSpecial {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (U : SU I) : SU J :=
  ⟨Matrix.reindex e e U.val, by
    obtain ⟨hU,hD⟩ := Matrix.mem_specialUnitaryGroup_iff.mp U.property
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_,by rwa [Matrix.det_reindex_self]⟩
    rw [Matrix.mem_unitaryGroup_iff]
    have h : U.val*U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    have Hstar : (Matrix.reindex e e U.val)ᴴ = Matrix.reindex e e U.valᴴ := by ext i j; rfl
    change (Matrix.reindex e e U.val)*(Matrix.reindex e e U.val)ᴴ = _
    rw [Hstar]
    change (Matrix.reindexRingEquiv ℂ e U.val)*(Matrix.reindexRingEquiv ℂ e U.valᴴ) = _
    rw [← map_mul,h,map_one]⟩

private def liftRight {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (U : SU J) : SU (I ⊕ J) :=
  ⟨Matrix.fromBlocks 1 0 0 U.val, by
    obtain ⟨hU,hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp U.property
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_,?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      have h : U.val*U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
      change Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 U.val *
        (Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 U.val)ᴴ = 1
      rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
      simpa [h] using (Matrix.fromBlocks_one (l:=I) (m:=J) (α:=ℂ))
    · rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,hdet,mul_one]⟩

private def liftIn {I J E : Type*} [Fintype I] [Fintype J] [Fintype E]
    [DecidableEq I] [DecidableEq J] [DecidableEq E] (e : I ⊕ J ≃ E) : SU J →* SU E where
  toFun U := reindexSpecial e (liftRight U)
  map_one' := by
    apply Subtype.ext
    change Matrix.reindex e e (Matrix.fromBlocks 1 0 0 1) = 1
    rw [Matrix.fromBlocks_one]
    exact (Matrix.reindexRingEquiv ℂ e).map_one
  map_mul' U V := by
    apply Subtype.ext
    change (Matrix.reindexRingEquiv ℂ e) (Matrix.fromBlocks 1 0 0 (U.val*V.val)) =
      (Matrix.reindexRingEquiv ℂ e) (Matrix.fromBlocks 1 0 0 U.val) *
      (Matrix.reindexRingEquiv ℂ e) (Matrix.fromBlocks 1 0 0 V.val)
    rw [← map_mul,Matrix.fromBlocks_multiply]
    simp

private theorem reindex_blocks {I J K E : Type*} (e : I ⊕ K ≃ E) (x : J ≃ K) (U : Matrix J J ℂ)
    [DecidableEq I] :
    Matrix.reindex e e (Matrix.fromBlocks 1 0 0 (Matrix.reindex x x U)) =
      Matrix.reindex (((Equiv.refl I).sumCongr x).trans e) (((Equiv.refl I).sumCongr x).trans e)
        (Matrix.fromBlocks 1 0 0 U) := by
  ext i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [Matrix.reindex_apply,Matrix.submatrix_apply]

theorem solution (n : ℕ) (H : Subgroup (SU (Fin (2+n))))
    (hH : ∀ (e : Fin 2 ⊕ Fin n ≃ Fin (2+n)) (W : SU (Fin 2)) (U : SU (Fin (2+n))),
      U.val = Matrix.reindex e e (Matrix.fromBlocks W.val 0 0 1) → U ∈ H) : H = ⊤ := by
  classical
  induction n with
  | zero =>
    apply top_unique
    intro U _
    let e : Fin 2 ⊕ Fin 0 ≃ Fin (2+0) := finSumFinEquiv
    have hleft (i : Fin 2) : e (Sum.inl i) = i := rfl
    refine hH e U U (by
      ext i j
      have H₁ : e.symm i = Sum.inl i := e.injective (by simp [hleft])
      have H₂ : e.symm j = Sum.inl j := e.injective (by simp [hleft])
      simp [Matrix.reindex_apply,Matrix.submatrix_apply,H₁,H₂])
  | succ n ih =>
    apply top_unique
    intro U _
    obtain ⟨V,hV,hcol⟩ := givens_first_column (n+1) H hH U
    let e : Fin 1 ⊕ Fin (2+n) ≃ Fin (2+(n+1)) :=
      finSumFinEquiv.trans (finCongr (by omega))
    have e₀ : e (Sum.inl 0) = 0 := by apply Fin.ext; rfl
    let U' := reindexSpecial e.symm (V*U)
    have hcol' (i : Fin 1 ⊕ Fin (2+n)) : U'.val i (Sum.inl 0) =
        if i = Sum.inl 0 then 1 else 0 := by
      change (V*U).val (e i) (e (Sum.inl 0)) = _
      rw [e₀,hcol]
      have H : e i = 0 ↔ i = Sum.inl 0 := by rw [← e₀,e.injective.eq_iff]
      simp only [H]
    obtain ⟨W,hW⟩ := fixed_column_compression (2+n) U' hcol'
    let R := liftIn e
    have hChild (x : Fin 2 ⊕ Fin n ≃ Fin (2+n)) (D : SU (Fin 2)) (B : SU (Fin (2+n)))
        (hB : B.val = Matrix.reindex x x (Matrix.fromBlocks D.val 0 0 1)) :
        B ∈ H.comap R := by
      change R B ∈ H
      let e₁ := ((Equiv.refl (Fin 1)).sumCongr x).trans e
      let e₂ := (Equiv.sumAssoc (Fin 2) (Fin 1) (Fin n)).symm.trans
          ((Equiv.sumComm (Fin 2) (Fin 1)).sumCongr (Equiv.refl (Fin n)))
        |>.trans (Equiv.sumAssoc (Fin 1) (Fin 2) (Fin n)) |>.trans e₁
      let f : Fin 1 ⊕ Fin n ≃ Fin (n+1) := finSumFinEquiv.trans (finCongr (by omega))
      let e₃ := ((Equiv.refl (Fin 2)).sumCongr f.symm).trans e₂
      refine hH e₃ D (R B) ?_
      change Matrix.reindex e e (Matrix.fromBlocks 1 0 0 B.val) = _
      rw [hB,reindex_blocks]
      change Matrix.reindex e₁ e₁ (Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks D.val 0 0 1)) = _
      rw [reassociate_two_level_blocks e₁ D.val]
      ext i j
      obtain ⟨i,rfl⟩ := e₂.surjective i
      obtain ⟨j,rfl⟩ := e₂.surjective j
      simp only [e₃,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.trans_apply,
        Equiv.symm_apply_apply,Equiv.sumCongr_symm]
      rcases i with i|i <;> rcases j with j|j <;>
        simp [e₂,Matrix.one_apply]
    have hEq : H.comap R = ⊤ := ih _ hChild
    have HW : R W ∈ H := by change W ∈ H.comap R; rw [hEq]; exact Subgroup.mem_top _
    have hRU : R W = V*U := by
      apply Subtype.ext
      change Matrix.reindex e e (Matrix.fromBlocks 1 0 0 W.val) = _
      rw [← hW]
      ext i j
      simp [U',reindexSpecial,Matrix.reindex_apply,Matrix.submatrix_apply]
    rw [hRU] at HW
    simpa using H.mul_mem (H.inv_mem hV) HW
