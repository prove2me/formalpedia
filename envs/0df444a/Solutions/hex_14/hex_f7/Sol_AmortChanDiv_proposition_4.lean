-- Prove2me | solution 1 for AmortChanDiv.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:15:31.788121+00:00
-- url     : https://prove2.me/submissions/f407b0a7-a792-4964-be7a-4b9443cc3377

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences

open Matrix MatrixMap RegChannelRenyi AmortChanDiv
open scoped ComplexOrder Kronecker

namespace AmortChanDivP4

lemma idTensor_isCPTP (A : Type) {B C : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] (E : MatrixMap B C ℂ) (hE : IsCPTP E) :
    IsCPTP (idTensor A E) :=
  ⟨MatrixMap.IsCompletelyPositive.kron MatrixMap.IsCompletelyPositive.id hE.1,
    MatrixMap.IsTracePreserving.kron MatrixMap.IsTracePreserving.id hE.2⟩

lemma density_map {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (E : MatrixMap B C ℂ) (hE : IsCPTP E) (σ : Matrix B B ℂ) (hσ : IsDensity σ) :
    IsDensity (E σ) :=
  ⟨hE.1.IsPositive hσ.1, (hE.2 σ).trans hσ.2⟩

/-- The trace channel `X ↦ tr X` onto a one-dimensional system. -/
noncomputable def trCh (c : Type) [Fintype c] [DecidableEq c] : MatrixMap c (Fin 1) ℂ :=
  ∑ x : c, MatrixMap.conj (Matrix.of fun (_ : Fin 1) (j : c) => if j = x then (1 : ℂ) else 0)

lemma trCh_apply {c : Type} [Fintype c] [DecidableEq c] (X : Matrix c c ℂ) :
    trCh c X = Matrix.of fun _ _ => X.trace := by
  ext i j
  simp [trCh, Matrix.sum_apply, Matrix.mul_apply, Matrix.trace, Matrix.conjTranspose_apply]

lemma trCh_isCPTP (c : Type) [Fintype c] [DecidableEq c] : IsCPTP (trCh c) := by
  refine ⟨?_, fun X => ?_⟩
  · exact MatrixMap.IsCompletelyPositive.finset_sum fun x =>
      MatrixMap.conj_isCompletelyPositive _
  · rw [trCh_apply]
    simp [Matrix.trace]

lemma one_le_D {c : Type} [Fintype c] [DecidableEq c] (D : DivFamily) (hD : IsGenDiv D)
    (ρ σ : Matrix c c ℂ) (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    D (Fin 1) (Matrix.of fun _ _ => (1 : ℂ)) (Matrix.of fun _ _ => (1 : ℂ)) ≤ D c ρ σ := by
  have h := hD.1 c (Fin 1) (trCh c) (trCh_isCPTP c) ρ σ hρ hσ
  rwa [trCh_apply, trCh_apply, hρ.2, hσ.2] at h

lemma one_density : IsDensity (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => (1 : ℂ)) := by
  have h : (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => (1 : ℂ)) = 1 := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [h]
  exact ⟨Matrix.PosSemidef.one, by simp⟩

lemma exists_density (c : Type) [Fintype c] [DecidableEq c] [Nonempty c] :
    ∃ ρ : Matrix c c ℂ, IsDensity ρ := by
  obtain ⟨x⟩ := ‹Nonempty c›
  refine ⟨Matrix.diagonal (Pi.single x 1), ?_, ?_⟩
  · refine Matrix.PosSemidef.diagonal fun i => ?_
    by_cases h : i = x
    · subst h; simp
    · simp [h]
  · simp [Matrix.trace_diagonal]

lemma le_sub_of_nonpos (x y : EReal) (hy : y ≤ 0) (hy' : y ≠ ⊥) : x ≤ x - y := by
  induction y using EReal.rec with
  | bot => exact absurd rfl hy'
  | top => exact absurd hy (by simp)
  | coe t =>
    have ht : t ≤ 0 := by exact_mod_cast hy
    rw [sub_eq_add_neg, ← EReal.coe_neg]
    exact le_add_of_nonneg_right (by exact_mod_cast neg_nonneg.mpr ht)

end AmortChanDivP4

open AmortChanDivP4 in
theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] (D : DivFamily) (hD : IsGenDiv D) (hF : IsFaithful D)
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) :
    chanD D N M ≤ amortD D N M ∧
    ((∀ (d : Type) [Fintype d] [DecidableEq d] (ρ : Matrix d d ℂ), IsDensity ρ → 0 ≤ D d ρ ρ) →
      0 ≤ chanD D N M) := by
  refine ⟨?_, fun h0 => ?_⟩
  · refine iSup_le fun k => iSup_le fun ρ => iSup_le fun hρ => ?_
    refine le_trans ?_ (le_iSup_of_le k (le_iSup_of_le ρ (le_iSup_of_le ρ
      (le_iSup_of_le ⟨hρ, hρ⟩ le_rfl))))
    exact le_sub_of_nonpos _ _ (hF _ ρ hρ) (hD.2 _ ρ ρ hρ hρ)
  · obtain ⟨ρ, hρ⟩ := exists_density (Fin (0 + 1) × a)
    refine le_trans ?_ (le_iSup_of_le 0 (le_iSup_of_le ρ (le_iSup_of_le hρ le_rfl)))
    exact (h0 (Fin 1) _ one_density).trans (one_le_D D hD _ _
      (density_map _ (idTensor_isCPTP _ N hN) ρ hρ) (density_map _ (idTensor_isCPTP _ M hM) ρ hρ))
