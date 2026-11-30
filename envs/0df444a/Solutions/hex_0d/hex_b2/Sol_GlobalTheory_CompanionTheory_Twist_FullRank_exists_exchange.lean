-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Twist.FullRank.exists_exchange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:56:23.151661+00:00
-- url     : https://prove2.me/submissions/ce959d15-8fca-4904-8e7c-a07590878212

import Mathlib
import Definitions.hex_0e.hex_65.Def_Formalism_LatticeRigidity_HeightMinimum_PackingCountGeometricMean
import Definitions.hex_b8.hex_33.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_NormDetLeFactorialMulProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Twist GlobalTheory.CompanionTheory.Twist.FullRank
namespace GlobalTheory.CompanionTheory.Twist.FullRank
theorem _root_.solution {E : Type} [Field E] {a d : ℕ} (γ : Matrix (Fin d) (Fin a) E)
    (hγ : γ.rank = a) (v : Fin a → E) (hv : v ≠ 0) :
    ∃ (s : Fin a → Fin d) (k : Fin a), ((γ.submatrix s id).updateRow k v).det ≠ 0 := by
  classical
  have hfr : Module.finrank E (Submodule.span E (Set.range γ.row)) = a := by
    rw [← Matrix.rank_eq_finrank_span_row, hγ]
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq E (Set.range γ.row)
  have hs : ∀ i : Fin a, ∃ r, γ.row r = f (Fin.cast hfr.symm i) := fun i => hf _
  choose s hs using hs
  have hli' : LinearIndependent E (γ.submatrix s id).row := by
    have h2 := hli.comp (Fin.cast hfr.symm) (Fin.cast_injective _)
    have h3 : (γ.submatrix s id).row = f ∘ Fin.cast hfr.symm := by
      funext i
      exact hs i
    rw [h3]
    exact h2
  have hdet : (γ.submatrix s id).det ≠ 0 := by
    have := Matrix.linearIndependent_rows_iff_isUnit.1 hli'
    exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero
  refine ⟨s, ?_⟩
  by_contra hcon
  push_neg at hcon
  apply hv
  set B := γ.submatrix s id with hB
  have hz : Bᵀ.cramer v = 0 := by
    funext k
    rw [cramer_apply, updateCol_transpose, det_transpose]
    exact hcon k
  have h3 := mulVec_cramer Bᵀ v
  rw [hz, mulVec_zero, det_transpose] at h3
  exact (smul_eq_zero.1 h3.symm).resolve_left hdet
end GlobalTheory.CompanionTheory.Twist.FullRank
