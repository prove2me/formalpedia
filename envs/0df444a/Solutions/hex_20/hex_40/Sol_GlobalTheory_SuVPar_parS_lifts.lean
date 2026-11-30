-- Prove2me | solution 1 for GlobalTheory.SuVPar.parS_lifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:54:03.955018+00:00
-- url     : https://prove2.me/submissions/20201425-fe1a-4546-9824-c8b623bdd0aa

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_8b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestTypeParameterAscent
import Theorems.hex_cd.hex_ed.Thm_GlobalTheory_SuVPar_rho_diff
import Theorems.hex_92.hex_5d.Thm_GlobalTheory_SuVPar_wt_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SuVPar
namespace GlobalTheory.SuVPar
theorem _root_.solution : ∀ (n : ℕ), 1 ≤ n → ∀ (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (m : ℤ) (π' π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), Ext ε m π' π → ∀ lam' : Fin n → ℝ, IsParS lam' → (∃ S : Submodule ℂ H, IsKTypeS ε lam' π' (lowCh ε lam') S) → IsParU (fun a => lam' a + (m : ℝ) / n) ∧ ∑ a, (lam' a + (m : ℝ) / n) = (m : ℝ) := by
  intro n hn ε H _ _ m π' π hE lam' hP hS
  obtain ⟨hsum0, hinj, -⟩ := hP
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a b h
    exact hinj (add_right_cancel h)
  · intro a
    obtain ⟨S, hΛ, -, -, -, ⟨v, -, hv, hw⟩, -⟩ := hS
    obtain ⟨k1, hk1⟩ := wt_int hn ε m π' π hE _ hΛ v hv hw a
    obtain ⟨k2, hk2⟩ := rho_diff ε lam' hinj a
    refine ⟨k1 + k2 - n + 1, ?_⟩
    have hl : lowCh ε lam' a = lam' a + rhoNh ε lam' a - rhoCh ε lam' a := rfl
    push_cast
    linarith
  · rw [Finset.sum_add_distrib, hsum0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
end GlobalTheory.SuVPar
