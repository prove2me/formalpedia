-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.diamond_action_on_classes
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:37:40.29794+00:00
-- url     : https://prove2.me/submissions/d703abca-0fe0-45cf-b9fb-27327e63fdac

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondActionOnHermitianChartClasses
import Theorems.hex_27.hex_65.Thm_GlobalTheory_Mem_Col2_DiaCl_card_stab_cl
import Theorems.hex_1f.hex_ba.Thm_GlobalTheory_Mem_Col2_DiaCl_cl_rep_eq
import Theorems.hex_8a.hex_48.Thm_GlobalTheory_Mem_Col2_DiaCl_cl_smul_eq
import Theorems.hex_19.hex_64.Thm_GlobalTheory_Mem_Col2_DiaCl_exists_move
import Theorems.hex_46.hex_d5.Thm_GlobalTheory_Mem_Col2_DiaCl_stab_dia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open DiaCl
theorem solution : ∀ {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ}
    {S : GStep E K n} {ST : Finset (HeightOneSpectrum (𝓞 E))} (A : TDat S ST) (T : ℕ), S.Ok → A.Ok T →
    (∀ P c, S.cl c.1 (A.diaPt P 1 c) = c) ∧
    (∀ P a b c, S.cl c.1 (A.diaPt P (a * b) c) = S.cl c.1 (A.diaPt P a (S.cl c.1 (A.diaPt P b c)))) ∧
    ∀ P a c, Nat.card (S.Stab (S.cl c.1 (A.diaPt P a c))) = Nat.card (S.Stab c) := by
  intro E K _ _ _ _ n S ST A T _ h
  refine ⟨fun P c => ?_, fun P a b c => ?_, fun P a c => ?_⟩
  · unfold TDat.diaPt
    rw [h.dia_one, cl_rep_eq]
  · unfold TDat.diaPt
    obtain ⟨g, hg⟩ := exists_move (S := S) c.1 (A.dia c.1 P b (S.rep c))
    rw [← cl_smul_eq c.1 g (A.dia c.1 P a _), ← h.dia_act, hg, h.dia_mul]
  · rw [card_stab_cl]
    unfold TDat.diaPt
    rw [stab_dia h]
