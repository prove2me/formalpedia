-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Princ.atIn_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:03:18.0533+00:00
-- url     : https://prove2.me/submissions/06009355-abe3-4c75-bd19-dbd00014f986

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_e5.hex_1c.Thm_GlobalTheory_Mem_Col2_tdatY_ok
import Theorems.hex_50.hex_77.Thm_GlobalTheory_Mem_Col2_tdatY_tied
import Theorems.hex_05.hex_48.Thm_GlobalTheory_Mem_Col2_Ys_triv_off
import Theorems.hex_4a.hex_32.Thm_GlobalTheory_Mem_Col2_Princ_free
import Theorems.hex_99.hex_8d.Thm_Formalism_L2_Col_T_unif
import Theorems.hex_b7.hex_a1.Thm_Formalism_L2_Col_moveHyp_of_ok


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
open GlobalTheory.Mem.Col2.Princ
variable (X : Fields) (Pr : Primes X) (R : Ranks) (u : Pr.Word)
variable (Jt : ∀ i, (Formalism.L2.Ker.DVar X.Tau (R.N i) (R.N (i + 1)) →₀ ℕ) → ℂ)
variable {X Pr R}
namespace GlobalTheory.Mem.Col2.Princ
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (hf : X.f = R.f) :
    ∃ psi, (atIn X Pr R u Jt psi).Ok := by
  have hpsi : ∀ P : Pr.vT u, ∃ ψ : AddChar (Res P.1) ℂ, ψ ≠ 1 := by
    intro P
    obtain ⟨ψ, hψ⟩ := (AddChar.exists_apply_ne_zero (a := (1 : Res P.1))).2 one_ne_zero
    exact ⟨ψ, fun h => hψ (by rw [h]; rfl)⟩
  choose psi hpsi using hpsi
  exact ⟨psi, hPr.T_prime u, (hPr.vT_card u).trans hf, fun P => hPr.vT_norm u P.1 P.2,
    fun i => tdatY_ok _ _ _ _ _ _ (fun P => (moveHyp_of_ok hPr u P).ne) (T_unif hX hPr u),
    fun i => tdatY_tied _ _ _ _ _ _ (moveHyp_of_ok hPr u) (T_unif hX hPr u)
      (fun _ w => absurd w.2 (Finset.notMem_empty _)) fun P => Ys.triv_off P.1,
    hpsi, free u Jt hX hPr hbig, Nat.one_pos, one_pos, one_lt_two⟩
end GlobalTheory.Mem.Col2.Princ
