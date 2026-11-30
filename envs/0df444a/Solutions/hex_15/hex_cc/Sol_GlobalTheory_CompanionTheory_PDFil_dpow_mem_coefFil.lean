-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PDFil.dpow_mem_coefFil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:50.505202+00:00
-- url     : https://prove2.me/submissions/8b6661ef-62bd-46d2-aa1c-95e8568b6baa

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_8f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerPolynomialFiltration
import Theorems.hex_83.hex_33.Thm_GlobalTheory_CompanionTheory_PDFil_dpow_mem_fil
import Theorems.hex_09.hex_ce.Thm_GlobalTheory_CompanionTheory_PDFil_algebraMap_mem_coefFil
import Theorems.hex_e6.hex_da.Thm_GlobalTheory_CompanionTheory_PDFil_e_mem_coefFil
import Theorems.hex_23.hex_bc.Thm_GlobalTheory_CompanionTheory_PDFil_e_mem_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PDFil
variable {B : Type} [CommRing B] {J : Ideal B}
namespace GlobalTheory.CompanionTheory.PDFil
theorem _root_.solution (δ : DividedPowers J) (Q : PDPoly B) (η : DividedPowers (Q.ext J))
    (h : Q.IsStd δ η) {y : Q.P} (hy : y ∈ Q.ext J) (n : ℕ) :
    η.dpow n y ∈ coefFil δ Q n := by
  let S : Ideal Q.P :=
    { carrier := {y | y ∈ Q.ext J ∧ ∀ n, η.dpow n y ∈ coefFil δ Q n}
      add_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨Ideal.add_mem _ hx hy, fun n ↦ ?_⟩
        rw [η.dpow_add hx hy]
        refine Submodule.sum_mem _ fun p hp ↦ ?_
        have := mul_mem_coefFil δ Q (hx' p.1) (hy' p.2)
        rwa [Finset.HasAntidiagonal.mem_antidiagonal.1 hp] at this
      zero_mem' := by
        refine ⟨Ideal.zero_mem _, fun n ↦ ?_⟩
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact mem_coefFil_zero δ Q _
        · rw [η.dpow_eval_zero hn.ne']
          exact Submodule.zero_mem _
      smul_mem' := by
        rintro a y ⟨hy, hy'⟩
        refine ⟨Ideal.mul_mem_left _ a hy, fun n ↦ ?_⟩
        rw [smul_eq_mul, η.dpow_mul hy]
        exact (coefIdeal δ Q n).mul_mem_left _ (hy' n) }
  have hS : Q.ext J ≤ S := by
    refine sup_le (Ideal.map_le_iff_le_comap.2 fun j hj ↦ ?_) (Ideal.span_le.2 ?_)
    · refine ⟨Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hj), fun n ↦ ?_⟩
      rw [h.dp.dpow_comp j hj]
      exact algebraMap_mem_coefFil δ Q (dpow_mem_fil δ n hj)
    · rintro _ ⟨k, rfl⟩
      have h1 : Q.e 1 ∈ Q.ext J := e_mem_ext Q J 0
      refine ⟨e_mem_ext Q J k, fun n ↦ ?_⟩
      show η.dpow n (Q.e (k + 1)) ∈ coefFil δ Q n
      rw [← h.var (k + 1), η.dpow_comp (Nat.succ_ne_zero k) h1, h.var, ← nsmul_eq_mul]
      exact nsmul_mem (e_mem_coefFil δ Q (Nat.le_mul_of_pos_right n (Nat.succ_pos k))) _
  exact (hS hy).2 n
end GlobalTheory.CompanionTheory.PDFil
