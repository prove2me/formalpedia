-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DepthZeroJac.fixed_inj_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:22:06.537492+00:00
-- url     : https://prove2.me/submissions/2184885f-95e6-4365-baef-acfa174caa7c

import Mathlib
import Definitions.hex_c9.hex_8a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MetaplecticLowRank_LowC
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_52.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FixedInjSmooth
import Theorems.hex_98.hex_89.Thm_GlobalTheory_DepthZeroJac_antitone_expo
import Theorems.hex_28.hex_43.Thm_GlobalTheory_DepthZeroJac_claim_of_antitone
import Theorems.hex_26.hex_29.Thm_GlobalTheory_DepthZeroJac_eventually_mem_twKer
import Theorems.hex_59.hex_b4.Thm_GlobalTheory_IwahoriInj_eventually_mem_twKer
import Theorems.hex_7c.hex_41.Thm_GlobalTheory_IwahoriInj_exists_deep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DepthZeroJac
open PositivityTheory.LowerBoundConstant GlobalTheory GlobalTheory.Published GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead Topology
open GlobalTheory.DepthZeroJac GlobalTheory.StepData GlobalTheory.IwahoriInj
namespace GlobalTheory.CompanionTheory.DepthZeroJac
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n s : ℕ) (d : Fin s → ℕ) (e : (Σ a, Fin (d a)) ≃ Fin n) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) k) V) (hπ : IsSmooth π) :
    ∀ v ∈ fixed π (Gx k e),
      (Submodule.Quotient.mk v : Jacquet π (unipRad k e)) = 0 → v = 0 := by
  intro v hv h0
  obtain ⟨c, hc0, hc1, hc2⟩ := exists_deep (k := k) 1
  have h1 : v ∈ twKer π (unipRad k e) 1 := (Submodule.Quotient.mk_eq_zero _).1 h0
  obtain ⟨M, hM⟩ := (eventually_mem_twKer (hc := hc0) hc1 hc2 h1).exists
  exact claim_of_antitone hc1 hc2 hπ _ _ rfl (antitone_expo M) v hv hM
end GlobalTheory.CompanionTheory.DepthZeroJac
