-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegBound.degBdd_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:43:11.731188+00:00
-- url     : https://prove2.me/submissions/3d6fc70a-a462-4730-8a57-227ccaea34f7

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
import Theorems.hex_20.hex_74.Thm_GlobalTheory_CompanionTheory_DegBound_exists_normal_basis
import Theorems.hex_98.hex_33.Thm_GlobalTheory_CompanionTheory_DegBound_rows_mul_frame
import Theorems.hex_c0.hex_7b.Thm_GlobalTheory_CompanionTheory_DegBound_degG_le
import Theorems.hex_ca.hex_fa.Thm_GlobalTheory_CompanionTheory_DegBound_continuous_fin_part
import Theorems.hex_ea.hex_1d.Thm_GlobalTheory_CompanionTheory_DegBound_continuous_inf_part
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegBound
namespace GlobalTheory.CompanionTheory.DegBound
theorem _root_.solution : WedgeF → WedgeI → MulF → MulI → SzFin → FinSupp → LogAbsBasic → DegBasisG → DegBdd := by
  intro _ hW hF hI hS hFS _ hDB E _ _ _ n
  refine ⟨fun x => ⟨n * (Fintype.card (InfinitePlace E) * Real.posLog ((n : ℝ) * n) + logSizeM x.val), ?_⟩, fun W => ?_⟩
  · rintro _ ⟨W, rfl⟩
    obtain ⟨k, M, s, hk, hs, hli, hsp⟩ := exists_normal_basis W
    have h := hDB E n (Fin k) x M hli
    rw [hsp] at h
    rw [← h]
    exact degG_le hF hI hW hS hFS x M s hs hk
  · obtain ⟨k, M, s, hk, hs, hli, hsp⟩ := exists_normal_basis W
    have h : (fun x : GA E n => deg x W) = fun x => degG x M := by
      funext x
      have h := hDB E n (Fin k) x M hli
      rw [hsp] at h
      exact h.symm
    rw [h]
    refine ((continuous_finset_sum _ fun v _ => ?_).add (continuous_fin_part hF _)).neg
    exact continuous_inf_part v _ fun x =>
      (hFS E (Fin n) (Fin k) _ _ (rows_mul_frame x M s hs)).1 v
end GlobalTheory.CompanionTheory.DegBound
