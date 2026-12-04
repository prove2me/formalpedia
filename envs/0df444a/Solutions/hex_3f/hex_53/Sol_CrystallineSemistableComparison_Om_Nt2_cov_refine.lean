-- Prove2me | solution 1 for CrystallineSemistableComparison.Om.Nt2.cov_refine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:54:02.183275+00:00
-- url     : https://prove2.me/submissions/f663371f-7494-4a58-975b-1fc63ae28eb3

import Mathlib
import Definitions.hex_59.hex_1a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_CovRefine
import Definitions.hex_03.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmoothCoordinateCover
import Definitions.hex_1f.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctorId
import Definitions.hex_72.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmegaPullId
import Definitions.hex_ff.hex_48.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CovOfLocal
import Definitions.hex_c1.hex_a1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_NeedPf
import Theorems.hex_b0.hex_59.Thm_P2M_CrystallineSemistableComparison_Om_Nt2_cov_of_local__7f49b3494583
import Theorems.hex_ad.hex_4c.Thm_GlobalTheory_CompanionTheory_CovEx_coord_basicOpen
import Theorems.hex_fd.hex_4f.Thm_GlobalTheory_CompanionTheory_CovEx_exists_basicOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Nt2
namespace CrystallineSemistableComparison.Om.Nt2
theorem _root_.solution : CovRefine := by
  intro K _ X q _ _ _ κ V hV
  refine cov_of_local' (fun W => ∃ k, W ≤ V k) q fun x => ?_
  have hx : x ∈ iSup V := by rw [hV]; trivial
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  obtain ⟨W, hW, hxW, hWk⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := V k) (x := x) hk
  have h : RingHom.Locally RingHom.IsStandardSmooth (q.appLE ⊤ W le_top).hom :=
    RingHom.smooth_iff_locally_isStandardSmooth.1 (q.smooth_appLE (isAffineOpen_top _) hW le_top)
  obtain ⟨f, hf, hst⟩ :=
    GlobalTheory.CompanionTheory.CovEx.exists_basicOpen RingHom.IsStandardSmooth RingHom.isStandardSmooth_respectsIso q hW h hxW
  obtain ⟨n, g, hg, he⟩ := hst.exists_etale_mvPolynomial
  exact ⟨_, n, hf, ⟨k, fun y hy => hWk (X.basicOpen_le f hy)⟩, GlobalTheory.CompanionTheory.CovEx.coord_basicOpen q hW f g hg he⟩
end CrystallineSemistableComparison.Om.Nt2
