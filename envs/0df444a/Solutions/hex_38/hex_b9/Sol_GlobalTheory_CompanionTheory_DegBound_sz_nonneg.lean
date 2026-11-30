-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegBound.sz_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:53:30.729398+00:00
-- url     : https://prove2.me/submissions/2bb666e8-6637-44e8-99cf-2f887e358f43

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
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

theorem solution {K ι κ : Type} [NormedField K] (g : Matrix ι κ K) : 0 ≤ sz g := by
  unfold sz
  exact Real.iSup_nonneg (fun p => norm_nonneg _)

