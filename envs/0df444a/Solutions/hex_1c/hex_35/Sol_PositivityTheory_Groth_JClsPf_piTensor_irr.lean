-- Prove2me | solution 1 for PositivityTheory.Groth.JClsPf.piTensor_irr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:29:00.099485+00:00
-- url     : https://prove2.me/submissions/7b5e1da8-e9bc-464c-b199-d859631feb37

import Mathlib
import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_ab.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WordOccursIrreducibleSubquotient
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLe
import Definitions.hex_ce.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLengthStatement
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_25.hex_b0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_JacquetFunctionalClass
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_11.hex_9c.Thm_GlobalTheory_ProdFiniteLength_piTensor_isIrreducible_of_schur
import Theorems.hex_32.hex_67.Thm_GlobalTheory_SchurAdm_schur_admissible
import Theorems.hex_6a.hex_10.Thm_GlobalTheory_SchurAdmissibility_schur_admissible
import Theorems.hex_58.hex_db.Thm_PositivityTheory_Tls2_BZGL_irreducibleAdmissibleGL_top
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M Zc.Cos
set_option synthInstance.maxHeartbeats 400000
open PositivityTheory PositivityTheory.Groth PositivityTheory.Groth.JClsPf
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Groth.JClsPf
theorem _root_.solution {h : ℕ} (x : Fin h → IrrGL k) : (piTensor fun a => (x a).rep).IsIrreducible :=
  GlobalTheory.ProdFiniteLength.piTensor_isIrreducible_of_schur _ (fun a => (x a).2.rep.irr) fun a φ hφ =>
    GlobalTheory.SchurAdm.schur_admissible _ (KO k (Fin (x a).1)) GlobalTheory.SplitFlip.isOpen_KO
      GlobalTheory.SplitFlip.isCompact_KO _ _ (x a).2.rep.irr
      (PositivityTheory.Tls2.BZGL.irreducibleAdmissibleGL_top k _ _ _ (x a).2.rep.smooth (x a).2.rep.irr) φ hφ
end PositivityTheory.Groth.JClsPf
