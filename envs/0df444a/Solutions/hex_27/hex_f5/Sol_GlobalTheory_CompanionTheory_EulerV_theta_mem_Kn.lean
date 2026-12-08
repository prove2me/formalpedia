-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EulerV.theta_mem_Kn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:08:28.764274+00:00
-- url     : https://prove2.me/submissions/bde3a3e2-b40f-4997-98b1-74b2c8ef67fa

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_31.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocEqOneOfMemGam
import Definitions.hex_4f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKGLIffVal
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_87.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteRestrictionVanishing
import Theorems.hex_88.hex_9e.Thm_GlobalTheory_CompanionTheory_EulerV_mem_Kf_iff
import Theorems.hex_b3.hex_78.Thm_GlobalTheory_CompanionTheory_EulerV_exists_Kf_lift
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_CompanionTheory_EulerV_pn_thF
import Theorems.hex_da.hex_0d.Thm_GlobalTheory_EulerTwKU_thF_mem_Kglob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EulerV
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.EulerV
theorem _root_.solution (hC : CjEx) {v : PlF E} {k : GL (Fin n) (Av v)} (hk : k ∈ Kn n v) :
    thetaGL n (cjv v) k ∈ Kn n v := by
  obtain ⟨x, hx, rfl⟩ := exists_Kf_lift hk
  rw [← pn_thF hC]
  exact mem_Kf_iff.1 (GlobalTheory.EulerTwKU.thF_mem_Kglob x hx) v
end GlobalTheory.CompanionTheory.EulerV
