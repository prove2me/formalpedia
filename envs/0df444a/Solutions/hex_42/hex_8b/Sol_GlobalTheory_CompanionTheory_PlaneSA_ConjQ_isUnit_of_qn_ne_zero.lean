-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.ConjQ.isUnit_of_qn_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:50:42.789507+00:00
-- url     : https://prove2.me/submissions/6dda06e0-57f0-4e31-8cef-c2572d059def

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_72.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionNormOneConjugate
import Theorems.hex_d7.hex_0d.Thm_GlobalTheory_CompanionTheory_PlaneSA_mul_star_eq
import Theorems.hex_a2.hex_8a.Thm_GlobalTheory_CompanionTheory_PlaneSA_star_mul_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.ConjQ
variable {F K : Type} [Field F] [Field K] [Algebra F K] {d β : F}
namespace GlobalTheory.CompanionTheory.PlaneSA.ConjQ
theorem _root_.solution {y : Q d β K} (h : qn y ≠ 0) : IsUnit y := by
  refine isUnit_iff_exists.2 ⟨(qn y)⁻¹ • star y, ?_, ?_⟩
  · rw [mul_smul_comm, mul_star_eq, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ h, map_one]
  · rw [smul_mul_assoc, star_mul_eq, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ h, map_one]
end GlobalTheory.CompanionTheory.PlaneSA.ConjQ
