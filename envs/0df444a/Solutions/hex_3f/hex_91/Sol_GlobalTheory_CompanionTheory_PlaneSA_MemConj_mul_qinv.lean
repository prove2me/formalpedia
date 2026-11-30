-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.MemConj.mul_qinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:43:10.001573+00:00
-- url     : https://prove2.me/submissions/a4e12899-d433-4998-aca6-1bbad367eb92

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_6f.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureConjugationInvariant
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d7.hex_0d.Thm_GlobalTheory_CompanionTheory_PlaneSA_mul_star_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.MemConj
variable {F : Type} [Field F] [NumberField F] {d β : F}
namespace GlobalTheory.CompanionTheory.PlaneSA.MemConj
theorem _root_.solution {K : Type} [Field K] [Algebra F K] {e : Q d β K} (h : qn e ≠ 0) :
    e * qinv e = 1 := by
  have h1 : e * algebraMap K (Q d β K) (qn e)⁻¹ = algebraMap K (Q d β K) (qn e)⁻¹ * e :=
    (Algebra.commutes _ _).symm
  rw [qinv, ← mul_assoc, h1, mul_assoc, mul_star_eq, ← map_mul, inv_mul_cancel₀ h, map_one]
end GlobalTheory.CompanionTheory.PlaneSA.MemConj
