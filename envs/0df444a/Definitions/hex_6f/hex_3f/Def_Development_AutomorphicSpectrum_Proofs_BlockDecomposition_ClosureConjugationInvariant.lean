-- Prove2me | Definitions.hex_6f.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureConjugationInvariant
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureConjugationInvariant
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:58:30.793641+00:00
-- url     : https://prove2.me/theorems/6f3ffa08-c626-515c-92b1-7e839bb6df3b
-- title:
--   Closure Conjugation Invariant
-- statement:
--   Definitions and structural lemmas for Closure Conjugation Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosureConjugationInvariant.lean

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
namespace GlobalTheory.CompanionTheory.PlaneSA.MemConj
variable {F : Type} [Field F] [NumberField F] {d β : F}
def qinv {K : Type} [Field K] [Algebra F K] (e : Q d β K) : Q d β K :=
  algebraMap K (Q d β K) (qn e)⁻¹ * star e
def psi (w : Pl F) (y : Q d β (Kp w)) : Q d β (AF F) :=
  ⟨1 + inc w (y.re - 1), inc w y.imI, inc w y.imJ, inc w y.imK⟩
end GlobalTheory.CompanionTheory.PlaneSA.MemConj


