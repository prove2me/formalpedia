-- Prove2me | Definitions.hex_8c.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerArithAgreement
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerArithAgreement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T09:06:49.536333+00:00
-- url     : https://prove2.me/theorems/8ccfc05c-ec02-5efb-a738-99c1a6d9e26b
-- title:
--   Real Tower Arith Agreement
-- statement:
--   Definitions and structural lemmas for Real Tower Arith Agreement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RealTowerArithAgreement.lean

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2b.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArithmeticIntersectionMultilinearPolarStatement
import Definitions.hex_c3.hex_71.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FunctionalProductLinearFormsStatement
import Definitions.hex_a7.hex_22.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MonomialLinesPermutationStatement
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_48.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PResAboveCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Top.RootNum
def rc {N : ℕ} (i k : Fin N) : ℤ := (if (k : ℕ) + 1 = i then 1 else 0) - (if k = i then 1 else 0)
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
def rootC : Option (Ψ × Fin N) → Option (Ψ × Fin N) → ℤ
  | none, none => 1
  | none, some _ => 0
  | some _, none => 0
  | some p, some q => if q.1 = p.1 then rc p.2 q.2 else 0
section Lines
variable {M : RootModel Ψ N} {S : PB.AnSys (dimFl Ψ N) (Option (Ψ × Fin N))} {n : ℕ}
end Lines
def cS (lam : Wt Ψ N) (s : ℝ) : Option (Ψ × Fin N) → ℝ := fun o => o.elim s fun r => -lam r.1 r.2
variable (M : RootModel Ψ N) (II : IntersectionSystem)
section Limits
variable {M II} {S : PB.AnSys (dimFl Ψ N) (Option (Ψ × Fin N))} {n : ℕ}
end Limits
end GlobalTheory.CompanionTheory.Ar.Top.RootNum


