-- Prove2me | Definitions.hex_92.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SepCountEqFactorialDegree
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_SepCountEqFactorialDegree
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T06:49:17.263227+00:00
-- url     : https://prove2.me/theorems/92ac1666-620e-5108-9966-9b37eb79982e
-- title:
--   Sep Count Eq Factorial Degree
-- statement:
--   Definitions and structural lemmas for Sep Count Eq Factorial Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SepCountEqFactorialDegree.lean

import Mathlib
import Definitions.hex_d1.hex_04.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SepCountNonneg
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.FlagCst
open Classical
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cmp.FlagCst.Polar
open MvPolynomial
def lamS {Ψ : Type} {N e : ℕ} (w : Fin e → Ψ × Fin N) (S : Finset (Fin e)) : Ψ → Fin N → ℝ :=
  fun τ k => ∑ r ∈ S, if (w r).1 = τ ∧ k ≤ (w r).2 then (1 : ℝ) else 0
end GlobalTheory.CompanionTheory.Ar.Cmp.FlagCst.Polar


