-- Prove2me | Definitions.hex_be.hex_0c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_SecondDifferenceCpowBound
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_SecondDifferenceCpowBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:58:52.387488+00:00
-- url     : https://prove2.me/theorems/be0c2446-a187-5627-a429-aba6315608cb
-- title:
--   Second Difference Cpow Bound
-- statement:
--   Definitions and structural lemmas for Second Difference Cpow Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/StripEstimates/SecondDifferenceCpowBound.lean

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology NumberField IsDedekindDomain
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real ArithmeticFunction.Moebius NumberTheorySymbols
namespace Ad3.S
namespace PLB
def v (k : ℕ) (s : ℂ) : ℂ := ((k : ℂ) + 1) ^ (-s)
def W (k : ℕ) (s : ℂ) : ℂ := ((k : ℂ) + 1) ^ (1 - s)
def D (k : ℕ) (s : ℂ) : ℂ := v k s - 2 * v (k + 1) s + v (k + 2) s
def E (k : ℕ) (s : ℂ) : ℂ := (s - 1) / 2 * (v k s + v (k + 1) s) - (W k s - W (k + 1) s)
end PLB
end Ad3.S
end


