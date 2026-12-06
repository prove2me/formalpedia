-- Prove2me | Definitions.hex_01.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_EUInvApply
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_EUInvApply
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T20:00:27.967755+00:00
-- url     : https://prove2.me/theorems/01811bbc-b9d7-51ca-bab2-b94f320497ba
-- title:
--   EUInv Apply
-- statement:
--   Definitions and structural lemmas for EUInv Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/SignatureIntegrality/SignatureTorusFixedPoints/EUInvApply.lean

import Definitions.hex_7a.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_HodgeTateFromSandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix Polynomial GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
namespace UpperTheory.V.Z.Sym.Sig
open Classical Loc Glob
section Alg
variable {K : Type} [Field K] {Δ s : K}
theorem neg_sq (hs : s * s = Δ) : (-s) * (-s) = Δ := by rw [neg_mul_neg, hs]
def lft (s a b : K) : Lsq K Δ := ⟨(a + b) / 2, (a - b) / (2 * s)⟩
end Alg
section Alg2
variable {K : Type} [Field K] {Δ s : K}
end Alg2
section Int
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {O : Type} [CommRing O] [Algebra O k] {Δ s : k}
end Int
end UpperTheory.V.Z.Sym.Sig
end


