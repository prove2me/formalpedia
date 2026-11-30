-- Prove2me | Definitions.hex_ae.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractingCentralUnipotentCongruence
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractingCentralUnipotentCongruence
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T05:23:38.294626+00:00
-- url     : https://prove2.me/theorems/ae1d9d53-6dd8-5134-ae4a-5d6eac6275a1
-- title:
--   Contracting Central Unipotent Congruence
-- statement:
--   Definitions and structural lemmas for Contracting Central Unipotent Congruence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractingCentralUnipotentCongruence.lean

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
noncomputable section
namespace GlobalTheory.CompanionTheory.ZjContract
open GroundTheory.Automorphic GroundTheory.Automorphic.Parabolic GroundTheory.Automorphic.GLnLocal
open GroundTheory.Automorphic.Iwasawa ValuativeRel Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def zjDiag {h N : ℕ} (d : Fin h → ℕ) (hd : ∑ a, d a = N) (t : kˣ) (j : Fin h) : Fin N → kˣ :=
  fun i => if Zl.JC.blockIdx d hd i ≤ j then t else 1
end GlobalTheory.CompanionTheory.ZjContract
end


