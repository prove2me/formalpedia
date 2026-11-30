-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContractingCosets.val_le_one_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:39:35.451159+00:00
-- url     : https://prove2.me/submissions/23bebe5d-0834-4367-afb0-524da98e482a

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_61.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideSide
import Definitions.hex_68.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractingDoubleCosetMeasurable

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContractingCosets
open ValuativeRel Matrix GroundTheory.Automorphic.GLnLocal
variable {k : Type} [Field k] [ValuativeRel k]
namespace GlobalTheory.CompanionTheory.ContractingCosets
theorem _root_.solution {N : ℕ} [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {g : GL (Fin N) k} (hg : g ∈ integralGL k N) (i j : Fin N) :
    valuation k ((g : Matrix (Fin N) (Fin N) k) i j) ≤ 1 :=
  (Valuation.mem_integer_iff _ _).mp (((mem_integralGL_iff k N).1 hg).1 i j)
end GlobalTheory.CompanionTheory.ContractingCosets
