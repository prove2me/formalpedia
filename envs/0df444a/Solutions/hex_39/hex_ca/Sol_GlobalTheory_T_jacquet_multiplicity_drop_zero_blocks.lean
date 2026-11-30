-- Prove2me | solution 1 for GlobalTheory.T.jacquet_multiplicity_drop_zero_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:26:27.258609+00:00
-- url     : https://prove2.me/submissions/b9c2a7f7-5bcf-4994-99aa-81b188119a9a

import Mathlib
import Definitions.hex_00.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityDropZeroBlocks
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_7d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DropHom
import Definitions.hex_27.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardBlocksReindexStrictMonoStatement
import Definitions.hex_e2.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorProductDropZeroFactorsStatement
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityJacquetEqBorelJacquetOfS
import Definitions.hex_44.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityDropZeroBlocksStatement
import Theorems.hex_88.hex_1e.Thm_GlobalTheory_CompanionTheory_FineProd_JmDrop_jm_drop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {r r' N : ℕ} (y : Fin r → IrrGL k) (hd : ∑ a, (y a).1 = N) (o : Fin r' → Fin r), StrictMono o → (∀ j, (y j).1 ≠ 0 → j ∈ Set.range o) → ∀ (hd' : ∑ a, (y (o a)).1 = N) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), jm y hd π = jm (fun a => y (o a)) hd' π := by
  first | exact @GlobalTheory.CompanionTheory.FineProd.JmDrop.jm_drop | exact GlobalTheory.CompanionTheory.FineProd.JmDrop.jm_drop | (intros; apply GlobalTheory.CompanionTheory.FineProd.JmDrop.jm_drop <;> assumption)
end _root_.GlobalTheory.T
