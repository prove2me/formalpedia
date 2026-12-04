-- Prove2me | solution 1 for GlobalTheory.CuspGeo.RedBasisPf.abs_le_entSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:09:16.506574+00:00
-- url     : https://prove2.me/submissions/a9923b9b-1a17-4485-aa41-ee46d399b8bf

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_29.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SiegelCover
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelSetEntryBoundOfLatticeMin
import Definitions.hex_f8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ReducedBasisIntegralConjEntriesBoundedStatement
import Definitions.hex_63.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelReducedIntegralFormBoundedEntriesStatement
import Definitions.hex_59.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspIntegralBasisCovolumeConstant
import Definitions.hex_18.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulMatTranspose
import Definitions.hex_3d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TraceFormRealCoordinatesIntegralGramStatement
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsReducedBasisBoundedTypeOfInstance

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo GlobalTheory.ClassFin
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CuspGeo GlobalTheory.CuspGeo.RedBasisPf
variable (I : AutInst)
namespace GlobalTheory.CuspGeo.RedBasisPf
theorem _root_.solution {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) : |X i j| ≤ entSum X := by
  unfold entSum
  calc |X i j| ≤ ∑ j', |X i j'| :=
        Finset.single_le_sum (f := fun j' => |X i j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', |X i' j'| :=
        Finset.single_le_sum (f := fun i' => ∑ j', |X i' j'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
end GlobalTheory.CuspGeo.RedBasisPf
