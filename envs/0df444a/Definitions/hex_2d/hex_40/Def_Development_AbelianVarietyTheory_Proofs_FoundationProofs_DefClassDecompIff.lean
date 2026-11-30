-- Prove2me | Definitions.hex_2d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefClassDecompIff
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefClassDecompIff
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T02:05:16.221818+00:00
-- url     : https://prove2.me/theorems/2d4054e4-33e8-5455-b794-01de666b5e15
-- title:
--   Def Class Decomp Iff
-- statement:
--   Definitions and structural lemmas for Def Class Decomp Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DefClassDecompIff.lean

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_57.hex_25.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_DoubleCosetDecomposition
import Definitions.hex_9b.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LeftInvOfUnitary
import Definitions.hex_b2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsOpenStabilizerCompletedLatticeAdelicUnitary
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Theorems.hex_1a.hex_c0.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelSubgroupStabilizers_mem_stabAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DecompCompare
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LevelSubgroupStabilizers Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Group
variable {G : Type} [Group G] (Γ K : Subgroup G)
end Group
section Stab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
def stabEquiv (K : Subgroup (HA (AF F) σ J)) (g : HA (AF F) σ J) :
    stabAt σ J K g ≃ Unfold.stab (ratPts σ J) K g where
  toFun γ := ⟨⟨γ.1, ((mem_stabAt σ J K g γ.1).1 γ.2).1⟩, by
    have h := ((mem_stabAt σ J K g γ.1).1 γ.2).2
    rw [mul_assoc] at h
    exact h⟩
  invFun γ := ⟨γ.1.1, (mem_stabAt σ J K g γ.1.1).2 ⟨γ.1.2, by
    rw [mul_assoc]
    exact γ.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
end Stab
variable (D : D7)
end GlobalTheory.DecompCompare


