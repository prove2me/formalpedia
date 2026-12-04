-- Prove2me | solution 1 for Formalism.IndefR.CxPass.BlockMetrics.blk_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:18:27.628918+00:00
-- url     : https://prove2.me/submissions/bb4ce174-24b9-46ae-bd74-2d8854cf875d

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
import Theorems.hex_f4.hex_32.Thm_Formalism_IndefR_CxPass_BlockMetrics_block_preserves_stable_subspace
import Theorems.hex_f7.hex_00.Thm_Formalism_L2_DIV_BlockDat_zE_mem
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_DIV_exists_mul_of_range_le
import Theorems.hex_df.hex_d7.Thm_Formalism_L2_DIV_subspace_image_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.BlockMetrics
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
namespace Formalism.IndefR.CxPass.BlockMetrics
theorem _root_.solution (B : BlockDat K G Pl0) (ℓ ℓ' : Lvl K G) (Z : Submodule K B.S.Forms)
    (hZ : ∀ g, Z ≤ Z.comap (B.r g)) (T : Matrix (Fin (B.nV ℓ')) (Fin (B.nV ℓ)) K) (a : MonoidAlgebra K G)
    (hT : B.vE ℓ' * T = B.S.gaMat B.r a * B.vE ℓ) : ∃ W, T * B.zE ℓ Z = B.zE ℓ' Z * W := by
  apply exists_mul_of_range_le
  rintro _ ⟨y, rfl⟩
  rw [show B.zE ℓ' Z = subE (B.Z0 ℓ' Z) from rfl, (subspace_image_spec K _ (B.Z0 ℓ' Z)).2,
    Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
  exact block_preserves_stable_subspace B ℓ ℓ' Z hZ T a hT (B.zE_mem ℓ Z y)
end Formalism.IndefR.CxPass.BlockMetrics
