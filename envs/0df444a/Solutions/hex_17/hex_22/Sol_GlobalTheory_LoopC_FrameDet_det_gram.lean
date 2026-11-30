-- Prove2me | solution 1 for GlobalTheory.LoopC.FrameDet.det_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:28:07.468298+00:00
-- url     : https://prove2.me/submissions/e2851c96-d1a5-499c-8161-067f3ddd06bf

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeLatIn
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_28.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscriminantOrderCommonFixedLatticeEmbeddedData
import Definitions.hex_97.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetFromBlocksSingle
import Definitions.hex_fc.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxNOneMulAbsNorm
import Theorems.hex_42.hex_57.Thm_GlobalTheory_LoopC_FrameDet_hT_fvec
import Theorems.hex_01.hex_66.Thm_GlobalTheory_LoopC_FrameDet_Dl_succ
import Theorems.hex_5f.hex_a5.Thm_GlobalTheory_LoopC_FrameDet_Dl_self
import Theorems.hex_28.hex_6c.Thm_GlobalTheory_SA_TransvG_det_fromBlocks_last


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FrameDet
open GlobalTheory.Mass GlobalTheory.Mass.DiscOrder Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace GlobalTheory.LoopC.FrameDet
theorem _root_.solution (F : FlagG S r T) (F' : FlagG S r T') :
    (Matrix.of fun i j => S.hT (Sum.elim F.fvec F'.fvec i) (Sum.elim F.fvec F'.fvec j)).det =
      (-1) ^ (r + 1) * Gflag F F' := by
  have e : (Matrix.of fun i j => S.hT (Sum.elim F.fvec F'.fvec i) (Sum.elim F.fvec F'.fvec j)) =
      fromBlocks (diagonal fun a => if a = Fin.last r then -T else 0) (Zhat F F') (Zhat F F')ᴴ
        (diagonal fun a => if a = Fin.last r then -T' else 0) := by
    ext (a | a) (b | b)
    · exact hT_fvec F a b
    · rfl
    · exact (S.herm.eq _ _).symm
    · exact hT_fvec F' a b
  rw [e, GlobalTheory.SA.TransvG.det_fromBlocks_last, ← conjTranspose_submatrix, det_conjTranspose, det_conjTranspose,
    Gflag, Dl_succ, Dl_self]
end GlobalTheory.LoopC.FrameDet
