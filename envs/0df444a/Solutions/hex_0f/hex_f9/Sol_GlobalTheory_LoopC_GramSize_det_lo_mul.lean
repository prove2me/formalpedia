-- Prove2me | solution 1 for GlobalTheory.LoopC.GramSize.det_lo_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:42:07.003898+00:00
-- url     : https://prove2.me/submissions/01b8d197-c522-4481-96a1-5807ba5ed51f

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_c0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGramRepresentativeSizeLeHHSq
import Theorems.hex_4d.hex_a4.Thm_GlobalTheory_LoopC_GramSize_sub_mul
import Theorems.hex_90.hex_11.Thm_GlobalTheory_LoopC_GramSize_det_lo
import Theorems.hex_59.hex_18.Thm_GlobalTheory_LoopC_GramSize_lt_of_not_range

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
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.GramSize
variable {K : Type} [Field K] {N n : ℕ}
namespace GlobalTheory.LoopC.GramSize
theorem _root_.solution {L : Matrix (Fin N) (Fin N) K} (h : IsLoUni L) (W : Matrix (Fin N) (Fin N) K)
    (hn : n ≤ N) (J : Fin n → Fin N) :
    ((L * W).submatrix (Fin.castLE hn) J).det = (W.submatrix (Fin.castLE hn) J).det := by
  have hsub : (L * W).submatrix (Fin.castLE hn) J =
      L.submatrix (Fin.castLE hn) (Fin.castLE hn) * W.submatrix (Fin.castLE hn) J :=
    GlobalTheory.LoopC.GramSize.sub_mul L W _ J (Fin.castLE hn) (Fin.castLE_injective hn) (fun i j k hk => by
      rw [(h _ _).1 (lt_of_not_range hn i k hk), zero_mul])
  rw [hsub, Matrix.det_mul, det_lo h _ (Fin.strictMono_castLE hn), one_mul]
end GlobalTheory.LoopC.GramSize
