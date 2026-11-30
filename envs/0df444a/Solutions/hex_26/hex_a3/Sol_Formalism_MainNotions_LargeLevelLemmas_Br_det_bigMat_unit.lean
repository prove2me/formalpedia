-- Prove2me | solution 1 for Formalism.MainNotions.LargeLevelLemmas.Br.det_bigMat_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:33:53.819093+00:00
-- url     : https://prove2.me/submissions/e786c4c0-0944-4bd9-a0cf-9595bf094e8c

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
open Formalism.MainNotions.LargeLevelLemmas.Br
open Formalism.NG Matrix Module Kronecker
variable {R K : Type*} [CommRing K] {g n d : Type*} [Fintype g] [DecidableEq g] [Fintype n]
  [DecidableEq n] [Fintype d] [DecidableEq d]
namespace Formalism.MainNotions.LargeLevelLemmas.Br
theorem _root_.solution (F : R → K) (Θ : Matrix g g R) :
    (bigMat (fun a => (Matrix.of fun _ _ : Unit => F a)) Θ).det =
      (Matrix.of fun p q => F (Θ p q)).det := by
  have hb : bigMat (fun a => (Matrix.of fun _ _ : Unit => F a)) Θ =
      Matrix.reindex (Equiv.prodPUnit g).symm (Equiv.prodPUnit g).symm
        (Matrix.of fun p q => F (Θ p q)) := by
    ext ⟨p, u⟩ ⟨q, v⟩
    rfl
  rw [hb, Matrix.det_reindex_self]
end Formalism.MainNotions.LargeLevelLemmas.Br
