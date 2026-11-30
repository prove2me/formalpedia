-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.SRel.listProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:53:45.912947+00:00
-- url     : https://prove2.me/submissions/95585073-9154-4c8d-b4fd-ea7cd8ee96ff

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
open Formalism.FourierDecayAlt.P.NormalFormRelations.SRel
variable {A A' : Type} [Ring A] [StarRing A] [Algebra ℂ A] [Ring A'] [StarRing A'] [Algebra ℂ A'] (R : SRel A A')
variable {R}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations.SRel
theorem _root_.solution {ι : Type} (l : List ι) {f : ι → A} {f' : ι → A'} (h : ∀ i ∈ l, R.r (f i) (f' i)) :
    R.r (l.map f).prod (l.map f').prod := by
  induction l with
  | nil => simpa using R.one
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact R.mul (h a List.mem_cons_self) (ih fun i hi => h i (List.mem_cons_of_mem _ hi))
end Formalism.FourierDecayAlt.P.NormalFormRelations.SRel
