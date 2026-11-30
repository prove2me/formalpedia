-- Prove2me | solution 1 for GlobalTheory.ThetaRank.map_allK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:54:49.141204+00:00
-- url     : https://prove2.me/submissions/296e82e0-a8bd-4717-bb00-db0fd32701a3

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ThetaSeriesDatumMemLevelTypeForms
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexRationalTmulCoord
import Theorems.hex_0a.hex_1e.Thm_GlobalTheory_ThetaRank_map_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaRank
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
namespace GlobalTheory.ThetaRank
theorem _root_.solution (i : X.Tw) (j : ℕ) (b : Bool) (k : ℕ) :
    (allK Y i j b k).map (eK Y i j b k) = ((V0 Y i j b).restrictScalars (X.O i)).baseChange (X.Ok i k) :=
  map_baseChange _ _
end GlobalTheory.ThetaRank
