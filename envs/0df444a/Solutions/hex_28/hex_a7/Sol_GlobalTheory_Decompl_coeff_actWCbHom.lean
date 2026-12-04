-- Prove2me | solution 1 for GlobalTheory.Decompl.coeff_actWCbHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:14:39.09515+00:00
-- url     : https://prove2.me/submissions/38006457-a313-480e-9452-a4350afc9c32

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Decompl
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Decompl
theorem _root_.solution {P : LocPrime l} (AI : LocAinf l P) (g : GQ l) (w : WCb l) (n : ℕ) :
    (AI.actWCbHom g w).coeff n = autCb l (AI.actT g) (w.coeff n) :=
  WittVector.map_coeff (autCb l (AI.actT g)).toRingHom w n
end GlobalTheory.Decompl
