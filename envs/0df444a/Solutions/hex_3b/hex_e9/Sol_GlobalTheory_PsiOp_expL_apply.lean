-- Prove2me | solution 1 for GlobalTheory.PsiOp.expL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:40:27.819495+00:00
-- url     : https://prove2.me/submissions/e1d64453-3c73-4c1d-a487-e18c137bac22

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_38.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleRingFreeOverFrobeniusImageStatement
import Definitions.hex_9d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFunctorRingPsiOperatorExistsOfGood

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.PsiOp
variable {R : Type} [CommRing R] (φ : R →+* R) (u : R) (l : ℕ)
namespace GlobalTheory.PsiOp
theorem _root_.solution (c : Fin l → R) : (expL φ u l c : R) = ∑ j : Fin l, u ^ (j : ℕ) * φ (c j) := rfl
end GlobalTheory.PsiOp
