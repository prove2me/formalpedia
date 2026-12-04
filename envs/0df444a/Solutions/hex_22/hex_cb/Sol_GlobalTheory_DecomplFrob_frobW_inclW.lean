-- Prove2me | solution 1 for GlobalTheory.DecomplFrob.frobW_inclW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:04:20.284656+00:00
-- url     : https://prove2.me/submissions/ba563fff-0f5e-4663-aba6-9c038bcec1e0

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_f6.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltSeparatedCompleteEpsilonRootSubOne
import Definitions.hex_84.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusConstantsPiAdicFiltrationModEll
import Theorems.hex_b6.hex_af.Thm_GlobalTheory_Decompl_coeff_frobW
import Theorems.hex_a2.hex_13.Thm_GlobalTheory_Decompl_coeff_inclW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Decompl
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.DecomplFrob
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.DecomplFrob
theorem _root_.solution (a : Ainf l) :
    frobW l (inclW l a) = inclW l (WittVector.map (frobenius (OCb l) l) a) := by
  ext n
  rw [coeff_frobW, coeff_inclW, coeff_inclW, WittVector.map_coeff, frobenius_def, map_pow]
end GlobalTheory.DecomplFrob
