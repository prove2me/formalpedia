-- Prove2me | solution 1 for GlobalTheory.DetGen.matKO_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:36:35.352321+00:00
-- url     : https://prove2.me/submissions/3c213116-7aad-4c06-a070-d00b87747a2b

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_77.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeterminantLemmaDiscreteValuationRingQuotientLen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open IsDiscreteValuationRing
open GlobalTheory GlobalTheory.DetGen
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
omit [IsDiscreteValuationRing O]
namespace GlobalTheory.DetGen
theorem _root_.solution {k : ℕ} (A : Matrix (Fin k) (Fin k) O) (y : Fin k → FractionRing O) :
    matKO A (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ((A.map (algebraMap O (FractionRing O))).mulVec y) := rfl
end GlobalTheory.DetGen
