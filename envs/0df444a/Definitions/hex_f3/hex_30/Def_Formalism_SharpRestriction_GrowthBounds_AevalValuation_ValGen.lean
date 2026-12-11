-- Prove2me | Definitions.hex_f3.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_ValGen
-- name    : Formalism_SharpRestriction_GrowthBounds_AevalValuation_ValGen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:10:11.888354+00:00
-- url     : https://prove2.me/theorems/f3307427-fa84-547b-a22a-141a225d8c28
-- title:
--   Val Gen
-- statement:
--   Definitions and structural lemmas for Val Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AevalValuation/ValGen.lean

import Definitions.hex_70.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_PlDefs
import Definitions.hex_df.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TwistedMonomialFiltration_TwistSubXMemSupported
import Definitions.hex_55.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_LowestWeightNonposOffSet
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.TraceSpectra
open Formalism.MainNotions.G Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.NormalSetCounting Formalism.MainNotions.TestSideWords.TwistedFiltration.G1
section Aeval
variable {Kf : Type} [Field Kf] {ι κ : Type} {n : ℕ}
def thetaG (g : ι × Fin n → MvPolynomial (κ × Fin n) Kf) :
    MvPolynomial (ι × Fin n) (GLLaurent Kf n) →+* MvPolynomial (κ × Fin n) (GLLaurent Kf n) :=
  eval₂Hom C fun v => MvPolynomial.map (coefL Kf n) (g v)
end Aeval
end Formalism.MainNotions.TraceSpectra


