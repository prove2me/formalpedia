-- Prove2me | Definitions.hex_95.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUArith
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUArith
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T13:05:49.666157+00:00
-- url     : https://prove2.me/theorems/95e798c0-a31f-572f-9ae4-13e748deacd9
-- title:
--   Vol UArith
-- statement:
--   Definitions and structural lemmas for Vol UArith, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolUArith.lean

import Mathlib
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_aa.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolTSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.SG.Pf.NcVal.VolUAr
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Ideal
section V
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
end V
section K
variable {K : Type} [Field K] [NumberField K]
end K
section FE
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end FE
section Arith
variable {F : Type} [Field F] [NumberField F]
end Arith
end Formalism.L2.SG.Pf.NcVal.VolUAr


