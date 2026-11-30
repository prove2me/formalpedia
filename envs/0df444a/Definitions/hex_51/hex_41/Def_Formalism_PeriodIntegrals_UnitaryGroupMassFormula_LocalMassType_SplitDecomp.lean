-- Prove2me | Definitions.hex_51.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitDecomp
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitDecomp
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:06:06.210623+00:00
-- url     : https://prove2.me/theorems/51412c72-91d0-5c6b-94ea-43ede8734e3e
-- title:
--   Split Decomp
-- statement:
--   Definitions and structural lemmas for Split Decomp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/SplitDecomp.lean

import Definitions.hex_a9.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SatSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
open scoped TensorProduct
section Generic
variable {A : Type} [CommRing A] {n : ℕ}
end Generic
section Split
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
end Split
end PI.LocMassTypW


