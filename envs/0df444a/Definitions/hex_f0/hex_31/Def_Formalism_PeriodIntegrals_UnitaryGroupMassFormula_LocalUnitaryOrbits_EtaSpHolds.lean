-- Prove2me | Definitions.hex_f0.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_EtaSpHolds
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_EtaSpHolds
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T15:09:16.83213+00:00
-- url     : https://prove2.me/theorems/f031f8b6-14d7-57f8-ad60-b071b3a4dd62
-- title:
--   Eta Sp Holds
-- statement:
--   Definitions and structural lemmas for Eta Sp Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/EtaSpHolds.lean

import Mathlib
import Definitions.hex_6a.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ResAlgOfEtaSp
import Definitions.hex_66.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_GenOfTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.OmLocU.Red
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Formalism.UG
open PI.VolStabSW PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))
end PI.OmLocU.Red


