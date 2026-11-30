-- Prove2me | Definitions.hex_f6.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_AdmCpt
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_AdmCpt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:43:19.048898+00:00
-- url     : https://prove2.me/theorems/f6bcb6d9-d5c7-4e70-8027-ba748c26227e
-- title:
--   Adm Cpt
-- statement:
--   Definitions and structural lemmas for Adm Cpt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/AdmCpt.lean

import Mathlib
import Definitions.hex_6b.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuNeSt
import Definitions.hex_b5.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PosNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolStabS.AdmissibleCompactSupport
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open PI.VolStabS PI.VolStabS.PositiveNearLattice Set Filter
open scoped TensorProduct RestrictedProduct
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E] {d : ℕ}
  (b : Module.Basis (Fin d) F E)
variable {a M : ℕ} (Φv : ∀ v : HeightOneSpectrum (𝓞 F), (Fin a → Fin M → Fv F v ⊗[F] E) → ℂ)
end PI.VolStabS.AdmissibleCompactSupport
namespace PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.VolFromSW PI.VolStabS.AdmissibleCompactSupport
end PI.VolStabS


