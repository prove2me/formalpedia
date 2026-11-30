-- Prove2me | Definitions.hex_3f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_ContinuousHRRight
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_ContinuousHRRight
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T09:56:31.506661+00:00
-- url     : https://prove2.me/theorems/3f75803d-8aac-49b7-89f9-edf5e4675178
-- title:
--   Continuous HRRight
-- statement:
--   Definitions and structural lemmas for Continuous HRRight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassOrder/ContinuousHRRight.lean

import Definitions.hex_f5.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_Development
import Definitions.hex_39.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_IsTopRingTens
import Definitions.hex_7a.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_SelfDualMeasureSFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace LocMassOrdKv
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain Topology Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
section OEv
variable (v : HeightOneSpectrum (𝓞 F))
end OEv
section Lat
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
def Into (Λ : Set (Fin n → E)) : Set (HA (Fv F v) σ J) :=
  {x | ∀ z ∈ latLoc (E := E) v Λ,
    ((HA.mat (Fv F v) σ J x : GL (Fin n) (Fv F v ⊗[F] E)) : Matrix (Fin n) (Fin n) _) *ᵥ z ∈
      latLoc (E := E) v Λ}
end Lat
end LocMassOrdKv


