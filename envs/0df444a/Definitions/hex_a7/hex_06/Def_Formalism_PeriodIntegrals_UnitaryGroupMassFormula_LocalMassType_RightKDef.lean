-- Prove2me | Definitions.hex_a7.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_RightKDef
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_RightKDef
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:04:19.448721+00:00
-- url     : https://prove2.me/theorems/a7066387-167b-5624-95d4-0631b5a25077
-- title:
--   Right KDef
-- statement:
--   Definitions and structural lemmas for Right KDef, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/RightKDef.lean

import Definitions.hex_47.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_Development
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol MeasureTheory NumberField IsDedekindDomain
def RightK : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
    (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E)) (μG : Measure (HA (Fv F v) σ J)),
    StdHyp σ J ψ → IsSDLoc σ J v Λ → UnramAt (E := E) v → etaV (E := E) v = 1 →
    LocMassOrdW.IsLatLoc v Λ → μG.IsHaarMeasure →
    ∀ κ ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v, ∀ A : Set (HA (Fv F v) σ J), MeasurableSet A →
      μG ((fun c => c * κ) ⁻¹' A) = μG A
end PI.LocMassTypW


