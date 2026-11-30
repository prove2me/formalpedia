-- Prove2me | Definitions.hex_39.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_IsTopRingTens
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_IsTopRingTens
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T08:59:54.621054+00:00
-- url     : https://prove2.me/theorems/39fbc44c-6c6c-4214-8de8-c20bdd77f7c4
-- title:
--   Is Top Ring Tens
-- statement:
--   Definitions and structural lemmas for Is Top Ring Tens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassOrder/IsTopRingTens.lean

import Definitions.hex_f5.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace LocMassOrdW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
instance isTopRing_tens (v : HeightOneSpectrum (𝓞 F)) : IsTopologicalRing (Fv F v ⊗[F] E) :=
  IsModuleTopology.isTopologicalRing (Fv F v) (Fv F v ⊗[F] E)
instance isTopGroup_HA (v : HeightOneSpectrum (𝓞 F)) (σ : E →ₐ[F] E) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) : IsTopologicalGroup (HA (Fv F v) σ J) :=
  inferInstanceAs (IsTopologicalGroup (HR (Fv F v) σ J))
instance borel_HA (v : HeightOneSpectrum (𝓞 F)) (σ : E →ₐ[F] E) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) : BorelSpace (HA (Fv F v) σ J) := ⟨rfl⟩
example (v : HeightOneSpectrum (𝓞 F)) (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) :
    MeasurableMul (HA (Fv F v) σ J) := inferInstance
end LocMassOrdW


