-- Prove2me | Definitions.hex_d0.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_HTOsmulRight
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_HTOsmulRight
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T16:26:15.186728+00:00
-- url     : https://prove2.me/theorems/d0ab9f9b-e72f-5873-bbb2-42963d2cff90
-- title:
--   HTOsmul Right
-- statement:
--   Definitions and structural lemmas for HTOsmul Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/HTOsmulRight.lean

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_f0.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ActsByFrameAct
import Definitions.hex_d9.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_CoeCj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace PI.NRL
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
section Prime
variable (Λ : Submodule (𝓞 E) S.V) (hU : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) (hint : IntLat Λ)
  (e : Fin r → S.V) (hind : LinearIndependent E e) (he : ∀ i, e i ∈ Λ) (P : HeightOneSpectrum (𝓞 E))
  (hloc : ∀ x ∈ Λ, x ∈ Submodule.span E (Set.range e) →
    ∃ s : 𝓞 E, s ∉ P.asIdeal ∧ s • x ∈ Submodule.span (𝓞 E) (Set.range e))
end Prime
end PI.NRL


