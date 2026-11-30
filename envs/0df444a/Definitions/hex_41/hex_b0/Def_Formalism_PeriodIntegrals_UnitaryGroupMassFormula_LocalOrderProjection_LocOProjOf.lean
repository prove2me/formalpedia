-- Prove2me | Definitions.hex_41.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_LocOProjOf
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_LocOProjOf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T13:36:37.82568+00:00
-- url     : https://prove2.me/theorems/41b0404f-a9be-5cf7-bcc9-79da1797c4e2
-- title:
--   Loc OProj Of
-- statement:
--   Definitions and structural lemmas for Loc OProj Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalOrderProjection/LocOProjOf.lean

import Mathlib
import Definitions.hex_9d.hex_49.Def_Formalism_PeriodIntegrals_LocHerm
import Definitions.hex_99.hex_a8.Def_Formalism_PeriodIntegrals_AlgebraMapMemO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism.MainNotions.S.Loc
namespace PI.LocHerm.OProj
def Concl {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Model F E) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module E W] (P : Submodule M.L.O W), P.FG →
    Module.Projective M.L.O P
def SqCase : Prop :=
  AllLoc fun {F} _ _ _ {E} _ _ _ _ M =>
  ∀ θ ∈ M.L.O, M.L.cj θ = -θ → ∀ D : 𝒪[F], (D : F) ≠ 0 → θ * θ = algebraMap F E D →
    (∃ s : F, s * s = D) → Concl M
def NonSqCase : Prop :=
  AllLoc fun {F} _ _ _ {E} _ _ _ _ M =>
  ∀ θ ∈ M.L.O, M.L.cj θ = -θ → ∀ D : 𝒪[F], (D : F) ≠ 0 → θ * θ = algebraMap F E D →
    (¬ ∃ s : F, s * s = D) → Concl M
end PI.LocHerm.OProj


