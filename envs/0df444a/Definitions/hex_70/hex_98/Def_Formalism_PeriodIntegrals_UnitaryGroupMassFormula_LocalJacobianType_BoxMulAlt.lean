-- Prove2me | Definitions.hex_70.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_BoxMulAlt
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_BoxMulAlt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T01:17:09.798794+00:00
-- url     : https://prove2.me/theorems/709861e2-553f-4327-85b6-d57bcee9c026
-- title:
--   Box Mul Alt
-- statement:
--   Definitions and structural lemmas for Box Mul Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalJacobianType/BoxMulAlt.lean

import Mathlib
import Definitions.hex_c5.hex_db.Def_Formalism_PeriodIntegrals_LocJacTyp
import Definitions.hex_4a.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.UnitaryGroupMassFormula.LocJacTyp
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain PI.LocJacTyp
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
def OTop : Prop :=
  IsCompact (OEv (E := E) v) ∧ IsOpen (OEv (E := E) v) ∧
  (1 : Fv F v ⊗[F] E) ∈ OEv (E := E) v ∧
  (∀ x ∈ OEv (E := E) v, ∀ y ∈ OEv (E := E) v, x * y ∈ OEv (E := E) v) ∧
  (∀ x ∈ OEv (E := E) v, ∀ y ∈ OEv (E := E) v, x + y ∈ OEv (E := E) v) ∧
  (∀ x ∈ OEv (E := E) v, -x ∈ OEv (E := E) v) ∧
  (∀ t ∈ v.adicCompletionIntegers F, ∀ x ∈ OEv (E := E) v, sc (E := E) v t * x ∈ OEv (E := E) v) ∧
  (∀ σ : E →ₐ[F] E, ∀ x ∈ OEv (E := E) v, sigR (Fv F v) σ x ∈ OEv (E := E) v)
def RTop : Prop :=
  LocallyCompactSpace (Fv F v ⊗[F] E) ∧ SecondCountableTopology (Fv F v ⊗[F] E) ∧
  T2Space (Fv F v ⊗[F] E) ∧ IsTopologicalRing (Fv F v ⊗[F] E)
def BoxMul : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Measure (ι → Fv F v ⊗[F] E)) [μ.IsAddHaarMeasure]
    (y : ι → Fv F v ⊗[F] E), (∀ i, IsUnit (y i)) →
    (μ (Set.univ.pi fun i => {c | y i * c ∈ OEv (E := E) v})).toReal =
      (μ (Obox (E := E) v ι)).toReal * ∏ i, (absV v (Algebra.norm (Fv F v) (y i)))⁻¹
end PI.UnitaryGroupMassFormula.LocJacTyp


