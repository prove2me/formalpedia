-- Prove2me | Definitions.hex_49.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_CongruenceDensity
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_CongruenceDensity
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:54:17.046076+00:00
-- url     : https://prove2.me/theorems/49c2f907-d4d6-5478-8c6b-6a2f0951ec33
-- title:
--   Congruence Density
-- statement:
--   Definitions and structural lemmas for Congruence Density, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalDensityCorank/CongruenceDensity.lean

import Mathlib
import Definitions.hex_24.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_SplitCount
import Definitions.hex_ef.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGFL
import Definitions.hex_2c.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_FlbHZeroRight
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Classical
noncomputable section
namespace PI.UnitaryGroupMassFormula.LocDensCorank
open Formalism.MainNotions.S
def act {R N ι : Type} [CommRing R] [AddCommGroup N] [Module R N] [Fintype ι] (P : Matrix ι ι R)
    (v : ι → N) : ι → N :=
  fun a => ∑ i, P i a • v i
section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V]
def cls (H : Loc.HermSp M V) (ϖ : 𝒪[F]) (Λ : Submodule M.L.O V) {ι : Type} (G : Matrix ι ι E) :
    Set (ι → V ⧸ H.smulLat (algebraMap F E (ϖ : F)) Λ) :=
  Set.range fun v : {v : ι → V // H.Prim Λ v ∧ ∀ a b,
      H.h (v b) (v a) - G a b ∈ Submodule.span M.L.O {algebraMap F E (ϖ : F)}} =>
      fun a => Submodule.Quotient.mk (p := H.smulLat (algebraMap F E (ϖ : F)) Λ) (v.1 a)
end
section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V]
end
end PI.UnitaryGroupMassFormula.LocDensCorank


