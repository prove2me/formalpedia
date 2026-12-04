-- Prove2me | Definitions.hex_72.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionStar
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionStar
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T08:01:58.455218+00:00
-- url     : https://prove2.me/theorems/72422f64-926f-53fc-a4a6-1fa0845d7fb4
-- title:
--   Is Smooth Automorphic Function Star
-- statement:
--   Definitions and structural lemmas for Is Smooth Automorphic Function Star, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSmoothAutomorphicFunctionStar.lean

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
namespace GlobalTheory.Mem.AutConj
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.SmoothForms
def ConjAlg (A : Type) : Type := A
instance (A : Type) [Ring A] : Ring (ConjAlg A) := inferInstanceAs (Ring A)
instance (A : Type) [Ring A] [Algebra ℂ A] : Algebra ℂ (ConjAlg A) :=
  RingHom.toAlgebra' (S := ConjAlg A) ((algebraMap ℂ A).comp (starRingEnd ℂ))
    fun c x => Algebra.commutes (A := A) (star c) x
variable {D : D7} {θ : InfF D} {V : HSp D}
def conjWord {α : Type} (w : α →₀ ℂ) : α →₀ ℂ := w.mapRange star (star_zero ℂ)
end GlobalTheory.Mem.AutConj
end


