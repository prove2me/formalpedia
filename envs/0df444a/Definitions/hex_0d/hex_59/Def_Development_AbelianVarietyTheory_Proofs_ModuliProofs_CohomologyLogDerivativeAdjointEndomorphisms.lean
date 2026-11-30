-- Prove2me | Definitions.hex_0d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CohomologyLogDerivativeAdjointEndomorphisms
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_CohomologyLogDerivativeAdjointEndomorphisms
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T08:03:03.770442+00:00
-- url     : https://prove2.me/theorems/0d593246-369e-4049-9c82-492b3bd9f6bb
-- title:
--   Cohomology Log Derivative Adjoint Endomorphisms
-- statement:
--   Definitions and structural lemmas for Cohomology Log Derivative Adjoint Endomorphisms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/CohomologyLogDerivativeAdjointEndomorphisms.lean

import Mathlib
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_6b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldsAlongGroupHom
import Definitions.hex_58.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstThickeningFieldStructure
import Definitions.hex_a9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueInvariantVectorFieldOfTangent
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
noncomputable section
namespace GlobalTheory.KS.AdjDlog
section Cech
variable {X Y Z : Scheme.{0}}
abbrev Sq : Type := ULift.{0} (Finset (Fin 2))
abbrev sqε : Sq → ℤ := fun I => (-1) ^ (2 - I.down.card)
def idx {T : Type} (i₀ i : T) : Sq → T := fun I => if 0 ∈ I.down then i else i₀
end Cech
section Alg
variable {R S : Type} [CommRing R] [CommRing S] (r : R →+* S) (e : S)
end Alg
section Thick
variable {K : Type} [Field K] (A : Over (Sp K))
def zpt (K : Type) [Field K] : 𝟙_ (Over (Sp K)) ⟶ epsR K :=
  Over.homMk (spMap (TrivSqZeroExt.fstHom K K K).toRingHom) (by
    change spMap _ ≫ spMap _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1)
def zsec : A ⟶ epsR K ⊗ A := lift (toUnit A ≫ zpt K) (𝟙 A)
abbrev eF (O : (epsR K ⊗ A).left.Opens) : Γ((epsR K ⊗ A).left, O) :=
  constFn (R := DualNumber K) (fst (epsR K) A).left O DualNumber.eps
variable [GrpObj A]
end Thick
section Main
variable {K : Type} [Field K] (A : Over (Sp K))
variable [GrpObj A] [IsCommMonObj A]
end Main
section Final
variable {K : Type} [Field K] (A : Over (Sp K)) [GrpObj A] [IsCommMonObj A]
end Final
end GlobalTheory.KS.AdjDlog
end


