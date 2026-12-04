-- Prove2me | Definitions.hex_52.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceHyperspecialStableLatticeEqMultiple
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceHyperspecialStableLatticeEqMultiple
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:00:43.199157+00:00
-- url     : https://prove2.me/theorems/52052114-e4a3-52eb-a40a-44dcd022852d
-- title:
--   Inert Place Hyperspecial Stable Lattice Eq Multiple
-- statement:
--   Definitions and structural lemmas for Inert Place Hyperspecial Stable Lattice Eq Multiple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceHyperspecialStableLatticeEqMultiple.lean

import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_5c.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsRow
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_c5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVector
import Definitions.hex_b6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchingLatticesMatchesSphericalOps
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_46.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompletedLatticeIntegralityFacts
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_d4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitarStatement
import Definitions.hex_86.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StabilisesCompletedLatticeIffLocalMatrixIntegralStatement
import Definitions.hex_02.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsComplexConjIsometryInertCompletionStatement
import Definitions.hex_ec.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingEquivTensorInertAdicCompletionStatement
import Definitions.hex_d2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableLatticeEqZpowStdInertCompletionStatement
import Definitions.hex_f5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderCompletionSurjectiveFromIntegralAdelesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram SphOp hyp)
open GlobalTheory.StdFrame (StdPsi)
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
noncomputable section
namespace GlobalTheory.InertLatMult
open GlobalTheory.PlaceComp GlobalTheory.SelfDualGenus
variable {D : D7} {n : ℕ}
def coord (v : HeightOneSpectrum (𝓞 D.host.F)) {K : Type} [CommRing K]
    (h : GL (Fin n) (Fv D.host.F v ⊗[D.host.F] D.host.E)) (ψ : (Fv D.host.F v ⊗[D.host.F] D.host.E) →+* K) :
    (Fin n → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E) →+ (Fin n → K) where
  toFun z i := ψ (((h⁻¹).1 *ᵥ fun j => evF D.host.E v (z j)) i)
  map_zero' := by
    funext i
    show ψ (((h⁻¹).1 *ᵥ fun j => evF D.host.E v ((0 : Fin n → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E) j)) i) = 0
    have : (fun j => evF D.host.E v ((0 : Fin n → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E) j)) = 0 :=
      funext fun j => map_zero _
    rw [this, Matrix.mulVec_zero, Pi.zero_apply, map_zero]
  map_add' a b := by
    funext i
    show ψ (((h⁻¹).1 *ᵥ fun j => evF D.host.E v ((a + b) j)) i) =
      ψ (((h⁻¹).1 *ᵥ fun j => evF D.host.E v (a j)) i) + ψ (((h⁻¹).1 *ᵥ fun j => evF D.host.E v (b j)) i)
    have : (fun j => evF D.host.E v ((a + b) j)) = (fun j => evF D.host.E v (a j)) + fun j => evF D.host.E v (b j) :=
      funext fun j => map_add _ _ _
    rw [this, Matrix.mulVec_add, Pi.add_apply, map_add]
section Coord
variable (v : HeightOneSpectrum (𝓞 D.host.F)) {K : Type} [CommRing K]
    (h : GL (Fin n) (Fv D.host.F v ⊗[D.host.F] D.host.E)) (ψ : (Fv D.host.F v ⊗[D.host.F] D.host.E) →+* K)
end Coord
end GlobalTheory.InertLatMult


