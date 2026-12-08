-- Prove2me | solution 3 for GlobalTheory.OneBasis.UnifLoc.cmb_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:04:59.585801+00:00
-- url     : https://prove2.me/submissions/68bbd881-5c8f-4732-a0a1-e36aaf2f461d

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_39.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FromGtOfMemUnitGrp
import Definitions.hex_3f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IntegralFamilyValuesTorsionTorusExtensionStatement
import Definitions.hex_f2.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionTorsionMemUnitThetaConstantGroupStatement
import Definitions.hex_14.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPointUnitValuePrimitiveIntegralFamiStatement
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijFAndExpandsFLin
import Definitions.hex_c3.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairingStatement
import Definitions.hex_33.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantValuationsUnitsEveryCosetStatement
import Definitions.hex_4b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationNonnegIffSpanMultiplicationTranslatesStatement
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_cb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedTableLatticeIntegralFamilies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.UnifLoc
variable {R : Type} [CommRing R] [IsDomain R] {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {F : Type} [Field F] [Algebra (FractionRing R) F] {k : ℕ}
theorem solution {n : ℕ} (b : Fin n → SecA A F k) (a : Fin n → F) (t : SecA A F k) :
    Cmb b a t ↔ ∀ j, t.f j = ∑ i, cHom _ (a i) * (b i).f j := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Cmb; try unfold t.f; try unfold cHom; first | tauto | simp_all | grind | aesop)
