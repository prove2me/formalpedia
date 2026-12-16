-- Prove2me | solution 1 for GlobalTheory.Mum.UpExt.isExtension_secPull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:50:27.04848+00:00
-- url     : https://prove2.me/submissions/c82202ef-30cb-468b-937e-4af06715e3c7

import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_50.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFinsetRepresentatives
import Definitions.hex_7a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_VGeIffExtended
import Definitions.hex_03.hex_93.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SymFrameClause
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_d6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExtensionSecPull
import Theorems.hex_64.hex_53.Thm_GlobalTheory_Mum_UpExt_isPullback_secMap
import Theorems.hex_23.hex_51.Thm_GlobalTheory_FieldBaseChange_isExtension_pullOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.UpExt
open GlobalTheory.FieldBaseChange
variable {R : Type} [CommRing R] [IsDomain R]
variable (A : PolAV (Sp (FractionRing R)))
variable (E F : Type) [Field E] [Field F] [Algebra (FractionRing R) E] [Algebra (FractionRing R) F] [Algebra E F]
    [IsScalarTower (FractionRing R) E F]
namespace GlobalTheory.Mum.UpExt
theorem _root_.solution (N : ℕ) : IsExtension (secPull A E F N) :=
  isExtension_pullOver (isPullback_secMap A E F) A.isLB _ _
end GlobalTheory.Mum.UpExt
