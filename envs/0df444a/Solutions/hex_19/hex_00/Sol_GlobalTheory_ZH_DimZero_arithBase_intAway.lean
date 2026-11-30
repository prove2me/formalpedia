-- Prove2me | solution 1 for GlobalTheory.ZH.DimZero.arithBase_intAway
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:35:49.847066+00:00
-- url     : https://prove2.me/submissions/ee027da6-335a-4636-b02c-582e431a24e4

import Mathlib
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_bf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecEqOfSecConst
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_25.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsPrimitiveRootPadicInt
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out Classical
open GlobalTheory.ZH.DimZero
open Inh
variable (B : Scheme.{0})
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
open NumberField
namespace GlobalTheory.ZH.DimZero
theorem _root_.solution (K : Type) [Field K] [NumberField K] : ArithBase (intAway K) K where
  ded := IsLocalization.isDedekindDomain (𝓞 K) (M := Submonoid.powers (3 : 𝓞 K))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num)) _
  ft := by
    haveI : Algebra.FinitePresentation (𝓞 K) (intAway K) := IsLocalization.Away.finitePresentation (3 : 𝓞 K)
    exact Algebra.FiniteType.trans (S := 𝓞 K) inferInstance inferInstance
  char := inferInstance
  inj := Subtype.val_injective
end GlobalTheory.ZH.DimZero
