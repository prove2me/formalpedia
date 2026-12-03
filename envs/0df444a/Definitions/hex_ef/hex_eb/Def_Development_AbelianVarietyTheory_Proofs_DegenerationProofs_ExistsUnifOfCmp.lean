-- Prove2me | Definitions.hex_ef.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnifOfCmp
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnifOfCmp
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T08:01:12.77799+00:00
-- url     : https://prove2.me/theorems/efebf2b0-46cd-52cd-b695-6b4870027514
-- title:
--   Exists Unif Of Cmp
-- statement:
--   Definitions and structural lemmas for Exists Unif Of Cmp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsUnifOfCmp.lean

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_97.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsUniquePartner
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEqIffExpansionEq
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTwistBasisOffPrime
import Definitions.hex_42.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijOfOnto
import Definitions.hex_1a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankFamOfExpBij
import Definitions.hex_39.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamOfIsPullDeg
import Definitions.hex_d6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamFieldPull
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsGTransport
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThickIsoOfIsPullDeg
import Definitions.hex_48.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankFamOfLaws
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
import Definitions.hex_bf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegral
import Definitions.hex_30.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisationChartValueFormsCorrespondStatement
import Definitions.hex_70.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueExpansionSectionAdmissibleBaseStatement
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory.LN
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnifDescent
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamFieldPull
section Field
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
def Restricts (F : Type) [Field F] [Algebra (FractionRing R) F] {k : ℕ} (s : Raw D F k) (f : ∀ α, D.SecB k α) : Prop :=
  ∀ α, GeneratorPullback.SecScal D.P.L (DegPre.famφ D F α) (DegPre.famε k) (s α) (D.famφB α) (DegPre.famε k) (f α)
    (DegPre.prB D F).left 1
end Field
section Pull
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D')
end Pull
section Exp
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
end Exp
section Cmp
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {I : Ideal R} {I' : Ideal R'}
  {φ : R →+* R'} {D : DegData R I} {D' : DegData R' I'}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {A' : PolAV (Spec (CommRingCat.of (FractionRing R')))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  {G' : Over (Spec (CommRingCat.of R'))} [GrpObj G'] [IsCommMonObj G']
def Level (hD : IsPullDeg φ D.toPre D'.toPre) (U : UnifPre I D A G) (U' : UnifPre I' D' A' G') (Ψ : G'.left ⟶ G.left)
    (wL : LB.Iso U'.LG.L (U.LG.L.pull Ψ)) (e : ℕ) : Prop :=
  ∃ h : (thickObj R' I' e G').left ⟶ (thickObj R I e G).left, h ≫ (fstG I e G).left = (fstG I' e G').left ≫ Ψ ∧
    ((U'.gt e).pG.left ≫ prA hD = h ≫ (U.gt e).pG.left ∧ ∀ x : D'.toPre.X,
      (∀ κ : Fin 4, D'.toPre.Oφ (U'.gt e).pG x κ ≫ prA hD = h ≫ D.toPre.Oφ (U.gt e).pG (hD.xe x) κ) ∧
      PMaps hD.w (D'.toPre.Oφ (U'.gt e).pG x) (D.toPre.Oφ (U.gt e).pG (hD.xe x)) Oinvε ((U'.gt e).t x)
        ((U.gt e).t (hD.xe x)) h) ∧
    ∀ (Z : Scheme.{0}) (r : Z ⟶ (thickObj R' I' e G').left) (z : Z) (jM : D.toPre.P.L.ι) (jM' : D'.toPre.P.L.ι)
      (jL : U.LG.L.ι) (jL' : U'.LG.L.ι), prA hD ((U'.gt e).pG.left (r z)) ∈ D.toPre.P.L.U jM →
      (U'.gt e).pG.left (r z) ∈ D'.toPre.P.L.U jM' → Ψ ((fstG I' e G').left (r z)) ∈ U.LG.L.U jL →
      (fstG I' e G').left (r z) ∈ U'.LG.L.U jL' →
      Geo.Tor.gw hD.w (r ≫ (U'.gt e).pG.left) z jM jM' * Geo.Tor.gw (U'.w e) r z jM' (fun _ => jL') =
        Geo.Tor.gw (U.w e) (r ≫ h) z jM (fun _ => jL) * Geo.Tor.gw wL (r ≫ (fstG I' e G').left) z jL jL'
end Cmp
end GlobalTheory.UnifDescent


