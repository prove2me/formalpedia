-- Prove2me | solution 1 for GlobalTheory.SplitAtTrait.pull_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:33:35.257246+00:00
-- url     : https://prove2.me/submissions/2b866ae3-2d10-4304-9713-527170098b7e

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_0f.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsIsoPairOfEq
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_3a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkInjective
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_44.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDVRResidueGaloisAutomorphismsStatement
import Definitions.hex_b5.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDatumMatchLengthSymmPreimagesStatement
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusPointWithCharactersIffPullDegStatement
import Definitions.hex_56.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSplitTorusExtensionDescentGaloisInvariantStatement
import Definitions.hex_c2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosedFibreSplitOfArcDataFiniteExtension
import Theorems.hex_1f.hex_03.Thm_GlobalTheory_SplitAtTrait_mono_fstG
import Theorems.hex_ae.hex_c2.Thm_GlobalTheory_T_torusPoint_with_characters_iff_pullDeg
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.SplitAtTrait
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {I : Ideal R} {I' : Ideal R'}
namespace GlobalTheory.SplitAtTrait
theorem _root_.solution {φ : R →+* R'} {D : DegData R I} {D' : DegData R' I'} {hD : IsPullDeg φ D.toPre D'.toPre}
    {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {A' : PolAV (Spec (CommRingCat.of (FractionRing R')))}
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
    {G' : Over (Spec (CommRingCat.of R'))} [GrpObj G'] [IsCommMonObj G']
    {bc : G' ≅ (Over.pullback (specOf φ)).obj G} {U : Unif I D A G} {U' : Unif I' D' A' G'}
    (hU : IsPullUnif φ hD bc U U') (e : ℕ) {X : Type} (ε : X → D.toPre.X) (ε' : X ≃ D'.toPre.X)
    (hε : ∀ x, hD.xe (ε' x) = ε x) {T : Scheme.{0}} (z' : T ⟶ (thickObj R' I' e G').left)
    (z : T ⟶ (thickObj R I e G).left)
    (hz : z' ≫ (fstG I' e G').left ≫ bc.hom.left ≫ pullback.fst G.hom (specOf φ) = z ≫ (fstG I e G).left) :
    z' ≫ (U'.gt e).pG.left ≫ hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf φ) = z ≫ (U.gt e).pG.left ∧
      ∀ a, TorPt (U'.gt e) z' ε' a ↔ TorPt (U.gt e) z ε a := by
  obtain ⟨_, _, _, _, lev⟩ := hU.lg
  obtain ⟨h, h₁, h₂, h₃, -⟩ := lev e
  have := mono_fstG (I := I) e G
  obtain rfl : z' ≫ h = z := by
    rw [← cancel_mono (fstG I e G).left, Category.assoc, h₁, hz]
  refine ⟨by rw [h₂, Category.assoc], fun a => ?_⟩
  have key := GlobalTheory.T.torusPoint_with_characters_iff_pullDeg R R' I I' φ D.toPre D'.toPre hD G G' e (U.gt e) (U'.gt e) h h₂ h₃ T z' (fun x => a (ε'.symm x))
  constructor
  · rintro ⟨τ, hτ, ha⟩
    obtain ⟨τ₁, k₁, k₂⟩ := key.1 ⟨τ, hτ, fun x => by rw [← ha, Equiv.apply_symm_apply]⟩
    exact ⟨τ₁, k₁, fun x => by rw [← hε, k₂, Equiv.symm_apply_apply]⟩
  · rintro ⟨τ, hτ, ha⟩
    obtain ⟨τ₁, k₁, k₂⟩ := key.2 ⟨τ, hτ, fun x => by rw [← ha, ← hε, Equiv.apply_symm_apply]⟩
    exact ⟨τ₁, k₁, fun x => by rw [k₂, Equiv.symm_apply_apply]⟩
end GlobalTheory.SplitAtTrait
