-- Prove2me | solution 1 for GlobalTheory.ArcCompare.inputBC_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:33.609805+00:00
-- url     : https://prove2.me/submissions/583e8502-20a2-457f-9f87-999ecbe7b6f8

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_7c.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArcTheta
import Definitions.hex_cf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LieIdentityArcWitnessIffStatement
import Definitions.hex_0d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessThetaPullbackStatement
import Definitions.hex_cd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsPullQkIffFractionMapStatement
import Definitions.hex_d5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessTangentPointStatement
import Definitions.hex_ba.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessTangentFamilyStatement
import Definitions.hex_72.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsUniqueH0Section
import Theorems.hex_46.hex_80.Thm_GlobalTheory_ArcCompare_qkBC_iff
import Theorems.hex_29.hex_ea.Thm_GlobalTheory_T_isPullQk_iff_fraction_map
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ
open GlobalTheory.IndefiniteRowSideFullHecke.SectionsThroughEpsilonPoints hiding Wit WitBC
open GlobalTheory.ConstTan GlobalTheory.FormalPoint ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj MonObj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {A A' : Type} [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A'] {b : O →+* A} {b' : O →+* A'}
variable (f : A →+* A') (a : ArcIn Dw l β A b) (a' : ArcIn Dw l β A' b') (p : Out.IsPullDeg f a.D₀ a'.D₀)
namespace GlobalTheory.ArcCompare
theorem _root_.solution : InputBC f a a' p ↔ ∃ s sA h, InBC f a (relevel a' s sA h) p := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, hf, h₅, h₆⟩
    choose sA hA hA' using fun v => (qkBC_iff p a.bimult hf _ _).1 (h₅ v)
    have : ∀ v, ∃ r, GlobalTheory.ArcPull.IsPullQk p (a.eta v) r ∧
        (v ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) Dw.La) → Out.QkPt.Equiv a'.D₀ _ r (a'.eta v)) := by
      intro v
      by_cases hv : v ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) Dw.La)
      · obtain ⟨r, h, h'⟩ := (qkBC_iff p a.bimult hf _ _).1 (h₆ v hv)
        exact ⟨r, h, fun _ => h'⟩
      · obtain ⟨r, h⟩ := GlobalTheory.ArcPull.exists_isPullQk GlobalTheory.globalFns_holds hf p a.bimult (a.eta v)
        exact ⟨r, h, fun h' => (hv h').elim⟩
    choose s hs hs' using this
    exact ⟨s, sA, ⟨hA', hs'⟩, h₁, h₂, h₄, h₃, hs, hA⟩
  · rintro ⟨s, sA, h, h₁, h₂, h₃, h₄, h₅, h₆⟩
    obtain ⟨hf, -⟩ := (GlobalTheory.T.isPullQk_iff_fraction_map A A' f _ _ p a.bimult _ _ _).1 (h₆ 0)
    exact ⟨h₁, h₂, h₄, h₃, hf, fun v => (qkBC_iff p a.bimult hf _ _).2 ⟨_, h₆ v, h.1 v⟩,
      fun v hv => (qkBC_iff p a.bimult hf _ _).2 ⟨_, h₅ v, h.2 v hv⟩⟩
end GlobalTheory.ArcCompare
