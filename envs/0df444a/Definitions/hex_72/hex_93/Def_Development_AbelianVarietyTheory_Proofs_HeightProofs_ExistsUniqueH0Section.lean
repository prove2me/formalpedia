-- Prove2me | Definitions.hex_72.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsUniqueH0Section
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsUniqueH0Section
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:04:48.787427+00:00
-- url     : https://prove2.me/theorems/729313e6-231b-50b2-ba02-fc2796d9b169
-- title:
--   Exists Unique H0 Section
-- statement:
--   Definitions and structural lemmas for Exists Unique H0 Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsUniqueH0Section.lean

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
import Theorems.hex_88.hex_42.Thm_GlobalTheory_TorusExt_equiv_of_qkExt
import Theorems.hex_cc.hex_aa.Thm_GlobalTheory_TorusExt_existsUnique_qkExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ArcCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ
open GlobalTheory.IndefiniteRowSideFullHecke.SectionsThroughEpsilonPoints hiding Wit WitBC
open GlobalTheory.ConstTan GlobalTheory.FormalPoint ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj MonObj
section Gt
variable {A : Type} [CommRing A] [IsDomain A] {D₀ : Out.DegPre A}
variable {A' : Type} [CommRing A'] [IsDomain A'] {D₁ : Out.DegPre A'} {f : A →+* A'}
end Gt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
section Inputs
variable {A A' : Type} [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A'] {b : O →+* A} {b' : O →+* A'}
def SameLevel (a : ArcIn Dw l β A b) (s : Dw.La → Out.QkPt a.D₀ (FractionRing A) l.M)
    (sA : Dw.La → Out.QkPt a.D₀ (FractionRing A) l.A) : Prop :=
  (∀ v, Out.QkPt.Equiv a.D₀ _ (sA v) (a.etaA v)) ∧
    ∀ v ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) Dw.La), Out.QkPt.Equiv a.D₀ _ (s v) (a.eta v)
def relevel (a : ArcIn Dw l β A b) (s : Dw.La → Out.QkPt a.D₀ (FractionRing A) l.M)
    (sA : Dw.La → Out.QkPt a.D₀ (FractionRing A) l.A) (h : SameLevel a s sA) : ArcIn Dw l β A b :=
  { a with
    eta := s
    etaA := sA
    geom := fun F _ _ _ r z hr hz f hf => by
      obtain ⟨h₁, I, h₂, h₃, h₄⟩ := a.geom F r z hr hz f hf
      refine ⟨h₁, I, h₂, fun v q hq => ?_, fun v hv q hq => ?_⟩
      · obtain ⟨q', hq', -⟩ := TorusExt.existsUnique_qkExt (F' := F) a.bimult (algebraMap _ F) (RingHom.comp_id _) (a.etaA v)
        exact TorusExt.equiv_trans a.bimult
          (TorusExt.equiv_of_qkExt a.bimult _ (RingHom.comp_id _) hq hq' (h.1 v)) (h₃ v q' hq')
      · obtain ⟨q', hq', -⟩ := TorusExt.existsUnique_qkExt (F' := F) a.bimult (algebraMap _ F) (RingHom.comp_id _) (a.eta v)
        exact TorusExt.equiv_trans a.bimult
          (TorusExt.equiv_of_qkExt a.bimult _ (RingHom.comp_id _) hq hq' (h.2 v hv)) (h₄ v hv q' hq') }
variable (f : A →+* A') (a : ArcIn Dw l β A b) (a' : ArcIn Dw l β A' b') (p : Out.IsPullDeg f a.D₀ a'.D₀)
variable {Y : Model Xo c β} {a a'} {χ : Sp (PowerSeries A) ⟶ Y.X}
end Inputs
section ThetaShiftProofs
variable {Y : Model Xo c β} {A : Type} [CommRing A] [IsDomain A] {b : O →+* A} {a : ArcIn Dw l β A b}
  {χ : Sp (PowerSeries A) ⟶ Y.X} (W : Wit Y a χ)
variable [IsLocalRing A] (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR A)) (th : a.D₀.P.L.Sec)
  {S : Type} [CommRing S] [Algebra c.F S] (io : PowerSeries A →+* S) (y : FrPt Xo c S)
end ThetaShiftProofs
end GlobalTheory.ArcCompare


