-- Prove2me | Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
-- name    : Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:49:15.90425+00:00
-- url     : https://prove2.me/theorems/b2f71718-73d7-5a9c-948c-ce186439de89
-- title:
--   Good Origin
-- statement:
--   Definitions and structural lemmas for Good Origin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/GoodOrigin.lean

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_89.hex_ab.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__FarguesHodgeTate_f90cb4c2f3d1a659
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_0a.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_SAOpenStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Top
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
def IsGlobal (Xo : ∀ l : Level H, Moduli D l) (l : Level H) (c : Coeff l)
    (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)) : Prop :=
  ∃ (Yl : ∀ (p : ℕ) (W : ValuationSubring ℂ), p.Prime → (p : ℂ) ∈ W.nonunits → LocalSystem Xo p W)
    (hg : ∀ p : ℕ, p.Prime → l.GoodAt p),
    (∀ p W hp hW, N2 (Yl p W hp hW) ∧
      ∀ i, (Yl p W hp hW i).SplitFibres ∧ (Yl p W hp hW i).N3 ∧ (Yl p W hp hW i).N4) ∧
    l.A = 1 ∧ Y.Descends ∧
    ∀ (p : ℕ) (W : ValuationSubring ℂ) (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) (b : 𝓞 c.F →+* c.V W),
      (∀ x, ((b x : c.V W) : c.F) = (x : c.F)) →
        ReciprocityTheory.ChartRestriction.G.Geo.Tor.Dominates Y (Yl p W hp hW ⟨l, c, hg p hp⟩) b
variable {l : Level H} {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)}
  {T : RootTower (CMType H) (D.p + D.q)} [DecidableEq (CMType H)]
def realOf (o : TowerOrigin Y T) : RealTower T where
  Sys := o.Sys
  n _ := Module.finrank ℚ c.F
  tie B a :=
    { Re := (o.Or B a).Re
      δ_eq := by rw [(o.Or B a).δ_eq, (o.Or B a).Re_deg]
      fund_deg := (o.Or B a).fund_deg
      fund_reg := (o.Or B a).fund_reg
      ref_none := (o.Or B a).ref_none
      phT_none := fun t x => ((o.Fx a).ph_none x).2 t }
  kA_eq B B' a := by rw [(o.Or B a).kA_eq, (o.Or B' a).kA_eq]
variable (Y T) in

structure GoodOrigin extends TowerOrigin Y T where
  omVB : ∀ B a, (toTowerOrigin.Or B a).𝔐.OmVB
  smooth : (realOf toTowerOrigin).Smooth
  flat : (realOf toTowerOrigin).Flat

  R : T.Comp → RootModel (CMType H) (D.p + D.q)

  refOr : ∀ a, RootOrigin Y ∅ (R a) (toTowerOrigin.Fx a)
  ref_deg : ∀ a, (refOr a).Fl.deg = 1
  ref_top : ∀ a, (refOr a).Re.J = ⊤
  ample : ∀ a, Ht.AmpleQ (R a).y (R a).A.a
def Given : Prop :=
  (PartI ∧ N1ab ∧ N1c ∧ ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H),
      ToroidalLevelCompatibility (D := D) ∧ ToroidalHeckeCompatibility (D := D)) ∧ KeyFormula ∧ GlobalTheory.Published.SemiAbelianHomExtension ∧
    GroundTheory.Heights₂.Heights.NumbersDVR.NumericalSegre.Statement ∧ ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement ∧ ReciprocityTheory.ChartRestriction.G.SA.SAStatement ∧
    HT.FarguesHodgeTate ∧ Flat.GagaSections ∧ SlopeBoundSt ∧ PB.Inputs ∧ Prov.HS ∧ Prov.An ∧ Prov.ZhangDimensionPushDownGrassmannianHeightBounds ∧
    GroundTheory.Heights₂.Heights.AntisymPerturbation.Statement
end GlobalTheory.CompanionTheory.Ar.Top


