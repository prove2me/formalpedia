-- Prove2me | Definitions.hex_2b.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeRelation
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeRelation
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:50:17.857046+00:00
-- url     : https://prove2.me/theorems/2b0317e4-94ff-414b-a575-cdd9802aa229
-- title:
--   Abelian Quotient Gauge Relation
-- statement:
--   Definitions and structural lemmas for Abelian Quotient Gauge Relation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianQuotientGaugeRelation.lean

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_74.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGermSubstitutionStatement
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PsJetTwistedSeriesOfLeOne
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.restrictPoints_val


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
section Jets
variable {R : Type} [CommRing R] {d d' : ℕ}
abbrev sgL (f : Fin d → PS R 1 d) (m : ℕ) : Jet R (Fin 2 × Fin d) m →ₐ[R] Jet R (Fin 2 × Fin d) m :=
  jetSubstP m (fun p : Fin 2 × Fin d => (![fun j => psIn d m ![0] (f j), fun j => MvPolynomial.X ((1 : Fin 2), j)] :
    Fin 2 → Fin d → MvPolynomial (Fin 2 × Fin d) R) p.1 p.2)
abbrev sgR (f : Fin d → PS R 1 d) (m : ℕ) : Jet R (Fin 2 × Fin d) m →ₐ[R] Jet R (Fin 2 × Fin d) m :=
  jetSubstP m (fun p : Fin 2 × Fin d => (![fun j => MvPolynomial.X ((0 : Fin 2), j), fun j => psIn d m ![1] (f j)] :
    Fin 2 → Fin d → MvPolynomial (Fin 2 × Fin d) R) p.1 p.2)
abbrev sg1 (f : Fin d' → PS R 1 d) (m : ℕ) : Jet R (Fin 1 × Fin d') m →ₐ[R] Jet R (Fin 1 × Fin d) m :=
  jetSubstP m fun p : Fin 1 × Fin d' => psTrunc m (f p.2)
end Jets
section Pts
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X : Scheme.{0}} (t : SAB H X)
  {k : Type} [Field k] (x : Sp k ⟶ X) {d : ℕ}
def jr (xm : ∀ m, jOG x d m 1 ⟶ t.G) (m : ℕ) :
    overAt (𝟙 (Sp k)) (Jet k (Fin 2 × Fin d) m) ⟶ GF t x ⊗ GF t x :=
  lift (fibPt t x (jptG t x d xm m (0 : Fin 2))) (fibPt t x (jptG t x d xm m (1 : Fin 2)))
def jrX (xm : ∀ m, jOG x d m 1 ⟶ t.G) (m : ℕ) :
    jOG x d m 2 ⟶ Over.mk ((GF t x ⊗ GF t x).hom ≫ x) :=
  Over.homMk (jr t x xm m).left (by
    have h := Over.w (jr t x xm m)
    show (jr t x xm m).left ≫ (GF t x ⊗ GF t x).hom ≫ x = _
    rw [← Category.assoc, h]
    simp)
end Pts
section Act
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X : Scheme.{0}} (t : SAB H X)
  {k : Type} [Field k] (x : Sp k ⟶ X) {d : ℕ} (xm : ∀ m, jOG x d m 1 ⟶ t.G)
end Act
section Quot
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X : Scheme.{0}} {t : SAB H X}
  {k : Type} [Field k] {x : Sp k ⟶ X} {d d' : ℕ}
end Quot
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf


