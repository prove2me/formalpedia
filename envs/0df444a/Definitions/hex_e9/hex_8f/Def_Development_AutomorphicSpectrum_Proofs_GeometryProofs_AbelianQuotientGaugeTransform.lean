-- Prove2me | Definitions.hex_e9.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeTransform
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeTransform
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T10:45:44.372657+00:00
-- url     : https://prove2.me/theorems/e98f0066-2d4b-5931-872c-fbd6d0916a14
-- title:
--   Abelian Quotient Gauge Transform
-- statement:
--   Definitions and structural lemmas for Abelian Quotient Gauge Transform, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianQuotientGaugeTransform.lean

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_41.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GeneratorRatioUnitExistsStatement
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_52.hex_41.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPrim
import Definitions.hex_c4.hex_8f.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdSy
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.Lamex
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
section Alg
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermB Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun
variable {R : Type} [CommRing R] {d d' : ℕ}
abbrev jAx0 (R : Type) [CommRing R] (d m : ℕ) : Jet R (Fin 2 × Fin d) m →ₐ[R] Jet R (Fin 1 × Fin d) m :=
  jetSubstP m fun p : Fin 2 × Fin d =>
    (![fun _ => 0, fun j => MvPolynomial.X ((0 : Fin 1), j)] : Fin 2 → Fin d → MvPolynomial (Fin 1 × Fin d) R) p.1 p.2
abbrev jAx1 (R : Type) [CommRing R] (d m : ℕ) : Jet R (Fin 2 × Fin d) m →ₐ[R] Jet R (Fin 1 × Fin d) m :=
  jetSubstP m fun p : Fin 2 × Fin d =>
    (![fun j => MvPolynomial.X ((0 : Fin 1), j), fun _ => 0] : Fin 2 → Fin d → MvPolynomial (Fin 1 × Fin d) R) p.1 p.2
end Alg
section Fib
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermB Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X : Scheme.{0}} (t : SAB H X)
  {k : Type} [Field k] (x : Sp k ⟶ X)
def pushId (A : Type) [CommRing A] [Algebra k A] : Over.mk ((overAt (𝟙 (Sp k)) A).hom ≫ x) ⟶ overAt x A :=
  Over.homMk (𝟙 _) (by simp)
variable {t x}
end Fib
section Tr
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermB Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun
variable {Xs Ys F : Scheme.{0}} {L : LB Xs} {M : LB Ys} {f : F ⟶ Xs} {g : F ⟶ Ys}
  (w : LB.Iso (L.pull f) (M.pull g)) {K : Type} [Fintype K] {Y₀ Y₁ : Scheme.{0}} {ε : K → ℤ}
end Tr
section Main
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermB Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun Formalism.MainNotions.ModuliIntegralCharts.H1.FrRatio
open ReciprocityTheory.ChartRestriction.G.DVR (pullGen_isGen)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {X : Scheme.{0}}
  {t : SAB H X} {k : Type} [Field k] {x : Sp k ⟶ X} {Q : AbQuot t x} {d d' : ℕ}
  (g : GermAt t x d) (gB : GermAt Q.tB (𝟙 (Sp k)) d')
  (w : LB.Iso (t.PP.L.pull (pullback.fst t.G.hom x)) (Q.tB.PP.L.pull Q.q.left)) (Qs : Fin d' → PS k 1 d)
abbrev xsG {X₀ : Scheme.{0}} {t₀ : SAB H X₀} {x₀ : Sp k ⟶ X₀} {n : ℕ} (g₀ : GermAt t₀ x₀ n) (m : ℕ) :
    Fin 2 → (jOG x₀ n m 2 ⟶ t₀.G) :=
  ![jptG t₀ x₀ n g₀.x m (0 : Fin 2), jptG t₀ x₀ n g₀.x m (1 : Fin 2)]
abbrev phiM (m : ℕ) : ULift (Finset (Fin 2)) → (Sp (Jet k (Fin 2 × Fin d) m) ⟶ Q.tB.G.left) :=
  fun I => (homAt (𝟙 (Sp k)) (sub2 Qs m)).left ≫ cφG Q.tB (xsG gB m) I
abbrev bG (m : ℕ) : LB.Gen (LB.LinComb Q.tB.PP.L (phiM gB Qs m) (cε 2)) :=
  LB.pullGen Q.tB.PP.L (cφG Q.tB (xsG gB m)) (cε 2) (gB.e m) (homAt (𝟙 (Sp k)) (sub2 Qs m)).left
abbrev TrG (m : ℕ) (u : Γ(Sp (Jet k (Fin 2 × Fin d) m), ⊤)ˣ) : Prop :=
  Tr w (cubeF t x (xsG g m)) (cφG t (xsG g m)) (phiM gB Qs m) (cε 2) (g.e m) (bG gB Qs m) u
variable {g gB Qs}
end Main
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.Lamex


