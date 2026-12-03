-- Prove2me | Definitions.hex_9e.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrCovA
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_FrCovA
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T07:52:14.086251+00:00
-- url     : https://prove2.me/theorems/9e7b3728-f6fb-5d51-9e15-823d27e59841
-- title:
--   Fr Cov A
-- statement:
--   Definitions and structural lemmas for Fr Cov A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FrCovA.lean

import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_bf.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBCFrameR
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_c3.hex_0b.Thm_Formalism_L2_Pj_dualMap_comp_alg
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_7b.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcLieAll
import Theorems.hex_20.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_genBC_frameR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj.FrCov
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
  {c : Coeff l}
section Comb
variable {S T : Type} [CommRing S] [CommRing T] {x : Sp S ⟶ Xo.X} {m : ℕ} {v : Fin m → (Sp (DualNumber S) ⟶ Xo.univ.t.G.left)}
  {cf : Fin m → S} {w w' : Sp (DualNumber S) ⟶ Xo.univ.t.G.left}
def ρD (ψ : S →+* T) (x : Sp S ⟶ Xo.X) : tEps (spMap ψ ≫ x) ⟶ tEps x :=
  Over.homMk (spMap (dualMap ψ)) (by
    show spMap _ ≫ spMap _ ≫ x = spMap _ ≫ spMap _ ≫ x
    rw [← Category.assoc, ← Category.assoc, spMap_comp_spMap, spMap_comp_spMap, dualMap_comp_alg])
def resM (ψ : S →+* T) (n : TanM x Xo.univ.t.G) : TanM (spMap ψ ≫ x) Xo.univ.t.G :=
  mkT (ρD ψ x ≫ tv n) (smT_zero_ovT (t := Xo.univ.t) (tan_bc ψ (isTanAtG_of (t := Xo.univ.t) (x0 := x) (tv n) (tv_mem n))))
def Full {κ : Type} [Fintype κ] (x : Sp S ⟶ Xo.X) (v : κ → TanM x Xo.univ.t.G) : Prop :=
  ∀ n : TanM x Xo.univ.t.G, ∃! a : κ → S, n = ∑ k, a k • v k
end Comb
variable (hS' : Out.SecBaseChangeAnySt) (hT : Out.SecTwistSt) {R T T' : Type} [CommRing R] [Algebra c.F R] [CommRing T]
  [Algebra c.F T] [CommRing T'] [Algebra c.F T']
def bc (ψ : R →ₐ[c.F] T) (y : FrPt Xo c R) : FrPt Xo c T where
  x := spMap ψ.toRingHom ≫ y.x
  x_over := by
    rw [Category.assoc, y.x_over, sOf, sOf, spMap_comp_spMap, ← RingHom.comp_assoc]
    congr 2
    exact ψ.comp_algebraMap
  u τ i := spMap (dualMap ψ.toRingHom) ≫ y.u τ i
  tan τ i := tan_bc ψ.toRingHom (y.tan τ i)
  eig τ i := eig_bc ψ τ (y.eig τ i)
  basis := bcLieAll c ψ y
  s := secCP (cpS ψ.toRingHom y.x) y.s
  gen := genBC_frameR hS' hT y.x ψ.toRingHom y.s y.gen
abbrev Mx (Dw : Datum H) (T : Type) : Type := ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) T
def Rl (y : FrPt Xo c R) (a : R →ₐ[c.F] T) (M : Mx Dw T) (t : T) (z : FrPt Xo c T) : Prop :=
  z.x = spMap a.toRingHom ≫ y.x ∧
    (∀ τ i, IsCombAt (spMap a.toRingHom ≫ y.x) (fun j => spMap (dualMap a.toRingHom) ≫ y.u τ j) (M τ i) (z.u τ i)) ∧
    ∃ pm : Gx z.x ⟶ Gx y.x, pm ≫ (snd (Over.mk y.x) Xo.univ.t.G).left = (snd (Over.mk z.x) Xo.univ.t.G).left ∧
      pm ≫ (fst (Over.mk y.x) Xo.univ.t.G).left = (fst (Over.mk z.x) Xo.univ.t.G).left ≫ spMap a.toRingHom ∧
      ∀ i, ∀ p ∈ (PPx z.x).U i, gs (𝟙 _) p _ (z.s.f i) = cst (fst (Over.mk z.x) Xo.univ.t.G).left p t * gs pm p _ (y.s.f i)
variable {y : FrPt Xo c R} {a : R →ₐ[c.F] T} {M M' N : Mx Dw T} {t t' r : T} {z z' : FrPt Xo c T} {w : FrPt Xo c T'}
include hS' hT
end Formalism.L2.Pj.FrCov


