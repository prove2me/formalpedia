-- Prove2me | Definitions.hex_82.hex_7a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealActionRational
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealActionRational
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:44:55.577408+00:00
-- url     : https://prove2.me/theorems/827a360a-2745-53ae-946a-7a07435c8112
-- title:
--   Real Action Rational
-- statement:
--   Definitions and structural lemmas for Real Action Rational, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/RealActionRational.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.Cx
namespace GlobalTheory.IndefiniteRowSideFullHecke.RealActionRational
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def fockOf (R : RealDat D A Ks) (i : Fin D.R.m) (t : T) (e : LowT (R.MW i (sg0 D A))) (w : (R.cV i).W) :
    WO (Vc D i) (Wc D i) → ℂ :=
  R.ptP i t (R.ioP i e w)
def levelForms (R : RealDat D A Ks) (i : Fin D.R.m) (t : T) : Submodule ℂ (Bridge.Gf (Vc D i) → (R.cV i).W) :=
  Bridge.AdForms (Bridge.ratF (Vc D i)) (R.cV i).coef.ρ (levEnv (Vc D i) (R.βV i) (R.datVt i t)).J
    (levEnv (Vc D i) (R.βV i) (R.datVt i t)).χ
def integrand (R : RealDat D A Ks) (i : Fin D.R.m) (t : T) (f : Bridge.Gf (Vc D i) → (R.cV i).W)
    (e : LowT (R.MW i (sg0 D A))) (g : GA D (Wc D i)) (h : GA D (Vc D i)) : ℂ :=
  thetaKO (R.ωP i t) h g (fockOf R i t e ((R.cV i).ext f h))
structure RealActionAt (R : RealDat D A Ks) (i : Fin D.R.m) (t : T) : Prop where

  act : ∀ u ∈ GinfC (Vc D i), ∀ (e : LowT (R.MW i (sg0 D A))) (w : (R.cV i).W),
    R.ωP i t (u, 1) (fockOf R i t e w) = fockOf R i t e ((R.cV i).ρ u w)

  ratFin : ∀ γ ∈ GQ (Vc D i), ∀ γf ∈ GfC (Vc D i), finHom (Vc D i) γf = finHom (Vc D i) γ →
    ∀ h ∈ GfC (Vc D i), ∀ (g : GA D (Wc D i)) (e : LowT (R.MW i (sg0 D A))) (w : (R.cV i).W),
      thetaKO (R.ωP i t) (γf * h) g (fockOf R i t e ((R.cV i).ρ γ w)) = thetaKO (R.ωP i t) h g (fockOf R i t e w)

  left : ∀ f ∈ levelForms R i t, ∀ (e : LowT (R.MW i (sg0 D A))) (g : GA D (Wc D i)), ∀ γ ∈ GQ (Vc D i),
    ∀ h : GA D (Vc D i), integrand R i t f e g (γ * h) = integrand R i t f e g h

  right : ∀ f ∈ levelForms R i t, ∀ (e : LowT (R.MW i (sg0 D A))) (g : GA D (Wc D i)), ∀ u ∈ GinfC (Vc D i),
    ∀ h : GA D (Vc D i), integrand R i t f e g (h * u) = integrand R i t f e g h
def RealActionFock : Prop :=
  ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m)
    (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A),
    R.Char F → ∀ (i : Fin D.R.m) (t : T), RealActionAt R i t
example (R : RealDat D A Ks) (F : Face D A) (hR : R.Char F) (i : Fin D.R.m) (t : T) :
    LinearMap.range (R.HV i t).e = levelForms R i t :=
  (hR.models.HV i t).2.1
example (R : RealDat D A Ks) (i : Fin D.R.m) (t : T) (x : (R.HV i t).H) (e : LowT (R.MW i (sg0 D A)))
    (g : GA D (Wc D i)) (h : GA D (Vc D i)) :
    integrand R i t ((R.HV i t).e x) e g h = thetaKO (R.ωP i t) h g (R.ptP i t (R.ioP i e (R.extV i t x h))) :=
  rfl
end GlobalTheory.IndefiniteRowSideFullHecke.RealActionRational
end


