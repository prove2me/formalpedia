-- Prove2me | Definitions.hex_41.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CommutingRationalGroups
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CommutingRationalGroups
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T15:24:06.711457+00:00
-- url     : https://prove2.me/theorems/41baf19b-6dd0-5c8f-bc17-290bfa082eca
-- title:
--   Commuting Rational Groups
-- statement:
--   Definitions and structural lemmas for Commuting Rational Groups, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/CommutingRationalGroups.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult NumberField
namespace GlobalTheory.IndefiniteRowSideFullHecke.CommutingRationalGroups
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
abbrev levV (i : Fin D.R.m) (t : T) : Bridge.LevDat D (Vc D i) := levEnv (Vc D i) (R.βV i) (R.datVt i t)
def IsLiftV (i : Fin D.R.m) (t : T) (g : G) (κ : (levV R i t).Q) : Prop :=
  rTup (R.βV i) (R.datVt i t) (Formalism.UG.bc (swapAE D) ((κ : Bridge.Gf (Vc D i)) : GL _ _)) = R.eG g
def IsLiftW (i : Fin D.R.m) (g : G) (κ : GA D (Wc D i)) : Prop :=
  IsLevelLift (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG g) κ
def IsAlgV (i : Fin D.R.m) (t : T) (c : G → ℂ) (κ : G → (levV R i t).Q) (x y : (R.HV i t).H) : Prop :=
  (R.HV i t).e y = ∑ g, c g • Bridge.g0Act (levV R i t).ch (κ g) ((R.HV i t).e x)
def algW (i : Fin D.R.m) (c : G → ℂ) : MMap (R.MW i (sg0 D A)) →ₗ[ℂ] MMap (R.MW i (sg0 D A)) :=
  postOn _ (gaL (Wc D i) (R.βW i) (R.datWp i R.triv) R.eG c)
structure Commutes (i : Fin D.R.m) (t : T) : Prop where

  liftV : ∀ g, ∃ κ, IsLiftV R i t g κ

  liftW : ∀ g, ∃ κ, IsLiftW R i g κ

  act : ∀ g κ, IsLiftV R i t g κ → ∀ x : (R.HV i t).H,
    ∃ y : (R.HV i t).H, (R.HV i t).e y = Bridge.g0Act (levV R i t).ch κ ((R.HV i t).e x)

  grp : ∀ g κ, IsLiftV R i t g κ → ∀ x y : (R.HV i t).H,
    (R.HV i t).e y = Bridge.g0Act (levV R i t).ch κ ((R.HV i t).e x) →
      R.thF i t y = FWT.actW R i (sg0 D A) g (R.thF i t x)

  grpAt : ∀ g κ κ', IsLiftV R i t g κ → IsLiftW R i g κ' → ∀ x y : (R.HV i t).H,
    (R.HV i t).e y = Bridge.g0Act (levV R i t).ch κ ((R.HV i t).e x) →
      ∀ v h, R.thF i t y v h = R.thF i t x v (h * κ')

  alg : ∀ (c : G → ℂ) (κ : G → (levV R i t).Q), (∀ g, IsLiftV R i t g (κ g)) → ∀ x y : (R.HV i t).H,
    IsAlgV R i t c κ x y → R.thF i t y = algW R i c (R.thF i t x)

  good : ∀ κ : G → (levV R i t).Q, (∀ g, IsLiftV R i t g (κ g)) → ∀ x y : (R.HV i t).H,
    IsAlgV R i t (RealDat.eC (A := A) (sg0 D A)) κ x y → R.thF i t y = postOn _ (R.eWf i (sg0 D A)) (R.thF i t x)

  goodG : ∀ κ : G → (levV R i t).Q, (∀ g, IsLiftV R i t g (κ g)) → ∀ x y : (R.HV i t).H,
    IsAlgV R i t (RealDat.eC (A := A) (sg0 D A)) κ x y → R.thG i t y = R.thG i t x

  ratGrp : ∀ (g : G) (f : (A.MtCSD i t).Forms),
    R.thF i t (R.jV i t (A.leftGroupActionLift i t g f)) = FWT.actW R i (sg0 D A) g (R.thF i t (R.jV i t f))

  ratGood : ∀ f : (A.MtCSD i t).Forms,
    R.thF i t (R.jV i t ((A.MtCSD i t).gaOp (A.leftGroupActionLift i t) (idemOf A.X) f)) =
      postOn _ (R.eWf i (sg0 D A)) (R.thF i t (R.jV i t f))

  ratGoodG : ∀ f : (A.MtCSD i t).Forms,
    R.thG i t (R.jV i t ((A.MtCSD i t).gaOp (A.leftGroupActionLift i t) (idemOf A.X) f)) = R.thG i t (R.jV i t f)
def ThetaCommutes (F : Face D A) : Prop :=
  R.Char F → ∀ (i : Fin D.R.m) (t : T), Commutes R i t
end GlobalTheory.IndefiniteRowSideFullHecke.CommutingRationalGroups
end


