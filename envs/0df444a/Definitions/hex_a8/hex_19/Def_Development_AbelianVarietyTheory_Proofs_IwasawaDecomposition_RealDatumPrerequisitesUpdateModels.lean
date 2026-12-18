-- Prove2me | Definitions.hex_a8.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealDatumPrerequisitesUpdateModels
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealDatumPrerequisitesUpdateModels
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T07:05:47.95021+00:00
-- url     : https://prove2.me/theorems/a8196f5c-c117-59bf-b4ac-c4d1f037cc2f
-- title:
--   Real Datum Prerequisites Update Models
-- statement:
--   Definitions and structural lemmas for Real Datum Prerequisites Update Models, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RealDatumPrerequisitesUpdateModels.lean

import Mathlib
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_5d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IoPOfIsIoWAt
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_81.hex_24.Thm_GlobalTheory_JointHarm_Sph_gram
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull
open scoped TensorProduct InnerProductSpace
namespace GlobalTheory.Mem.KeepRef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def ModW (R : RealDat D A Ks) : Prop := R.models_HW ∧ R.models_gW ∧ R.models_νW ∧ R.models_BV
def WeilAt (R : RealDat D A Ks) (t : T) : Prop := ∀ i : Fin D.R.m,
  IsWeilFull R.ψ (Vc D i) (Wc D i) (Lift.chrTh (R.toLevCh.mu t) R.eta ((i : ℕ) + 1)).1
    (Lift.chrTh (R.toLevCh.mu t) R.eta ((i : ℕ) + 1)).2 (R.ωP i t) ∧
  IsThPVecOf R.ψ R.θ (Vc D i) (Wc D i) (fun _ => 1) (cart (R.MW i (sg0 D A))) (R.ΛV i) (R.ΛW i) (R.βV i) (R.βW i)
    R.Pg (R.Q t) (R.xiR t) (R.vacP i) (R.vP i t) ∧
  IsIoW R.θ (R.MW i (sg0 D A)) (R.cV i) (R.ωP i t) (R.ptP i t) (RealDat.Delta i) (R.ioP i)
def ModVAt (R : RealDat D A Ks) (t : T) : Prop := ∀ i : Fin D.R.m,
  (R.HV i t).Is (Bridge.AdForms (Bridge.ratF (Vc D i)) (R.cV i).coef.ρ (levEnv _ (R.βV i) (R.datVt i t)).J
      (levEnv _ (R.βV i) (R.datVt i t)).χ)
    (Bridge.adInner (Bridge.ratF (Vc D i)) (levEnv _ (R.βV i) (R.datVt i t)).J (R.B.L i t).pres.y) ∧
  IsMeasDef (Vc D i) (lev D.sp.cm (Vc D i).gram (R.βV i) (R.datVt i t)) (R.νV i t) (R.fdV i t)
def LiftAt (R : RealDat D A Ks) (t : T) : Prop := ∀ i : Fin D.R.m, R.PThF i t (R.thF i t) ∧ R.PThG i t (R.thG i t)
def RatAt (R : RealDat D A Ks) (t : T) : Prop := ∀ (i : Fin D.R.m) (x : A.fam.amb.FL i t) (v : (R.HV i t).H),
  (R.HV i t).e v = R.B.jL i t x → ∃ y, (R.FW i).j (sg0 D A) y = R.thG i t v
def updM (R : RealDat D A Ks) (HX : type_of% R.HX) (HV : type_of% R.HV) (HE : type_of% R.HE)
    (gE : Representation ℂ G HE.H)
    (jX : ∀ t, A.fam.amb.FR t →ₛₗ[D.what₂.embLL] (HX t).H) (jV : ∀ i t, A.fam.amb.FL i t →ₛₗ[D.what₂.embLL] (HV i t).H)
    (νY : type_of% R.νY) (fdY : type_of% R.fdY) (ν0 : type_of% R.ν0) (fd0 : type_of% R.fd0) (νX : type_of% R.νX) (fdX : type_of% R.fdX)
    (νV : type_of% R.νV) (fdV : type_of% R.fdV) (ωP : type_of% R.ωP) (vP : type_of% R.vP)
    (thF : ∀ i t, (HV i t).H →ₗ[ℂ] MMap (R.MW i (sg0 D A))) (thG : ∀ i t, (HV i t).H →ₗ[ℂ] (R.HW i (sg0 D A)).H) : RealDat D A Ks :=
  { R with
    HX := HX, HV := HV, HE := HE, gE := gE, jX := jX, jV := jV,
    νY := νY, fdY := fdY, ν0 := ν0, fd0 := fd0, νX := νX, fdX := fdX, νV := νV, fdV := fdV,
    ioX := fun _ => 0, Th := fun _ => 0, ωP := ωP, vP := vP, thF := thF, thG := thG }
def SameAt (R R' : RealDat D A Ks) (t : T) : Prop := ∀ i : Fin D.R.m,
  R'.ωP i t = R.ωP i t ∧ R'.vP i t = R.vP i t ∧ HEq (R'.HV i t) (R.HV i t) ∧ HEq (R'.thF i t) (R.thF i t) ∧
    HEq (R'.thG i t) (R.thG i t) ∧ R'.νV i t = R.νV i t ∧ R'.fdV i t = R.fdV i t
def PF (R : RealDat D A Ks) (i : Fin D.R.m) (H : HMod (Bridge.Gf (Vc D i) → (R.cV i).W)) (ν : Measure (GA D (Vc D i)))
    (fd : Set (GA D (Vc D i))) (ω : GA D (Vc D i) × GA D (Wc D i) →* Module.End ℂ (WO (Vc D i) (Wc D i) → ℂ))
    (v : WO (Vc D i) (Wc D i) → ℂ) (th : H.H →ₗ[ℂ] MMap (R.MW i (sg0 D A))) : Prop :=
  (∀ x, th x ∈ R.Wall i (sg0 D A)) ∧
    ∃ thP, Lift.IsThetaP ν fd (fun g h f => thetaKO ω h g f)
        (pureTensorO R.ψ R.θ (Vc D i) (Wc D i) (fun _ => 1) (cart (R.MW i (sg0 D A))) (R.BV i) (onb (R.MW i (sg0 D A))) v) (R.ioP i)
        (LinearMap.range ((R.cV i).ext ∘ₗ H.e)) thP ∧
      ∀ x (v : ∀ ρ, lowT (R.MW i (sg0 D A)) ρ),
        th x (fun ρ => v ρ) = thP (((R.cV i).ext ∘ₗ H.e).rangeRestrict x) (PiTensorProduct.tprod ℂ v)
def PG (R : RealDat D A Ks) (i : Fin D.R.m) {H : Type} [AddCommGroup H] [Module ℂ H] (th : H →ₗ[ℂ] MMap (R.MW i (sg0 D A)))
    (g : H →ₗ[ℂ] (R.HW i (sg0 D A)).H) : Prop :=
  ∀ x, (R.HW i (sg0 D A)).e (g x) = postOn _ (R.eWf i (sg0 D A)) (th x)
def IsUpd (R R' : RealDat D A Ks) : Prop := R' = R ∨ ∃ HX HV HE HW gE gW jX jV νY fdY ν0 fd0 νX fdX νV fdV νW fdW BV,
  R' = R.upd1 HX HV HE HW gE gW jX jV νY fdY ν0 fd0 νX fdX νV fdV νW fdW BV
end GlobalTheory.Mem.KeepRef
end


