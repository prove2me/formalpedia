-- Prove2me | Definitions.hex_50.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLStmt
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLStmt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T20:28:27.795156+00:00
-- url     : https://prove2.me/theorems/50fbb14c-53d8-5f80-89d9-5736aa26381a
-- title:
--   Sat Gram Act LStmt
-- statement:
--   Definitions and structural lemmas for Sat Gram Act LStmt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SatGramActLStmt.lean

import Mathlib
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_5b.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActRRep
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.NormCut Formalism.L2.SG.PoincareInHH.PoincareSetting
namespace Formalism.L2.SG.Pf.SatGramActL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def LeftActC' : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
    OOIntAll X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') →
    AmpWellDef (X.Fu u) (X.Fu u') (Y.cs u) (Y.cs u') →
    OOFundIndep X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') →
    ∀ S ∈ ({(Y.tO u u').genSet, (Y.tO u u').ngSet, (Y.tO u u').degSet} :
      Set (Set (GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')))),
    Formalism.L2.SG.Pf.SatGram.LeftAct (X.Fu u) (X.Fu u') Y.TR (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') S
      (Aset Y.TR (Y.cs u))
def kB {D : D7} {X : HidaSetting D} {w : D.what₂.Word} {rs : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
    (c : ColSys X w rs) (Λ : Submodule (𝓞 D.host.E) (VS D).V) (γ : Gam X w) : X.B.I.Gf :=
  ((c.h (c.base Λ) : X.B.I.Gf) * X.xu w)⁻¹ * (iotaF X w γ : X.B.I.Gf) * ((c.h (c.base Λ) : X.B.I.Gf) * X.xu w)
def kBB {D : D7} {X : HidaSetting D} (Y : Full X) (u u' : D.what₂.Word) (Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V)
    (x : X.B.I.GA) : X.B.I.Gf :=
  kOf X u u' ((Y.cs u).h ((Y.cs u).base Λ) : X.B.I.Gf) ((Y.cs u').h ((Y.cs u').base Λ') : X.B.I.Gf) x
def BetaLift : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (w : D.what₂.Word) (rs : Finset (Submodule (𝓞 D.host.E) (VS D).V)) (c : ColSys X w rs)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V), Λ ∈ rs → ∀ γ : Gam X w, kB c Λ γ ∈ X.B.I.Kset →
    ∃ β : (VS D).V ≃ₗ[D.host.E] (VS D).V, RatLink X (γ : X.B.I.GA) β ∧ β ∈ Saturated.AutF Λ (lf D (X.Fu w))
def SMemLeft : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word)
    (t t' : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')) (β : (VS D).V ≃ₗ[D.host.E] (VS D).V),
    β ∈ Saturated.AutF t.lam (lf D (X.Fu u)) → t'.lam = t.lam → t'.lam' = t.lam' →
    (∃ n ∈ NLam t.lam (lf D (X.Fu u)), ∃ n' ∈ NLam t.lam' (lf D (X.Fu u')), t'.lin = n * (β * t.lin) * n') →
    ∀ S ∈ ({(Y.tO u u').genSet, (Y.tO u u').ngSet, (Y.tO u u').degSet} :
      Set (Set (GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')))), t ∈ S → t' ∈ S
def IotaLeft : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word)
    (t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')) (γ : Gam X u), kB (Y.cs u) t.lam γ ∈ X.B.I.Kset →
      levi Y.TR (kB (Y.cs u) t.lam γ * kBB Y u u' t.lam t.lam' t.rep.1.1) =
        levi Y.TR (kB (Y.cs u) t.lam γ) * levi Y.TR (kBB Y u u' t.lam t.lam' t.rep.1.1)
def ChiNLeft : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word) (Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V),
    Λ ∈ Y.what₂ u → Λ' ∈ Y.what₂ u' → ∀ γ : Gam X u, kB (Y.cs u) Λ γ ∈ X.B.I.Kset →
    ∀ p : GCar X u u' (X.Fu u) (X.Fu u') Λ Λ',
      chiN X (kB (Y.cs u) Λ γ * kBB Y u u' Λ Λ' p.1.1) = chiN X (kBB Y u u' Λ Λ' p.1.1)
def OOLeft : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (u u' : D.what₂.Word) (s : X.B.I.Ginf), s ∈ Hinf X u →
    ∀ (Ω : Set X.B.I.Ginf) (y : X.B.I.Ginf), MeasurableSet Ω →
      (haveI := FiniteDimensional.complete ℂ (X.Vpi u)
       OO (Formalism.L2.SG.ProjRows.muInf X.B.I) ((fun x => s⁻¹ * x) ⁻¹' Ω) (X.Wu u) (X.Wu u') (s * y)) =
      (X.piU u s).comp (haveI := FiniteDimensional.complete ℂ (X.Vpi u)
        OO (Formalism.L2.SG.ProjRows.muInf X.B.I) Ω (X.Wu u) (X.Wu u') y)
def FundConj : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (u u' : D.what₂.Word) (Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V) (x0 : X.B.I.GA)
    (β γ : (VS D).V ≃ₗ[D.host.E] (VS D).V), RatLink X x0 β → β ∈ Saturated.AutF Λ (lf D (X.Fu u)) →
    ∀ Ω : Set X.B.I.Ginf, IsSFund X.B.I (ROset X (X.Fu u) (X.Fu u') Λ Λ' γ) Ω →
      IsSFund X.B.I (ROset X (X.Fu u) (X.Fu u') Λ Λ' (β * γ)) ((fun x => x0.1⁻¹ * x) ⁻¹' Ω)
section NC
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {Λ : Submodule (𝓞 E) S.V}
  {r : ℕ} {T : E} {F : LFlag S r T}
end NC
end Formalism.L2.SG.Pf.SatGramActL


