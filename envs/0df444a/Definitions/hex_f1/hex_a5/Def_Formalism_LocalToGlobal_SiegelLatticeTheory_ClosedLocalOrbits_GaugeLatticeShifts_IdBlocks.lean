-- Prove2me | Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T08:01:14.10817+00:00
-- url     : https://prove2.me/theorems/f1a5ba7b-e578-5305-abc7-c351fb8bb73c
-- title:
--   Id Blocks
-- statement:
--   Definitions and structural lemmas for Id Blocks, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdBlocks.lean

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
namespace Formalism.L2.SG.TermOp.IdBlocks
section Schur
variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
def IrrOn (H : Set G) (π : G → (V →L[ℂ] V)) : Prop :=
  ∀ U : Submodule ℂ V, (∀ h ∈ H, ∀ x ∈ U, π h x ∈ U) → U = ⊥ ∨ U = ⊤
end Schur
section Avg
variable {G V : Type*} [Group G] [MeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]
end Avg
section Fund
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
def IsFundL (Γ Ω : Set G) : Prop :=
  MeasurableSet Ω ∧ (∀ x, ∃ s ∈ Γ, s * x ∈ Ω) ∧ ∀ x ∈ Ω, ∀ s ∈ Γ, s * x ∈ Ω → s = 1
end Fund
section Unfold
variable {G V : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [TopologicalSpace G]
  [OpensMeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
end Unfold
section OOEq
variable {G V : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [TopologicalSpace G]
  [OpensMeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
end OOEq
section WeilInt
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
end WeilInt
section Cross
variable {G V V' : Type*} [Group G] [MeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [FiniteDimensional ℂ V']
end Cross
section CrossUnfold
variable {G V V' : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [TopologicalSpace G]
  [OpensMeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [FiniteDimensional ℂ V']
end CrossUnfold
section Diag
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut
variable {D : D7} {X : HidaSetting D}
variable (X) in

def PiIrr (u : D.what₂.Word) : Prop := IrrOn ((Hinf X u : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf) (X.piU u)
end Diag
section DiagSteps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut
variable {D : D7} {X : HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
def Meets (cs : ColSys X u what₂) (cs' : ColSys X u' rows') (t : GTerm X u u' F0 F0' what₂ rows')
    (ρ : cs.Cl) (ρ' : cs'.Cl) : Prop :=
  cs.lamOf ρ = t.lam ∧ cs'.lamOf ρ' = t.lam' ∧
    kOf X u u' (cs.h ρ : X.B.I.Gf) (cs'.h ρ' : X.B.I.Gf) t.pt ∈ X.K2
variable (F0) in

def IdMeetOne (cs : ColSys X u what₂) : Prop :=
  (∀ (ρ ρ' : cs.Cl) (t : GTerm X u u F0 F0 what₂ what₂), t.isId → Meets cs cs t ρ ρ' → ρ = ρ') ∧
    (∀ (ρ : cs.Cl) (t t' : GTerm X u u F0 F0 what₂ what₂), t.isId → t'.isId → Meets cs cs t ρ ρ →
      Meets cs cs t' ρ ρ → t = t') ∧
    ∀ ρ : cs.Cl, ∃ t : GTerm X u u F0 F0 what₂ what₂, t.isId ∧ Meets cs cs t ρ ρ
variable (F0) in

def IdMeetPhase (cs : ColSys X u what₂) : Prop :=
  ∀ (ρ : cs.Cl) (t : GTerm X u u F0 F0 what₂ what₂), t.isId → Meets cs cs t ρ ρ →
    t.pt.1⁻¹ ∈ X.NinfU u ∧
      X.chi2 (kOf X u u (cs.h ρ : X.B.I.Gf) (cs.h ρ : X.B.I.Gf) t.pt) * starRingEnd ℂ (X.psiInfU u t.pt.1⁻¹) = 1
variable (F0) in

def IdMeetRO (cs : ColSys X u what₂) : Prop :=
  ∀ (ρ : cs.Cl) (t : GTerm X u u F0 F0 what₂ what₂), t.isId → Meets cs cs t ρ ρ →
    (ROinf t).Countable ∧ (∀ a ∈ ROinf t, ∀ b ∈ ROinf t, a * b ∈ ROinf t) ∧ (∀ a ∈ ROinf t, a⁻¹ ∈ ROinf t) ∧
      ROinf t ⊆ X.NinfU u
variable (F0) in

def IdMeetVol (cs : ColSys X u what₂) (FdN : Set X.B.I.Ginf) : Prop :=
  ∀ (ρ : cs.Cl) (t : GTerm X u u F0 F0 what₂ what₂), t.isId → Meets cs cs t ρ ρ →
    X.muN u (FundOf t) = X.muN u FdN
end DiagSteps
section ClosedDiag
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
  Formalism.L2.SG.PoincareInHH.Cut
def PiIrrC : Prop := ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word), PiIrr X u
def NeatC : Prop := ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), NeatKu X u Y.hK
def IdMeetC : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), NeatKu X u Y.hK →
    FundExists X u u (X.Fu u) (X.Fu u) (Y.what₂ u) (Y.what₂ u) →
    IdMeetOne (X.Fu u) (Y.cs u) ∧ IdMeetPhase (X.Fu u) (Y.cs u) ∧ IdMeetRO (X.Fu u) (Y.cs u) ∧
      IdMeetVol (X.Fu u) (Y.cs u) (Y.FN u)
def IdCellDiagNeatC : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), NeatKu X u Y.hK →
    FundExists X u u (X.Fu u) (X.Fu u) (Y.what₂ u) (Y.what₂ u) →
    Formalism.L2.SG.TermOp.IdCellDiag (X.Fu u) (Y.cs u) (Y.FN u)
end ClosedDiag
section Off
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut
variable {D : D7} {X : HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (F0 F0' what₂ rows') in

def IdOffConj : Prop :=
  u ≠ u' → ∀ t : GTerm X u u' F0 F0' what₂ rows', t.isId →
    (∀ s ∈ X.SinfU u, t.pt.1⁻¹ * s * t.pt.1 ∈ X.SinfU u' ∧
      X.psiInfU u' (t.pt.1⁻¹ * s * t.pt.1) = X.psiInfU u s) ∧
    ∀ n ∈ X.NinfU u, t.pt.1⁻¹ * n * t.pt.1 ∈ X.NinfU u'
variable (F0 F0' what₂ rows') in

def IdOffIneq : Prop :=
  u ≠ u' → ∀ t : GTerm X u u' F0 F0' what₂ rows', t.isId →
    ∀ T : X.Vpi u' →ₗ[ℂ] X.Vpi u, (∀ h ∈ ((Hinf X u : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf), ∀ x,
      T (X.piU u' (t.pt.1⁻¹ * h * t.pt.1) x) = X.piU u h (T x)) → T = 0
variable (F0 F0' what₂ rows') in

def IdOffRO : Prop :=
  u ≠ u' → ∀ t : GTerm X u u' F0 F0' what₂ rows', t.isId →
    (ROinf t).Countable ∧ (∀ a ∈ ROinf t, ∀ b ∈ ROinf t, a * b ∈ ROinf t) ∧ (∀ a ∈ ROinf t, a⁻¹ ∈ ROinf t) ∧
      ROinf t ⊆ X.NinfU u
end Off
section ClosedOff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
def IdOffC : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
    FundExists X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') →
    IdOffConj (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') (X := X) ∧
      IdOffIneq (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') (X := X) ∧
      IdOffRO (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') (X := X)
end ClosedOff
end Formalism.L2.SG.TermOp.IdBlocks


