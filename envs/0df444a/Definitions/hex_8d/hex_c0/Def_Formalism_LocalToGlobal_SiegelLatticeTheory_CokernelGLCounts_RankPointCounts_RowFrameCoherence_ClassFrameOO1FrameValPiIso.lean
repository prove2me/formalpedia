-- Prove2me | Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T16:24:52.844253+00:00
-- url     : https://prove2.me/theorems/8dc0220e-4db0-53f6-ae64-96e4302cf527
-- title:
--   Class Frame OO1 Frame Val Pi Iso
-- statement:
--   Definitions and structural lemmas for Class Frame OO1 Frame Val Pi Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrameOO1FrameValPiIso.lean

import Mathlib
import Definitions.hex_34.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClassFrameCut
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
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
namespace Formalism.L2.SG.Pf.RowForm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting MeasureTheory
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace ClassFrameUnitaryProducts
variable {D : D7} (X : HidaSetting D)
section Transfer
variable {n r k : ℕ}
def nrm1 (ε : Fin n → Bool) (f f' : Fin (r + 1) → Fin n → ℂ) (g : Matrix (Fin n) (Fin n) ℂ) (wb : Fin k → Fin n → ℂ) :
    Fin k → ℂ :=
  (Formalism.L2.SG.RealObj.Dl (Formalism.L2.SG.RealObj.Zhat ε f f' g) (r + 1))⁻¹ •
    Formalism.L2.SG.RealObj.wCoord ε wb (Formalism.L2.SG.RealObj.xPr (Formalism.L2.SG.RealObj.Zhat ε f f' g) g f')
def nrm2 (ε : Fin n → Bool) (f f' : Fin (r + 1) → Fin n → ℂ) (g gi : Matrix (Fin n) (Fin n) ℂ)
    (wb' : Fin k → Fin n → ℂ) : Fin k → ℂ :=
  (star (Formalism.L2.SG.RealObj.Dl (Formalism.L2.SG.RealObj.Zhat ε f f' g) (r + 1)))⁻¹ •
    Formalism.L2.SG.RealObj.wCoord ε wb' (gi *ᵥ Formalism.L2.SG.RealObj.xUn (Formalism.L2.SG.RealObj.Zhat ε f f' g) f)
end Transfer
end ClassFrameUnitaryProducts
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
  (vR : Term D u u' (X.Fu u) (Y.what₂ u) → ℝ)
  (i0 i0' : ∀ _ : NumberField.InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
  (κ : Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
def dVal (h h' : X.B.I.Ginf) (s : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')) :
    X.Vpi u' →L[ℂ] X.Vpi u :=
  Formalism.L2.SG.PairVal.cTerm vR s.toTerm •
    ((X.piU u h).comp ((Formalism.L2.SG.RealObj.unscaledOperatorAtPointRepresentative X u u' 1 i0 i0' νq (Formalism.L2.SG.PairVal.ptOf s.toTerm)).comp
      (X.piU u' h'⁻¹)))
def PtValueC : Prop :=
  ∀ (R : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR) (ρ : ℕ) (s : LiftT X Y u u' κ R ρ), s.1.relevant →
    ∃ h h', Formalism.L2.SG.RealObj.IsDFrameX X u u' 1 i0 i0' s.1.pt.1 h h' ∧
      (X.piU u h⁻¹).comp ((chiOO X Y u u' s.1).comp (X.piU u' h')) =
        Formalism.L2.SG.PairVal.cTerm vR s.1.toTerm •
          Formalism.L2.SG.RealObj.unscaledOperatorAtPointRepresentative X u u' 1 i0 i0' νq (Formalism.L2.SG.PairVal.ptOf s.1.toTerm)
def VIndepLiftC : Prop :=
  ∀ (R : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR) (ρ : ℕ) (s : LiftT X Y u u' κ R ρ), s.1.relevant →
    ∀ h₁ h₁' h₂ h₂', Formalism.L2.SG.RealObj.IsDFrameX X u u' 1 i0 i0' s.1.pt.1 h₁ h₁' →
      Formalism.L2.SG.RealObj.IsDFrameX X u u' 1 i0 i0' s.1.pt.1 h₂ h₂' →
        (X.piU u h₁⁻¹).comp ((chiOO X Y u u' s.1).comp (X.piU u' h₁')) =
          (X.piU u h₂⁻¹).comp ((chiOO X Y u u' s.1).comp (X.piU u' h₂'))
def OOtNuC : Prop :=
  ∀ (R : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR) (ρ : ℕ) (s : LiftT X Y u u' κ R ρ), s.1.relevant →
    ∃ a : ℂ, Formalism.L2.SG.TermOp.OOt s.1 =
      a • (haveI := FiniteDimensional.complete ℂ (X.Vpi u)
        Formalism.L2.SG.TermOp.OO (νq s.1.pt.1) Set.univ (X.Wu u) (X.Wu u') s.1.pt.1)
def CommonDFrameC : Prop :=
  ∀ (R : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR) (ρ : ℕ),
    ∃ h ∈ Formalism.L2.SG.RealObj.HsetU X u, ∃ h' ∈ Formalism.L2.SG.RealObj.HsetU X u', ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      ∀ s : LiftT X Y u u' κ R ρ, s.1.relevant →
        ∃ hs hs', Formalism.L2.SG.RealObj.IsDFrameX X u u' 1 i0 i0' s.1.pt.1 hs hs' ∧
          dVal X Y u u' vR i0 i0' νq hs hs' s.1 = ζ • dVal X Y u u' vR i0 i0' νq h h' s.1
def CommonDFrameExactC : Prop :=
  ∀ (R : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR) (ρ : ℕ),
    ∃ h ∈ Formalism.L2.SG.RealObj.HsetU X u, ∃ h' ∈ Formalism.L2.SG.RealObj.HsetU X u',
      ∀ s : LiftT X Y u u' κ R ρ, s.1.relevant → Formalism.L2.SG.RealObj.IsDFrameX X u u' 1 i0 i0' s.1.pt.1 h h'
def IrrelZeroC : Prop :=
  ∀ (R : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR) (ρ : ℕ) (s : LiftT X Y u u' κ R ρ), ¬ s.1.relevant →
    chiOO X Y u u' s.1 = 0 ∧ (Formalism.L2.SG.PairVal.cTerm vR s.1.toTerm = 0 ∨
      Formalism.L2.SG.RealObj.unscaledOperatorAtPointRepresentative X u u' 1 i0 i0' νq (Formalism.L2.SG.PairVal.ptOf s.1.toTerm) = 0)
def PairDFrameC : Prop :=
  ∀ (R : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR) (ρ : ℕ) (s₁ s₂ : LiftT X Y u u' κ R ρ),
    s₁.1.relevant → s₂.1.relevant → ∀ h h', Formalism.L2.SG.RealObj.IsDFrameX X u u' 1 i0 i0' s₁.1.pt.1 h h' →
      Formalism.L2.SG.RealObj.IsDFrameX X u u' 1 i0 i0' s₂.1.pt.1 h h'
def ScalarAgreeC : Prop :=
  ∀ (R : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR) (ρ : ℕ) (s₁ s₂ : LiftT X Y u u' κ R ρ),
    s₁.1.relevant → s₂.1.relevant → ∀ v,
      ClassFrameUnitaryProducts.nrm1 (X.B.I.ε v) (Formalism.L2.SG.RealObj.frm X u 1 v) (Formalism.L2.SG.RealObj.frm X u' 1 v)
          (uMat (s₁.1.pt.1 v)) (X.wfr u v) =
        ClassFrameUnitaryProducts.nrm1 (X.B.I.ε v) (Formalism.L2.SG.RealObj.frm X u 1 v) (Formalism.L2.SG.RealObj.frm X u' 1 v)
          (uMat (s₂.1.pt.1 v)) (X.wfr u v) ∧
      ClassFrameUnitaryProducts.nrm2 (X.B.I.ε v) (Formalism.L2.SG.RealObj.frm X u 1 v) (Formalism.L2.SG.RealObj.frm X u' 1 v)
          (uMat (s₁.1.pt.1 v)) (uMat ((s₁.1.pt.1 v)⁻¹)) (X.wfr u' v) =
        ClassFrameUnitaryProducts.nrm2 (X.B.I.ε v) (Formalism.L2.SG.RealObj.frm X u 1 v) (Formalism.L2.SG.RealObj.frm X u' 1 v)
          (uMat (s₂.1.pt.1 v)) (uMat ((s₂.1.pt.1 v)⁻¹)) (X.wfr u' v) ∧
      ∀ y₂ : Fin X.B.I.n → ℂ, (∀ a, Formalism.L2.SG.HidaSetting.hJ (X.B.I.ε v) (Formalism.L2.SG.RealObj.frm X u 1 v a) y₂ = 0) →
        (∀ b, Formalism.L2.SG.HidaSetting.hJ (X.B.I.ε v) (uMat (s₂.1.pt.1 v) *ᵥ Formalism.L2.SG.RealObj.frm X u' 1 v b) y₂ = 0) →
          ∃ y₁ : Fin X.B.I.n → ℂ, (∀ a, Formalism.L2.SG.HidaSetting.hJ (X.B.I.ε v) (Formalism.L2.SG.RealObj.frm X u 1 v a) y₁ = 0) ∧
            (∀ b, Formalism.L2.SG.HidaSetting.hJ (X.B.I.ε v) (uMat (s₁.1.pt.1 v) *ᵥ Formalism.L2.SG.RealObj.frm X u' 1 v b) y₁ = 0) ∧
            Formalism.L2.SG.RealObj.wCoord (X.B.I.ε v) (X.wfr u v) y₁ = Formalism.L2.SG.RealObj.wCoord (X.B.I.ε v) (X.wfr u v) y₂ ∧
            Formalism.L2.SG.RealObj.wCoord (X.B.I.ε v) (X.wfr u' v) (uMat ((s₁.1.pt.1 v)⁻¹) *ᵥ y₁) =
              Formalism.L2.SG.RealObj.wCoord (X.B.I.ε v) (X.wfr u' v) (uMat ((s₂.1.pt.1 v)⁻¹) *ᵥ y₂)
end Formalism.L2.SG.Pf.RowForm


