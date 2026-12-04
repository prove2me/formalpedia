-- Prove2me | Definitions.hex_d0.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:13:47.395387+00:00
-- url     : https://prove2.me/theorems/d05310f0-c91a-5578-b782-7bc947118a84
-- title:
--   Row Frame Coherence
-- statement:
--   Definitions and structural lemmas for Row Frame Coherence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence.lean

import Mathlib
import Definitions.hex_f9.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataForm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
  Formalism.L2.SG.MassDataConc Formalism.L2.SG.MassDataForm MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (Y : Formalism.L2.SG.Full.Full X)
  (u u' : D.what₂.Word) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E)
  (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ) (sd C Th : ℝ)
  (vR : Term D u u' (X.Fu u) (Y.what₂ u) → ℝ) (Q : Formalism.L2.SG.PairVal.PairSys D u u' (X.Fu u) (Y.what₂ u))
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (i0 i0' : ∀ _ : NumberField.InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
  (κ : Term D u u' (X.Fu u) (Y.what₂ u) → ℕ) (nc : ℝ)
abbrev ClassT (ρ : ℕ) : Type := {t : Term D u u' (X.Fu u) (Y.what₂ u) // Formalism.L2.SG.DataInst.Elig t ∧ κ t = ρ}
def clsVec (ρ : ℕ) : Formalism.L2.SG.PackageTie.HS (X.Vpi u') (X.Vpi u) :=
  ∑' t : ClassT X Y u u' κ ρ,
    (((Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u) t.1.lam) : ℝ) : ℂ) * Formalism.L2.SG.PairVal.cTerm vR t.1) •
      Formalism.L2.SG.PackageTie.hsEmb (Formalism.L2.SG.RealObj.unscaledOperatorAtPointRepresentative X u u' 1 i0 i0' νq (Formalism.L2.SG.PairVal.ptOf t.1))
def SigRowsC : Prop :=
  (∀ ρ, Summable (fun t : ClassT X Y u u' κ ρ =>
    ‖(((Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u) t.1.lam) : ℝ) : ℂ) * Formalism.L2.SG.PairVal.cTerm vR t.1) •
      Formalism.L2.SG.PackageTie.hsEmb (Formalism.L2.SG.RealObj.unscaledOperatorAtPointRepresentative X u u' 1 i0 i0' νq (Formalism.L2.SG.PairVal.ptOf t.1))‖)) ∧
  Summable (fun ρ => ‖clsVec X Y u u' vR i0 i0' νq κ ρ‖ ^ 2) ∧
    (bCF X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') sd C Th vR Q M δ i0 i0' νq).c0 *
        (bCF X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') sd C Th vR Q M δ i0 i0' νq).c0' *
        SigOf (Y.tO u u') = ∑' ρ, ‖clsVec X Y u u' vR i0 i0' νq κ ρ‖ ^ 2
def RowVecC : Prop :=
  ∀ ρ, (∑' p : Formalism.FourierDecayAlt.TB.Pt D.host.E,
      Formalism.L2.SG.DataInst.rowVec vR κ (nc * ∏' q, Formalism.L2.SG.DataInst.alpD u u' q) ρ p •
        Formalism.L2.SG.RealObj.VtPt X u u' 1 i0 i0' (Y.FN u) (Y.FN u') νq p) =
      ((Real.sqrt (ngFac D / (Formalism.L2.SG.MassDataConc.kapN D * (nc * ∏' q, Formalism.L2.SG.DataInst.alpD u u' q) *
          Formalism.MainNotions.S.Cnt.massRows D (X.Fu u) (Y.what₂ u))) : ℝ) : ℂ) •
        clsVec X Y u u' vR i0 i0' νq κ ρ
abbrev LiftT (R : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR) (ρ : ℕ) : Type :=
  {s : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') //
    (Y.tO u u').G s ≠ 0 ∧ (Y.tO u u').gener s ∧ (Y.tO u u').rowOf s = R ∧ κ s.toTerm = ρ}
def ScalTC : Prop :=
  ∀ s₁ s₂ : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u'),
    (Y.tO u u').G s₁ ≠ 0 → (Y.tO u u').G s₂ ≠ 0 → (Y.tO u u').gener s₁ → (Y.tO u u').gener s₂ →
    (Y.tO u u').rowOf s₁ = (Y.tO u u').rowOf s₂ →
      (((Y.tO u u').s0 s₁ s₂ = 1 ∧ (Y.tO u u').scal s₁ s₂) ↔ κ s₁.toTerm = κ s₂.toTerm)
def liftVec (s : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')) :
    Formalism.L2.SG.PackageTie.HS (X.Vpi u') (X.Vpi u) :=
  ((Formalism.L2.SG.TermOp.wt s : ℝ) : ℂ) • Formalism.L2.SG.PackageTie.hsEmb (Formalism.L2.SG.TermOp.ampN (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') s)
def RowRegroupC : Prop :=
  (∀ q : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR × ℕ,
      Summable (fun s : LiftT X Y u u' κ q.1 q.2 => ‖liftVec X Y u u' s.1‖)) ∧
    Summable (fun q : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR × ℕ =>
      ‖∑' s : LiftT X Y u u' κ q.1 q.2, liftVec X Y u u' s.1‖ ^ 2) ∧
    SigOf (Y.tO u u') = ∑' q : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR × ℕ,
      ‖∑' s : LiftT X Y u u' κ q.1 q.2, liftVec X Y u u' s.1‖ ^ 2
def liftVal (R : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR) (ρ : ℕ) : Formalism.L2.SG.PackageTie.HS (X.Vpi u') (X.Vpi u) :=
  ∑' s : LiftT X Y u u' κ R ρ,
    ((Formalism.L2.SG.TermOp.wt s.1 : ℝ) * Formalism.L2.SG.PairVal.cTerm vR s.1.toTerm : ℂ) •
      Formalism.L2.SG.PackageTie.hsEmb (Formalism.L2.SG.RealObj.unscaledOperatorAtPointRepresentative X u u' 1 i0 i0' νq (Formalism.L2.SG.PairVal.ptOf s.1.toTerm))
def ClassFrameC : Prop :=
  ∀ (R : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR) (ρ : ℕ),
    ‖∑' s : LiftT X Y u u' κ R ρ, liftVec X Y u u' s.1‖ ^ 2 =
      ((bCF X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') sd C Th vR Q M δ i0 i0' νq).c0 *
          (bCF X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') sd C Th vR Q M δ i0 i0' νq).c0')⁻¹ *
        ‖liftVal X Y u u' vR i0 i0' νq κ R ρ‖ ^ 2
def TorsorC : Prop :=
  ∀ ρ, Summable (fun R : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR => ‖liftVal X Y u u' vR i0 i0' νq κ R ρ‖ ^ 2) ∧
    ∑' R : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR, ‖liftVal X Y u u' vR i0 i0' νq κ R ρ‖ ^ 2 =
      ‖clsVec X Y u u' vR i0 i0' νq κ ρ‖ ^ 2
def ClassAbsC : Prop :=
  ∀ ρ, Summable (fun t : ClassT X Y u u' κ ρ =>
    ‖(((Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u) t.1.lam) : ℝ) : ℂ) * Formalism.L2.SG.PairVal.cTerm vR t.1) •
      Formalism.L2.SG.PackageTie.hsEmb (Formalism.L2.SG.RealObj.unscaledOperatorAtPointRepresentative X u u' 1 i0 i0' νq (Formalism.L2.SG.PairVal.ptOf t.1))‖)
def AlTieC : Prop :=
  (bCF X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') sd C Th vR Q M δ i0 i0' νq).al =
    ∏' q, Formalism.L2.SG.DataInst.alpD u u' q
def ptVal (ρ : ℕ) (p : Formalism.FourierDecayAlt.TB.Pt D.host.E) : Formalism.L2.SG.PackageTie.HS (X.Vpi u') (X.Vpi u) :=
  match Formalism.L2.SG.DataInst.ptOfList (D := D) (D.R.rS + 1) p with
  | some w => (∑' t : {t : Term D u u' (X.Fu u) (Y.what₂ u) // Formalism.L2.SG.DataInst.Elig t ∧ κ t = ρ ∧ t.atPt w},
        ((Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u) t.1.lam) : ℝ) : ℂ) * Formalism.L2.SG.PairVal.cAt vR t.1 w) •
      Formalism.L2.SG.PackageTie.hsEmb (Formalism.L2.SG.RealObj.unscaledOperatorAtPointRepresentative X u u' 1 i0 i0' νq w)
  | none => 0
def WeightConstC (c : ℝ) : Prop :=
  0 < c → ∀ (p : Formalism.FourierDecayAlt.TB.Pt D.host.E) (w : Point D.host.E (D.R.rS + 1)),
    Formalism.L2.SG.DataInst.ptOfList (D := D) (D.R.rS + 1) p = some w →
    (∃ t : Term D u u' (X.Fu u) (Y.what₂ u), Formalism.L2.SG.DataInst.Elig t ∧ t.atPt w) →
    0 < Formalism.L2.SG.DataInst.phi (D := D) (D.R.rS + 1) p ∧
    0 < Formalism.MainNotions.S.LocalSplitGroups.n0 c (D.mem u).A.T (D.mem u').A.T w ∧
    Formalism.L2.SG.RealObj.nW X u u' w = ngFac D / (Formalism.L2.SG.MassDataConc.kapN D * c) *
      (Formalism.MainNotions.S.LocalSplitGroups.n0 c (D.mem u).A.T (D.mem u').A.T w * Formalism.L2.SG.DataInst.phi (D := D) (D.R.rS + 1) p ^ 2)
def PointRegroupC : Prop :=
  ∀ ρ, ∑' p : Formalism.FourierDecayAlt.TB.Pt D.host.E, ptVal X Y u u' vR i0 i0' νq κ ρ p = clsVec X Y u u' vR i0 i0' νq κ ρ
end Formalism.L2.SG.Pf.RowForm
namespace Formalism.L2.SG.Pf
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
  Formalism.L2.SG.MassDataConc Formalism.L2.SG.MassDataForm Formalism.L2.SG.Pf.RowForm MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.SG.Pf


