-- Prove2me | Definitions.hex_a5.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO3FrameValTrans
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO3FrameValTrans
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:41:39.059321+00:00
-- url     : https://prove2.me/theorems/a553105a-2a4e-5cf5-b1fb-7d5e3d3a73da
-- title:
--   Class Frame OO3 Frame Val Trans
-- statement:
--   Definitions and structural lemmas for Class Frame OO3 Frame Val Trans, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrameOO3FrameValTrans.lean

import Mathlib
import Definitions.hex_11.hex_0b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DecompPhaseCOf
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
namespace Formalism.L2.SG.Pf.RowForm.ClassFrameLeviDecomposition
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
end Formalism.L2.SG.Pf.RowForm.ClassFrameLeviDecomposition
namespace Formalism.L2.SG.Pf.RowForm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
  Formalism.L2.SG.MassDataConc Formalism.L2.SG.MassDataForm MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
  (vR : Term D u u' (X.Fu u) (Y.what₂ u) → ℝ)
  (i0 i0' : ∀ _ : NumberField.InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
  (κ : Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
def decVal (g g' h h' : X.B.I.Ginf) (s : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')) :
    X.Vpi u' →L[ℂ] X.Vpi u :=
  Formalism.L2.SG.PairVal.cTerm vR s.toTerm •
    ((X.piU u g).comp ((X.piU u h).comp ((Formalism.L2.SG.RealObj.unscaledOperatorAtPointRepresentative X u u' 1 i0 i0' νq (Formalism.L2.SG.PairVal.ptOf s.toTerm)).comp
      ((X.piU u' h'⁻¹).comp (X.piU u' g'⁻¹)))))
def CommonDC : Prop :=
  ∀ (R : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR) (ρ : ℕ),
    ∃ (U : X.Vpi u ≃ₗᵢ[ℂ] X.Vpi u) (U' : X.Vpi u' ≃ₗᵢ[ℂ] X.Vpi u') (ζ : ℂ), ‖ζ‖ = 1 ∧
      ∀ s : LiftT X Y u u' κ R ρ, s.1.relevant →
        ∀ g ∈ X.SinfU u, ∀ g' ∈ X.SinfU u',
          s.1.pt.1 = g * Formalism.L2.SG.RealObj.gamW X u u' (Formalism.L2.SG.PairVal.ptOf s.1.toTerm) * g'⁻¹ →
          ∀ h h', Formalism.L2.SG.RealObj.IsDFrameX X u u' 1 i0 i0'
              (Formalism.L2.SG.RealObj.gamW X u u' (Formalism.L2.SG.PairVal.ptOf s.1.toTerm)) h h' →
            decVal X Y u u' vR i0 i0' νq g g' h h' s.1 = ζ • frameVal X Y u u' vR i0 i0' νq U U' s.1
def DFrameMoveC : Prop :=
  ∀ γ h h' g g' : X.B.I.Ginf, Formalism.L2.SG.RealObj.IsDFrameX X u u' 1 i0 i0' γ h h' → g ∈ X.SinfU u → g' ∈ X.SinfU u' →
    ∃ k k', Formalism.L2.SG.RealObj.IsDFrameX X u u' 1 i0 i0' (g * γ * g'⁻¹) k k' ∧
      X.piU u k = (X.piU u g).comp (X.piU u h) ∧ X.piU u' k' = (X.piU u' g').comp (X.piU u' h')
def SDecompC (w : D.what₂.Word) : Prop :=
  ∀ g ∈ X.SinfU w, ∃ n ∈ X.NinfU w, ∃ a ∈ Formalism.L2.SG.RealObj.HsetU X w, g = n * a
def DFrameMoveHC : Prop :=
  ∀ γ h h' n a n' a' : X.B.I.Ginf, Formalism.L2.SG.RealObj.IsDFrameX X u u' 1 i0 i0' γ h h' →
    n ∈ X.NinfU u → a ∈ Formalism.L2.SG.RealObj.HsetU X u → n' ∈ X.NinfU u' → a' ∈ Formalism.L2.SG.RealObj.HsetU X u' →
      Formalism.L2.SG.RealObj.IsDFrameX X u u' 1 i0 i0' (n * a * γ * a'⁻¹ * n'⁻¹) (a * h) (a' * h')
end Formalism.L2.SG.Pf.RowForm


