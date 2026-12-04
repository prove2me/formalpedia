-- Prove2me | Definitions.hex_76.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_OrthogonalComplementRational
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_OrthogonalComplementRational
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T16:35:35.79708+00:00
-- url     : https://prove2.me/theorems/76713adf-4a81-5a64-9d37-5570957c898d
-- title:
--   Orthogonal Complement Rational
-- statement:
--   Definitions and structural lemmas for Orthogonal Complement Rational, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean

import Mathlib
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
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
namespace Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
open Module
open scoped Matrix
section Coord
variable {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
def famE (w : D.what₂.Word) : Fin (D.R.rS + 1) → Fin X.B.I.n → X.B.I.E :=
  Fin.snoc (α := fun _ => Fin X.B.I.n → X.B.I.E) X.eR (X.zR w)
def WperpE (w : D.what₂.Word) : Submodule X.B.I.E (Fin X.B.I.n → X.B.I.E) :=
  Submodule.span X.B.I.E (Set.range X.eR ∪ Set.range X.fR ∪ {X.zR w})
end Coord
section Real
variable {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
def ZE (u u' : D.what₂.Word) (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) :
    Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) X.B.I.E :=
  fun a b => Formalism.L2.SG.Pf.Level.hE X (famE X u a) (M *ᵥ famE X u' b)
def xPrE (u u' : D.what₂.Word) (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) : Fin X.B.I.n → X.B.I.E :=
  ∑ b, (ZE X u u' M).adjugate b (Fin.last _) • (M *ᵥ famE X u' b)
def xUnE (u u' : D.what₂.Word) (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) : Fin X.B.I.n → X.B.I.E :=
  ∑ a, star ((ZE X u u' M).adjugate (Fin.last _) a) • famE X u a
def nu1E (u u' : D.what₂.Word) (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) : Fin X.B.I.n → X.B.I.E :=
  ((ZE X u u' M).det)⁻¹ • xPrE X u u' M
def nu2E (u u' : D.what₂.Word) (M Mi : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) : Fin X.B.I.n → X.B.I.E :=
  (star (ZE X u u' M).det)⁻¹ • (Mi *ᵥ xUnE X u u' M)
def orthogonalComplementRational (u u' : D.what₂.Word) (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) (y : Fin X.B.I.n → X.B.I.E) : Prop :=
  (∀ a, Formalism.L2.SG.Pf.Level.hE X (famE X u a) y = 0) ∧ ∀ b, Formalism.L2.SG.Pf.Level.hE X (M *ᵥ famE X u' b) y = 0
variable (u u' : D.what₂.Word) (v : NumberField.InfinitePlace X.B.I.F)
abbrev rl (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) ℂ :=
  (X.B.I.P v)⁻¹ * M.map (X.B.I.φ v) * X.B.I.P v
end Real
end Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
namespace Formalism.L2.SG.Pf.RowForm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
  (κ : TermDef.Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
def ratM (s : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')) :
    GL (Fin X.B.I.n) X.B.I.E :=
  s.rep.2.1.choose
def ScalarAgreeRatC : Prop :=
  ∀ (R : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR) (ρ : ℕ) (s₁ s₂ : LiftT X Y u u' κ R ρ),
    s₁.1.relevant → s₂.1.relevant →
      nu1E X u u' (ratM X Y u u' s₁.1 : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) -
          nu1E X u u' (ratM X Y u u' s₂.1 : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) ∈ WperpE X u ∧
      nu2E X u u' (ratM X Y u u' s₁.1 : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E)
            (((ratM X Y u u' s₁.1)⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) -
          nu2E X u u' (ratM X Y u u' s₂.1 : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E)
            (((ratM X Y u u' s₂.1)⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) ∈ WperpE X u' ∧
      ∀ y₂, orthogonalComplementRational X u u' (ratM X Y u u' s₂.1 : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) y₂ →
        ∃ y₁, orthogonalComplementRational X u u' (ratM X Y u u' s₁.1 : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) y₁ ∧ y₁ - y₂ ∈ WperpE X u ∧
          (((ratM X Y u u' s₁.1)⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) *ᵥ y₁ -
            (((ratM X Y u u' s₂.1)⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) *ᵥ y₂ ∈
              WperpE X u'
end Formalism.L2.SG.Pf.RowForm
namespace Formalism.L2.SG.Pf.RowForm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
  (κ : TermDef.Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
end Formalism.L2.SG.Pf.RowForm


