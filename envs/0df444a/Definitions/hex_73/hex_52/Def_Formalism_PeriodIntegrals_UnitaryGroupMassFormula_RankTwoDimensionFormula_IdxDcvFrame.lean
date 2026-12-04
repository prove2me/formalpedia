-- Prove2me | Definitions.hex_73.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrame
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrame
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T13:46:27.976493+00:00
-- url     : https://prove2.me/theorems/73521404-a215-54f2-8f8b-40400892e274
-- title:
--   Idx Dcv Frame
-- statement:
--   Definitions and structural lemmas for Idx Dcv Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxDcvFrame.lean

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_86.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvAlg
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Definitions.hex_5e.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_Transp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
  PI.UnitaryDimensionFormula.unitaryCongruence PI.UnitaryDimensionFormula.NormCutK
namespace PI.UnitaryDimensionFormula.FrameX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
def E1 (e : Af X.B.I.F) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F := (1 : X.B.I.E) ⊗ₜ[X.B.I.F] e
variable {X}
variable (X)
def zv (u : D.what₂.Word) : VA X.B.I := X.B.I.fmat (X.xu u)⁻¹ *ᵥ incl X.B.I (X.zR u)
end PI.UnitaryDimensionFormula.FrameX
namespace PI.UnitaryDimensionFormula.FrameX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
def eh (e : Af X.B.I.F) (a : Fin D.R.rS) : VA X.B.I := E1 X e • incl X.B.I (X.eR a)
def fh (e : Af X.B.I.F) (a : Fin D.R.rS) : VA X.B.I := E1 X e • incl X.B.I (X.fR a)
def zh (e : Af X.B.I.F) (u : D.what₂.Word) : VA X.B.I := E1 X e • zv X u
def Qv (e : Af X.B.I.F) (u : D.what₂.Word) (y : VA X.B.I) : VA X.B.I :=
  FrameAlg.Q (sigA X.B.I) (JA X.B.I) (eh X e) (fh X e) (zh X e u) y
variable {X}
variable (hJ : IdxDJacE) {e : Af X.B.I.F} (hE : EgProp X.B.I.F X.B.g e) (u : D.what₂.Word)
include hJ hE
end PI.UnitaryDimensionFormula.FrameX
namespace PI.UnitaryDimensionFormula.FrameX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PI.UnitaryDimensionFormula
def FrGramS : Prop := ∀ (D : D7) (X : HidaSetting D) (e : Af X.B.I.F), EgProp X.B.I.F X.B.g e →
  ∀ G : Matrix (Fin D.R.k) (Fin D.R.k) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F), (∀ l j, G l j ∈ IntAf X.B.I.F X.B.I.E) →
  (∀ l j, ZMod' X.B.I X.B.g (G l j - if l = j then epsX X e else 0)) →
  ∃ y ∈ IntAf X.B.I.F X.B.I.E, epsX X e * G.det * y = epsX X e
variable {D : D7} {X : HidaSetting D}
variable {e : Af X.B.I.F}
def bv (e : Af X.B.I.F) (u : D.what₂.Word) (j : Fin D.R.k) : VA X.B.I := epsX X e • Qv X e u (X.bw j)
def cv (e : Af X.B.I.F) (u : D.what₂.Word) (l : Fin D.R.k) : VA X.B.I :=
  sigA X.B.I (epsX X e) • Qv X e u (X.bwd l)
end PI.UnitaryDimensionFormula.FrameX


