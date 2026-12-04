-- Prove2me | Definitions.hex_c7.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsJoinPinned
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsJoinPinned
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T12:49:13.802941+00:00
-- url     : https://prove2.me/theorems/c7a8e5dd-cbd9-5234-b96a-e02193e6e7fd
-- title:
--   Rows Join Pinned
-- statement:
--   Definitions and structural lemmas for Rows Join Pinned, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RowsJoinPinned.lean

import Mathlib
import Definitions.hex_10.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsJoinS
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.dupNamespace false
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.IndefR.Links Formalism.L2.DIV
open Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace
namespace Formalism.L2.SG.RowsJoinPinned
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def castGA {I I' : Formalism.MainNotions.S.AutInst} (h : I = I') : I.GA ≃ₜ* I'.GA := h ▸ ContinuousMulEquiv.refl I.GA
variable {D : D7}
def iotaX (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D) :
    GA D (D.sp.Y 0) ≃ₜ* X.B.I.GA :=
  (Formalism.IndefR.RationalEmbedding.iota D).trans (castGA h.symm)
variable {G' : Type} [Group G'] [Fintype G'] {Pl0 T : Type} {A : FamIn D.what₂.LL G' Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
abbrev MP (R : RealDat D A Ks) : DSModel (D.sp.Y 0) (parB (tparRec D) 0) := R.MY 0
abbrev EP (R : RealDat D A Ks) (F : Face D A) : Submodule ℂ (MMap (MP R)) := R.EEat (R.levR F true)
def RowsJoinPinned (R : RealDat D A Ks) (F : Face D A) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (G : GoodOp X)
    (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D) (ιH : D.s.HH ≃ₗᵢ[ℂ] HHX X) : Prop :=
  ∃ c : ℝ, 0 < c ∧ (X.B.I.muA X.B.μf).map (iotaX X h).symm = ENNReal.ofReal c • R.ν0 ∧
    ∃ v₀ : (MP R).Vec, IsLowVec (MP R) v₀ ∧
      ∃ (j : EP R F ≃ₗ[ℂ] EEC X G) (k : D.what₂.EE ≃ₗ[ℂ] EP R F),
        (∀ T : EP R F, ((j T : EEC X G) : L2X X) =ᵐ[muX X]
            (fun x => ev (MP R) v₀ (T : MMap (MP R)) ((iotaX X h).symm x)) ∧
          ‖((j T : EEC X G) : L2X X)‖ ^ 2 = c * (ipM (MP R) R.ν0 R.fd0 (T : MMap (MP R)) (T : MMap (MP R))).re) ∧
        ∀ F' : D.what₂.EE, ιH (D.sEE F') = conjHH X G (j (k F'))
variable {R : RealDat D A Ks} {F : Face D A} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {G : GoodOp X}
  {h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D} {ιH : D.s.HH ≃ₗᵢ[ℂ] HHX X}
end Formalism.L2.SG.RowsJoinPinned
end


