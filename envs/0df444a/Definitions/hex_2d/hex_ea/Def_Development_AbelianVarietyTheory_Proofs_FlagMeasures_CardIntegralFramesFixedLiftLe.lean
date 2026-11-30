-- Prove2me | Definitions.hex_2d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardIntegralFramesFixedLiftLe
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardIntegralFramesFixedLiftLe
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T21:59:58.15172+00:00
-- url     : https://prove2.me/theorems/2dea876b-0c77-5dc7-a759-ead72c332f75
-- title:
--   Card Integral Frames Fixed Lift Le
-- statement:
--   Definitions and structural lemmas for Card Integral Frames Fixed Lift Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardIntegralFramesFixedLiftLe.lean

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_fa.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralOfUnimodular
import Definitions.hex_2d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CentralMapMemIntegralUnipotentFixingFrame
import Definitions.hex_c4.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PerpendicularRankIdealBoundStatement
import Definitions.hex_11.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFramesPerpendicularVectorsStatement
import Definitions.hex_07.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramesSameGramDifferBySkewSolutionStatement
import Definitions.hex_2d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MinorSmulEqRowSpaceOfCofVecOrth
import Definitions.hex_f2.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_XClassesDenom
import Definitions.hex_4b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeNormMulAbsNormSq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LoopC.FixedLift
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
  {Λ : Submodule (𝓞 E) S.V} {T : E} {F : LFlag S r T}
def move {T' : E} (n : S.V ≃ₗ[E] S.V) (hn : n ∈ Formalism.HermitianLatticesTheory.isom S.hT) (F' : LFlag S r T') :
    LFlag S r T' where
  fl :=
    { e := fun a => n (F'.fl.e a)
      z := n F'.fl.z
      e_indep := F'.fl.e_indep.map' (n : S.V →ₗ[E] S.V) n.ker
      e_iso := fun a b => (hn _ _).trans (F'.fl.e_iso a b)
      z_orth := fun a => (hn _ _).trans (F'.fl.z_orth a)
      z_norm := (hn _ _).trans F'.fl.z_norm }
  zt := n F'.fl.z
def cls {T' : E} (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (X : Set (LFlag S r T'))
    (f : Fin (r + 1) → S.V) : Set (LFlag S r T') :=
  {b | b ∈ X ∧ ∃ n ∈ NLam Λ F, ∃ ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E),
    (∀ a b, b < a → ξ a b = 0) ∧ (∀ a, ξ a a = 1) ∧ frame b = frameAct (fun a => n (f a)) ξ}
end Gen
section Rec
variable (D : D7)
def ddI : Ideal (𝓞 D.host.E) :=
  Ideal.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) (differentIdeal ℤ (𝓞 D.host.F))
end Rec
section Main
variable {D : D7}
def FixGr (Λ : LatV D) {T : D.host.E} (F : Fg D T) (P : LatW D) (φ : P →ₗ[𝓞 D.host.E] (hS D).V)
    (n : (hS D).V ≃ₗ[D.host.E] (hS D).V) : Prop :=
  n ∈ NLam Λ F ∧ (∀ b, n (frame F b) = frame F b) ∧
    ∀ p : P, n (D.sp.iXY 0 (p : (D.sp.X 0).V) + φ p) = D.sp.iXY 0 (p : (D.sp.X 0).V) + φ p
def Shifts {T : D.host.E} (F : Fg D T) (n : (hS D).V ≃ₗ[D.host.E] (hS D).V)
    (v : Fin D.R.rS → (D.sp.X 0).V) : Prop :=
  ∀ x σ, (hS D).hT (D.sp.iXY 0 σ) (n x) =
    (hS D).hT (D.sp.iXY 0 σ) x + ∑ a, (hS D).hT (F.fl.e a) x * (D.sp.X 0).hT σ (v a)
end Main
end GlobalTheory.LoopC.FixedLift
end


