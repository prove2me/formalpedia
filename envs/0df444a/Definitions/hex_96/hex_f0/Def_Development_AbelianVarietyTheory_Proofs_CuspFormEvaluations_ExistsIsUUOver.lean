-- Prove2me | Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:08:19.894956+00:00
-- url     : https://prove2.me/theorems/96f04b63-5ce3-4047-9c86-070491c3a619
-- title:
--   Exists Is UUOver
-- statement:
--   Definitions and structural lemmas for Exists Is UUOver, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsIsUUOver.lean

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_6c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGrpPullback
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TranslMove
section Values
variable {X X' Y Y' : Scheme.{0}} {L₀ : LB X} {L₁ : LB X'} {F : X' ⟶ X}
def wv (w : LB.Iso L₁ (L₀.pull F)) {Z : Scheme.{0}} (z : Z) (J₀ : (Z ⟶ X) → L₀.ι) (J : (Z ⟶ X') → L₁.ι)
    (ψ : Z ⟶ X') : (Z.presheaf.stalk z)ˣ := gw w ψ z (J₀ (ψ ≫ F)) (J ψ)
def GenRel (w : LB.Iso L₁ (L₀.pull F)) (h : Y' ⟶ Y) {a₀ b₀ : Y ⟶ X} {a b : Y' ⟶ X'} {m n : ℤ}
    (t : LB.Gen (LB.LinComb L₀ (K := Fin 2) ![a₀, b₀] ![m, n]))
    (u : LB.Gen (LB.LinComb L₁ (K := Fin 2) ![a, b] ![m, n])) : Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) J₀ J, Good L₀ z J₀ → Good L₁ z J →
    val t (r ≫ h) z J₀ = wv w z J₀ J (r ≫ a) ^ m * wv w z J₀ J (r ≫ b) ^ n * val u r z J
end Values
section Points
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A]
  {f : S' ⟶ S} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
  {T : Over S'} {T₀ : Over S} {τ : T.left ⟶ T₀.left}
include hp
variable {Ψ : (T ⊗ A).left ⟶ (T₀ ⊗ G).left} (h₁ : Ψ ≫ (fst T₀ G).left = (fst T A).left ≫ τ)
  (h₂ : Ψ ≫ (snd T₀ G).left = (snd T A).left ≫ φ)
include h₁ h₂
end Points
section Sections
open GlobalTheory.VVRank
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A] {φ : A.left ⟶ G.left}
  {T : Over S'} {T₀ : Over S} {L₀ : LB G.left} {L₁ : LB A.left}
def SecRel (w : LB.Iso L₁ (L₀.pull φ)) (Ψ : (T ⊗ A).left ⟶ (T₀ ⊗ G).left) {a : ℤ} (s₀ : LB.Sec (LPow G L₀ a T₀))
    (s : LB.Sec (LPow A L₁ a T)) : Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ (T ⊗ A).left) (z : Z) J₀ J, Good L₀ z J₀ → Good L₁ z J →
    sv G s₀ (r ≫ Ψ) z J₀ = (wv w z J₀ J (r ≫ (snd T A).left) ^ a).val * sv A s r z J
variable {w : LB.Iso L₁ (L₀.pull φ)} {Ψ : (T ⊗ A).left ⟶ (T₀ ⊗ G).left}
end Sections
section Theta
open GlobalTheory.VVRank
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A]
  {f : S' ⟶ S} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
  {T : Over S'} {T₀ : Over S} {τ : T.left ⟶ T₀.left} {L₀ : LB G.left} {L₁ : LB A.left}
  (hL₀ : L₀.IsLB) (hL₁ : L₁.IsLB) {w : LB.Iso L₁ (L₀.pull φ)} (hw : w.IsGen)
  {Ψ : (T ⊗ A).left ⟶ (T₀ ⊗ G).left} (h₁ : Ψ ≫ (fst T₀ G).left = (fst T A).left ≫ τ)
  (h₂ : Ψ ≫ (snd T₀ G).left = (snd T A).left ≫ φ)
include hp hL₀ hL₁ hw h₁ h₂
end Theta
end GlobalTheory.TranslMove


