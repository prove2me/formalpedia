-- Prove2me | Definitions.hex_45.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionMapWelldefinedAdditiveCharacters
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionMapWelldefinedAdditiveCharacters
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T19:09:42.764644+00:00
-- url     : https://prove2.me/theorems/458452ca-58a2-56f8-9ce0-3f9f75431b79
-- title:
--   Torus Extension Map Welldefined Additive Characters
-- statement:
--   Definitions and structural lemmas for Torus Extension Map Welldefined Additive Characters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionMapWelldefinedAdditiveCharacters.lean

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_d8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformizationEndomorphismCalculus
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
noncomputable section
namespace GlobalTheory.Mum.Two
variable {R : Type} [CommRing R] [IsDomain R] {D₁ D₂ : DegPre R}
section Rep
open FreeAbelianGroup
variable {T₀ : Over (Sp R)}
abbrev JVals (D₁ D₂ : DegPre R) (T₀ : Over (Sp R)) :=
  ∀ (T : Over (Sp R)) (_ : T ⟶ T₀) (z : T.left) (_ : (T.left ⟶ D₁.P.A.left ⨿ D₂.P.A.left) → (JN D₁ D₂).ι),
    (T.left.presheaf.stalk z)ˣ
def fsEval {U : Type} [CommGroup U] (h : (T₀.left ⟶ D₁.P.A.left ⨿ D₂.P.A.left) → U)
    (s : FreeAbelianGroup (T₀ ⟶ D₁.P.A) × FreeAbelianGroup (T₀ ⟶ D₂.P.A)) : U :=
  (FreeAbelianGroup.lift (fun q : T₀ ⟶ D₁.P.A => Additive.ofMul (h (q.left ≫ coprod.inl))) s.1 +
    FreeAbelianGroup.lift (fun q : T₀ ⟶ D₂.P.A => Additive.ofMul (h (q.left ≫ coprod.inr))) s.2).toMul
def JRep (s : FreeAbelianGroup (T₀ ⟶ D₁.P.A) × FreeAbelianGroup (T₀ ⟶ D₂.P.A)) (v : JVals D₁ D₂ T₀) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (φ : K → (T₀.left ⟶ D₁.P.A.left ⨿ D₂.P.A.left)) (ε : K → ℤ)
    (t : LB.Gen (LB.LinComb (JN D₁ D₂) φ ε)), t.IsGen ∧
    (∀ (U : Type) [CommGroup U] (h : (T₀.left ⟶ D₁.P.A.left ⨿ D₂.P.A.left) → U), ∏ k, h (φ k) ^ ε k = fsEval h s) ∧
    ∀ T (ρ : T ⟶ T₀) z J, Good (JN D₁ D₂) z J → val t ρ.left z J = v T ρ z J
end Rep
end GlobalTheory.Mum.Two
namespace GlobalTheory.Mum.Two
variable {R : Type} [CommRing R] [IsDomain R] {D₁ D₂ : DegPre R}
section Cmp
open FreeAbelianGroup
variable {b : D₁.P.A ⟶ D₂.P.A} {p p' p'' : D₁.X} {χ χ' χ'' : D₂.X} {T : Over (Sp R)} {z : T.left}
  {J : (T.left ⟶ D₁.P.A.left ⨿ D₂.P.A.left) → (JN D₁ D₂).ι}
end Cmp
end GlobalTheory.Mum.Two
namespace GlobalTheory.Mum.Two
variable {R : Type} [CommRing R] [IsDomain R] {D₁ D₂ : DegPre R}
section Act
open GlobalTheory.TorusExt
variable {b : D₁.P.A ⟶ D₂.P.A} {hh : D₂.X →+ D₁.X} {F : Type} [Field F] [Algebra (FractionRing R) F]
end Act
end GlobalTheory.Mum.Two
namespace GlobalTheory.Mum.Two
end GlobalTheory.Mum.Two


