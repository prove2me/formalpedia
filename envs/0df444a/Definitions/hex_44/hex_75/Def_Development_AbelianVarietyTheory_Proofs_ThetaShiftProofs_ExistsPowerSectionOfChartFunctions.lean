-- Prove2me | Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T07:50:04.36584+00:00
-- url     : https://prove2.me/theorems/4475aea2-d0af-59e2-a861-c7bd07d2720b
-- title:
--   Exists Power Section Of Chart Functions
-- statement:
--   Definitions and structural lemmas for Exists Power Section Of Chart Functions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPowerSectionOfChartFunctions.lean

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
  NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaUnit
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection
def IsPullTerm {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) {B₀ : Scheme.{0}} {M₀ : LB B₀}
    (φ : D.P.A.left ⟶ B₀) (w : LB.Iso D.P.L (M₀.pull φ)) (th : M₀.Sec) (t : D.SecB 1 0) : Prop :=
  ∀ (j : Fin 4 → D.P.L.ι) (j₀ : M₀.ι) (V : D.P.A.left.Opens) (h₁ : V ≤ LB.wchart D.P.L (D.famφB 0) j)
    (h₂ : V ≤ (LB.div (M₀.pull φ) D.P.L).U (fun _ => j₀, j 1)) (h₃ : V ≤ φ ⁻¹ᵁ M₀.U j₀),
    LB.Coh D.P.L (D.famφB 0) j →
    (φ.appLE _ _ h₃).hom (th.f j₀) = resG _ h₂ (w.s (fun _ => j₀, j 1)).val * resG _ h₁ (t.f j)
def PullsToMul {R : Type} [CommRing R] {X X' : Scheme.{0}} (p : X' ⟶ Sp R) {L : LB X} {L' : LB X'} (F : X' ⟶ X)
    (w : LB.Iso L' (L.pull F)) (V : X.Opens) (s : ∀ j, Γ(X, V ⊓ L.U j)) (r : R) (σ : H0 L' 1) : Prop :=
  ∀ (j : L.ι) (k : L'.ι) (W : X'.Opens) (h₁ : W ≤ F ⁻¹ᵁ (V ⊓ L.U j))
    (h₂ : W ≤ (LB.div (L.pull F) L').U (fun _ => j, k))
    (h₃ : W ≤ LB.wchart L' (fun _ : Fin 1 => 𝟙 X') (fun _ => k)),
    (F.appLE _ _ h₁).hom (s j) = resG _ h₂ (w.s (fun _ => j, k)).val * constFn p W r * resG _ h₃ (σ.f (fun _ => k))
def IsPushGen {X : Scheme.{0}} (G : Over X) (L : LB G.left) (V : X.Opens)
    (θ : ∀ i, Γ(G.left, G.hom ⁻¹ᵁ V ⊓ L.U i)) : Prop :=
  θ ∈ secOn L (G.hom ⁻¹ᵁ V) ∧ ∀ (W : X.Opens) (hW : W ≤ V), ∀ s ∈ secOn L (G.hom ⁻¹ᵁ W), ∃! a : Γ(X, W), ∀ i,
    s i = (G.hom.appLE W (G.hom ⁻¹ᵁ W ⊓ L.U i) inf_le_left).hom a *
      resG G.left (inf_le_inf_right _ (G.hom.preimage_mono hW)) (θ i)
section General
variable {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
end General
section Term
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {B₀ : Scheme.{0}} {M₀ : LB B₀} {φ : D.P.A.left ⟶ B₀}
  {w : LB.Iso D.P.L (M₀.pull φ)} {th : M₀.Sec}
end Term
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
end GlobalTheory.ThetaUnit
namespace GlobalTheory
open GlobalTheory.ThetaUnit
end GlobalTheory


