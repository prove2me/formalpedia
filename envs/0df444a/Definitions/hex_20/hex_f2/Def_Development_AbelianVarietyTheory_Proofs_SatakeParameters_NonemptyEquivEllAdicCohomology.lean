-- Prove2me | Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivEllAdicCohomology
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivEllAdicCohomology
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:46:55.354842+00:00
-- url     : https://prove2.me/theorems/20f22a3e-1810-5f31-809c-3a464ff6a60f
-- title:
--   Nonempty Equiv Ell Adic Cohomology
-- statement:
--   Definitions and structural lemmas for Nonempty Equiv Ell Adic Cohomology, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivEllAdicCohomology.lean

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
namespace GlobalTheory.Et.Small
universe w w' v₁ v₂ v₃ u₁ u₂ u₃
structure Good {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] (Φ : A ⥤ B) : Prop where
  lim : PreservesFiniteLimits Φ
  colim : PreservesFiniteColimits Φ
  inj : Φ.PreservesInjectiveObjects
theorem Good.comp {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {C : Type u₃} [Category.{v₃} C]
    {Φ : A ⥤ B} {Ψ : B ⥤ C} (h : Good Φ) (h' : Good Ψ) : Good (Φ ⋙ Ψ) := by
  obtain ⟨_, _, _⟩ := h
  obtain ⟨_, _, _⟩ := h'
  exact ⟨comp_preservesFiniteLimits _ _, comp_preservesFiniteColimits _ _, inferInstance⟩
def sliceDiscrete {C : Type u₁} [Category.{v₁} C] (X : C) (U : Cᵒᵖ) :
    Discrete (U.unop ⟶ X) ⥤ CostructuredArrow (Over.forget X).op U :=
  Discrete.functor fun f => CostructuredArrow.mk (Y := op (Over.mk f)) (𝟙 U)
variable (R : Type) [CommRing R]
def restrict (X : Scheme.{0}) : Shv R ⥤ Sheaf (Scheme.ProEt.topology X) Ab.{1} :=
  sheafCompose _ (forget₂ (ModuleCat.{1} (ULift.{1} R)) Ab.{1}) ⋙
    (Over.forget X).sheafPushforwardContinuous Ab.{1} (Scheme.proetaleTopology.over X) Scheme.proetaleTopology ⋙
    (Scheme.ProEt.forget X).sheafPushforwardContinuous Ab.{1} (Scheme.ProEt.topology X) (Scheme.proetaleTopology.over X)
def freeOnEquiv (X : Scheme.{0}) (F : Shv R) : ((freeOn R).obj X ⟶ F) ≃ F.obj.obj (op X) :=
  ((sheafificationAdjunction _ _).homEquiv _ F).trans
    (((((ModuleCat.adj (ULift.{1} R)).whiskerRight Scheme.{0}ᵒᵖ)).homEquiv (uliftYoneda.{1}.obj X) F.obj).trans
      uliftYonedaEquiv)
set_option backward.isDefEq.respectTransparency.types false in

def isTerminalId (X : Scheme.{0}) : IsTerminal (Scheme.ProEt.mk (𝟙 X)) :=
  MorphismProperty.Over.mkIdTerminal @WeaklyEtale X
variable [TopologicalSpace R] [IsTopologicalRing R]
end GlobalTheory.Et.Small
end


