-- Prove2me | Definitions.hex_34.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LeafOneHighPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafOneHighPf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:53:35.447961+00:00
-- url     : https://prove2.me/theorems/345f2902-06d5-5086-b5c0-f503a3cd3b03
-- title:
--   Leaf One High Pf
-- statement:
--   Definitions and structural lemmas for Leaf One High Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOneHighPf.lean

import Definitions.hex_08.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_PullInjOfIso
import Definitions.hex_59.hex_33.Def_Development_EtaleCohomology_EtaleSheaves_LeafKillCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.E.LeafOneHighPf
open LateralTheory.E.E4
instance disc_pres : PreservesLimitsOfShape WalkingCospan (disc : PSh ⥤ Spc) := by
  unfold disc SimplicialObject.const
  infer_instance
instance sch_pres : PreservesLimitsOfShape WalkingCospan sch := by
  show PreservesLimitsOfShape WalkingCospan (yoneda ⋙ disc)
  infer_instance
def DedAff (Ω : Type) [Field Ω] (Y : Scheme.{0}) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : IsDedekindDomain B) (_ : Algebra Ω B) (_ : Algebra.FiniteType Ω B), Nonempty (Y ≅ Sp B)
def LeafTwoAff : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] {C : Scheme.{0}} (c : C ⟶ Sp Ω), IsCurve c →
  ∃ (U V : Scheme.{0}) (u : U ⟶ C) (v : V ⟶ C), IsOpenImmersion u ∧ IsOpenImmersion v ∧
    Set.range u.base ∪ Set.range v.base = Set.univ ∧ DedAff Ω U ∧ DedAff Ω V ∧ DedAff Ω (pullback u v)
def LeafOpenCover : Prop := ∀ (R : Type) [CommRing R] {U V X : Scheme.{0}} (u : U ⟶ X) (v : V ⟶ X),
  IsOpenImmersion u → IsOpenImmersion v → Set.range u.base ∪ Set.range v.base = Set.univ →
  ∀ n, Epi (biprod.desc ((free R).map ((sch.map u).app n)) ((free R).map ((sch.map v).app n)))
def LeafMV : Prop := LateralTheory.E.MVPf.MVSpc
end LateralTheory.E.LeafOneHighPf


