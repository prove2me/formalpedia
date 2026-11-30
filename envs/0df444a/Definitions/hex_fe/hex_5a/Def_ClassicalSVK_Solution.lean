-- Prove2me | Definitions.hex_fe.hex_5a.Def_ClassicalSVK_Solution
-- name    : ClassicalSVK_Solution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T08:57:40.959067+00:00
-- url     : https://prove2.me/theorems/fe5a0852-b5cf-5386-a223-2f0a4392f1a0
-- title:
--   Solution
-- statement:
--   Definitions and structural lemmas for Solution, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Solution.lean

import Definitions.hex_03.hex_a7.Def_ClassicalSVK_Pushout
set_option autoImplicit true
universe u v
noncomputable section
open CategoryTheory
namespace ClassicalSVK
def completeStatement : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (U V : Set X),
    IsOpen U → IsOpen V → U ∪ V = Set.univ →
    let i₁ : TopCat.of (U ∩ V : Set X) ⟶ TopCat.of U :=
      TopCat.ofHom ⟨(fun x => (⟨x.1, x.2.1⟩ : U)),
        Continuous.subtype_mk continuous_subtype_val (fun x => x.2.1)⟩
    let i₂ : TopCat.of (U ∩ V : Set X) ⟶ TopCat.of V :=
      TopCat.ofHom ⟨(fun x => (⟨x.1, x.2.2⟩ : V)),
        Continuous.subtype_mk continuous_subtype_val (fun x => x.2.2)⟩
    let j₁ : TopCat.of U ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let j₂ : TopCat.of V ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    IsPushout
      (CategoryTheory.Grpd.forgetToCat.map (FundamentalGroupoid.fundamentalGroupoidFunctor.map i₁))
      (CategoryTheory.Grpd.forgetToCat.map (FundamentalGroupoid.fundamentalGroupoidFunctor.map i₂))
      (CategoryTheory.Grpd.forgetToCat.map (FundamentalGroupoid.fundamentalGroupoidFunctor.map j₁))
      (CategoryTheory.Grpd.forgetToCat.map (FundamentalGroupoid.fundamentalGroupoidFunctor.map j₂))
end ClassicalSVK


