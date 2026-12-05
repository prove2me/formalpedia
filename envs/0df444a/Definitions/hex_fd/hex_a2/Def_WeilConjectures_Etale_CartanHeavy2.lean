-- Prove2me | Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
-- name    : WeilConjectures_Etale_CartanHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:34:17.4796+00:00
-- url     : https://prove2.me/theorems/fda21939-6128-59ab-b5dc-3be5474af2b9
-- title:
--   Cartan's lemma: Čech acyclicity passes to cokernels
-- statement:
--   Given Cartan data (a class of objects with covering families refining every covering and stable under fibre products), if $\iota:F\to G$ is a monomorphism of abelian sheaves and $F$ is Čech acyclic for these families, then $G(N)\to(G/F)(N)$ is surjective on decomposable objects (`surjective_of_decomp`), and if $G$ is also Čech acyclic so is $G/F$ (`cechAcyclicFor_cokernel`).
--
--   **Formalization Note.** Companion file of `WeilConjectures_Etale_Cartan`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   H. Cartan's lemma (e.g. Stacks Project, Čech cohomology chapter); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_76.hex_97.Def_WeilConjectures_Etale_Cech
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Theorems.hex_bd.hex_d7.Thm_WeilConjectures_Etale_Cech_surjective_of_cechAcyclic
import Definitions.hex_88.hex_4e.Def_WeilConjectures_Etale_Cartan

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cartan's lemma: Čech acyclicity passes to cokernels -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian

namespace WeilConjectures.Etale.Cech

universe u

variable {C : Type (u + 1)} [Category.{u} C] [HasFiniteWidePullbacks C]

variable (J : GrothendieckTopology C)

variable {J}

section Cartan

variable [HasSheafify J AddCommGrpCat.{u + 1}] [HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1})]

variable (D : CartanData J)

variable {D}

theorem surjective_of_decomp {F G : Sheaf J AddCommGrpCat.{u + 1}} (ι : F ⟶ G) [Mono ι]
    (hF : CechAcyclicFor D F) {N : C} (hN : Decomp J D.𝔅 N) :
    Function.Surjective ((cokernel.π ι).hom.app (op N)) := by
  obtain ⟨ι', W, f, hW, hbij⟩ := hN
  intro q
  have hloc : ∀ j, ∃ g, (cokernel.π ι).hom.app (op (W j)) g =
      (cokernel ι).obj.map (f j).op q := fun j ↦ surjective_of_cechAcyclic ι hF (hW j) _
  choose g hg using hloc
  obtain ⟨g', hg'⟩ := (hbij G).2 g
  refine ⟨g', (hbij (cokernel ι)).1 (funext fun j ↦ ?_)⟩
  change (cokernel ι).obj.map (f j).op ((cokernel.π ι).hom.app (op N) g') =
    (cokernel ι).obj.map (f j).op q
  rw [← ConcreteCategory.comp_apply, ← (cokernel.π ι).hom.naturality, ConcreteCategory.comp_apply,
    ← hg j]
  exact congr_arg _ (congr_fun hg' j)

theorem cechAcyclicFor_cokernel {F G : Sheaf J AddCommGrpCat.{u + 1}} (ι : F ⟶ G) [Mono ι]
    (hF : CechAcyclicFor D F) (hG : CechAcyclicFor D G) : CechAcyclicFor D (cokernel ι) := by
  intro U hU 𝒰 h𝒰 n c hc
  set π := cokernel.π ι
  have hS := embSeq_shortExact ι
  have hlift : ∀ σ, ∃ b, π.hom.app _ b = c σ := fun σ ↦
    surjective_of_decomp ι hF (D.nerve_decomp U hU 𝒰 h𝒰 _ σ) (c σ)
  choose b hb using hlift
  have hπb : mapCochain 𝒰 π.hom (n + 1) b = c := funext hb
  have ha : ∀ σ, ∃ a, ι.hom.app _ a = dC 𝒰 G.obj (n + 1) b σ := fun σ ↦ by
    refine sections_exact hS _ ?_
    have := congr_fun (dC_mapCochain 𝒰 π.hom (n + 1) b) σ
    rw [hπb, hc] at this
    exact this.symm
  choose a ha using ha
  have hinj : Function.Injective (mapCochain 𝒰 ι.hom (n + 2 + 1)) := fun a b hab ↦
    funext fun σ ↦ sections_injective ι _ (congr_fun hab σ)
  have hιa : mapCochain 𝒰 ι.hom (n + 2) a = dC 𝒰 G.obj (n + 1) b := funext ha
  have hda : dC 𝒰 F.obj (n + 2) a = 0 := by
    apply hinj
    rw [← dC_mapCochain, map_zero, hιa, dC_dC]
  obtain ⟨e, he⟩ := hF U hU 𝒰 h𝒰 (n + 1) a hda
  have hcyc : dC 𝒰 G.obj (n + 1) (b - mapCochain 𝒰 ι.hom (n + 1) e) = 0 := by
    rw [map_sub, dC_mapCochain, he, hιa, sub_self]
  obtain ⟨f, hf⟩ := hG U hU 𝒰 h𝒰 n _ hcyc
  refine ⟨mapCochain 𝒰 π.hom n f, ?_⟩
  rw [dC_mapCochain, hf, map_sub, hπb, mapCochain_π_ι, sub_zero]

end Cartan

end WeilConjectures.Etale.Cech


