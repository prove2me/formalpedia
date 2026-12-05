-- Prove2me | Definitions.hex_8a.hex_0b.Def_WeilConjectures_P1Proper_TorsorClassHeavy1
-- name    : WeilConjectures_P1Proper_TorsorClassHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:42:22.804077+00:00
-- url     : https://prove2.me/theorems/8a0beb70-b136-5734-8262-43b7098b8587
-- title:
--   Every class is the class of a finite étale torsor
-- statement:
--   For a scheme $X$ and an abelian group $M$, $H^1(X,M)$ (Lean `H1 X M`) is $\operatorname{Ext}^1(\mathbb Z[X],M_X)$ on $X_{\text{ét}}$; a finite étale $M$-torsor over $X$ (Lean `FEtTorsor X M`) is a finite étale surjective $p:E\to X$ with an action of $M$ by $X$-automorphisms which is free and transitive on connected points. For $M$ finite, every $\xi\in H^1(X,M)$ is the class of a finite étale $M$-torsor.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 85.1 (tag 0A5G), p. 160. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101. Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 4.3 (tag 03AJ) and its proof, p. 4. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_49.hex_ae.Def_WeilConjectures_P1Proper_TorsorClassGlueHeavy2
import Definitions.hex_1d.hex_42.Def_WeilConjectures_P1Proper_TorsorClass

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Every class is the class of a finite étale torsor -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale

namespace WeilConjectures.P1Proper.TorsorClass

open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU WeilConjectures.P1Proper.FFaith

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {M : Ab.{u + 1}} [Finite M]

theorem ClassOf.exists_torsor (ξ : H1 X M) : ∃ P : FEtTorsor X M, ClassOf X M P ξ := by
  let J := smallEtaleSiteTopology X
  let I := torsorSeq J (LCM X M)
  have hI : I.ShortExact := torsorSeq_shortExact J _
  obtain ⟨s, hs⟩ := exists_section_extClass J hI
    (ξ.comp (Ext.mk₀ (constIsoLC (X := X) M).hom) (add_zero 1))
  obtain ⟨P, ⟨R⟩⟩ := exists_real_global hI (Iso.refl _) s
  refine ⟨P, I, hI, Iso.refl _, s, ⟨R⟩, ?_⟩
  rw [toH1, cls, hs]
  simp only [Iso.refl_hom, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Iso.hom_inv_id, Ext.comp_mk₀_id]

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [HenselianLocalRing A]
  {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of A)) [IsProper f] (N : Ab.{u + 1}) [Finite N]

end WeilConjectures.P1Proper.TorsorClass


