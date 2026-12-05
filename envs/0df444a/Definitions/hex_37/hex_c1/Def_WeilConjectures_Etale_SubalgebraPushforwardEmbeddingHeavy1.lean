-- Prove2me | Definitions.hex_37.hex_c1.Def_WeilConjectures_Etale_SubalgebraPushforwardEmbeddingHeavy1
-- name    : WeilConjectures_Etale_SubalgebraPushforwardEmbeddingHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:04:21.510268+00:00
-- url     : https://prove2.me/theorems/37c18f1c-c2bd-5088-a1a6-0fb040070d00
-- title:
--   Sections over $\operatorname{Spec}K$ come from a finite subalgebra
-- statement:
--   For an $A$-algebra $K$ which is a field, an affine étale object $V$ over $\operatorname{Spec}A$ and a section $t$ of $(\operatorname{Spec}K\to\operatorname{Spec}A)_*\mathcal{LC}_E$ over $V$, there is a finite set $T\subseteq K$ of elements integral over $A$ such that $t$ comes via `iotaB` from every subalgebra $B\supseteq T$ (`exists_finset_mem_range_iotaB`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_23.hex_6b.Thm_WeilConjectures_Etale_Embed_nonempty_specPres
import Definitions.hex_c1.hex_b4.Def_WeilConjectures_Etale_SubalgebraFibreProductMapHeavy

attribute [local instance] WeilConjectures.Etale.Embed.hasFiniteBiproducts_sheaf'''

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sections over $\operatorname{Spec}K$ come from a finite subalgebra -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.Etale.Embed

open HenselPair (specAlg)

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Iota

variable {Z Y W : Scheme.{u}} (gK : Y ⟶ Z) (π : W ⟶ Z) (h : Y ⟶ W) (hh : h ≫ π = gK)
  (E : Ab.{u + 1})

end Iota

variable {A : Type u} [CommRing A]


attribute [instance] SpecPres.ring SpecPres.alg SpecPres.etale

section Factor

variable {K : Type u} [Field K] [Algebra A K] (E : Ab.{u + 1})

lemma exists_finset_mem_range_iotaB (V : (Spec (CommRingCat.of A)).Etale) [IsAffine V.left]
    (t : ToType (((smallEtalePushforward (specAlg A K)).obj
      (LocConstU.LC (X := Spec (.of K)) E)).obj.obj (op V))) :
    ∃ T : Finset K, (∀ a ∈ T, IsIntegral A a) ∧ ∀ B : Subalgebra A K, (↑T : Set K) ⊆ B →
      ∃ u, (iotaB E B).hom.app (op V) u = t := by
  obtain ⟨Pv⟩ := WeilConjectures.Etale.Embed.nonempty_specPres V
  obtain ⟨T, hT, H⟩ := exists_finset_lcComap (A := A) (C := Pv.C) (K := K)
    (((smallEtalePushforward (specAlg A K)).obj (LocConstU.LC (X := Spec (.of K)) E)).obj.map
      Pv.iso.inv.op t)
  refine ⟨T, hT, fun B hB ↦ ?_⟩
  apply mem_range_of_iso (iotaB E B).hom Pv.iso
  obtain ⟨F', hF'⟩ := H B hB
  exact ⟨F', hF'⟩

end Factor

end WeilConjectures.Etale.Embed


