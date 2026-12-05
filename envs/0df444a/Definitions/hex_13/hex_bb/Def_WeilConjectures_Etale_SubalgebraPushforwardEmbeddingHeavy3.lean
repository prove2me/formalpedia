-- Prove2me | Definitions.hex_13.hex_bb.Def_WeilConjectures_Etale_SubalgebraPushforwardEmbeddingHeavy3
-- name    : WeilConjectures_Etale_SubalgebraPushforwardEmbeddingHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:12:35.856456+00:00
-- url     : https://prove2.me/theorems/13bb1265-066a-56c4-b910-40290d7b7822
-- title:
--   Morphisms into the pushforward from a field factor through a finite subalgebra
-- statement:
--   Let $G$ be an abelian sheaf on $(\operatorname{Spec}A)_{ét}$ with finitely many generating sections whose induced map onto $G$ is an epimorphism, and $\psi:G\to(\operatorname{Spec}K\to\operatorname{Spec}A)_*\mathcal{LC}_E$. There are a subalgebra $B\subseteq K$ finite over $A$ and $\chi:G\to(\operatorname{Spec}B\to\operatorname{Spec}A)_*\mathcal{LC}_E$ with $\chi$ followed by `iotaB` equal to $\psi$ (`exists_factor_iotaB`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_37.hex_c1.Def_WeilConjectures_Etale_SubalgebraPushforwardEmbeddingHeavy1
import Definitions.hex_88.hex_62.Def_WeilConjectures_Etale_SubalgebraPushforwardEmbeddingHeavy2

attribute [local instance] WeilConjectures.Etale.Embed.hasFiniteBiproducts_sheaf'''

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Morphisms into the pushforward from a field factor through a finite subalgebra -/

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

local notation "𝕏" => Spec (CommRingCat.of A)

attribute [instance] SpecPres.ring SpecPres.alg SpecPres.etale

section Factor

variable {K : Type u} [Field K] [Algebra A K] (E : Ab.{u + 1})

theorem exists_factor_iotaB {G : SmallEtaleAbelianSheaf 𝕏} (S : Finset (Gen G))
    [Epi (genTot S)]
    (ψ : G ⟶ (smallEtalePushforward (specAlg A K)).obj (LocConstU.LC (X := Spec (.of K)) E)) :
    ∃ (B : Subalgebra A K) (_ : Module.Finite A B)
      (χ : G ⟶ (smallEtalePushforward (specAlg A B)).obj (LocConstU.LC (X := Spec (.of B)) E)),
      χ ≫ iotaB E B = ψ := by
  classical
  have hT : ∀ a : Gen G, ∃ T : Finset K, (∀ t ∈ T, IsIntegral A t) ∧
      ∀ B : Subalgebra A K, (↑T : Set K) ⊆ B →
        ∃ u, (iotaB E B).hom.app (op a.V) u = ψ.hom.app (op a.V) a.s := fun a ↦ by
    have := a.affine
    exact exists_finset_mem_range_iotaB E a.V _
  choose T hTi hTB using hT
  let B : Subalgebra A K := Algebra.adjoin A (↑(S.biUnion T) : Set K)
  have hBfin : Module.Finite A B := by
    have hfg := fg_adjoin_of_finite (R := A) (Finset.finite_toSet (S.biUnion T)) (fun t ht ↦ by
      obtain ⟨a, -, hta⟩ := Finset.mem_biUnion.1 ht
      exact hTi a t hta)
    exact Module.Finite.iff_fg.2 hfg
  have hrange : ∀ a ∈ S, ∃ u, (iotaB E B).hom.app (op a.V) u = ψ.hom.app (op a.V) a.s :=
    fun a ha ↦ hTB a B (fun t ht ↦ Algebra.subset_adjoin (Finset.mem_biUnion.2 ⟨a, ha, ht⟩))
  have := mono_iotaB E B
  have hfac : genTot S ≫ ψ ≫ cokernel.π (iotaB E B) = 0 := by
    refine biproduct.hom_ext' _ _ fun a ↦ ?_
    rw [comp_zero, ι_genTot_assoc, ← Category.assoc, gen_comp]
    obtain ⟨u, hu⟩ := hrange a.1 a.2
    have hNu : a.1.N • u = 0 := by
      have := a.1.affine
      apply iotaB_injective E B a.1.V
      rw [map_nsmul, hu, ← map_nsmul, a.1.hs, map_zero, map_zero]
    rw [gen_congr hu.symm _ (by rw [← map_nsmul, hNu, map_zero]), ← gen_comp _ u hNu,
      Category.assoc, cokernel.condition, comp_zero]
  have hψc : ψ ≫ cokernel.π (iotaB E B) = 0 :=
    (cancel_epi (genTot S)).1 (by rw [hfac, comp_zero])
  exact ⟨B, hBfin, Abelian.monoLift _ ψ hψc, Abelian.monoLift_comp _ ψ hψc⟩

end Factor

end WeilConjectures.Etale.Embed


