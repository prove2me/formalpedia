-- Prove2me | Definitions.hex_55.hex_f3.Def_WeilConjectures_Etale_FiniteApproximationEmbeddingHeavy3
-- name    : WeilConjectures_Etale_FiniteApproximationEmbeddingHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:19:54.769842+00:00
-- url     : https://prove2.me/theorems/55f36e2a-c575-5474-9987-6c2303e620a3
-- title:
--   Morphisms into $g_*\mathcal{LC}_E$ factor through a finite approximation
-- statement:
--   Let $g:X'\to X$ be as in the light bundle, $G$ an abelian sheaf with finitely many small generating sections $S$ whose induced map onto $G$ is an epimorphism, and $\psi:G\to g_*\mathcal{LC}_E$. There is a finite set $T$ of global functions on $X'$ and $\chi:G\to\pi_{T*}\mathcal{LC}_E$ with $\chi$ followed by `iotaT` equal to $\psi$ (`exists_factor_iotaT`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b5.hex_66.Def_WeilConjectures_Etale_FiniteApproximationEmbeddingHeavy1
import Definitions.hex_c3.hex_fb.Def_WeilConjectures_Etale_FiniteApproximationEmbeddingHeavy2

attribute [local instance] WeilConjectures.Etale.EmbedGlobal.hasFiniteBiproducts_sheafG

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Morphisms into $g_*\mathcal{LC}_E$ factor through a finite approximation -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.Etale.EmbedGlobal




universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Iota

variable {X X' : Scheme.{u}} (g : X' ⟶ X) [QuasiCompact g] [QuasiSeparated g] (T : Set Γ(X', ⊤))
  (E : Ab.{u + 1})

variable (hAff : ∀ W : X.Opens, IsAffineOpen W → IsAffineOpen (g ⁻¹ᵁ W))

variable (hsurj : ∀ W : X.Opens, Function.Surjective (resTop g W).hom)

include hAff hsurj in

theorem exists_factor_iotaT {G : SmallEtaleAbelianSheaf X} (S : Finset (Gen G))
    (hS : ∀ a ∈ S, IsSmallEt a.V) [Epi (genTot S)]
    (ψ : G ⟶ (smallEtalePushforward g).obj (LocConstU.LC (X := X') E)) :
    ∃ (T : Finset Γ(X', ⊤))
      (χ : G ⟶ (smallEtalePushforward (fromFin g ↑T)).obj
        (LocConstU.LC (X := finScheme g ↑T) E)), χ ≫ iotaT g ↑T E = ψ := by
  classical
  have hT : ∀ a : Gen G, ∃ T₀ : Finset Γ(X', ⊤), a ∈ S → ∀ T : Set Γ(X', ⊤),
      (↑T₀ : Set Γ(X', ⊤)) ⊆ T → ∃ u, (iotaT g T E).hom.app (op a.V) u = ψ.hom.app (op a.V) a.s := by
    intro a
    by_cases ha : a ∈ S
    · obtain ⟨T₀, h⟩ := exists_finset_mem_range_iotaT g E hAff hsurj a.V (hS a ha)
        (ψ.hom.app (op a.V) a.s)
      exact ⟨T₀, fun _ ↦ h⟩
    · exact ⟨∅, fun h ↦ absurd h ha⟩
  choose T₀ hT₀ using hT
  let T : Finset Γ(X', ⊤) := S.biUnion T₀
  have hrange : ∀ a ∈ S, ∃ u, (iotaT g ↑T E).hom.app (op a.V) u = ψ.hom.app (op a.V) a.s :=
    fun a ha ↦ hT₀ a ha _ fun t ht ↦ Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨a, ha, ht⟩)
  have := mono_iotaT g (↑T) E hAff
  have hfac : genTot S ≫ ψ ≫ cokernel.π (iotaT g ↑T E) = 0 := by
    refine biproduct.hom_ext' _ _ fun a ↦ ?_
    rw [comp_zero, ι_genTot_assoc, ← Category.assoc, gen_comp]
    obtain ⟨u, hu⟩ := hrange a.1 a.2
    have hNu : a.1.N • u = 0 := by
      apply iotaT_injective g (↑T) E hAff a.1.V (hS a.1 a.2)
      rw [map_nsmul, hu, ← map_nsmul, a.1.hs, map_zero, map_zero]
    rw [Embed.gen_congr hu.symm _ (by rw [← map_nsmul, hNu, map_zero]), ← gen_comp _ u hNu,
      Category.assoc, cokernel.condition, comp_zero]
  have hψc : ψ ≫ cokernel.π (iotaT g ↑T E) = 0 :=
    (cancel_epi (genTot S)).1 (by rw [hfac, comp_zero])
  exact ⟨T, Abelian.monoLift _ ψ hψc, Abelian.monoLift_comp _ ψ hψc⟩

end Iota

attribute [instance] GDatum.isFinite

end WeilConjectures.Etale.EmbedGlobal


