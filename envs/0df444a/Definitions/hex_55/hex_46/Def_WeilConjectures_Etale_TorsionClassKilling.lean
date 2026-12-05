-- Prove2me | Definitions.hex_55.hex_46.Def_WeilConjectures_Etale_TorsionClassKilling
-- name    : WeilConjectures_Etale_TorsionClassKilling
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:50:16.762238+00:00
-- url     : https://prove2.me/theorems/554620f1-6dd9-5884-9aeb-9a6497abcdef
-- title:
--   Killing properties for Gabber's affine theorem: definitions
-- statement:
--   Let $A$ be a ring and $I$ an ideal, $Z=\operatorname{Spec}A/I\to\operatorname{Spec}A$.
--   - `KillsH I n G`: every class $\xi\in H^n(Z_{ét},G|_Z)$ is killed by $i^{*}$ of some monomorphism $G\to G'$ into a torsion sheaf on $\operatorname{Spec}A$ (hypothesis-type predicate).
--   - `LiftsPoints B C`: every ring map $B\to\Omega$ to an algebraically closed field (universe $u$) extends to $C$; equivalently geometric points of $\operatorname{Spec}B$ lift to $\operatorname{Spec}C$ (`LiftsPoints.exists_lift`).
--   - `CoverKills B J n M`: every class in $H^n((\operatorname{Spec}B/J)_{ét},M)$ with $M$ a constant abelian group becomes zero on $\operatorname{Spec}(B/J\otimes_BC)$ for some finite $B$-algebra $C$ with `LiftsPoints B C`.
--   - `KillsH` passes to subsheaves (`killsH_of_mono`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.1 (tag 09ZE): on an affine scheme, a class of positive degree on a closed subscheme is killed by an injection of torsion sheaves, p. 148. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ff.hex_2c.Def_WeilConjectures_Etale_FinitePushforwardEmbedding
import Definitions.hex_e8.hex_55.Def_WeilConjectures_Etale_TorsionKillingFinitePushforward

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Killing properties for Gabber's affine theorem: definitions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale TensorProduct

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

open TorsionKilling

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- Every degree-`n` class of `G|_Z` is killed by an injection of `G` into a torsion sheaf. -/
def KillsH (n : ℕ) (G : SmallEtaleAbelianSheaf (Spec (CommRingCat.of A))) : Prop :=
  ∀ ξ : Ext (freeSheaf (smallEtaleSiteTopology (Spec (CommRingCat.of (A ⧸ I))))
      (topEtale (Spec (CommRingCat.of (A ⧸ I)))))
      ((smallEtalePullback (HenselPair.specMk I)).obj G) n,
    ∃ (G' : SmallEtaleAbelianSheaf (Spec (CommRingCat.of A))) (m : G ⟶ G') (N : ℕ),
      Mono m ∧ 0 < N ∧ N • 𝟙 G' = 0 ∧
        ξ.comp (Ext.mk₀ ((smallEtalePullback (HenselPair.specMk I)).map m)) (add_zero n) = 0

/-- Every geometric point of `Spec B` lifts to `Spec C`. -/
def LiftsPoints (B C : Type u) [CommRing B] [CommRing C] [Algebra B C] : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (φ : B →+* Ω), ∃ ψ : C →+* Ω,
    ψ.comp (algebraMap B C) = φ

lemma LiftsPoints.exists_lift {B C : Type u} [CommRing B] [CommRing C] [Algebra B C]
    (h : LiftsPoints B C) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (CommRingCat.of B)) :
    ∃ t : Spec (.of Ω) ⟶ Spec (CommRingCat.of C),
      t ≫ Spec.map (CommRingCat.ofHom (algebraMap B C)) = s := by
  obtain ⟨ψ, hψ⟩ := h Ω (Spec.preimage s).hom
  refine ⟨Spec.map (CommRingCat.ofHom ψ), ?_⟩
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ, CommRingCat.ofHom_hom, Spec.map_preimage]

/-- Every degree-`n` class with constant coefficients on `Spec B/J` dies on a finite cover lifting all geometric points. -/
def CoverKills (B : Type u) [CommRing B] (J : Ideal B) (n : ℕ) (M : Ab.{u + 1}) : Prop :=
  ∀ η : Ext (freeSheaf (smallEtaleSiteTopology (Torsor.SpecR (B ⧸ J)))
      (topEtale (Torsor.SpecR (B ⧸ J)))) (const (Torsor.SpecR (B ⧸ J)) M) n,
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra B C) (_ : Module.Finite B C),
      LiftsPoints B C ∧ η.mapExactFunctor (smallEtalePullback
        (Spec.map (CommRingCat.ofHom (algebraMap (B ⧸ J) ((B ⧸ J) ⊗[B] C))))) = 0

end WeilConjectures.Etale.B7

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

open TorsionKilling

local instance hasFiniteBiproducts_smallEtaleAbelianSheaf (X : Scheme.{u}) :
    HasFiniteBiproducts (SmallEtaleAbelianSheaf X) :=
  Abelian.hasFiniteBiproducts

variable {A : Type u} [CommRing A] (I : Ideal A)

theorem killsH_of_mono {n : ℕ} {F G : SmallEtaleAbelianSheaf (Spec (CommRingCat.of A))}
    (m₀ : F ⟶ G) [Mono m₀] (hG : KillsH I n G) : KillsH I n F := by
  intro ξ
  obtain ⟨G', m, N, hm, hN, hNG, hk⟩ :=
    hG (ξ.comp (Ext.mk₀ ((smallEtalePullback (HenselPair.specMk I)).map m₀)) (add_zero n))
  refine ⟨G', m₀ ≫ m, N, mono_comp _ _, hN, hNG, ?_⟩
  rw [Functor.map_comp, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero]
  exact hk

end WeilConjectures.Etale.B7


