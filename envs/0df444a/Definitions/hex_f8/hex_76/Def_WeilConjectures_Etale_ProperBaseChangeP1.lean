-- Prove2me | Definitions.hex_f8.hex_76.Def_WeilConjectures_Etale_ProperBaseChangeP1
-- name    : WeilConjectures_Etale_ProperBaseChangeP1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:05.4365+00:00
-- url     : https://prove2.me/theorems/f876abe3-3e6f-5fe9-935f-4235fedb3078
-- title:
--   Hypotheses for proper base change on the projective line
-- statement:
--   For a ring $A$ and an ideal $I$:
--   - `iP1 I`: the closed immersion $\mathbb P^1_{A/I}\to\mathbb P^1_A$.
--   - `IdempotentLiftingHyp A I`: for every finite $\pi:Y\to\mathbb P^1_A$, restriction induces a bijection between idempotents of $\Gamma(Y,\mathcal O)$ and of $\Gamma(Y\times_{\mathbb P^1_A}\mathbb P^1_{A/I},\mathcal O)$.
--   - `FinitePushforwardEmbeddingP1Hyp A`: every constructible torsion sheaf on $\mathbb P^1_A$ embeds into a finite sum of finite pushforwards.
--   - $\mathbb P^1_B$ is quasi-compact and quasi-separated, and locally noetherian for $B$ noetherian (instances); for $I$ in the Jacobson radical every open containing $\mathbb P^1_{A/I}$ is everything (`openNbhdTotal_P1`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.3 (tag 0A3S): proper base change over a henselian local ring, p. 182. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c8.hex_ab.Def_WeilConjectures_Etale_ProperBaseChangeP1Generic
import Definitions.hex_2f.hex_da.Def_WeilConjectures_Etale_ProperBaseChangeP1Idempotents
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Hypotheses for proper base change on the projective line -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.ProperBaseChangeP1

open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- The closed immersion of the projective line over `A/I` into that over `A`. -/
abbrev iP1 : P1 (A ⧸ I) ⟶ P1 A := P1.bcMap A (A ⧸ I)

variable (A) in

/-- Idempotents of finite schemes over the projective line lift from the closed fibre. -/
def IdempotentLiftingHyp : Prop :=
  ∀ (Y : Scheme.{u}) (π : Y ⟶ P1 A), IsFinite π →
    Function.Bijective (idemMap (pullback.fst π (iP1 I)).appTop)

variable (A) in

/-- Constructible torsion sheaves on the projective line embed into finite pushforwards. -/
def FinitePushforwardEmbeddingP1Hyp : Prop :=
  ∀ G : SmallEtaleAbelianSheaf (P1 A), IsConstructibleTorsion G → EmbedsFin G

/-- The projective line is quasi-compact. Registered as an instance. -/
instance compactSpace_P1 (B : Type u) [CommRing B] : CompactSpace (P1 B) :=
  QuasiCompact.compactSpace_of_compactSpace (P1.π B)

/-- The projective line is quasi-separated. Registered as an instance. -/
instance quasiSeparatedSpace_P1 (B : Type u) [CommRing B] : QuasiSeparatedSpace (P1 B) :=
  quasiSeparatedSpace_of_quasiSeparated (P1.π B)

/-- The projective line over a noetherian ring is locally noetherian. Registered as an instance. -/
instance isLocallyNoetherian_P1 [IsNoetherianRing A] : IsLocallyNoetherian (P1 A) :=
  LocallyOfFiniteType.isLocallyNoetherian (P1.π A)

theorem openNbhdTotal_P1 (hI : I ≤ Ideal.jacobson ⊥) : OpenNbhdTotal (iP1 I) := by
  intro U hU hsub
  let C : Set (P1 A) := Uᶜ
  let U' : Set (Spec (CommRingCat.of A)) := ((P1.π A).base '' C)ᶜ
  have hU' : IsOpen U' :=
    ((P1.π A).isClosedMap _ hU.isClosed_compl).isOpen_compl
  have hfst : (P1.closedFiberIso A I).inv ≫ iP1 I = pullback.fst _ _ := by
    show (P1.bcIso A (A ⧸ I)).inv ≫ P1.bcMap A (A ⧸ I) = _
    rw [← P1.bcIso_hom_fst, Iso.inv_hom_id_assoc]
    rfl
  have hsub' : Set.range (specMk I).base ⊆ U' := by
    rintro _ ⟨q, rfl⟩ ⟨y, hyC, hy⟩
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := P1.π A) (g := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) y q hy
    have hyi : y ∈ Set.range (iP1 I).base := by
      refine ⟨(P1.closedFiberIso A I).inv.base z, ?_⟩
      rw [← Scheme.Hom.comp_apply, hfst, hz]
    exact hyC (hsub hyi)
  have hU'u := eq_univ_of_range_subset hI U' hU' hsub'
  refine Set.eq_univ_of_forall fun x ↦ ?_
  by_contra hx
  have : (P1.π A).base x ∈ U' := hU'u ▸ Set.mem_univ _
  exact this ⟨x, hx, rfl⟩

end WeilConjectures.Etale.ProperBaseChangeP1


