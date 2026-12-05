-- Prove2me | Definitions.hex_ab.hex_2e.Def_WeilConjectures_CurveTrace_PerfectFiniteHomSequence
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomSequence
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:19:48.037576+00:00
-- url     : https://prove2.me/theorems/ab2ea1de-39f9-5e98-8960-0eca57ada5ea
-- title:
--   The Godement short exact sequence with group action
-- statement:
--   `godementUnit A`, `godementQuotientProjection A`, `godementSequence A`: $0\to A\to$ (Godement step of $A$) $\to$ (quotient) $\to0$ with its $G$-action; it is short exact, and so is its image under equivariant homomorphisms from $M$ at every iterated stage when the stalks of $A$ are injective $\mathbb Z/n[G]$-modules.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9f.hex_e7.Def_WeilConjectures_CurveTrace_PerfectFiniteHomSheafExact
import Definitions.hex_2b.hex_ac.Def_WeilConjectures_CurveTrace_PerfectGodementQuotient

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Godement short exact sequence with group action -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {G : Type} [Monoid G]

/-- The unit from a sheaf with action into its Godement step. -/
def godementUnit (A : Action (SmallEtaleAbelianSheaf X) G) :
    A ⟶ ((Godement.step X).mapAction G).obj A :=
  ⟨(Godement.unit X).app A.V, fun g => (Godement.unit X).naturality (A.ρ g)⟩

/-- The projection from the Godement step to its quotient. -/
def godementQuotientProjection (A : Action (SmallEtaleAbelianSheaf X) G) :
    ((Godement.step X).mapAction G).obj A ⟶ ((Godement.quotient X).mapAction G).obj A :=
  ⟨(Godement.quotientProjection X).app A.V,
    fun g => (Godement.quotientProjection X).naturality (A.ρ g)⟩

/-- The Godement short exact sequence of a sheaf with action. -/
def godementSequence (A : Action (SmallEtaleAbelianSheaf X) G) :
    ShortComplex (Action (SmallEtaleAbelianSheaf X) G) :=
  ShortComplex.mk (godementUnit A) (godementQuotientProjection A)
    (Action.hom_ext _ _ (cokernel.condition _))

theorem godementSequence_shortExact (A : Action (SmallEtaleAbelianSheaf X) G) :
    ((godementSequence A).map (Action.forget (SmallEtaleAbelianSheaf X) G)).ShortExact :=
  Godement.shortExact X A.V

variable [Finite G] {M : Type} [AddCommGroup M] [Finite M]
  (σ : G →* AddMonoid.End M) (A : Action (SmallEtaleAbelianSheaf X) G)
  (n : ℕ) (hA : n • 𝟙 A.V = 0) [Finite (MonoidAlgebra (ZMod n) G)]

theorem iterated_godement_shortExact (q : ℕ)
    (hi : ∀ x : X, Injective (TorsionActions.throughModule (sf (Godement.point X x)) n A.V hA A.ρ)) :
    ((godementSequence (((Godement.quotientIter X q).mapAction G).obj A)).map (functor σ)).ShortExact := by
  let Q := Godement.quotientIter X q
  let B := (Q.mapAction G).obj A
  have hB : n • 𝟙 B.V = 0 := TorsionActions.mapKilled Q n A.V hA
  apply sheaf_shortExact σ n (godementSequence B) hB
    (Godement.nsmul_step X hB) (Godement.nsmul_cokernel X hB)
    (godementSequence_shortExact B)
  intro x
  exact Injective.of_iso (TorsionActions.compositionIso Q (sf (Godement.point X x)) n A.V hA A.ρ)
    (Godement.quotientIter_fibre_injective X n A.V hA A.ρ q x hi)

end WeilConjectures.CurveTrace.FiniteHom


