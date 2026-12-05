-- Prove2me | Definitions.hex_f3.hex_11.Def_WeilConjectures_Etale_JacobsonUnitInjective
-- name    : WeilConjectures_Etale_JacobsonUnitInjective
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:59:00.351949+00:00
-- url     : https://prove2.me/theorems/f3111779-a4fc-5294-bfd6-b95bc4c7168b
-- title:
--   A closed subset contained in the Jacobson radical meets every nonempty closed set
-- statement:
--   Let $A$ be a ring and $I\subseteq A$ an ideal contained in the Jacobson radical. Every open subset of $\operatorname{Spec}A$ containing the image of $\operatorname{Spec}A/I$ is the whole spectrum (`eq_univ_of_range_subset`).
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 11.6 (tag 09XI): characterizations of henselian pairs (lifting along étale maps, idempotents of finite and integral algebras, Gabber's criterion), p. 30. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_97.hex_8b.Def_WeilConjectures_Etale_StalkPullbackUnit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A closed subset contained in the Jacobson radical meets every nonempty closed set -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.HenselPair

universe u

set_option backward.isDefEq.respectTransparency.types false

open WeilConjectures.Etale

variable {X Z : Scheme.{u}} (i : Z ⟶ X)

lemma eq_univ_of_range_subset {A : Type u} [CommRing A] {I : Ideal A}
    (hI : I ≤ Ideal.jacobson ⊥) (U : Set (Spec (CommRingCat.of A)))
    (hU : IsOpen U)
    (hsub : Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) ⊆ U) :
    U = Set.univ := by
  refine Set.eq_univ_of_forall fun p ↦ ?_
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  let M : Spec (CommRingCat.of A) := ⟨m, hm.isPrime⟩
  have hIm : I ≤ m := hI.trans (sInf_le ⟨bot_le, hm⟩)
  have hM : M ∈ U := by
    apply hsub
    let q : PrimeSpectrum (A ⧸ I) := ⟨m.map (Ideal.Quotient.mk I),
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
        rw [Ideal.mk_ker]; exact hIm)⟩
    refine ⟨q, ?_⟩
    apply PrimeSpectrum.ext
    change Ideal.comap (Ideal.Quotient.mk I) (m.map (Ideal.Quotient.mk I)) = m
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr hIm]
  have hsp : p ⤳ M := (PrimeSpectrum.le_iff_specializes p M).1 hpm
  exact hsp.mem_open hU hM

end WeilConjectures.Etale.HenselPair


