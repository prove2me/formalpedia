-- Prove2me | Definitions.hex_9c.hex_fc.Def_WeilConjectures_Etale_HenselianLocConstHeavy
-- name    : WeilConjectures_Etale_HenselianLocConstHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:33:08.510727+00:00
-- url     : https://prove2.me/theorems/9cfccea3-5d97-51f8-b525-b90ecd86dd12
-- title:
--   Locally constant functions on a finite algebra over a henselian pair
-- statement:
--   Let $(A,I)$ be a henselian pair and $R$ a finite $A$-algebra. For every type $M$, restriction along $\operatorname{Spec}R/IR\to\operatorname{Spec}R$ is a bijection between locally constant $M$-valued functions (`bijective_locallyConstant_comap_of_finite`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 11.6 (tag 09XI): characterizations of henselian pairs (lifting along étale maps, idempotents of finite and integral algebras, Gabber's criterion), p. 30. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_ec.hex_cd.Thm_WeilConjectures_Etale_HenselPair_bijective_locallyConstant_comap
import Theorems.hex_7a.hex_1d.Thm_WeilConjectures_Etale_HenselPair_exists_isIdempotentElem_mk_eq_of_finite_pair

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Locally constant functions on a finite algebra over a henselian pair -/

noncomputable section

open PrimeSpectrum

namespace WeilConjectures.Etale.HenselPair

universe u v w

variable {R : Type u} [CommRing R] (J : Ideal R)

theorem bijective_locallyConstant_comap_of_finite {A : Type v} [CommRing A] (I : Ideal A)
    [HenselianRing A I] [Algebra A R] [Module.Finite A R] (M : Type w) :
    Function.Bijective (fun f : LocallyConstant (PrimeSpectrum R) M ↦
      f.comap (specQuotMap (I.map (algebraMap A R)))) :=
  bijective_locallyConstant_comap _ (map_le_jacobson_of_isIntegral HenselianRing.jac)
    (fun _ hē ↦ exists_isIdempotentElem_mk_eq_of_finite_pair I hē) M

end WeilConjectures.Etale.HenselPair


