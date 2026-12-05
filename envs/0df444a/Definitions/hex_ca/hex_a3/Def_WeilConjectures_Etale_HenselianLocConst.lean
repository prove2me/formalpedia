-- Prove2me | Definitions.hex_ca.hex_a3.Def_WeilConjectures_Etale_HenselianLocConst
-- name    : WeilConjectures_Etale_HenselianLocConst
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:55:17.191594+00:00
-- url     : https://prove2.me/theorems/caa3a363-2e29-53bc-9105-b16e957be86f
-- title:
--   The map $\operatorname{Spec}R/J\to\operatorname{Spec}R$ and closed sets
-- statement:
--   For a ring $R$ and an ideal $J$, `specQuotMap J` is the continuous map $\operatorname{Spec}R/J\to\operatorname{Spec}R$. If $J$ lies in the Jacobson radical, a closed subset of $\operatorname{Spec}R$ disjoint from its image is empty (`eq_empty_of_isClosed_of_disjoint`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1d.hex_c0.Def_WeilConjectures_Etale_HenselianIdemFinite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The map $\operatorname{Spec}R/J\to\operatorname{Spec}R$ and closed sets -/

noncomputable section

open PrimeSpectrum

namespace WeilConjectures.Etale.HenselPair

universe u v w

variable {R : Type u} [CommRing R] (J : Ideal R)

/-- The continuous map `Spec (R/J) → Spec R`. -/
abbrev specQuotMap : C(PrimeSpectrum (R ⧸ J), PrimeSpectrum R) :=
  ⟨PrimeSpectrum.comap (Ideal.Quotient.mk J), PrimeSpectrum.continuous_comap _⟩

lemma eq_empty_of_isClosed_of_disjoint (hJ : J ≤ Ideal.jacobson ⊥) {S : Set (PrimeSpectrum R)}
    (hS : IsClosed S) (hdisj : ∀ q, specQuotMap J q ∉ S) : S = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  let M : PrimeSpectrum R := ⟨m, hm.isPrime⟩
  have hMS : M ∈ S := ((PrimeSpectrum.le_iff_specializes p M).1 hpm).mem_closed hS hp
  have hJm : J ≤ m := hJ.trans (sInf_le ⟨bot_le, hm⟩)
  let q : PrimeSpectrum (R ⧸ J) := ⟨m.map (Ideal.Quotient.mk J),
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
      rw [Ideal.mk_ker]; exact hJm)⟩
  have hq : specQuotMap J q = M := by
    apply PrimeSpectrum.ext
    change Ideal.comap (Ideal.Quotient.mk J) (m.map (Ideal.Quotient.mk J)) = m
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr hJm]
  exact hdisj q (hq ▸ hMS)

end WeilConjectures.Etale.HenselPair


