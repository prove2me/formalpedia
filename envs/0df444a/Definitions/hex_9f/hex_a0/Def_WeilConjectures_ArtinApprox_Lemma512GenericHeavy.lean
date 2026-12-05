-- Prove2me | Definitions.hex_9f.hex_a0.Def_WeilConjectures_ArtinApprox_Lemma512GenericHeavy
-- name    : WeilConjectures_ArtinApprox_Lemma512GenericHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:28:39.712155+00:00
-- url     : https://prove2.me/theorems/9fa08661-13b7-5942-b476-65841cf0a399
-- title:
--   Coefficients of the generic polynomials
-- statement:
--   The file proves: a polynomial of degree $<d$ is `remPoly` of its coefficients; the coefficients of `genPoly`; and a monic polynomial of degree $d$ is `genPoly` of its lower coefficients.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.Lemma512.coeff_remPoly` (imported as a statement).
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.12 and its proof, (5.13)–(5.19), pp. 48–49 (Numdam PDF pp. 27–28). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_06.hex_ee.Thm_WeilConjectures_ArtinApprox_Lemma512_coeff_remPoly

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Coefficients of the generic polynomials -/

noncomputable section

namespace WeilConjectures.ArtinApprox.Lemma512

open IsLocalRing
open WeilConjectures.ArtinApprox.Formal

universe u

section Polys

open Polynomial

variable {T : Type*} [CommRing T] {d : ℕ}

theorem remPoly_coeff_eq {r : T[X]} (hr : r.degree < d) :
    remPoly (fun l : Fin d ↦ r.coeff l) = r := by
  ext k
  rw [coeff_remPoly]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr (by exact_mod_cast not_lt.1 h))).symm

theorem coeff_genPoly (a : Fin d → T) (k : ℕ) :
    (genPoly a).coeff k = (if k = d then 1 else 0) + if h : k < d then a ⟨k, h⟩ else 0 := by
  rw [genPoly, coeff_add, coeff_X_pow, coeff_remPoly]

theorem genPoly_coeff_eq {P : T[X]} (hP : P.Monic) (hd : P.natDegree = d) :
    genPoly (fun p : Fin d ↦ P.coeff p) = P := by
  ext k
  rw [coeff_genPoly]
  rcases lt_trichotomy k d with h | h | h
  · rw [if_neg h.ne, zero_add, dif_pos h]
  · subst h
    rw [if_pos rfl, dif_neg (lt_irrefl _), add_zero, ← hd]
    exact hP.leadingCoeff.symm
  · rw [if_neg h.ne', dif_neg (not_lt.2 h.le), add_zero]
    exact (coeff_eq_zero_of_natDegree_lt (hd ▸ h)).symm

end Polys

end WeilConjectures.ArtinApprox.Lemma512


