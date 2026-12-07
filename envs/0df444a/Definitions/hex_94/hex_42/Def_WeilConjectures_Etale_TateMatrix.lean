-- Prove2me | Definitions.hex_94.hex_42.Def_WeilConjectures_Etale_TateMatrix
-- name    : WeilConjectures_Etale_TateMatrix
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:45:33.657219+00:00
-- url     : https://prove2.me/theorems/94426b4a-ca72-5857-ba22-06219d977406
-- title:
--   The ℓ-adic matrix of a compatible endomorphism
-- statement:
--   A family of additive endomorphisms $\varphi_\nu$ of $(\mathbb Z/\ell^{\nu+1})^r$ compatible with reductions is given by a matrix $A\in M_r(\mathbb Z_\ell)$: $\varphi_\nu=A\bmod\ell^{\nu+1}$ (`compatMatrix_mulVec`).
-- source:
--   Standard; formulation of this project. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_4e.hex_65.Def_WeilConjectures_Etale_PadicSystemsComplement
import Definitions.hex_b5.hex_dd.Def_WeilConjectures_Etale_TateBases

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The ℓ-adic matrix of a compatible endomorphism -/

noncomputable section

open scoped BigOperators

namespace WeilConjectures.Etale

variable {ℓ : ℕ} [Fact ℓ.Prime] {r : ℕ}

omit [Fact ℓ.Prime] in
lemma redZ_single (ν : ℕ) (j : Fin r) :
    (fun i ↦ redZ (ℓ := ℓ) ν ((Pi.single j 1 : Fin r → ZMod (ℓ ^ (ν + 1 + 1))) i)) =
      Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst h
    simp only [Pi.single_eq_same]
    exact map_one _
  · simp [h]

lemma addHom_apply_eq_sum {m : ℕ} [NeZero m] (ψ : (Fin r → ZMod m) →+ (Fin r → ZMod m))
    (v : Fin r → ZMod m) (i : Fin r) : ψ v i = ∑ j, ψ (Pi.single j 1) i * v j := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have : Pi.single j (v j) = (v j).val • (Pi.single j 1 : Fin r → ZMod m) := by
    funext k
    by_cases h : k = j
    · subst h
      simp
    · simp [h]
  rw [this, map_nsmul, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

variable (φ : ∀ ν : ℕ, (Fin r → ZMod (ℓ ^ (ν + 1))) →+ (Fin r → ZMod (ℓ ^ (ν + 1))))
  (hφ : ∀ ν v j, φ ν (fun i ↦ redZ ν (v i)) j = redZ ν (φ (ν + 1) v j))

include hφ in
lemma compat_single (i j : Fin r) (ν : ℕ) :
    redZ ν (φ (ν + 1) (Pi.single j 1) i) = φ ν (Pi.single j 1) i := by
  rw [← hφ, redZ_single]

def compatMatrix : Matrix (Fin r) (Fin r) ℤ_[ℓ] :=
  fun i j ↦ padicLimit (fun ν ↦ φ ν (Pi.single j 1) i) (compat_single φ hφ i j)

theorem compatMatrix_mulVec (ν : ℕ) (v : Fin r → ZMod (ℓ ^ (ν + 1))) :
    φ ν v = ((compatMatrix φ hφ).map (PadicInt.toZModPow (ν + 1))).mulVec v := by
  funext i
  rw [addHom_apply_eq_sum (φ ν) v i]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, compatMatrix, toZModPow_padicLimit]

variable {A : Type*} [AddCommGroup A]

def torsMap (ψ : A →+ A) (m : ℕ) : tors A m →+ tors A m :=
  (ψ.comp (tors A m).subtype).codRestrict _ fun x ↦ by
    rw [mem_tors, AddMonoidHom.comp_apply, ← map_nsmul]
    simp [mem_tors.1 x.2]

@[simp] lemma coe_torsMap (ψ : A →+ A) (m : ℕ) (x : tors A m) : (torsMap ψ m x : A) = ψ x := rfl

omit [Fact ℓ.Prime] in
lemma torsMap_mulL (ψ : A →+ A) (ν : ℕ) (x : tors A (ℓ ^ (ν + 1 + 1))) :
    torsMap ψ _ (mulL ℓ ν x) = mulL ℓ ν (torsMap ψ _ x) :=
  Subtype.ext (by simp [map_nsmul])

variable (hdiv : ∀ y : A, ∃ x, ℓ • x = y)
  (hcard : ∀ ν, Nat.card (tors A (ℓ ^ (ν + 1))) = ℓ ^ (r * (ν + 1)))

def tateFamily (ψ : A →+ A) (ν : ℕ) : (Fin r → ZMod (ℓ ^ (ν + 1))) →+ (Fin r → ZMod (ℓ ^ (ν + 1))) :=
  ((tateEquiv hdiv hcard ν).toAddMonoidHom.comp (torsMap ψ _)).comp
    (tateEquiv hdiv hcard ν).symm.toAddMonoidHom

lemma tateEquiv_symm_red (ν : ℕ) (v : Fin r → ZMod (ℓ ^ (ν + 1 + 1))) :
    (tateEquiv hdiv hcard ν).symm (fun i ↦ redZ ν (v i)) =
      mulL ℓ ν ((tateEquiv hdiv hcard (ν + 1)).symm v) := by
  apply (tateEquiv hdiv hcard ν).injective
  funext i
  rw [AddEquiv.apply_symm_apply, tateEquiv_mulL, AddEquiv.apply_symm_apply]

lemma tateFamily_compat (ψ : A →+ A) (ν : ℕ) (v : Fin r → ZMod (ℓ ^ (ν + 1 + 1))) (j : Fin r) :
    tateFamily hdiv hcard ψ ν (fun i ↦ redZ ν (v i)) j =
      redZ ν (tateFamily hdiv hcard ψ (ν + 1) v j) := by
  simp only [tateFamily, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [tateEquiv_symm_red, torsMap_mulL, tateEquiv_mulL]

def tateMatrix (ψ : A →+ A) : Matrix (Fin r) (Fin r) ℤ_[ℓ] :=
  compatMatrix (tateFamily hdiv hcard ψ) (tateFamily_compat hdiv hcard ψ)

theorem tateEquiv_torsMap (ψ : A →+ A) (ν : ℕ) (y : tors A (ℓ ^ (ν + 1))) :
    tateEquiv hdiv hcard ν (torsMap ψ _ y) =
      ((tateMatrix hdiv hcard ψ).map (PadicInt.toZModPow (ν + 1))).mulVec
        (tateEquiv hdiv hcard ν y) := by
  rw [tateMatrix, ← compatMatrix_mulVec]
  simp [tateFamily]

end WeilConjectures.Etale


