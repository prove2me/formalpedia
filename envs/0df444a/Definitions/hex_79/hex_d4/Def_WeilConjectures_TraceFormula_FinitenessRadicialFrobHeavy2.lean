-- Prove2me | Definitions.hex_79.hex_d4.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrobHeavy2
-- name    : WeilConjectures_TraceFormula_FinitenessRadicialFrobHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:20:34.61855+00:00
-- url     : https://prove2.me/theorems/79d449ed-0fcf-5f40-a797-2dcbfcf2f695
-- title:
--   Étale-local lifting for base changes of a Frobenius sandwich
-- statement:
--   If $h:V'\to V$ sits between Frobenius powers ($k\circ h$ and $h\circ k$ are $N$-th Frobenii), every base change of $h$ has the étale-local lifting property (`etaleLocalLiftHyp_of_isPullback_sandwich`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_17.hex_81.Thm_WeilConjectures_TraceFormula_Finiteness_etaleLocalLiftHyp_of_sandwich
import Theorems.hex_96.hex_67.Thm_WeilConjectures_TraceFormula_Finiteness_exists_isFrobPow

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étale-local lifting for base changes of a Frobenius sandwich -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime]

variable {p}

theorem etaleLocalLiftHyp_of_isPullback_sandwich {N : ℕ} {V' V T T' : Scheme.{0}} (h : V' ⟶ V)
    (fV : V ⟶ Spec (.of (ZMod p))) (k : V ⟶ V') (FV : V ⟶ V) (FV' : V' ⟶ V')
    (hFV : IsFrobPow p N fV FV) (hFV' : IsFrobPow p N (h ≫ fV) FV') (hk : k ≫ h = FV)
    (hk' : h ≫ k = FV') {a : T ⟶ V} {b : T' ⟶ T} {c : T' ⟶ V'} (hP : IsPullback c b h a) :
    EtaleLocalLiftHyp b := by
  obtain ⟨FT, hFT⟩ := WeilConjectures.TraceFormula.Finiteness.exists_isFrobPow p N (a ≫ fV)
  obtain ⟨FT', hFT'⟩ := WeilConjectures.TraceFormula.Finiteness.exists_isFrobPow p N (b ≫ a ≫ fV)
  have na : FT ≫ a = a ≫ FV := frob_naturality a rfl hFT hFV
  have nb : FT' ≫ b = b ≫ FT := frob_naturality b rfl hFT' hFT
  have nc : FT' ≫ c = c ≫ FV' := frob_naturality c
    (by rw [← Category.assoc, hP.w, Category.assoc]) hFT' hFV'
  let kT : T ⟶ T' := hP.lift (a ≫ k) FT (by rw [Category.assoc, hk, na])
  have hkT : kT ≫ b = FT := hP.lift_snd _ _ _
  have hkT' : b ≫ kT = FT' := by
    apply hP.hom_ext
    · rw [Category.assoc, hP.lift_fst, ← Category.assoc, ← hP.w, Category.assoc, hk', nc]
    · rw [Category.assoc, hkT, nb]
  exact WeilConjectures.TraceFormula.Finiteness.etaleLocalLiftHyp_of_sandwich b (a ≫ fV) kT FT' hFT' hkT'

variable (p)

variable {p}

end WeilConjectures.TraceFormula.Finiteness


