-- Prove2me | Definitions.hex_71.hex_3b.Def_WeilConjectures_TraceFormula_FinitenessCdFieldHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessCdFieldHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:55:20.540685+00:00
-- url     : https://prove2.me/theorems/713b64a4-c2df-5181-8443-d28a2ab84760
-- title:
--   Cohomological dimension of a field from Tsen-type vanishing
-- statement:
--   Let $K$ contain a primitive $\ell$-th root of unity and assume $H^{i+1}(\operatorname{Spec}L,\mathbb G_m)=0$ for all finite $L/K$. Then $H^{m+2}(\operatorname{Spec}K,N)=0$ for every finite locally constant $N$ killed by $\ell$ (`subsingleton_H_of_lcc_field`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 67.12 (tag 03RG), p. 109 ($H^q(\operatorname{Spec}K,\mathbb G_m)=0$ for $q\ge1$, $K$ of transcendence degree 1 over an algebraically closed field). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_02.hex_9c.Thm_WeilConjectures_TraceFormula_Finiteness_subsingleton_H_of_galois
import Definitions.hex_d5.hex_c9.Def_WeilConjectures_TraceFormula_FinitenessCdField

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomological dimension of a field from Tsen-type vanishing -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem subsingleton_H_of_lcc_field (K : Type) [Field K] (ℓ : ℕ) [Fact ℓ.Prime] {ζ : K}
    (hζ : IsPrimitiveRoot ζ ℓ)
    (hT : ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] (i : ℕ),
      Subsingleton ((Gm (SpecK L)).H (i + 1)))
    (N : SmallEtaleAbelianSheaf (SpecK K)) (hN : IsFiniteLocallyConstant N) (hℓ : ℓ • 𝟙 N = 0)
    (m : ℕ) : Subsingleton (N.H (m + 2)) := by
  obtain ⟨M, _, _, _, _, A, _, ⟨e⟩⟩ := exists_galois_trivializing K N hN
  refine WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_galois K M ℓ (fun E m ↦ ?_) N A e hℓ m
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  exact subsingleton_H_constZN E ℓ (hζ.map_of_injective (algebraMap K E).injective) (hT E) m

end WeilConjectures.TraceFormula.Finiteness


