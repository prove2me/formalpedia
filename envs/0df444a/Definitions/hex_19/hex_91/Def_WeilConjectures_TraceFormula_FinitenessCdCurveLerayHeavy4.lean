-- Prove2me | Definitions.hex_19.hex_91.Def_WeilConjectures_TraceFormula_FinitenessCdCurveLerayHeavy4
-- name    : WeilConjectures_TraceFormula_FinitenessCdCurveLerayHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:26:54.234638+00:00
-- url     : https://prove2.me/theorems/1991b9d9-d094-5e59-8c02-46bd5999424e
-- title:
--   Vanishing of Ext from a finite separable extension of the function field
-- statement:
--   For a finite locally constant $N$ on $\operatorname{Spec}k(X)$ killed by $\ell$ and a finite separable $L/k(X)$, $\mathrm{Ext}^{m+2}(\mathbb Z_{\operatorname{Spec}L},N)=0$ on the small étale site of $\operatorname{Spec}k(X)$ (`ext_etaleObj_subsingleton`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 67.12 (tag 03RG), p. 109 ($H^q(\operatorname{Spec}K,\mathbb G_m)=0$ for $q\ge1$, $K$ of transcendence degree 1 over an algebraically closed field). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_04.hex_91.Thm_WeilConjectures_Etale_ext_subsingleton_of_iso
import Definitions.hex_c3.hex_e1.Def_WeilConjectures_TraceFormula_FinitenessCdCurveLerayHeavy3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Vanishing of Ext from a finite separable extension of the function field -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale Abelian TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} [IsIntegral X]

variable {k : Type} [Field k] (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]

section Leray

variable [IsAlgClosed k] [Algebra (RatFunc k) X.functionField]
  [FiniteDimensional (RatFunc k) X.functionField]

variable (ℓ : ℕ) [Fact ℓ.Prime] {ζ : X.functionField} (hζ : IsPrimitiveRoot ζ ℓ)

omit [SmoothOfRelativeDimension 1 c] in
include k hζ in

lemma ext_etaleObj_subsingleton (N : SmallEtaleAbelianSheaf (Spec X.functionField))
    (hN : IsFiniteLocallyConstant N) (hℓ : ℓ • 𝟙 N = 0) (L : Type) [Field L]
    [Algebra X.functionField L] [FiniteDimensional X.functionField L]
    [Algebra.IsSeparable X.functionField L] (m : ℕ) :
    Subsingleton (Ext (freeSheaf (Scheme.smallEtaleTopology (SpecK X.functionField))
      (etaleObj X.functionField L)) N (m + 2)) := by
  let j := (etaleObj X.functionField L).hom
  have : AlgebraicGeometry.Etale j := (etaleObj X.functionField L).prop
  have hN' : IsFiniteLocallyConstant ((restr j).obj N) :=
    (isFiniteLocallyConstant_iso ((restrIsoPullback j).app N)).mpr
      (isFiniteLocallyConstant_pullback j hN)
  have hℓ' : ℓ • 𝟙 ((restr j).obj N) = 0 := by
    ext W s
    rw [nsmul_hom_app']
    have h := nsmul_hom_app' (𝟙 N) ℓ ((etaleMap j).obj W.unop) s
    rw [hℓ] at h
    exact h.symm
  have h1 : Subsingleton (((restr j).obj N).H (m + 2)) :=
    cd_fieldExt (k := k) ℓ hζ L _ hN' hℓ' m
  have h2 := subsingleton_ext_top_of_H ((restr j).obj N) (m + 2)
  have h3 : Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology (SpecK X.functionField))
      ((etaleMap j).obj (topEtale (SpecK L)))) N (m + 2)) :=
    ⟨fun a b ↦ (extRestrEquiv j (topEtale (SpecK L)) N (m + 2)).symm.injective (h2.elim _ _)⟩
  exact WeilConjectures.Etale.ext_subsingleton_of_iso _ (TorsionColim.isoTop (etaleObj X.functionField L)).symm N
    (m + 2) h3

attribute [local instance] Ext.subsingleton_of_injective

end Leray

end WeilConjectures.TraceFormula.Finiteness


