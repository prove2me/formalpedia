-- Prove2me | Definitions.hex_1d.hex_3c.Def_WeilConjectures_TraceFormula_CorollaryPNHcReduce
-- name    : WeilConjectures_TraceFormula_CorollaryPNHcReduce
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:46:18.651626+00:00
-- url     : https://prove2.me/theorems/1d3c8e9e-4922-50b5-a72e-ec6f8b810ca0
-- title:
--   Reduction of the hyperplane comparison to a geometric statement
-- statement:
--   - `HEquivHH`: $H^i(X,A)$ agrees with the hypercohomology `HH X i` of the single complex $A[0]$.
--   - For $p:X'\to X$, a closed immersion $k:T\to X$ and an open $V\subset X'$ mapping isomorphically onto $X\setminus T$ by a pullback square: `isPullback_bc`, `isIso_bcW` (the base change of $p$ over the open part is an isomorphism).
--   - `PNGeomHyp`: for every algebraically closed $\Omega$ and $n$ there are a closed immersion $\iota:\mathbb P^n\to\mathbb P^{n+1}$ with affine complement, a closed $\kappa:Z\to\mathbb P^n\times\mathbb P^1$, an isomorphism between the two complements, and a scheme $X'$ with locally projective maps to $\mathbb P^{n+1}$ and $\mathbb P^n\times\mathbb P^1$ through which both open inclusions are pullbacks.
--
--   **Formalization Note.** $\mathbb P^n_\Omega\times\mathbb P^1_\Omega$ (`SP Ω n`) is registered as quasi-separated.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e2.hex_52.Def_WeilConjectures_CurveTrace_PerfectGlobalDerivedCohomology
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal
import Definitions.hex_39.hex_51.Def_WeilConjectures_TraceFormula_AdditivityProjStalk
import Definitions.hex_1b.hex_73.Def_WeilConjectures_TraceFormula_CorollaryPNCdMain
import Definitions.hex_a4.hex_6d.Def_WeilConjectures_TraceFormula_CorollaryPNHcConstr

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Reduction of the hyperplane comparison to a geometric statement -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll.PNHc

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness WeilConjectures.TraceFormula.ModEll WeilConjectures.TraceFormula.Additivity WeilConjectures.CurveTrace WeilConjectures.TraceFormula.ModEll.PNCd

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

/-- `H^i(X, A) ≃ HH X i (single A)`: sheaf cohomology as hypercohomology of a single complex. -/
def HEquivHH {X : Scheme.{0}} (A : SmallEtaleAbelianSheaf X) (i : ℕ) :
    A.H i ≃ HH X (i : ℤ) (single A) :=
  (CompactSupportModel.globalDerivedCohomologyEquiv A i).toEquiv.symm

section Compare

variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] {X X' V T : Scheme.{0}} (p : X' ⟶ X)
  (hp : LocallyProjective Ω p) (k : T ⟶ X) [IsClosedImmersion k] (a : V ⟶ X')
  [IsOpenImmersion a] (b : V ⟶ (openCompl k).toScheme) [IsIso b]
  (hab : IsPullback a b p (jCompl k))

lemma isPullback_bc :
    IsPullback (pullback.snd (jCompl k) (bcZ (LocClosed.ofOpen k) p) ≫ pullback.snd (𝟙 X) p)
      (bcW (LocClosed.ofOpen k) p) p (jCompl k) := by
  have s := (IsPullback.of_hasPullback (jCompl k) (bcZ (LocClosed.ofOpen k) p)).flip
  have t := (IsPullback.of_hasPullback (𝟙 X) p).flip
  have h := s.paste_horiz t
  rwa [Category.comp_id] at h

omit [IsOpenImmersion a] in
include hab in

lemma isIso_bcW : IsIso (bcW (LocClosed.ofOpen k) p) := by
  let φ := hab.isoIsPullback _ _ (isPullback_bc p k)
  have h : φ.hom ≫ bcW (LocClosed.ofOpen k) p = b := hab.isoIsPullback_hom_snd _ _ _
  have : bcW (LocClosed.ofOpen k) p = φ.inv ≫ b := by rw [← h, Iso.inv_hom_id_assoc]
  rw [this]
  infer_instance

end Compare

/-- Geometric input: the hyperplane complement of `ℙ^{n+1}` and an open of `ℙ^n × ℙ¹` are linked by locally projective maps from a common scheme. -/
def PNGeomHyp : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (n : ℕ),
    ∃ (ι : PS Ω n ⟶ PS Ω (n + 1)) (_ : IsClosedImmersion ι) (_ : IsAffine (openCompl ι).toScheme)
      (Z : Scheme.{0}) (κ : Z ⟶ SP Ω n) (_ : IsClosedImmersion κ)
      (e : (openCompl ι).toScheme ≅ (openCompl κ).toScheme)
      (X' : Scheme.{0}) (p : X' ⟶ PS Ω (n + 1)) (q : X' ⟶ SP Ω n)
      (s : (openCompl ι).toScheme ⟶ X'),
      LocallyProjective Ω p ∧ LocallyProjective Ω q ∧
        IsPullback s (𝟙 _) p (jCompl ι) ∧ IsPullback s e.hom q (jCompl κ)

/-- `ℙ^n × ℙ¹` over a field is quasi-separated. Registered as an instance. -/
instance instQuasiSeparatedSpaceCarrierCarrierCommRingCatSP (Ω : Type) [Field Ω] (n : ℕ) : QuasiSeparatedSpace (SP Ω n) :=
  quasiSeparatedSpace_of_quasiSeparated (πS Ω n)

variable (ℓ : ℕ)

end WeilConjectures.TraceFormula.ModEll.PNHc


