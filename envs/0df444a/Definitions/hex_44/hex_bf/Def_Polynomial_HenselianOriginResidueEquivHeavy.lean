-- Prove2me | Definitions.hex_44.hex_bf.Def_Polynomial_HenselianOriginResidueEquivHeavy
-- name    : Polynomial_HenselianOriginResidueEquivHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:08:00.426871+00:00
-- url     : https://prove2.me/theorems/44bfe81c-0369-5a1f-b23b-643ca1488210
-- title:
--   The residue field of $R\langle t\rangle$
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$. For a local ring $R$, `henselianOriginResidueEquiv R` is a ring isomorphism between the residue field of $R\langle t\rangle$ and that of $R$.
--
--   **Formalization Note.** The file also contains a private lemma: for a maximal ideal $I$ of $A$, the maximal ideal of the henselization of $(A,I)$ is $IA^h$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 155.1 (tag 04GN), p. 420. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_67.hex_11.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy2
import Definitions.hex_dc.hex_61.Def_Polynomial_HenselianOriginResidueEquiv

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The residue field of $R\langle t\rangle$ -/

open private Polynomial.originPolynomialResidueEquiv from Definitions.hex_dc.hex_61.Def_Polynomial_HenselianOriginResidueEquiv
set_option autoImplicit false

noncomputable section
universe u

open IsLocalRing
open WeilConjectures.Etale.Henselization

namespace Polynomial
open private originPolynomialResidueEquiv from Definitions.hex_dc.hex_61.Def_Polynomial_HenselianOriginResidueEquiv

private theorem maximalIdealHenselization
    {A : Type u} [CommRing A] (I : Ideal A) [I.IsMaximal] :
    maximalIdeal (pairHenselization I) = I.map (algebraMap A (pairHenselization I)) := by
  letI quotientField : Field (A ⧸ I) := Ideal.Quotient.field I
  have hJ : (I.map (algebraMap A (pairHenselization I))).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _
      (MulEquiv.isField (Field.toIsField (A ⧸ I)) (quotientEquiv I).toMulEquiv)
  exact (eq_maximalIdeal hJ).symm

/-- The ring isomorphism `ResidueField (henselianOrigin R) ≃ ResidueField R`. -/
noncomputable def henselianOriginResidueEquiv
    (R : Type u) [CommRing R] [IsLocalRing R] :
    ResidueField (henselianOrigin R) ≃+* ResidueField R := by
  let L := originPolynomialLocalization R
  let M := maximalIdeal L
  let H := henselianOrigin R
  let hM : maximalIdeal H = M.map (algebraMap L H) :=
    maximalIdealHenselization M
  let q : ResidueField H ≃+* (H ⧸ M.map (algebraMap L H)) := Ideal.quotEquivOfEq hM
  let h : (H ⧸ M.map (algebraMap L H)) ≃+* ResidueField L := quotientEquiv M
  let l : (R[X] ⧸ originPolynomialIdeal R) ≃+* ResidueField L :=
    IsLocalization.AtPrime.equivQuotMaximalIdeal (originPolynomialIdeal R) L
  exact ((q.trans h).trans l.symm).trans (originPolynomialResidueEquiv R)

end Polynomial


