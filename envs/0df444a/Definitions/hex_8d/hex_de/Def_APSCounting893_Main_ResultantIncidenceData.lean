-- Prove2me | Definitions.hex_8d.hex_de.Def_APSCounting893_Main_ResultantIncidenceData
-- name    : APSCounting893_Main_ResultantIncidenceData
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T18:38:16.263217+00:00
-- url     : https://prove2.me/theorems/8ddeca36-c22b-5140-aad0-099c58204624
-- title:
--   Universal homogeneous forms and their root-incidence chart
-- statement:
--   Fix positive degree labels $d_0,\ldots,d_n$. Over any commutative coefficient ring K, the universal homogeneous forms are
--   $$
--   P_i(X)=\sum_{|\alpha|=d_i}u_{i,\alpha}X^\alpha.
--   $$
--   Their coefficient variables are the actual finite labels from the universal resultant interface.
--
--   The root-incidence chart normalizes the first root coordinate to one. It retains the remaining n root coordinates and all form coefficients except the pure-first-coordinate coefficients. It assigns the omitted coefficient by
--   $$
--   u_{i,d_i e_0}
--   =-\sum_{\alpha\ne d_i e_0}u_{i,\alpha}
--    \prod_{j=1}^{n}x_j^{\alpha_j}.
--   $$
--   The chart homomorphism substitutes these coefficient polynomials into the universal coefficient ring; its target is the polynomial ring in the retained coefficients and root coordinates.
--
--   These are the actual polynomial objects for the universal incidence construction. They work over arbitrary commutative rings and contain no assumed resultant root criterion or factorization.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Definition 4.1, printed p. 22, universal homogeneous forms and their coefficient variables. https://arxiv.org/pdf/2602.17904. Demazure, Résultant, discriminant, L’Enseignement Mathématique 58 (2012), pp. 333–373, Sections 2–3, especially pp. 340–345, universal coefficient polynomials and the affine root-incidence elimination chart. https://ems.press/content/serial-article-files/44241. The chart uses the first coordinate rather than the last, a coordinate relabeling. These objects support the arbitrary-characteristic resultant specialization used in APS submission #893, Remark 6.7, printed p. 27.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Definitions.hex_a4.hex_3a.Def_ResultantVNP_CoeffVar
set_option autoImplicit false
namespace APSCounting893.Main.ResultantIncidence
noncomputable def universalForm {K : Type*} [CommSemiring K] {n : ℕ}
    (d : Fin n → ℕ) (i : Fin n) : MvPolynomial (Fin n) (MvPolynomial (ResultantVNP.CoeffVar d) K) :=
  ∑ e : {e : Fin n →₀ ℕ // ∑ j, e j = d i},
    MvPolynomial.monomial e.1 (MvPolynomial.X ⟨i,e⟩)

lemma universalForm_homogeneous {K : Type*} [CommSemiring K] {n : ℕ}
    (d : Fin n → ℕ) (i : Fin n) : (universalForm (K := K) d i).IsHomogeneous (d i) := by
  classical
  apply MvPolynomial.IsHomogeneous.sum
  intro e he
  exact MvPolynomial.isHomogeneous_monomial _ (by rw [Finsupp.degree_eq_sum]; exact e.2)

abbrev FreeResultantCoefficient {n : ℕ} (d : Fin (n+1) → ℕ) :=
  {v : ResultantVNP.CoeffVar d // v.2.1 ≠ Finsupp.single 0 (d v.1)}

abbrev ResultantChartVariable {n : ℕ} (d : Fin (n+1) → ℕ) :=
  Sum (FreeResultantCoefficient d) (Fin n)

noncomputable def resultantChartRoot {K : Type*} [CommRing K] {n : ℕ}
    (d : Fin (n+1) → ℕ) : Fin (n+1) → MvPolynomial (ResultantChartVariable d) K :=
  Fin.cons 1 (fun j => MvPolynomial.X (Sum.inr j))

noncomputable def resultantChartRemainder {K : Type*} [CommRing K] {n : ℕ}
    (d : Fin (n+1) → ℕ) (i : Fin (n+1)) : MvPolynomial (ResultantChartVariable d) K :=
  ∑ e : {e : Fin (n+1) →₀ ℕ // ∑ j, e j = d i},
    if h : e.1 = Finsupp.single 0 (d i) then 0 else
      MvPolynomial.X (Sum.inl ⟨⟨i,e⟩,h⟩) *
        ∏ j : Fin n, MvPolynomial.X (Sum.inr j) ^ e.1 j.succ

noncomputable def resultantChartCoefficient {K : Type*} [CommRing K] {n : ℕ}
    (d : Fin (n+1) → ℕ) (v : ResultantVNP.CoeffVar d) :
    MvPolynomial (ResultantChartVariable d) K :=
  if h : v.2.1 = Finsupp.single 0 (d v.1) then -resultantChartRemainder d v.1
  else MvPolynomial.X (Sum.inl ⟨v,h⟩)

noncomputable def resultantChartHom {K : Type} [CommRing K] {n : ℕ}
    (d : Fin (n+1) → ℕ) :
    MvPolynomial (ResultantVNP.CoeffVar d) K →ₐ[K] MvPolynomial (ResultantChartVariable d) K :=
  MvPolynomial.aeval (resultantChartCoefficient d)
end APSCounting893.Main.ResultantIncidence


