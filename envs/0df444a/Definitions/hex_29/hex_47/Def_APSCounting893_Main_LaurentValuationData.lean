-- Prove2me | Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
-- name    : APSCounting893_Main_LaurentValuationData
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T17:25:01.036943+00:00
-- url     : https://prove2.me/theorems/29471a15-3189-56dd-a2f3-941ac0992d2d
-- title:
--   Extended valuation and residue data on the actual algebraic Laurent closure
-- statement:
--   For a field K, write Omega for the actual algebraic closure of its Laurent-series field K((t)). This structure packages an additive valuation v on Omega with rational values and positive infinity at zero, together with a residue homomorphism from its valuation ring onto K.
--
--   Its required compatibility identities state that v restricts to the ordinary integer Laurent order included in the rational value group, the residue homomorphism is surjective, every coefficient constant has its actual representative with the same residue, and
--   $$
--   \rho(a)=0\iff v(a)>0
--   \quad(a\in\mathcal O_v).
--   $$
--   The constructor API supplies the coefficient embedding into the valuation ring, the actual Laurent parameter t in that ring, and polynomial evaluation at t. These are defined from the stored compatibility proofs.
--
--   Existence for every algebraically closed K in arbitrary characteristic is established by the separately proved algebraic Laurent valuation/residue model. The structure adds no characteristic-zero, separability or finite-ramification assumption.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, second bullet, extended t-adic valuations and residues on the actual algebraic closure of K((t)). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This interface packages the separately proved characteristic-unrestricted valuation/residue model for use in curve normalization and specialization.

import Mathlib
set_option autoImplicit false
namespace APSCounting893.Main
abbrev AlgebraicLaurentField (K : Type) [Field K] := AlgebraicClosure (LaurentSeries K)
/-- Extended t-adic valuation and residue data on the actual algebraic Laurent closure. -/
structure LaurentValuationData (K : Type) [Field K] where
  valuation : AddValuation (AlgebraicLaurentField K) (WithTop ℚ)
  residue : (AddValuation.toValuation valuation).valuationSubring →+* K
  base_order : ∀ x : LaurentSeries K,
    valuation (algebraMap (LaurentSeries K) (AlgebraicLaurentField K) x)=
      WithTop.map (fun n : ℤ => (n : ℚ)) x.orderTop
  residue_surjective : Function.Surjective residue
  residue_positive : ∀ x : (AddValuation.toValuation valuation).valuationSubring,
    residue x=0 ↔ 0<valuation x.val
  constants : ∀ c : K,∃ x : (AddValuation.toValuation valuation).valuationSubring,
    x.val=algebraMap (LaurentSeries K) (AlgebraicLaurentField K) (HahnSeries.C c) ∧ residue x=c
namespace LaurentValuationData
noncomputable abbrev ring {K : Type} [Field K] (D : LaurentValuationData K) :=
  (AddValuation.toValuation D.valuation).valuationSubring
noncomputable def constantEmbedding (K : Type) [Field K] : K →+* AlgebraicLaurentField K :=
  (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)).comp
    (HahnSeries.C : K →+* LaurentSeries K)
noncomputable def coefficient {K : Type} [Field K] (D : LaurentValuationData K) : K →+* D.ring :=
  (constantEmbedding K).codRestrict D.ring.toSubring (by
    intro c
    obtain ⟨x,hx,hres⟩ := D.constants c
    change constantEmbedding K c∈D.ring
    rw [show constantEmbedding K c=x.val from hx.symm]
    exact x.property)
@[simp] lemma coefficient_val {K : Type} [Field K] (D : LaurentValuationData K) (c : K) :
    (D.coefficient c).val=constantEmbedding K c := rfl
@[simp] lemma residue_coefficient {K : Type} [Field K] (D : LaurentValuationData K) (c : K) :
    D.residue (D.coefficient c)=c := by
  obtain ⟨x,hx,hres⟩ := D.constants c
  have he : D.coefficient c=x := Subtype.ext hx.symm
  rw [he]
  exact hres
noncomputable def parameter {K : Type} [Field K] (D : LaurentValuationData K) : D.ring :=
  ⟨algebraMap (LaurentSeries K) (AlgebraicLaurentField K)
    (HahnSeries.single (1 : ℤ) (1 : K)),by
      change 0≤D.valuation _
      rw [D.base_order,HahnSeries.orderTop_single one_ne_zero,WithTop.map_coe]
      norm_num⟩
noncomputable def polynomialMap {K : Type} [Field K] (D : LaurentValuationData K) :
    Polynomial K →+* D.ring :=
  Polynomial.eval₂RingHom D.coefficient D.parameter
end LaurentValuationData
end APSCounting893.Main


