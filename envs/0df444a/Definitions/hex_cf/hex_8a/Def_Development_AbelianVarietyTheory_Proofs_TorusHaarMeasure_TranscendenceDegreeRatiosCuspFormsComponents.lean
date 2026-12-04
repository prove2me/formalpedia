-- Prove2me | Definitions.hex_cf.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_TranscendenceDegreeRatiosCuspFormsComponents
-- name    : Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_TranscendenceDegreeRatiosCuspFormsComponents
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:21:46.683675+00:00
-- url     : https://prove2.me/theorems/cf8a0767-4c6d-5145-85cd-301aa9d4e7b7
-- title:
--   Transcendence Degree Ratios Cusp Forms Components
-- statement:
--   Definitions and structural lemmas for Transcendence Degree Ratios Cusp Forms Components, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/TranscendenceDegreeRatiosCuspFormsComponents.lean

import Mathlib
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_50.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpC
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_47.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_ESecPfA
import Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_PhRec
import Definitions.hex_44.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfD
import Definitions.hex_18.hex_6f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_CurvatureStatementHolds
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_dc.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompSplitRecord
import Definitions.hex_89.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CuspEqZeroOfGenericValues
import Definitions.hex_b3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenFrExAndGenFromTest
import Definitions.hex_e3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CptDifferentiable
import Definitions.hex_4a.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_BoundOfIneqs
import Definitions.hex_f3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsCompactOfDefinite
import Definitions.hex_c6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_EqZeroOfDetFderivNeZero
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsOpenSameModel
import Definitions.hex_52.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExtendByZeroStrictAntiOfPositiveGaps
import Theorems.hex_b5.hex_5f.Thm_Formalism_L2_Pj_evalAt_mul
import Theorems.hex_3f.hex_bb.Thm_Formalism_L2_Pj_evalAt_one
import Theorems.hex_9c.hex_83.Thm_Formalism_L2_Pj_evalAt_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.BigTrdeg
section Alg
open MvPolynomial
def homog {K : Type} [Field K] {n N : ℕ} (j0 : Fin N) (jj : Fin n → Fin N) (d : ℕ) (p : MvPolynomial (Fin n) K) :
    MvPolynomial (Fin N) K :=
  ∑ α ∈ p.support, C (p.coeff α) * X j0 ^ (d - ∑ k, α k) * ∏ k, X (jj k) ^ α k
end Alg
section Model
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates Filter Topology
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
def RatiosFree (X : Data E r) {N : ℕ} (w : Fin N → Frame X.Ψ r → ℂ) : Prop :=
  ∃ (j0 : Fin N) (jj : Fin (nd X) → Fin N), (∃ x ∈ X.dom, w j0 x ≠ 0) ∧
    ∀ p : MvPolynomial (Fin (nd X)) ℂ,
      (∀ x ∈ X.dom, w j0 x ≠ 0 → MvPolynomial.eval (fun k => w (jj k) x / w j0 x) p = 0) → p = 0
end Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
  GlobalTheory.BigRec
section Read
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
def rdHom (U : Unf Xo c σ r) (k : U.Comp) {x} (hx : x ∈ (U.X k).dom)
    (hT : FromTest (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) (U.un k ⟨x, hx⟩)) :
    Rul Xo c →+* ℂ where
  toFun f := toC (evR Xo c f (U.un k ⟨x, hx⟩))
  map_one' := evalAt_one (S := CAt σ) _ _ (U.un k ⟨x, hx⟩) hT
  map_mul' f g := evalAt_mul _ _ f g (U.un k ⟨x, hx⟩)
  map_zero' := evalAt_zero _ _ (U.un k ⟨x, hx⟩)
  map_add' f g := evalAt_add _ _ f g (U.un k ⟨x, hx⟩)
end Read
section Record
variable {D : D7} {T : Top D} (h : LawsP T) {j : ℕ} (hj : InR D j)
end Record
end GlobalTheory.BigTrdeg


