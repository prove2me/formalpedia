-- Prove2me | solution 1 for GlobalTheory.DomainDens.coeff_charpolyRev_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:33:59.977481+00:00
-- url     : https://prove2.me/submissions/e8b0f134-7cf1-4ef7-868c-2f597e7fb8f0

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_95.hex_28.Def_Formalism_DegreeFormula_Statement
import Definitions.hex_ec.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingCompEquiv
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockSymApply
import Definitions.hex_1f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CurvatureFormMatrixBoundedDomainModelMetricAtZerStatement
import Definitions.hex_b3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffProdBlockSymbolDetPowStatement
import Definitions.hex_80.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffBlockSymbolDetPowCayleyStatement
import Definitions.hex_ee.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernTopDensityModelMetricOrigin
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism.DegreeFormula MvPolynomial GlobalTheory.GoodMetric GlobalTheory.DomainDens
noncomputable section
open GlobalTheory GlobalTheory.DomainDens
namespace GlobalTheory.DomainDens
theorem _root_.solution {R : Type} [CommRing R] [Nontrivial R] {p : ℕ} (M : Matrix (Fin p) (Fin p) R) :
    M.charpolyRev.coeff p = (-1) ^ p * M.det := by
  rw [← Matrix.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
    Polynomial.revAt_le le_rfl, Nat.sub_self, Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, ← mul_assoc,
    ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
end GlobalTheory.DomainDens
