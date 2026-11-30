-- Prove2me | Definitions.hex_cc.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthogonalSumCoefficientLatticeIsLatticeAndDual
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthogonalSumCoefficientLatticeIsLatticeAndDual
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:05:07.314217+00:00
-- url     : https://prove2.me/theorems/cc9121ca-59e9-595a-a402-7a083c93305a
-- title:
--   Orthogonal Sum Coefficient Lattice Is Lattice And Dual
-- statement:
--   Definitions and structural lemmas for Orthogonal Sum Coefficient Lattice Is Lattice And Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrthogonalSumCoefficientLatticeIsLatticeAndDual.lean

import Mathlib
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSelfDualE
import Definitions.hex_97.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSelfDualETwo
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_d4.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
import Theorems.hex_da.hex_b1.Thm_GlobalTheory_TestLat_Model_valAt_bijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.TestLat Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder
noncomputable section
namespace GlobalTheory.TestLat.SumLat
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n N : ℕ} {C : Type}
def valEquiv (lam : ι → DomWeight n) (e : Fin N ≃ C × VVIdx lam) : (Fin N → K) ≃ₗ[K] (C → VV K lam) :=
  LinearEquiv.ofBijective (LinearMap.pi fun c => valAt lam e c) (Model.valAt_bijective lam e)
end GlobalTheory.TestLat.SumLat


