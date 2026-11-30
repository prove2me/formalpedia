-- Prove2me | Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T06:54:58.960368+00:00
-- url     : https://prove2.me/theorems/04db5799-f6ff-47af-b203-010016818424
-- title:
--   Standard Weyl Lattices Fock Dual
-- statement:
--   Definitions and structural lemmas for Standard Weyl Lattices Fock Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StandardWeylLatticesFockDual.lean

import Mathlib
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSelfDualE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_d4.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
import Definitions.hex_f2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StdWeylLatticesFgAndSpanCoeffSpace
import Definitions.hex_69.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitriMonomialOfLowerTri
import Definitions.hex_b0.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LowerTriOfInterlaced
import Definitions.hex_92.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FockQWordRowActAdj
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LowerTriIntegral
import Definitions.hex_d2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyWordMemDualWeyl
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
namespace GlobalTheory.StdDual
def bidSet (R : Type) [CommRing R] (n : ℕ) (ν : Fin n → ℕ) : Set (MvPolynomial (Fin n × Fin n) R) :=
  {f | ∃ (K : ℕ) (sz : Fin K → ℕ) (hsz : ∀ k, sz k ≤ n) (I : ∀ k, Fin (sz k) → Fin n),
    Formalism.GradedWeylDivisibility.shapeDeg sz = ν ∧ f = Formalism.GradedWeylDivisibility.bideterminant R sz hsz I}
def wordSet (R : Type) [CommRing R] (n : ℕ) (ν : Fin n → ℕ) : Set (MvPolynomial (Fin n × Fin n) R) :=
  Set.range fun w : List (Fin n × Fin n × ℕ) => Formalism.GradedWeylDivisibility.applyWord R w (Formalism.GradedWeylDivisibility.hw R le_rfl ν)
end GlobalTheory.StdDual


