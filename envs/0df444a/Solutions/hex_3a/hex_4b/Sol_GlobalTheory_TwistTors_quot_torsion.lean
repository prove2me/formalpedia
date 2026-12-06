-- Prove2me | solution 1 for GlobalTheory.TwistTors.quot_torsion
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:29:45.288179+00:00
-- url     : https://prove2.me/submissions/db8fe289-3a83-4b85-bce0-7f57f203c81e

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_41.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCocyclesMulInvariantsDiscrete
import Definitions.hex_da.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLengthEqAndCardEqPowOfIsFiniteLength
import Definitions.hex_9c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthTorsionByQuotientDivisibleLe
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_5f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGenerator
import Definitions.hex_d5.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDRAndDdRLeFilZeroOfTwist
import Definitions.hex_4d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IotaTmulOneMem
import Definitions.hex_ed.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTopologicalClosureZpowersSupInertia
import Definitions.hex_6c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnramifiedCharacter
import Definitions.hex_f4.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemGKChiPowNeOne
import Definitions.hex_74.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfLocallyConstant
import Definitions.hex_40.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeZeroSmulMemOfSpanEqTop
import Definitions.hex_cd.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightGoodReductionAtPrime
import Theorems.hex_bb.hex_d1.Thm_GlobalTheory_QuotientLatticeTorsion_quotient_lattice_torsion
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
open GlobalTheory GlobalTheory.TwistTors
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K] [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K] {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B] [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR] [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] (PD : PeriodData G Qp K₀ K B BdR)
  [TopologicalSpace Qp] {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] {O : Type} [CommRing O] [Algebra O LL]
omit [TopologicalSpace Qp]
theorem solution [IsDomain O] [IsFractionRing O LL] (T : LocLat G Qp LL O)
    (w : T.V ⧸ T.L.T) : ∃ b : O, b ≠ 0 ∧ b • w = 0 := by
  first
  | exact @_root_.GlobalTheory.QuotientLatticeTorsion.quotient_lattice_torsion
  | exact _root_.GlobalTheory.QuotientLatticeTorsion.quotient_lattice_torsion
  | (apply _root_.GlobalTheory.QuotientLatticeTorsion.quotient_lattice_torsion <;> assumption)
  | (intros; apply _root_.GlobalTheory.QuotientLatticeTorsion.quotient_lattice_torsion <;> assumption)
  | (intros; apply @_root_.GlobalTheory.QuotientLatticeTorsion.quotient_lattice_torsion <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.QuotientLatticeTorsion.quotient_lattice_torsion ..)
