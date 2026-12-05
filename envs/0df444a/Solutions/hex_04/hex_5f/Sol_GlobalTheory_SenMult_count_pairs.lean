-- Prove2me | solution 1 for GlobalTheory.SenMult.count_pairs
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:13:37.063235+00:00
-- url     : https://prove2.me/submissions/a3021883-0a1a-44bc-9e08-82ffee3092b5

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_f5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyOfDiagWith
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_c7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapDcrisEqDdRCrystallineUnramified
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSpanImageEqCard
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_3f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPtPrimitiveRoot
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe
import Definitions.hex_f6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqZeroOfDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SenMult
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.SenLines TensorProduct
open GlobalTheory.WachTie.MatF
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (J : O⟦X⟧ →ₐ[O] O⟦X⟧) (i : ZMod n)
omit T J i
theorem solution {r : ℕ} (u : Fin r → ℤ) (y k : ℕ) (x : ℤ) :
    ((Finset.univ.filter fun p : Fin r × Fin ((k : ℤ) - -(y : ℤ)).toNat => -x = -(y : ℤ) - u p.1 + (p.2 : ℕ)).card : ℤ) =
      ∑ j ∈ Finset.Icc (1 - (k : ℤ)) (y : ℤ), ((Finset.univ.filter fun s => x - j = u s).card : ℤ) := by
  rw [← Nat.cast_sum, ← Finset.card_sigma]
  congr 1
  refine Finset.card_bij (fun p _ => ⟨(y : ℤ) - (p.2 : ℕ), p.1⟩) (fun p hp => ?_) (fun p _ q _ h => ?_)
    (fun p hp => ?_)
  · have := p.2.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
    omega
  · obtain ⟨h1, h2⟩ := Sigma.mk.inj h
    exact Prod.ext (eq_of_heq h2) (Fin.ext (by omega))
  · obtain ⟨a, s⟩ := p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
    refine ⟨(s, ⟨((y : ℤ) - a).toNat, by omega⟩), by simp only; omega, ?_⟩
    congr 1
    simp only
    omega
