-- Prove2me | solution 1 for GlobalTheory.ExpDef.orbit_teich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:36:19.87675+00:00
-- url     : https://prove2.me/submissions/c86d2318-d5b1-483f-b35a-6802ed01fefc

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinfStatement
import Definitions.hex_2a.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinfStatement
import Definitions.hex_e0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateInvariantsCyclotomicTwistStatement
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTwistCocycleCoboundaryStatement
import Definitions.hex_42.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1BallCocycleLogCyclotomicStatement
import Definitions.hex_fe.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodDataStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialExistsUniqueCyclotomicLevel
import Theorems.hex_c8.hex_50.Thm_GlobalTheory_ExpDef_orbit_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpDef
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc Filter Topology
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
variable (AI : LocAinf l P)
namespace GlobalTheory.ExpDef
theorem _root_.solution (n k : ℕ) (x : OCb l) : ∀ᶠ g in 𝓝 (1 : GQ l),
    AI.actW g (WittVector.teichmuller l x) - WittVector.teichmuller l x ∈
      Ideal.span {((l : ℕ) : Ainf l) ^ k} ⊔ Ideal.span {AI.ξ ^ n} := by
  obtain ⟨y, rfl⟩ : ∃ y, y ^ l ^ (k + n) = x := (bijective_iterateFrobenius (OCb l) l (k + n)).2 x
  filter_upwards [orbit_one AI (WittVector.teichmuller l y)] with g hg
  have h := SModEq.sub_mem.1 ((SModEq.sub_mem.2 hg).pow_pow_add_one
    (Ideal.mem_sup_left (Ideal.mem_span_singleton_self ((l : ℕ) : Ainf l))) (k + n))
  rw [map_pow, map_pow, ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
  exact Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_le_pow_right (Nat.le_succ _) h)
end GlobalTheory.ExpDef
