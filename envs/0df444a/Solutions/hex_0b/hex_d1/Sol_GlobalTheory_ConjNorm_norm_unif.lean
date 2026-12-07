-- Prove2me | solution 1 for GlobalTheory.ConjNorm.norm_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:02:59.75267+00:00
-- url     : https://prove2.me/submissions/fbdaa7ef-aa69-45c4-afc9-59c5264eeb36

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjCongr
import Definitions.hex_ea.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnramifiedPeriodAinfUnit
import Definitions.hex_2b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyClosureHomTiltField
import Definitions.hex_87.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDvdNorm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dc.hex_d5.Thm_GlobalTheory_AinfK_exists_thetaW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.BKReal Formalism.BasicNotions.Examples₂.LB
open scoped Formalism.Per
open GlobalTheory GlobalTheory.ConjNorm
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
namespace GlobalTheory.ConjNorm
theorem _root_.solution {π : ↥(OL K)} (hπ : Irreducible π) :
    ∃ u : W0 K, IsUnit u ∧ Algebra.norm (W0 K) π = (l : W0 K) * u := by
  haveI : FaithfulSMul (W0 K) ↥(OL K) := (faithfulSMul_iff_algebraMap_injective _ _).2 (thetaW_injective K)
  haveI : CharZero (W0 K) := (algebraMap (W0 K) ↥(OL K)).charZero
  let P := IsLocalRing.maximalIdeal ↥(OL K)
  let p := IsLocalRing.maximalIdeal (W0 K)
  haveI hlo : P.LiesOver p := by
    constructor
    have : (P.under (W0 K)).IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
    exact (IsLocalRing.eq_maximalIdeal this).symm
  have hrel := Ideal.relNorm_eq_pow_of_isMaximal P p
  have hf : P.inertiaDeg (W0 K) = 1 := by
    rw [Ideal.inertiaDeg_eq_of_isMaximal p P]
    letI := Ideal.Quotient.field p
    letI := Ideal.Quotient.field P
    refine Algebra.finrank_eq_one_iff_bijective_algebraMap.2 ⟨RingHom.injective _, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨w, hw⟩ := exists_thetaW (card_res K) x
    exact ⟨Ideal.Quotient.mk _ w, hw⟩
  have hP : P = Ideal.span {π} := hπ.maximalIdeal_eq
  have hp : p = Ideal.span {(l : W0 K)} := (WittVector.irreducible l).maximalIdeal_eq
  rw [hf, pow_one, hP, Ideal.relNorm_singleton, hp, Algebra.intNorm_eq_norm] at hrel
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hrel.symm
  exact ⟨u, u.isUnit, hu.symm⟩
end GlobalTheory.ConjNorm
