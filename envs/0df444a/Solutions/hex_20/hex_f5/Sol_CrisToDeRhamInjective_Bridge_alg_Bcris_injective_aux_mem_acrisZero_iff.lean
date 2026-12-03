-- Prove2me | solution 1 for CrisToDeRhamInjective.Bridge.alg_Bcris_injective_aux.mem_acrisZero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:23:04.849683+00:00
-- url     : https://prove2.me/submissions/df014e50-257b-4802-b227-0b4fce9ae579

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_9c.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Comparison
import Definitions.hex_1a.hex_ec.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Envelope
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi



set_option autoImplicit false
open CrisToDeRhamInjective
noncomputable section
open CrisToDeRhamInjective.Bridge CrisToDeRhamInjective.Bridge.alg_Bcris_injective_aux
open Ideal Reformulated.AutPerF
universe u
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [IsDomain R] [ValuationRing R] [CharZero R] [IsAlgClosed (FractionRing R)]
namespace CrisToDeRhamInjective.Bridge.alg_Bcris_injective_aux
theorem _root_.solution (ϖ : PFlat p R) (x : AinfInv p R) :
    x ∈ acrisZero p R ↔ x ∈ dpSpan (AinfInv p R) (Ainf.xi ϖ) Set.univ := by
  constructor
  · intro hx
    have := AcrisZero.mem_span_gamma_xi ϖ hx
    rw [dpSpan, Set.image_univ]
    exact this
  · intro hx
    refine (show dpSpan (AinfInv p R) (Ainf.xi ϖ) Set.univ ≤
      Subalgebra.toSubmodule (acrisZero p R) from ?_) hx
    rw [dpSpan, Submodule.span_le]
    rintro _ ⟨m, -, rfl⟩
    exact (AcrisZero.gamma m (Ainf.xi ϖ) (Ainf.theta_xi ϖ)).2
end CrisToDeRhamInjective.Bridge.alg_Bcris_injective_aux
