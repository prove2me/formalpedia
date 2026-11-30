-- Prove2me | solution 1 for GlobalTheory.HenQ.Regroup.term_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:18:10.945975+00:00
-- url     : https://prove2.me/submissions/02c3cada-5173-429b-bd78-70caea5b86ab

import Mathlib
import Definitions.hex_e2.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaPair
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_e4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvOneSubBound
import Theorems.hex_d5.hex_da.Thm_GlobalTheory_HenQ_Regroup_mem_fin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Polynomial GlobalTheory.HenQ
noncomputable section
namespace GlobalTheory.HenQ.Regroup
open IsDedekindDomain NumberField in
private lemma one_le_ramificationIdx_mul_inertiaDeg_of_mem (E : Type) [Field E]
    [NumberField E] (p : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    {P : Ideal (NumberField.RingOfIntegers E)}
    (hP : P ∈ IsDedekindDomain.primesOverFinset p.asIdeal (NumberField.RingOfIntegers E)) :
    1 ≤ p.asIdeal.ramificationIdx' P * p.asIdeal.inertiaDeg' P := by
  haveI := p.isMaximal
  rw [IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot] at hP
  haveI : P.IsPrime := hP.1
  haveI : P.LiesOver p.asIdeal := hP.2
  exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver P p.ne_bot)
    (Ideal.inertiaDeg'_pos p.asIdeal P).ne')
end GlobalTheory.HenQ.Regroup
namespace GlobalTheory.HenQ.Regroup
end GlobalTheory.HenQ.Regroup
namespace GlobalTheory.HenQ.Regroup
end GlobalTheory.HenQ.Regroup
namespace GlobalTheory.HenQ.Regroup
end GlobalTheory.HenQ.Regroup
namespace GlobalTheory.HenQ.Regroup
end GlobalTheory.HenQ.Regroup
namespace GlobalTheory.HenQ.Regroup
end GlobalTheory.HenQ.Regroup
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.HenQ
noncomputable section
open GlobalTheory GlobalTheory.HenQ GlobalTheory.HenQ.Regroup
open IsDedekindDomain NumberField
namespace GlobalTheory.HenQ.Regroup
namespace _root_.GlobalTheory.HenQ.Regroup
theorem _root_.solution (E : Type) [Field E] [NumberField E]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E)) :
    (1 : ℕ) ≤
      (IsDedekindDomain.HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) v).asIdeal.ramificationIdx'
          v.asIdeal *
        (IsDedekindDomain.HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) v).asIdeal.inertiaDeg'
          v.asIdeal :=
  one_le_ramificationIdx_mul_inertiaDeg_of_mem E _ (_root_.GlobalTheory.HenQ.Regroup.mem_fin E v)
end _root_.GlobalTheory.HenQ.Regroup
end GlobalTheory.HenQ.Regroup
