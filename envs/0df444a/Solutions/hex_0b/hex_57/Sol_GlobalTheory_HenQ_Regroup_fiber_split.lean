-- Prove2me | solution 1 for GlobalTheory.HenQ.Regroup.fiber_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:22:00.075731+00:00
-- url     : https://prove2.me/submissions/2d981477-45da-4f65-add4-10532b90d377

import Mathlib
import Definitions.hex_e2.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaPair
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_e4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvOneSubBound
import Theorems.hex_d5.hex_da.Thm_GlobalTheory_HenQ_Regroup_mem_fin
import Theorems.hex_06.hex_3c.Thm_GlobalTheory_HenQ_Regroup_sum_eq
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
open IsDedekindDomain NumberField in
private lemma card_le_sum_ramificationIdx_mul_inertiaDeg_le_two (E : Type) [Field E]
    [NumberField E] (hE : Module.finrank ℚ E = 2)
    (p : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (T : Finset (Ideal (NumberField.RingOfIntegers E)))
    (hT : T ⊆ IsDedekindDomain.primesOverFinset p.asIdeal (NumberField.RingOfIntegers E)) :
    T.card ≤ ∑ P ∈ T, p.asIdeal.ramificationIdx' P * p.asIdeal.inertiaDeg' P ∧
      ∑ P ∈ T, p.asIdeal.ramificationIdx' P * p.asIdeal.inertiaDeg' P ≤ 2 := by
  constructor
  · rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun P hP =>
      one_le_ramificationIdx_mul_inertiaDeg_of_mem E p (hT hP)
  · calc ∑ P ∈ T, p.asIdeal.ramificationIdx' P * p.asIdeal.inertiaDeg' P
        ≤ ∑ P ∈ IsDedekindDomain.primesOverFinset p.asIdeal (NumberField.RingOfIntegers E),
            p.asIdeal.ramificationIdx' P * p.asIdeal.inertiaDeg' P :=
          Finset.sum_le_sum_of_subset hT
      _ = 2 := _root_.GlobalTheory.HenQ.Regroup.sum_eq E hE p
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
    (hE : Module.finrank ℚ E = (2 : ℕ))
    (w w' v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E))
    (hw' : IsDedekindDomain.HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) w' =
        IsDedekindDomain.HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) w)
    (hv : IsDedekindDomain.HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) v =
        IsDedekindDomain.HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) w)
    (hne : w' ≠ w) : v = w ∨ v = w' := by
  by_contra hcon
  push_neg at hcon
  have h1 : w.asIdeal ≠ w'.asIdeal := fun he => hne (HeightOneSpectrum.ext he).symm
  have h2 : w.asIdeal ≠ v.asIdeal := fun he => hcon.1 (HeightOneSpectrum.ext he).symm
  have h3 : w'.asIdeal ≠ v.asIdeal := fun he => hcon.2 (HeightOneSpectrum.ext he).symm
  have mw := _root_.GlobalTheory.HenQ.Regroup.mem_fin E w
  have mw' := _root_.GlobalTheory.HenQ.Regroup.mem_fin E w'
  have mv := _root_.GlobalTheory.HenQ.Regroup.mem_fin E v
  rw [hw'] at mw'
  rw [hv] at mv
  have hsub : ({w.asIdeal, w'.asIdeal, v.asIdeal} : Finset (Ideal (NumberField.RingOfIntegers E))) ⊆
      IsDedekindDomain.primesOverFinset
        (HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) w).asIdeal
        (NumberField.RingOfIntegers E) := by
    intro P hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl
    · exact mw
    · exact mw'
    · exact mv
  have hb := card_le_sum_ramificationIdx_mul_inertiaDeg_le_two E hE _ _ hsub
  have hcard :
      ({w.asIdeal, w'.asIdeal, v.asIdeal} : Finset (Ideal (NumberField.RingOfIntegers E))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
  omega
end _root_.GlobalTheory.HenQ.Regroup
end GlobalTheory.HenQ.Regroup
