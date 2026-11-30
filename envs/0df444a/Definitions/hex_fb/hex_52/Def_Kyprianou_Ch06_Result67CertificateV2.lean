-- Prove2me | Definitions.hex_fb.hex_52.Def_Kyprianou_Ch06_Result67CertificateV2
-- name    : Kyprianou_Ch06_Result67CertificateV2
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T20:48:47.386758+00:00
-- url     : https://prove2.me/theorems/fb520f0d-d70a-59bd-a438-f252dcf9c814
-- title:
--   Theorem 6.7: continuous local time or exponential marks (source and measurability correction) certificate
-- statement:
--   For a Lévy process adapted to a right-continuous filtration with future increments independent of the information at every earlier deterministic time, prove Theorem 6.7. First, existence and uniqueness up to positive deterministic scale of continuous F-adapted local time at its maximum is equivalent to regularity of zero for [0,∞). Second, in the irregular case, construct an independent extension with arbitrary-rate iid exponential marks at successive discrete maximum contacts, and a suitably enlarged filtration that makes the cumulative marked clock admissible. The compatibility assumptions on the given F exclude anticipative or trivial filtrations which cannot support the original path and its adapted local time. The completed original filtration and an explicit completed marked extension preserve the original process, reveal only used marks, and retain independent future increments.
-- source:
--   Kyprianou (2006), Theorem 6.7(i)–(ii), printed pp. 144–145; two-up PDF pp. 77–78.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

def certificate_result_6_7_v2 : Prop := ∀
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}),
    ((∃ L : NNReal → Omega → NNReal,
      IsContinuousLocalTimeAtMaximum P F X L ∧
      ∀ L' : NNReal → Omega → NNReal,
        IsContinuousLocalTimeAtMaximum P F X L' →
        ∃ c : Real, 0 < c ∧
          ∀ᵐ omega ∂P, ∀ t : NNReal,
            (L' t omega : Real) = c * (L t omega : Real)) ↔
      IsRegularFor P X 0 (Set.Ici 0)) ∧
    ((IsIrregularFor P X 0 (Set.Ici 0)) →
      ∀ lambda : Real, 0 < lambda →
        ∃ (OmegaExt : Type) (mExt : MeasurableSpace OmegaExt),
          letI : MeasurableSpace OmegaExt := mExt
          ∃ (Q : Measure OmegaExt) (pi : OmegaExt → Omega)
            (marks : Nat → OmegaExt → NNReal)
            (Fext : NNReal → MeasurableSpace OmegaExt)
            (n : NNReal → Omega → Nat)
            (L : NNReal → OmegaExt → NNReal),
            IsProbabilityMeasure Q ∧ Measurable pi ∧ Measure.map pi Q = P ∧
            (∀ i, Measurable (marks i)) ∧
            IsFiltration Fext ∧ IsRightContinuousFiltration Fext ∧
            (∀ (t : NNReal) (B : Set OmegaExt), Q B = 0 →
              @MeasurableSet OmegaExt (Fext t) B) ∧
            (∀ (t : NNReal) (B : Set Omega), @MeasurableSet Omega (F t) B →
              @MeasurableSet OmegaExt (Fext t) (pi ⁻¹' B)) ∧
            (∀ t, @Measurable Omega Nat (F t) inferInstance (n t)) ∧
            (∀ᵐ z ∂Q, ∀ t : NNReal,
              L t z = ∑ i ∈ Finset.range (n t (pi z) + 1), marks i z) ∧
            (∀ᵐ omega ∂P, ∀ t : NNReal,
              Set.Finite {s : NNReal | 0 < s ∧ s ≤ t ∧
                X s omega = runningMaximum X s omega}) ∧
            (∀ᵐ omega ∂P, ∀ t : NNReal,
              n t omega = ({s : NNReal | 0 < s ∧ s ≤ t ∧
                X s omega = runningMaximum X s omega}).ncard) ∧
            (∀ (i : Nat) (t : NNReal),
              Q {z | t < marks i z} =
                ENNReal.ofReal (Real.exp (-lambda * (t : Real)))) ∧
            (∀ (k : Nat) (A : Fin k → Set NNReal),
              (∀ i, MeasurableSet (A i)) →
              Q {z | ∀ i : Fin k, marks i z ∈ A i} =
                ∏ i : Fin k, Q {z | marks i z ∈ A i}) ∧
            (∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega),
              (∀ i, MeasurableSet (A i)) → MeasurableSet B →
              Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} =
                P B * Q {z | ∀ i : Fin k, marks i z ∈ A i}) ∧
            (∀ (t : NNReal) (i : Nat) (A : Set NNReal), MeasurableSet A →
              @MeasurableSet OmegaExt (Fext t)
                {z | i ≤ n t (pi z) ∧ marks i z ∈ A}) ∧
            (∀ (t : NNReal) (j k : Nat) (A : Fin k → Set NNReal)
              (B : Set OmegaExt), (∀ i, MeasurableSet (A i)) →
              @MeasurableSet OmegaExt (Fext t) B →
              Q {z | z ∈ B ∧ n t (pi z) = j ∧
                (∀ i : Fin k, marks (j + 1 + i) z ∈ A i)} =
                Q {z | z ∈ B ∧ n t (pi z) = j} *
                  ∏ i : Fin k, Q {z | marks i z ∈ A i}) ∧
            (∀ (t : NNReal) (k : Nat) (times : Fin k → NNReal)
              (A : Fin k → Set Real) (B : Set OmegaExt),
              (∀ i, MeasurableSet (A i)) → @MeasurableSet OmegaExt (Fext t) B →
              Q {z | z ∈ B ∧ (∀ i : Fin k,
                X (t + times i) (pi z) - X t (pi z) ∈ A i)} =
                Q B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) ∧
            IsAdmissibleLocalTimeAtMaximum Q Fext
              (fun t z => X t (pi z)) L)

end Kyprianou.Ch06


