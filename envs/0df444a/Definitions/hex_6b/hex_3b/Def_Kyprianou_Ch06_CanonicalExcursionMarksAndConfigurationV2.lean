-- Prove2me | Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
-- name    : Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T20:40:44.823333+00:00
-- url     : https://prove2.me/theorems/6b3b47c5-5b3f-534f-810c-fa02e6679815
-- title:
--   Canonical excursion marks and counting configuration (corrected Definitions 6.13–6.14)
-- statement:
--   Canonical excursion path relative to the running maximum at the left inverse epoch, stopped at its finite terminal record increment; extended depth, optional terminal height, trace sigma algebra on valid excursions and true counting measure over all positive inverse jumps before killing. An infinite terminal excursion is retained separately. The old defective indexed-excursion module is not imported.
-- source:
--   Kyprianou (2006), Definitions 6.13–6.14 and Theorem 6.15, pp. 154–157; corrected initial baseline and infinite-count convention.

import Mathlib.MeasureTheory.Measure.GiryMonad
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

noncomputable section

/-- Strict inverse of a nondecreasing right-continuous local clock. -/
def excursionInverseClockV2
    {Omega : Type} (L : NNReal → Omega → NNReal)
    (s : NNReal) (omega : Omega) : WithTop NNReal :=
  sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
    {t : NNReal | s < L t omega})

/-- Left inverse limit, with the initial convention zero. -/
def excursionInverseClockLeftV2
    {Omega : Type} (L : NNReal → Omega → NNReal)
    (s : NNReal) (omega : Omega) : WithTop NNReal :=
  if s = 0 then 0 else
    sSup ((fun u : NNReal => excursionInverseClockV2 L u omega) ''
      {u : NNReal | u < s})

/-- The disjoint-union sigma algebra on an optional measurable mark. -/
instance (priority := low) instMeasurableOptionExcursionV2
    {A : Type} [MeasurableSpace A] : MeasurableSpace (Option A) :=
  MeasurableSpace.comap (fun a : Option A =>
    match a with
    | some v => (Sum.inl v : A ⊕ Unit)
    | none => Sum.inr ()) inferInstance

/-- Canonical stopped path, positive lifetime, extended depth and optional
nonnegative terminal record increment. Infinite paths have no terminal mark. -/
abbrev ExcursionMarkDataV2 :=
  (NNReal → Real) × WithTop NNReal × ENNReal × Option NNReal

/-- The depth is the extended supremum of the negative interior values.
The path is constant after a finite terminal epoch, and its endpoint is
the increase of the running maximum at recovery (zero for a left-limit
contact). -/
def ValidExcursionMarkV2 (z : ExcursionMarkDataV2) : Prop :=
  (0 : WithTop NNReal) < z.2.1 ∧
  (∀ r : NNReal, 0 < r → (r : WithTop NNReal) < z.2.1 → z.1 r < 0) ∧
  (∀ r : NNReal, ContinuousWithinAt z.1 (Set.Ici r) r) ∧
  (∀ r : NNReal, 0 < r → ∃ y : Real,
    Tendsto z.1 (nhdsWithin r (Set.Iio r)) (nhds y)) ∧
  z.2.2.1 = ⨆ r : {r : NNReal // 0 < r ∧
    (r : WithTop NNReal) < z.2.1}, ENNReal.ofReal (-z.1 r.1) ∧
  (if z.2.1 = ⊤ then z.2.2.2 = none else
    let b := z.2.1.untopD 0
    0 ≤ z.1 b ∧ z.2.2.2 = some (z.1 b).toNNReal ∧
    ∀ r : NNReal, b ≤ r → z.1 r = z.1 b)

/-- The trace sigma algebra of the path coordinates and explicit marks
on genuine canonical excursions; no uncountable cylinder event is used
to assert measurability of the validity predicate. -/
def ExcursionMarkV2 := {z : ExcursionMarkDataV2 // ValidExcursionMarkV2 z}

instance : MeasurableSpace ExcursionMarkV2 :=
  MeasurableSpace.comap (fun z : ExcursionMarkV2 => z.val) inferInstance

def excursionLifetimeV2 (z : ExcursionMarkV2) : WithTop NNReal := z.val.2.1
def excursionDepthV2 (z : ExcursionMarkV2) : ENNReal := z.val.2.2.1
def excursionTerminalHeightV2 (z : ExcursionMarkV2) : Option NNReal := z.val.2.2.2

/-- Actual excursion data at a strict inverse-clock jump. Subtract M_a
rather than X_a; stop finite paths at their terminal record height. -/
noncomputable def indexedExcursionDataV2
    {Omega : Type} (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (s : NNReal) (omega : Omega) : Option ExcursionMarkDataV2 :=
  let a := excursionInverseClockLeftV2 L s omega
  let b := excursionInverseClockV2 L s omega
  if a < b then
    let start := a.untopD 0
    let life := if b = ⊤ then ⊤ else
      ((b.untopD 0 - start : NNReal) : WithTop NNReal)
    let baseline := runningMaximum X start omega
    let path : NNReal → Real := fun r =>
      if life ≠ ⊤ ∧ life.untopD 0 ≤ r then
        runningMaximum X (b.untopD 0) omega - baseline
      else X (start + r) omega - baseline
    let depth := ⨆ r : {r : NNReal // 0 < r ∧ (r : WithTop NNReal) < life},
      ENNReal.ofReal (-path r.1)
    some (path, life, depth, if life = ⊤ then none else
      some (path (life.untopD 0)).toNNReal)
  else none

/-- Lift only genuine excursion data to the canonical measurable mark type.
The theorem must establish validity simultaneously on all inverse jumps. -/
noncomputable def indexedExcursionV2
    {Omega : Type} (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (s : NNReal) (omega : Omega) : Option ExcursionMarkV2 := by
  classical
  exact (indexedExcursionDataV2 X L s omega).bind fun z =>
    if h : ValidExcursionMarkV2 z then some ⟨z,h⟩ else none

/-- Extended total local time, with infinity retained. -/
noncomputable def totalLocalTimeV2
    {Omega : Type} (L : NNReal → Omega → NNReal) (omega : Omega) :
    WithTop NNReal :=
  ⨆ t : NNReal, (L t omega : WithTop NNReal)

/-- Countable configuration as a genuine sum of unit point masses,
allowing infinite counts. Include all positive labels strictly before
total local time; the terminal mark is stored separately. -/
noncomputable def preterminalExcursionConfigurationV2
    {Omega : Type} (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (omega : Omega) : Measure (NNReal × ExcursionMarkV2) :=
  Measure.sum (fun a : {a : NNReal × ExcursionMarkV2 //
    0 < a.1 ∧ (a.1 : WithTop NNReal) < totalLocalTimeV2 L omega ∧
    indexedExcursionV2 X L a.1 omega = some a.2} => Measure.dirac a.val)

/-- Terminal excursion, with none denoting infinite total local time. -/
noncomputable def terminalExcursionV2
    {Omega : Type} (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (omega : Omega) : Option ExcursionMarkV2 :=
  let k := totalLocalTimeV2 L omega
  if k = ⊤ then none else indexedExcursionV2 X L (k.untopD 0) omega

end

end Kyprianou.Ch06


