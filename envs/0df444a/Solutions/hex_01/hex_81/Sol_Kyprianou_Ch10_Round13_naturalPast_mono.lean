-- Prove2me | solution 1 for Kyprianou.Ch10.Round13.naturalPast_mono
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T23:30:23.841908+00:00
-- url     : https://prove2.me/submissions/1caf0ab9-f012-40e4-a5de-e9a08a2ce800

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
-- CARD-PREAMBLE-END

/-- The natural past of a path is increasing in time: if a set of outcomes is
measurable for the history up to `s`, it is measurable for the history up to
any `t ≥ s`.

This is the monotonicity that the `filtration_increases` field of
`Conditioning.CandidateLaw` needs, and it is a statement about measurable
spaces only: the natural past at `s` is the comap of the path map into the
product sigma-algebra on the functions from the window `[0, s]` to the mass,
and the restriction map between the two function spaces is measurable because
the preimage of a cylinder is a cylinder.

No hypothesis on the path is used: the statement is about the measurable
spaces alone, so it is available to every card that builds a candidate
law with the natural past filtration. -/
theorem solution :
    ∀ {Ω : Type} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω)
      {s t : Kyprianou.Ch10.Time}, s ≤ t →
      Kyprianou.Ch10.naturalPast Y s ≤ Kyprianou.Ch10.naturalPast Y t := by
  intro Ω _ Y s t hst
  intro A hA
  unfold Kyprianou.Ch10.naturalPast at hA
  rcases (MeasurableSpace.measurableSet_comap
    (m := (inferInstance : MeasurableSpace
      ({u : Kyprianou.Ch10.Time // u ≤ s} → Kyprianou.Ch10.Mass)))).mp hA with
    ⟨B, hB, hAB⟩
  let R : ({u : Kyprianou.Ch10.Time // u ≤ t} → Kyprianou.Ch10.Mass) →
            ({u : Kyprianou.Ch10.Time // u ≤ s} → Kyprianou.Ch10.Mass) :=
    fun f u => f ⟨u.1, le_trans u.2 hst⟩
  have hR : Measurable R := by
    rw [measurable_pi_iff]
    intro u
    exact measurable_pi_apply (⟨u.1, le_trans u.2 hst⟩ : {u : Kyprianou.Ch10.Time // u ≤ t})
  unfold Kyprianou.Ch10.naturalPast
  show ∃ B' : Set ({u : Kyprianou.Ch10.Time // u ≤ t} → Kyprianou.Ch10.Mass),
    MeasurableSet B' ∧
      (fun ω : Ω => fun u : {u : Kyprianou.Ch10.Time // u ≤ t} =>
        Y.process u.1 ω) ⁻¹' B' = A
  refine ⟨R ⁻¹' B, MeasurableSet.preimage hB hR, ?_⟩
  have hg : (R ∘ (fun ω : Ω => fun u : {u : Kyprianou.Ch10.Time // u ≤ t} =>
        Y.process u.1 ω)) =
      (fun ω : Ω => fun u : {u : Kyprianou.Ch10.Time // u ≤ s} => Y.process u.1 ω) := by
    funext ω
    funext u
    rfl
  calc
    (fun ω : Ω => fun u : {u : Kyprianou.Ch10.Time // u ≤ t} => Y.process u.1 ω) ⁻¹'
        (R ⁻¹' B)
        = (R ∘ (fun ω : Ω => fun u : {u : Kyprianou.Ch10.Time // u ≤ t} =>
            Y.process u.1 ω)) ⁻¹' B := rfl
    _ = (fun ω : Ω => fun u : {u : Kyprianou.Ch10.Time // u ≤ s} =>
          Y.process u.1 ω) ⁻¹' B := by
            rw [hg]
    _ = A := hAB
