-- Prove2me | Definitions.hex_78.hex_6d.Def_APFB06_RecordServiceAndBill
-- name    : APFB06_RecordServiceAndBill
-- status  : Definition
-- author  : @FiniteUniverse
-- created : 2026-12-01T01:46:16.430563+00:00
-- url     : https://prove2.me/theorems/786d1965-998c-50ab-bd22-aa18d77dd21a
-- title:
--   B06 records needed to draw a distinction
-- statement:
--   For each original distinction, the protocols that draw it are exactly those that keep its assigned set of records. In each context some protocol draws none of the tested distinctions. The assignments and the empty-drawing witness refer to the same words, maintained records, and sufficient and actually used supports as the B06 occupancy and price interface.
--
--   This is the part of current B06 needed to price a singleton. A distinction’s assigned records form a set. The later history clause is outside this definition.
-- source:
--   Foundation Inputs 2026-11-28.1, SHA256 4ef699503e98598357e5f143f7d0022e40121941678b9cd24052d47010709f80. B06 certified process form 7c1097d3c659c5e58c32ac781ace2503e8854fb2529e58e8da9cd1970ae298c2, with the same clauses in the November 28 narrowed form 4d9fe2a7a9e290ea892962661dadc4516396c7a811600b7b3deee0b8490a7b13. Paper 1 Supplement v9.28, physical distinctions and tested tasks, lines 1744–1767.

import Definitions.hex_85.hex_8b.Def_APFB06_RecordBill

/-! The record assignment and the protocol drawing no tested distinction, on the
same words as B06 occupancy and price. These are the certified per-context
clauses of the November 28 basis needed for positive singleton cost. -/
set_option autoImplicit false
namespace APFB06
open APFPaper1.Continuation

def RecordServiceAndBill
    {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
    [∀ g, DecidableEq (Record g)]
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
    (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) →
      Set {p // p ∈ protocols g})
    (actualJoint : Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      Task (Cont step resource calibration C g) (D g) → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
    (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop)
    (epsilon : Context → ℝ) : Prop :=
  OccupancyAndRecordBill step resource calibration C D protocols J actualJoint keptFrag epsilon ∧
  ∀ g, let maintained := fun q : {p // p ∈ protocols g} =>
          (↑(keptByFragments keptFrag g q.val.2) : Set (Record g))
       let draws := fun q d => ∃ s : Set (Record g),
          s ⊆ maintained q ∧ sufficient g q s d ∧ usesToRealize g q d s
       (∃ recordOf : Task (Cont step resource calibration C g) (D g) → Set (Record g),
          ∀ q d, draws q d ↔ recordOf d ⊆ maintained q) ∧
       ∃ q0, ∀ d, tested g d → ¬ draws q0 d

end APFB06


