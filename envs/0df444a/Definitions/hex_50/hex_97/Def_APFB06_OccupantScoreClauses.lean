-- Prove2me | Definitions.hex_50.hex_97.Def_APFB06_OccupantScoreClauses
-- name    : APFB06_OccupantScoreClauses
-- status  : Definition
-- author  : @FiniteUniverse
-- created : 2026-12-02T00:57:54.716823+00:00
-- url     : https://prove2.me/theorems/5097328d-cff2-5c83-b996-b3c5f98234b5
-- title:
--   The B06 clauses for an occupant’s record score
-- statement:
--   The B06 clauses used for the finite record score bind one actual occupant, its whole joint protocol and an original input admitting that protocol. The same protocol draws the entire carried family and no other tested distinction. Every subfamily has an exact drawer. In each context the original drawing and record-need clauses use the same kept sets, and each complete word pays the existing positive tariff for its own kept records.
-- source:
--   APF Reconstruction Spine, FOUNDATION_INPUTS 2026-11-28.1, B06, SHA256 4ef699503e98598357e5f143f7d0022e40121941678b9cd24052d47010709f80. Occupancy, record service, complete-word price and exact subfamily drawing are projected on the original data from the author-designated narrow process form, source SHA256 4d9fe2a7a9e290ea892962661dadc4516396c7a811600b7b3deee0b8490a7b13. Checked projection APFB06.ScoreBinding.of_current_narrow, source SHA256 c4855bb97091b4b8c4deb5bd046cd2c423c0f653bb4b16c5c9e04c63f4362f0f.

import Definitions.hex_85.hex_8b.Def_APFB06_RecordBill
import Definitions.hex_da.hex_89.Def_APFB06_ExtensionalJoint

/-! The parts of the certified B06 process form used for the original
occupant's record score. The claimant of an admission and the drawer of the
whole family are the same protocol. Price is the existing Foundation tariff. -/
set_option autoImplicit false

namespace APFB06
open APFPaper1.Continuation

def OccupantScoreClauses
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
  let kept := fun g (p : {q // q ∈ protocols g}) =>
    (↑(keptByFragments keptFrag g p.val.2) : Set (Record g))
  let serves := fun g => Serves (kept g) (sufficient g) (usesToRealize g)
  let draws := fun g p d => ∃ s : Set (Record g),
    s ⊆ kept g p ∧ sufficient g p s d ∧ usesToRealize g p d s
  let exactFamily := fun g p (S : Finset (Task (Cont step resource calibration C g) (D g))) =>
    serves g p S ∧ ∀ d, tested g d → draws g p d → d ∈ S
  (∃ o : Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g),
    o ∈ actualJoint ∧ o.2.carried.Nonempty ∧
    originalCost (J o.1) (fun p : {p // p ∈ protocols o.1} => resource o.1 p.val)
      (calibration o.1) o.2.carried ≤ (C o.1 : ENNReal) ∧
    ∃ p : {q // q ∈ protocols o.1}, p ∈ J o.1 o.2.carried ∧
      (∃ x : Raw o.1, Cont step resource calibration C o.1 x p.val) ∧
      exactFamily o.1 p o.2.carried ∧
      ∀ S ⊆ o.2.carried, ∃ q, exactFamily o.1 q S) ∧
  (∀ g, (∃ recordOf : Task (Cont step resource calibration C g) (D g) → Set (Record g),
    ∀ p d, draws g p d ↔ recordOf d ⊆ kept g p) ∧
    ∀ p r, r ∈ kept g p → ∃ S : Finset (Task (Cont step resource calibration C g) (D g)),
      S.Nonempty ∧ (∀ d ∈ S, tested g d) ∧ serves g p S ∧
      ∀ q, serves g q S → r ∈ kept g q) ∧
  RecordBill resource calibration keptFrag epsilon

end APFB06


