-- Prove2me | Definitions.hex_85.hex_8b.Def_APFB06_RecordBill
-- name    : APFB06_RecordBill
-- status  : Definition
-- author  : @FiniteUniverse
-- created : 2026-12-01T01:33:08.880138+00:00
-- url     : https://prove2.me/theorems/858b4a87-e0b7-5b8b-9c46-3a0b5e97c48d
-- title:
--   B06 occupancy and the price per kept record
-- statement:
--   In each starting context there is a positive price for one record. Every complete process pays that price times the number of distinct records its fragments keep. A record kept by two fragments is counted once. The original occupied alignment, joint protocol and raw-input witness use the same words, calibrated resource and context budget.
--
--   The two definitions expose the price clause and the combined occupancy-and-price part of declared B06 in Foundation Inputs 2026-11-28.1. The price applies to all words. No assertion about how a process changes a recorded distinction is needed here.
-- source:
--   APF Reconstruction Spine/FOUNDATION_INPUTS.json, B06, revision 2026-11-28.1 (sha256 4ef699503e98598357e5f143f7d0022e40121941678b9cd24052d47010709f80). Author-certified sentences 1–10, 2026-11-27; this interface uses the original occupancy clauses and sentence 7. Process-bill source sha256 7c1097d3c659c5e58c32ac781ace2503e8854fb2529e58e8da9cd1970ae298c2. Narrowed source sha256 4d9fe2a7a9e290ea892962661dadc4516396c7a811600b7b3deee0b8490a7b13.

import Definitions.hex_f6.hex_cb.Def_APFPaper1_KeptByFragments
import Definitions.hex_67.hex_b0.Def_APF_B06_DeclaredInput

/-! Sentence 7 of Foundation Inputs 2026-11-28.1, B06. The tariff uses each
complete word's resource and the original calibration of its starting context.
The shared fragment ledger counts a record once, including across fragments.
This predicate names the price clause alone. -/
set_option autoImplicit false

namespace APFB06
open APFPaper1.Continuation

def RecordBill {Context : Type*} {Frag : Context → Context → Type*}
    {R Record : Context → Type*} [∀ g, DecidableEq (Record g)]
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal)
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (epsilon : Context → ℝ) : Prop :=
  ∀ g, 0 < epsilon g ∧ ∀ w : WordFrom Frag g,
    (calibration g (resource g w) : ℝ) =
      epsilon g * ((keptByFragments keptFrag g w.2).card : ℝ)

/-- The occupied-alignment and price clauses of the same declared B06 input
in revision 2026-11-28.1. The source's original joint class, witnessed
protocol, resource, calibration and capacity use the same complete words as
the record bill. This interface has no clause about changes to recorded facts. -/
def OccupancyAndRecordBill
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
    (epsilon : Context → ℝ) : Prop :=
  AmendedB06_20260914 (Cont step resource calibration C) D protocols J
    (fun g p => resource g p.val) calibration C actualJoint ∧
    RecordBill resource calibration keptFrag epsilon

end APFB06


