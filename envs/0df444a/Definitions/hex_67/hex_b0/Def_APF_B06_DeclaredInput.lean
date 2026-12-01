-- Prove2me | Definitions.hex_67.hex_b0.Def_APF_B06_DeclaredInput
-- name    : APF_B06_DeclaredInput
-- status  : Definition
-- author  : @FiniteUniverse
-- created : 2026-10-06T20:54:27.907037+00:00
-- url     : https://prove2.me/theorems/67b0b53b-07e8-4fa1-b10e-c6f0ec36b828
-- title:
--   Declared input — B06 — Occupancy
-- statement:
--   **Declared input B06 · Occupancy · Foundation Inputs 2026-11-28.1**
--
--   The world is instantiated: distinctions are actually drawn, including irreducibly joint distinctions. For at least one actually instantiated irreducibly joint structural alignment o in its original context Gamma, let S be its entire nonempty carried family. In addition to the original held-family bound kappa_Gamma(S) <= C_Gamma, there exist a whole protocol p in the unchanged original joint class J_Gamma(S) and an original raw input x such that the same complete p belongs to Cont_Gamma(x). The original full task conditions, support, whole-resource accounting, calibration and context budget are retained. To draw a distinction is to keep its record: each distinction has one record, the same in every protocol, and a protocol draws the distinction exactly when it keeps that record. Every record a protocol keeps is the record of some tested distinction or family of tested distinctions, and is used for it. Every process pays epsilon for each record it keeps, and nothing else, where epsilon is positive and fixed by the context. In every context some protocol draws no distinction. The occupant draws exactly its family, and every part of that family is drawn alone by some protocol. A process that keeps no record costs nothing. A process that keeps no record changes nothing that is recorded.
--
--   **What this Lean definition covers.** The declaration below encodes the original occupied alignment, its held-family budget bound and the protocol and raw-input witness. It predates the record and process-bill clauses. Those clauses are part of the current input text above. The designated formal interface for this same B06 input’s occupied alignment and per-record price is [B06 occupancy and the price per kept record](https://prove2.me/theorems/858b4a87-e0b7-5b8b-9c46-3a0b5e97c48d) (`APFB06.OccupancyAndRecordBill`). It uses this node’s occupied-alignment predicate on the same continuation words, original joint class, calibrated resource and context budget as the price clause. Its price covers every word and counts each distinct kept record once. The interface covers these clauses only. The additional [B06 records needed to draw a distinction](https://prove2.me/theorems/786d1965-998c-50ab-bd22-aa18d77dd21a) interface (`APFB06.RecordServiceAndBill`) uses the same words and price, the common record assignment for each task, and the protocol that draws no tested distinction.
--
--   The author certified sentences 1–10 of the proposed form on November 27. Revision 2026-11-28.1 reads sentence 11 through what an earlier history recorded. Its formal reading carries the qualifications recorded in that revision.
-- source:
--   Current wording: APF Reconstruction Spine/FOUNDATION_INPUTS.json, revision 2026-11-28.1, SHA-256 4ef699503e98598357e5f143f7d0022e40121941678b9cd24052d47010709f80. Historical Lean definition: APF Reconstruction Spine/FOUNDATION_INPUTS.json; revision 2026-10-04.1; SHA-256 bb3b59f6011dd70c5d34c9c830ab65aad0a224b11e26d4d438c4e1ab2ad445c4; declared input B06. Formal B06 occupancy/price interface under this revision: 858b4a87-e0b7-5b8b-9c46-3a0b5e97c48d, APFB06.OccupancyAndRecordBill. Both checked projections preserve original data, from author-certified source SHA-256 7c1097d3c659c5e58c32ac781ace2503e8854fb2529e58e8da9cd1970ae298c2 and the November 28 narrowed form. Scoped B06 service, record price and empty-drawing clauses under this same revision: 786d1965-998c-50ab-bd22-aa18d77dd21a, APFB06.RecordServiceAndBill.

import Definitions.hex_46.hex_88.Def_APF_B01_DeclaredInput
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Basic

/-! B06 is exactly the amended ORIGINAL joint occupancy input.
This uses R1's exact B01 quotient definition, not a duplicate or alternate one.
The shared source correspondence binds J to the unchanged original joint class,
wholeResource/calibration to the same original complete process account, and
actualJoint to actual irreducibly joint alignments. Support/task metadata stays
in those original source referents; no generic JointService/SourceB06 is assumed.
No T, same-use boundary, qualified admission or all-protocol availability is added.
Source: Supplement v9.27:1824-1876; author B06 current_wording.
-/
set_option autoImplicit false
namespace APFB06

abbrev Task {X Q : Type*} (Cont : X → Q → Prop)
    (D : Set (APFB01.PhysicalState Cont → Bool)) :=
  {d : APFB01.PhysicalState Cont → Bool // d ∈ D}

/-- The original carrier and its entire finite active carried family.
The active clause is the definition of an alignment (P1:1831-1836),
not HeldSource membership-faithfulness or an additional physical law. -/
structure OriginalAlignment {X Q : Type*} (Cont : X → Q → Prop)
    (D : Set (APFB01.PhysicalState Cont → Bool)) where
  carrier : APFB01.PhysicalState Cont
  carried : Finset (Task Cont D)
  active : ∀ d ∈ carried, d.val carrier = true

noncomputable def originalCost
    {D P R : Type*} (J : Finset D → Set P)
    (wholeResource : P → R) (calibration : R → NNReal) (S : Finset D) : ENNReal :=
  sInf {c : ENNReal | ∃ p ∈ J S, (calibration (wholeResource p) : ENNReal) = c}

def AmendedB06_20260914
    {Context : Type*} {Raw FullProcess Resource : Context → Type*}
    (Cont : (g : Context) → Raw g → FullProcess g → Prop)
    (D : (g : Context) → Set (APFB01.PhysicalState (Cont g) → Bool))
    (protocols : (g : Context) → Set (FullProcess g))
    (J : (g : Context) → Finset (Task (Cont g) (D g)) → Set {p // p ∈ protocols g})
    (wholeResource : (g : Context) → {p // p ∈ protocols g} → Resource g)
    (calibration : (g : Context) → Resource g → NNReal)
    (C : Context → NNReal)
    (actualJoint : Set (Sigma fun g => OriginalAlignment (Cont g) (D g))) : Prop :=
  ∃ o : Sigma fun g => OriginalAlignment (Cont g) (D g),
    o ∈ actualJoint ∧ o.2.carried.Nonempty ∧
    originalCost (J o.1) (wholeResource o.1) (calibration o.1) o.2.carried ≤
      (C o.1 : ENNReal) ∧
    ∃ p : {p // p ∈ protocols o.1}, p ∈ J o.1 o.2.carried ∧
      ∃ x : Raw o.1, Cont o.1 x p.val

end APFB06


