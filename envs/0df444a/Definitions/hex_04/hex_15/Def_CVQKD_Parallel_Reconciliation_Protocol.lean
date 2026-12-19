-- Prove2me | Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
-- name    : CVQKD_Parallel_Reconciliation_Protocol
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:22:23.884576+00:00
-- url     : https://prove2.me/theorems/0415c6dd-cc8c-58ac-9b78-283616f262e8
-- title:
--   CVQKD definitions for Parallel / Reconciliation / Protocol
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Reconciliation.Protocol` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The fixed-code, fixed-length pre-hashing protocol. The decoder cannot receive the verification seed: its guess is fixed from X,C0,HZ first. All public data-dependent messages are C0, the m-bit syndrome and the r-bit tag. The ready and accepted flags are fixed on the accepted branch. Specifically, it provides `Syndrome`, `binarySyndrome`, `rawGuessDiscreteMeasurableSpace`, `rawGuessMeasurableSpace`, `syndrome_card` (5 declarations in total).
--
--   Mathematically, these definitions belong to the parallel information reconciliation, verification tagging, and leftover-hashing privacy amplification layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Reconciliation.Protocol` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Reconciliation/Protocol.lean#L15-L34

import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-! The fixed-code, fixed-length pre-hashing protocol. The decoder cannot
receive the verification seed: its guess is fixed from X,C0,HZ first. All
public data-dependent messages are C0, the m-bit syndrome and the r-bit tag.
The ready and accepted flags are fixed on the accepted branch. -/
noncomputable section
open scoped BigOperators Classical Matrix
open MeasureTheory CVQKD.VirtualSymmetry
namespace CVQKD.Parallel.Reconciliation

abbrev Syndrome (m : ℕ) := Fin m → ZMod 2

/-- Successful guesses and decoder failure form a finite discrete register. -/
instance rawGuessMeasurableSpace (n : ℕ) : MeasurableSpace (Option (RawTargets n)) := ⊤

instance rawGuessDiscreteMeasurableSpace (n : ℕ) :
    DiscreteMeasurableSpace (Option (RawTargets n)) := ⟨fun _ => trivial⟩

/-- Every announced syndrome value is an m-bit binary vector. -/
theorem syndrome_card (m : ℕ) : Fintype.card (Syndrome m) = 2 ^ m := by
  simp [Syndrome]

/-- Literal multiplication HZ with the exact block-major 2n-bit target encoding. -/
def binarySyndrome (n m : ℕ) (hn : 4 ∣ n)
    (H : Matrix (Fin m) (Fin (2*n)) (ZMod 2)) (z : RawTargets n) : Syndrome m :=
  H.mulVec (fun j => if (rawTargetEquiv n hn z) j then 1 else 0)

end CVQKD.Parallel.Reconciliation


