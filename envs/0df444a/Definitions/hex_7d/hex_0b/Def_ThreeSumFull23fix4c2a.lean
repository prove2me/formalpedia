-- Prove2me | Definitions.hex_7d.hex_0b.Def_ThreeSumFull23fix4c2a
-- name    : ThreeSumFull23fix4c2a
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:37:45.653277+00:00
-- url     : https://prove2.me/theorems/7d0ba28b-9f8f-52ce-a946-70e4fe8b2f20
-- title:
--   ThreeSumFull23fix4c2a
-- statement:
--   ThreeSumFull23fix4c2a is the first finer-recut piece of burned 23fix4c2 in the ThreeSum development, importing the published server module Definitions.Def_ThreeSumFull23fix4c1 (L1 SERVER-module rule; PUBLISHED run481, tid 43313912, server sha a7466e14) then the c1-published Mathlib sub-imports verbatim. It carries header_kept only, properly closed (end namespace + bare end; the missing-end anomaly of burned c2 fixed), per keeper report-23fix4c2recut.md Status: COMPLETE (diagnosis: burned c2 FAILED REPL-parse empty stdout/stderr, monolith+missing-end triggers; recut c2a-c2e+d1-repointed staged EXIT0, concat fidelity asserted). Formalization Note: Definitions-chunk submission; sole predecessor is SERVER Def_ThreeSumFull23fix4c1; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats absent; c2a carries no heartbeat line, removal-first n/a); gate490 own olean-deleted rebuild EXIT0 Built Definitions.Def_ThreeSumFull23fix4c2a (2.0s) WALL 5.60s <=120s pinned v4.33.1 shared-cache threesum sandbox (sandbox file byte-identical to staged piece, sha asserted), FULL64 recomputed fresh == keeper metadata (857ecb7d..., 989B). NEVER post burned c2 66e2121a bytes.

import Definitions.hex_43.hex_31.Def_ThreeSumFull23fix4c1
import Mathlib
import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Lemmas
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.FieldTheory.Finite.GaloisField


set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightExtensionQuotientPredicate (from Submission/Submission/ThreeSum/LightExtensionQuotientPredicate.lean) -/

namespace ThreeSum.LightExtensionQuotientPredicate
open Light
variable {lim : Limits} {P : Program} {depth : ℕ}

theorem header_kept {C : Layout} {μ ν : ℕ → ℤ} {ctx keep : ℕ}
    (H : Seg μ ctx (header C)) (hctx : ctx+10≤ keep) (hkeep : Kept μ ν keep) :
    Seg ν ctx (header C) := by
  intro i hi
  have hi' : i<10 := by simpa [header] using hi
  rw [hkeep _ (by omega)]
  exact H i hi


end ThreeSum.LightExtensionQuotientPredicate
end


