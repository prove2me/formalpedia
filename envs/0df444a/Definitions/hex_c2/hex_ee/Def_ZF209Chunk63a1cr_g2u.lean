-- Prove2me | Definitions.hex_c2.hex_ee.Def_ZF209Chunk63a1cr_g2u
-- name    : ZF209Chunk63a1cr_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:04:28.920724+00:00
-- url     : https://prove2.me/theorems/c2eee9ac-146b-5f38-b6c2-309698b5867f
-- title:
--   ZF209Chunk63a1cr_g2u
-- statement:
--   ZF209Chunk63a1cr_g2u is the next piece after the ZF63A1B repair recut 63a1br in the Palomar ZF209 development (repair report wave6/zf209/report-zf63a1brepair.md Status COMPLETE; NEVER post burned 63a1b 70fb2793 run498 300s, NEVER post held 63a1c f862b3e3 as-is), with pred-only envelope public-importing only the published SERVER module Def_ZF209Chunk63a1br_g2u (PUBLISHED run502 1st poll, job 4aa031d0, tid 6d16b947-f986-574e-a606-c4fca6bc66ad, server sha dd82d157) plus Std. Gate order: 63a1a(PUBLISHED run495)->63a1br(PUBLISHED run502)->63a1cr->63a1dr... one step/run. Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent; maxRecDepth 100000 x1 kept per repair report); gate502 own olean-deleted rebuild EXIT0 Built Definitions.Def_ZF209Chunk63a1cr_g2u (1.0s) WALL 2.65s <=120s pinned v4.33.1 shared-cache zf209 sandbox (sandbox file byte-identical to staged handoff, sha asserted; bounded sandbox-clear wait), FULL64 recomputed fresh == repair metadata handoffs/zf209/ZF209Chunk63a1cr_g2u/metadata.json.

module

public import Definitions.hex_6d.hex_16.Def_ZF209Chunk63a1br_g2u
public import Std


set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section
section
/-! unit: M209.Startup.S020 (from ProofSources/M209/Startup/S020.lean) -/
section
set_option maxRecDepth 100000
namespace M209.Startup
open M6.Zip
theorem run0242 : run literal 128 c0242 = some c0243 := by decide +kernel


