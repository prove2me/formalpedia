-- Prove2me | Definitions.hex_87.hex_4e.Def_ZF209Chunk63a1er_g2u
-- name    : ZF209Chunk63a1er_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:07:43.504453+00:00
-- url     : https://prove2.me/theorems/874e2f52-50a9-5ad5-92ea-afe2dbc82267
-- title:
--   ZF209Chunk63a1er_g2u
-- statement:
--   ZF209Chunk63a1er_g2u is the next piece after ZF209Chunk63a1dr_g2u in the Palomar ZF209 development (repair report wave6/zf209/report-zf63a1brepair.md Status COMPLETE + repair addenda repointing 63a1e L1 to 63a1dr; NEVER post burned 63a1b 70fb2793 run498 300s, NEVER post held 63a1c f862b3e3 or held 63a1d 554616dc as-is, NEVER post held 63a1e 62f84fe8 as-is), with pred-only envelope public-importing only the published SERVER module Def_ZF209Chunk63a1dr_g2u (sole L1; PUBLISHED run504 1st poll, job 9e23bf64, tid 620f8d54-5756-5794-8d03-14fa8ace85a5, server sha 019b7dc0) plus Std. Gate order: 63a1a(PUBLISHED run495)->63a1br(PUBLISHED run502)->63a1cr(PUBLISHED run503)->63a1dr(PUBLISHED run504)->63a1er... one step/run. Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent; maxRecDepth 100000 x1 kept per repair report); gate504 own olean-deleted rebuild EXIT0 Built Definitions.Def_ZF209Chunk63a1er_g2u (2.4s) WALL 3.21s <=120s pinned v4.33.1 shared-cache zf209 sandbox (sandbox file byte-identical to staged handoff, sha asserted; bounded sandbox-clear wait 20s), FULL64 recomputed fresh == repair metadata handoffs/zf209/ZF209Chunk63a1er_g2u/metadata.json.

module

public import Definitions.hex_62.hex_0f.Def_ZF209Chunk63a1dr_g2u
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
theorem run0244 : run literal 128 c0244 = some c0245 := by decide +kernel


