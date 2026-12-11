-- Prove2me | Definitions.hex_f3.hex_c0.Def_ZF209Chunk63a1hr_g2u
-- name    : ZF209Chunk63a1hr_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:15:50.612823+00:00
-- url     : https://prove2.me/theorems/f3c0cae8-268f-53f4-8203-669174f76f99
-- title:
--   ZF209Chunk63a1hr_g2u
-- statement:
--   ZF209Chunk63a1hr_g2u is the 63a1h repoint piece (L1 -> 63a1gr) in the Palomar ZF209 development, body byte-identical to held 63a1h (229B body sha 1e5cbcea) with pred-only envelope mirroring 63a1gr exactly except sole-L1 pred 63a1fr->63a1gr; NEVER post held 63a1h 64f1df31 as-is, NEVER post burned 63a1b 70fb2793 run498, NEVER post held 63a1c f862b3e3 / held 63a1d 554616dc / held 63a1e 62f84fe8 / held 63a1f eae9b07f / held 63a1g d02f5696 as-is. Sole L1 public-imports the published SERVER module Definitions.Def_ZF209Chunk63a1gr_g2u (PUBLISHED run507 1st poll, job 1fbb0324, tid 18ce397a-2774-5feb-b604-a6adbb194ee4, server sha f2035a95 == posted) plus Std. Gate order: 63a1a(PUBLISHED run495)->63a1br(PUBLISHED run502)->63a1cr(PUBLISHED run503)->63a1dr(PUBLISHED run504)->63a1er(PUBLISHED run505)->63a1fr(PUBLISHED run506)->63a1gr(PUBLISHED run507)->63a1hr... one step/run. Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent; maxRecDepth 100000 x1 kept per repair report); gate507 own olean-deleted rebuild EXIT0 Built Definitions.Def_ZF209Chunk63a1hr_g2u (3.3s) WALL 4.40s <=120s pinned v4.33.1 shared-cache zf209 sandbox (sandbox file byte-identical to staged repoint, sha asserted; scoped sandbox-clear bounded wait 10s for unrelated 64crr lean), FULL64 recomputed fresh == metadata handoffs/zf209/ZF209Chunk63a1hr_g2u/metadata.json (8f1ab565).

module

public import Definitions.hex_18.hex_ce.Def_ZF209Chunk63a1gr_g2u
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
theorem run0247 : run literal 128 c0247 = some c0248 := by decide +kernel


