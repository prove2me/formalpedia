-- Prove2me | Definitions.hex_7a.hex_86.Def_ZF209Chunk63a1kr_g2u
-- name    : ZF209Chunk63a1kr_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:27:30.132032+00:00
-- url     : https://prove2.me/theorems/7a86a07e-3d53-5a83-93fe-5b1a9e4ffb2a
-- title:
--   ZF209Chunk63a1kr_g2u
-- statement:
--   ZF209Chunk63a1kr_g2u is the 63a1k repoint piece (L1 -> 63a1jr) in the Palomar ZF209 development, body byte-identical to held 63a1k (229B body sha 1fce75cd) with pred-only envelope mirroring 63a1jr exactly except sole-L1 pred 63a1ir->63a1jr; NEVER post held 63a1k 4c789716 as-is, NEVER post held 63a1j 7518c996 as-is, NEVER post held 63a1i 26318264 as-is, NEVER post held 63a1h 64f1df31 as-is, NEVER post burned 63a1b 70fb2793 run498, NEVER post held 63a1c f862b3e3 / held 63a1d 554616dc / held 63a1e 62f84fe8 / held 63a1f eae9b07f / held 63a1g d02f5696 as-is. Sole L1 public-imports the published SERVER module Definitions.Def_ZF209Chunk63a1jr_g2u (PUBLISHED run510 1st poll, job 89d47f06, tid 83307f6e-96ca-54f0-8aa6-1a39fefd5e06, server sha 50022bc1 == posted) plus Std. Gate order: 63a1a(PUBLISHED run495)->63a1br(PUBLISHED run502)->63a1cr(PUBLISHED run503)->63a1dr(PUBLISHED run504)->63a1er(PUBLISHED run505)->63a1fr(PUBLISHED run506)->63a1gr(PUBLISHED run507)->63a1hr(PUBLISHED run508)->63a1ir(PUBLISHED run509)->63a1jr(PUBLISHED run510)->63a1kr... one step/run. Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent; maxRecDepth 100000 x1 kept per repair report, distinct from burned 63a1b 70fb2793); gate510 own olean-deleted rebuild EXIT0 Built Definitions.Def_ZF209Chunk63a1kr_g2u (1.9s) WALL 2.51s <=120s pinned v4.33.1 shared-cache zf209 sandbox (sandbox file byte-identical to staged repoint, sha asserted; sandbox-clear 0s cwd-scoped pgrep first), FULL64 recomputed fresh == metadata handoffs/zf209/ZF209Chunk63a1kr_g2u/metadata.json (70cadc5b).

module

public import Definitions.hex_83.hex_30.Def_ZF209Chunk63a1jr_g2u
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
theorem run0250 : run literal 128 c0250 = some c0251 := by decide +kernel


