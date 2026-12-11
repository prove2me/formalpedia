-- Prove2me | Definitions.hex_fe.hex_e3.Def_ZF209Chunk63a2rr_g2u
-- name    : ZF209Chunk63a2rr_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:32:05.882509+00:00
-- url     : https://prove2.me/theorems/fee3a89c-d871-59a4-893d-b0f854d1b9a5
-- title:
--   ZF209Chunk63a2rr_g2u
-- statement:
--   ZF209Chunk63a2rr_g2u is the 63a2r repoint piece (L1 -> 63a1lr) in the Palomar ZF209 development, body byte-identical to staged 63a2r (1065B body sha 59612a7b, 12 theorems run0252..run0263) with pred-only envelope mirroring staged 63a2r exactly except sole-L1 pred 63a1l->63a1lr; NEVER post staged 63a2r 7ffc55d9 as-is (its L1 names held 63a1l, not 63a1lr), NEVER post held 63a1l d181ff0d as-is, NEVER post held 63a1k 4c789716 / held 63a1j 7518c996 / held 63a1i 26318264 / held 63a1h 64f1df31 as-is, NEVER post burned 63a1b 70fb2793 run498, NEVER post held 63a1c f862b3e3 / held 63a1d 554616dc / held 63a1e 62f84fe8 / held 63a1f eae9b07f / held 63a1g d02f5696 as-is, NEVER post burned 63a1 de99910b / burned 63a 3fbcf1ab. Sole L1 public-imports the published SERVER module Definitions.Def_ZF209Chunk63a1lr_g2u (PUBLISHED run513 1st poll, job 8c792195, tid 56c79c8b-e515-5c08-a93a-0488e310e265, server sha 18bfac4d == posted) plus Std. Gate order: 63a1a(PUBLISHED run495)->63a1br(PUBLISHED run502)->63a1cr(PUBLISHED run503)->63a1dr(PUBLISHED run504)->63a1er(PUBLISHED run505)->63a1fr(PUBLISHED run506)->63a1gr(PUBLISHED run507)->63a1hr(PUBLISHED run508)->63a1ir(PUBLISHED run509)->63a1jr(PUBLISHED run510)->63a1kr(PUBLISHED run512)->63a1lr(PUBLISHED run513)->63a2rr... one step/run. Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent; maxRecDepth 100000 x1 kept per repair report, distinct from burned 63a1b 70fb2793); gate513 own olean-deleted rebuild EXIT0 Built Definitions.Def_ZF209Chunk63a2rr_g2u (19s) WALL 20.78s <=120s pinned v4.33.1 shared-cache zf209 sandbox (sandbox file byte-identical to staged repoint, sha asserted; sandbox-clear 0s cwd-scoped pgrep first), FULL64 recomputed fresh == metadata handoffs/zf209/ZF209Chunk63a2rr_g2u/metadata.json (1f8e4414).

module

public import Definitions.hex_56.hex_c7.Def_ZF209Chunk63a1lr_g2u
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
/-! unit: M209.Startup.S021 (from ProofSources/M209/Startup/S021.lean) -/
section
set_option maxRecDepth 100000
namespace M209.Startup
open M6.Zip
theorem run0252 : run literal 128 c0252 = some c0253 := by decide +kernel
theorem run0253 : run literal 128 c0253 = some c0254 := by decide +kernel
theorem run0254 : run literal 128 c0254 = some c0255 := by decide +kernel
theorem run0255 : run literal 128 c0255 = some c0256 := by decide +kernel
theorem run0256 : run literal 128 c0256 = some c0257 := by decide +kernel
theorem run0257 : run literal 128 c0257 = some c0258 := by decide +kernel
theorem run0258 : run literal 128 c0258 = some c0259 := by decide +kernel
theorem run0259 : run literal 128 c0259 = some c0260 := by decide +kernel
theorem run0260 : run literal 128 c0260 = some c0261 := by decide +kernel
theorem run0261 : run literal 128 c0261 = some c0262 := by decide +kernel
theorem run0262 : run literal 128 c0262 = some c0263 := by decide +kernel
theorem run0263 : run literal 128 c0263 = some c0264 := by decide +kernel
end M209.Startup
end


