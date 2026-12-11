-- Prove2me | Definitions.hex_6d.hex_16.Def_ZF209Chunk63a1br_g2u
-- name    : ZF209Chunk63a1br_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:00:29.85498+00:00
-- url     : https://prove2.me/theorems/6d16b947-f986-574e-a606-c4fca6bc66ad
-- title:
--   ZF209Chunk63a1br_g2u
-- statement:
--   ZF209Chunk63a1br_g2u is the ZF63A1B repair recut in the Palomar ZF209 development (fresh bytes vs ERROR-BURNED 63a1b 70fb2793 run498 300s; NEVER post 70fb2793), with minimal-direct envelope public-importing only the published SERVER modules Def_ZF209Chunk49_g2u, Def_ZF209Chunk50_g2u and Def_ZF209Chunk60a_g2u plus Std (repair report wave6/zf209/report-zf63a1brepair.md Status COMPLETE; body byte-identical 229B to burned 63a1b body, theorem run0241). Gate order: 62c(published)->63a1a(PUBLISHED run495)->63a1br->63a1cr->63a1dr... one step/run. Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent; maxRecDepth 100000 x1 kept per repair report); gate501 own olean-deleted rebuild EXIT0 Built Definitions.Def_ZF209Chunk63a1br_g2u (1.0s) WALL 2.65s <=120s pinned v4.33.1 shared-cache zf209 sandbox (sandbox file byte-identical to staged handoff, sha asserted), FULL64 recomputed fresh == repair metadata handoffs/zf209/ZF209Chunk63a1br_g2u/metadata.json.

module

public import Definitions.hex_ef.hex_c7.Def_ZF209Chunk49_g2u
public import Definitions.hex_63.hex_5b.Def_ZF209Chunk50_g2u
public import Definitions.hex_68.hex_68.Def_ZF209Chunk60a_g2u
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
theorem run0241 : run literal 128 c0241 = some c0242 := by decide +kernel


