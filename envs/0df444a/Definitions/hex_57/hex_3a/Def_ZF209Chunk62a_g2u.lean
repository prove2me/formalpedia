-- Prove2me | Definitions.hex_57.hex_3a.Def_ZF209Chunk62a_g2u
-- name    : ZF209Chunk62a_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T11:08:41.31896+00:00
-- url     : https://prove2.me/theorems/573ad17b-66e3-53c8-a57d-db1be655e8bd
-- title:
--   ZF209Chunk62a_g2u
-- statement:
--   ZF209Chunk62a_g2u is the first split chunk (units 0--3) of chunk 62 in the Palomar ZF209 development, importing the published server chain through Def_ZF209Chunk61_g2u plus Std. It carries the startup units S010--S013 with their run lemmas preserved verbatim from the keeper body modulo envelope and recorded heartbeat removals. $$\mathrm{ZF209}$$ Formalization Note: Definitions-chunk submission; predecessor chain through published SERVER Def_ZF209Chunk61_g2u (job 2141a3fb PUBLISHED run459 tid 37b1d1ef server sha 051a847d); envelope exactly keeper-staged published-pattern (full chain thru 61_g2u + Std, set_option/@[expose] block); 4x maxHeartbeats 64000000 removed removal-first per keeper report, ZERO in final, maxRecDepth kept x4 recorded; concat of 62a+62b+62c bodies == keeper62 body byte-exact; gate462 own olean-deleted rebuild EXIT0 Built 46s wall 47.30s pinned v4.33.1.

module

public import Definitions.hex_7e.hex_d6.Def_ZF209AesopInit
public import Definitions.hex_52.hex_29.Def_ZF209Chunk47r2_g2u
public import Definitions.hex_d6.hex_bb.Def_ZF209Chunk48_g2u
public import Definitions.hex_ef.hex_c7.Def_ZF209Chunk49_g2u
public import Definitions.hex_63.hex_5b.Def_ZF209Chunk50_g2u
public import Definitions.hex_23.hex_b4.Def_ZF209Chunk51_g2u
public import Definitions.hex_50.hex_44.Def_ZF209Chunk52_g2u
public import Definitions.hex_b4.hex_d1.Def_ZF209Chunk53_g2u
public import Definitions.hex_96.hex_3b.Def_ZF209Chunk54_g2u
public import Definitions.hex_b0.hex_e3.Def_ZF209Chunk55_g2u
public import Definitions.hex_89.hex_eb.Def_ZF209Chunk56_g2u
public import Definitions.hex_72.hex_66.Def_ZF209Chunk57_g2u
public import Definitions.hex_97.hex_8a.Def_ZF209Chunk58_g2u
public import Definitions.hex_b6.hex_9d.Def_ZF209Chunk59mc_g2u
public import Definitions.hex_68.hex_68.Def_ZF209Chunk60a_g2u
public import Definitions.hex_2f.hex_25.Def_ZF209Chunk60b_g2u
public import Definitions.hex_37.hex_b1.Def_ZF209Chunk61_g2u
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
/-! unit: M209.Startup.S010 (from ProofSources/M209/Startup/S010.lean) -/
section
set_option maxRecDepth 100000
namespace M209.Startup
open M6.Zip
theorem run0120 : run literal 128 c0120 = some c0121 := by decide +kernel
theorem run0121 : run literal 128 c0121 = some c0122 := by decide +kernel
theorem run0122 : run literal 128 c0122 = some c0123 := by decide +kernel
theorem run0123 : run literal 128 c0123 = some c0124 := by decide +kernel
theorem run0124 : run literal 128 c0124 = some c0125 := by decide +kernel
theorem run0125 : run literal 128 c0125 = some c0126 := by decide +kernel
theorem run0126 : run literal 128 c0126 = some c0127 := by decide +kernel
theorem run0127 : run literal 128 c0127 = some c0128 := by decide +kernel
theorem run0128 : run literal 128 c0128 = some c0129 := by decide +kernel
theorem run0129 : run literal 128 c0129 = some c0130 := by decide +kernel
theorem run0130 : run literal 128 c0130 = some c0131 := by decide +kernel
theorem run0131 : run literal 128 c0131 = some c0132 := by decide +kernel
end M209.Startup
end

section
/-! unit: M209.Startup.S011 (from ProofSources/M209/Startup/S011.lean) -/
section
set_option maxRecDepth 100000
namespace M209.Startup
open M6.Zip
theorem run0132 : run literal 128 c0132 = some c0133 := by decide +kernel
theorem run0133 : run literal 128 c0133 = some c0134 := by decide +kernel
theorem run0134 : run literal 128 c0134 = some c0135 := by decide +kernel
theorem run0135 : run literal 128 c0135 = some c0136 := by decide +kernel
theorem run0136 : run literal 128 c0136 = some c0137 := by decide +kernel
theorem run0137 : run literal 128 c0137 = some c0138 := by decide +kernel
theorem run0138 : run literal 128 c0138 = some c0139 := by decide +kernel
theorem run0139 : run literal 128 c0139 = some c0140 := by decide +kernel
theorem run0140 : run literal 128 c0140 = some c0141 := by decide +kernel
theorem run0141 : run literal 128 c0141 = some c0142 := by decide +kernel
theorem run0142 : run literal 128 c0142 = some c0143 := by decide +kernel
theorem run0143 : run literal 128 c0143 = some c0144 := by decide +kernel
end M209.Startup
end

section
/-! unit: M209.Startup.S012 (from ProofSources/M209/Startup/S012.lean) -/
section
set_option maxRecDepth 100000
namespace M209.Startup
open M6.Zip
theorem run0144 : run literal 128 c0144 = some c0145 := by decide +kernel
theorem run0145 : run literal 128 c0145 = some c0146 := by decide +kernel
theorem run0146 : run literal 128 c0146 = some c0147 := by decide +kernel
theorem run0147 : run literal 128 c0147 = some c0148 := by decide +kernel
theorem run0148 : run literal 128 c0148 = some c0149 := by decide +kernel
theorem run0149 : run literal 128 c0149 = some c0150 := by decide +kernel
theorem run0150 : run literal 128 c0150 = some c0151 := by decide +kernel
theorem run0151 : run literal 128 c0151 = some c0152 := by decide +kernel
theorem run0152 : run literal 128 c0152 = some c0153 := by decide +kernel
theorem run0153 : run literal 128 c0153 = some c0154 := by decide +kernel
theorem run0154 : run literal 128 c0154 = some c0155 := by decide +kernel
theorem run0155 : run literal 128 c0155 = some c0156 := by decide +kernel
end M209.Startup
end

section
/-! unit: M209.Startup.S013 (from ProofSources/M209/Startup/S013.lean) -/
section
set_option maxRecDepth 100000
namespace M209.Startup
open M6.Zip
theorem run0156 : run literal 128 c0156 = some c0157 := by decide +kernel
theorem run0157 : run literal 128 c0157 = some c0158 := by decide +kernel
theorem run0158 : run literal 128 c0158 = some c0159 := by decide +kernel
theorem run0159 : run literal 128 c0159 = some c0160 := by decide +kernel
theorem run0160 : run literal 128 c0160 = some c0161 := by decide +kernel
theorem run0161 : run literal 128 c0161 = some c0162 := by decide +kernel
theorem run0162 : run literal 128 c0162 = some c0163 := by decide +kernel
theorem run0163 : run literal 128 c0163 = some c0164 := by decide +kernel
theorem run0164 : run literal 128 c0164 = some c0165 := by decide +kernel
theorem run0165 : run literal 128 c0165 = some c0166 := by decide +kernel
theorem run0166 : run literal 128 c0166 = some c0167 := by decide +kernel
theorem run0167 : run literal 128 c0167 = some c0168 := by decide +kernel
end M209.Startup
end


