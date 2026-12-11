-- Prove2me | Definitions.hex_ed.hex_f4.Def_ZF209Chunk62b_g2u
-- name    : ZF209Chunk62b_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T11:22:27.781463+00:00
-- url     : https://prove2.me/theorems/edf49af6-7c51-5c61-b754-7497aca96d4b
-- title:
--   ZF209Chunk62b_g2u
-- statement:
--   ZF209Chunk62b_g2u is the second split chunk (units 4--6) of chunk 62 in the Palomar ZF209 development, importing the published server chain through Def_ZF209Chunk62a_g2u plus Std. It carries the startup units S014--S016 with their run lemmas preserved verbatim from the keeper body modulo envelope and recorded heartbeat removals. $$\mathrm{ZF209}$$ Formalization Note: Definitions-chunk submission; predecessor chain through published SERVER Def_ZF209Chunk62a_g2u (job 251aa9ef PUBLISHED run465 3rd poll, server sha 41b18b06); envelope exactly keeper-staged (full chain thru 62a_g2u + Std, set_option/@[expose] block); maxHeartbeats ABSENT (3x 64000000 removed removal-first), maxRecDepth 100000 kept x3 recorded; concat of 62a+62b+62c bodies == keeper62 body byte-exact; gate465 own olean-deleted rebuild EXIT0 Built 36s wall 37.68s pinned v4.33.1 shared-cache sandbox.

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
public import Definitions.hex_57.hex_3a.Def_ZF209Chunk62a_g2u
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
/-! unit: M209.Startup.S014 (from ProofSources/M209/Startup/S014.lean) -/
section
set_option maxRecDepth 100000
namespace M209.Startup
open M6.Zip
theorem run0168 : run literal 128 c0168 = some c0169 := by decide +kernel
theorem run0169 : run literal 128 c0169 = some c0170 := by decide +kernel
theorem run0170 : run literal 128 c0170 = some c0171 := by decide +kernel
theorem run0171 : run literal 128 c0171 = some c0172 := by decide +kernel
theorem run0172 : run literal 128 c0172 = some c0173 := by decide +kernel
theorem run0173 : run literal 128 c0173 = some c0174 := by decide +kernel
theorem run0174 : run literal 128 c0174 = some c0175 := by decide +kernel
theorem run0175 : run literal 128 c0175 = some c0176 := by decide +kernel
theorem run0176 : run literal 128 c0176 = some c0177 := by decide +kernel
theorem run0177 : run literal 128 c0177 = some c0178 := by decide +kernel
theorem run0178 : run literal 128 c0178 = some c0179 := by decide +kernel
theorem run0179 : run literal 128 c0179 = some c0180 := by decide +kernel
end M209.Startup
end

section
/-! unit: M209.Startup.S015 (from ProofSources/M209/Startup/S015.lean) -/
section
set_option maxRecDepth 100000
namespace M209.Startup
open M6.Zip
theorem run0180 : run literal 128 c0180 = some c0181 := by decide +kernel
theorem run0181 : run literal 128 c0181 = some c0182 := by decide +kernel
theorem run0182 : run literal 128 c0182 = some c0183 := by decide +kernel
theorem run0183 : run literal 128 c0183 = some c0184 := by decide +kernel
theorem run0184 : run literal 128 c0184 = some c0185 := by decide +kernel
theorem run0185 : run literal 128 c0185 = some c0186 := by decide +kernel
theorem run0186 : run literal 128 c0186 = some c0187 := by decide +kernel
theorem run0187 : run literal 128 c0187 = some c0188 := by decide +kernel
theorem run0188 : run literal 128 c0188 = some c0189 := by decide +kernel
theorem run0189 : run literal 128 c0189 = some c0190 := by decide +kernel
theorem run0190 : run literal 128 c0190 = some c0191 := by decide +kernel
theorem run0191 : run literal 128 c0191 = some c0192 := by decide +kernel
end M209.Startup
end

section
/-! unit: M209.Startup.S016 (from ProofSources/M209/Startup/S016.lean) -/
section
set_option maxRecDepth 100000
namespace M209.Startup
open M6.Zip
theorem run0192 : run literal 128 c0192 = some c0193 := by decide +kernel
theorem run0193 : run literal 128 c0193 = some c0194 := by decide +kernel
theorem run0194 : run literal 128 c0194 = some c0195 := by decide +kernel
theorem run0195 : run literal 128 c0195 = some c0196 := by decide +kernel
theorem run0196 : run literal 128 c0196 = some c0197 := by decide +kernel
theorem run0197 : run literal 128 c0197 = some c0198 := by decide +kernel
theorem run0198 : run literal 128 c0198 = some c0199 := by decide +kernel
theorem run0199 : run literal 128 c0199 = some c0200 := by decide +kernel
theorem run0200 : run literal 128 c0200 = some c0201 := by decide +kernel
theorem run0201 : run literal 128 c0201 = some c0202 := by decide +kernel
theorem run0202 : run literal 128 c0202 = some c0203 := by decide +kernel
theorem run0203 : run literal 128 c0203 = some c0204 := by decide +kernel
end M209.Startup
end


