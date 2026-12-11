-- Prove2me | Definitions.hex_71.hex_91.Def_ZF209Chunk62c_g2u
-- name    : ZF209Chunk62c_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T11:30:03.624099+00:00
-- url     : https://prove2.me/theorems/7191d1d9-4114-563b-89f4-8a01f8830125
-- title:
--   ZF209Chunk62c_g2u
-- statement:
--   ZF209Chunk62c_g2u is the third split chunk (units 7--9) of chunk 62 in the Palomar ZF209 development, importing the published server chain through Def_ZF209Chunk62b_g2u plus Std. It carries the startup units S017--S019 with their run lemmas preserved verbatim from the keeper body modulo envelope and recorded heartbeat removals. $$\mathrm{ZF209}$$ Formalization Note: Definitions-chunk submission; predecessor chain through published SERVER Def_ZF209Chunk62b_g2u (job 7d0751f4 PUBLISHED run468 3rd poll, server sha 6585bd1e); envelope exactly keeper-staged (full chain thru 62b_g2u + Std, set_option/@[expose] block); maxHeartbeats ABSENT (3x 64000000 removed removal-first), maxRecDepth 100000 kept recorded; concat of 62a+62b+62c bodies == keeper62 body byte-exact; gate468 own olean-deleted rebuild EXIT0 Built 41s wall 42s pinned v4.33.1 shared-cache sandbox. Burned whole-62 ae719297 (gate459, never posted) and 59_g2u c7cb6add never reposted.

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
public import Definitions.hex_ed.hex_f4.Def_ZF209Chunk62b_g2u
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
/-! unit: M209.Startup.S017 (from ProofSources/M209/Startup/S017.lean) -/
section
set_option maxRecDepth 100000
namespace M209.Startup
open M6.Zip
theorem run0204 : run literal 128 c0204 = some c0205 := by decide +kernel
theorem run0205 : run literal 128 c0205 = some c0206 := by decide +kernel
theorem run0206 : run literal 128 c0206 = some c0207 := by decide +kernel
theorem run0207 : run literal 128 c0207 = some c0208 := by decide +kernel
theorem run0208 : run literal 128 c0208 = some c0209 := by decide +kernel
theorem run0209 : run literal 128 c0209 = some c0210 := by decide +kernel
theorem run0210 : run literal 128 c0210 = some c0211 := by decide +kernel
theorem run0211 : run literal 128 c0211 = some c0212 := by decide +kernel
theorem run0212 : run literal 128 c0212 = some c0213 := by decide +kernel
theorem run0213 : run literal 128 c0213 = some c0214 := by decide +kernel
theorem run0214 : run literal 128 c0214 = some c0215 := by decide +kernel
theorem run0215 : run literal 128 c0215 = some c0216 := by decide +kernel
end M209.Startup
end

section
/-! unit: M209.Startup.S018 (from ProofSources/M209/Startup/S018.lean) -/
section
set_option maxRecDepth 100000
namespace M209.Startup
open M6.Zip
theorem run0216 : run literal 128 c0216 = some c0217 := by decide +kernel
theorem run0217 : run literal 128 c0217 = some c0218 := by decide +kernel
theorem run0218 : run literal 128 c0218 = some c0219 := by decide +kernel
theorem run0219 : run literal 128 c0219 = some c0220 := by decide +kernel
theorem run0220 : run literal 128 c0220 = some c0221 := by decide +kernel
theorem run0221 : run literal 128 c0221 = some c0222 := by decide +kernel
theorem run0222 : run literal 128 c0222 = some c0223 := by decide +kernel
theorem run0223 : run literal 128 c0223 = some c0224 := by decide +kernel
theorem run0224 : run literal 128 c0224 = some c0225 := by decide +kernel
theorem run0225 : run literal 128 c0225 = some c0226 := by decide +kernel
theorem run0226 : run literal 128 c0226 = some c0227 := by decide +kernel
theorem run0227 : run literal 128 c0227 = some c0228 := by decide +kernel
end M209.Startup
end

section
/-! unit: M209.Startup.S019 (from ProofSources/M209/Startup/S019.lean) -/
section
set_option maxRecDepth 100000
namespace M209.Startup
open M6.Zip
theorem run0228 : run literal 128 c0228 = some c0229 := by decide +kernel
theorem run0229 : run literal 128 c0229 = some c0230 := by decide +kernel
theorem run0230 : run literal 128 c0230 = some c0231 := by decide +kernel
theorem run0231 : run literal 128 c0231 = some c0232 := by decide +kernel
theorem run0232 : run literal 128 c0232 = some c0233 := by decide +kernel
theorem run0233 : run literal 128 c0233 = some c0234 := by decide +kernel
theorem run0234 : run literal 128 c0234 = some c0235 := by decide +kernel
theorem run0235 : run literal 128 c0235 = some c0236 := by decide +kernel
theorem run0236 : run literal 128 c0236 = some c0237 := by decide +kernel
theorem run0237 : run literal 128 c0237 = some c0238 := by decide +kernel
theorem run0238 : run literal 128 c0238 = some c0239 := by decide +kernel
theorem run0239 : run literal 128 c0239 = some c0240 := by decide +kernel
end M209.Startup
end


