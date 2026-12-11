-- Prove2me | Definitions.hex_37.hex_b1.Def_ZF209Chunk61_g2u
-- name    : ZF209Chunk61_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:39:58.229435+00:00
-- url     : https://prove2.me/theorems/37b1d1ef-7c00-5b92-bba3-418ab948bf18
-- title:
--   ZF209Chunk61_g2u
-- statement:
--   ZF209Chunk61_g2u is chunk 61 of the ZF209 development, importing the published server chain through Def_ZF209Chunk60b_g2u plus Std. It contains the M209.Startup.S000-S009 run-table units. $$\mathrm{c0000}$$ The units are preserved verbatim from the keeper 61 chunk modulo envelope. Formalization Note: Definitions-chunk submission; envelope is the published 60b envelope plus Def_ZF209Chunk60b_g2u before Std (AesopInit plus 47r2_g2u through 58_g2u plus 59mc_g2u plus 60a_g2u plus 60b_g2u plus Std) per corrected map in report-zf59recut.md, predecessor job 72f037cf PUBLISHED run457 tid 2f25a5f6 server sha 07da157d; body verbatim modulo envelope and proactive scrub of ten maxHeartbeats lines (removal-first, own rebuild EXIT0); maxRecDepth lines kept; FULL expanded guard zero apart from scrub; universe-annotation zero.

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
/-! unit: M209.Startup.S000 (from ProofSources/M209/Startup/S000.lean) -/
section
set_option maxRecDepth 100000
namespace M209.Startup
open M6.Zip
theorem run0000 : run literal 128 c0000 = some c0001 := by decide +kernel
theorem run0001 : run literal 128 c0001 = some c0002 := by decide +kernel
theorem run0002 : run literal 128 c0002 = some c0003 := by decide +kernel
theorem run0003 : run literal 128 c0003 = some c0004 := by decide +kernel
theorem run0004 : run literal 128 c0004 = some c0005 := by decide +kernel
theorem run0005 : run literal 128 c0005 = some c0006 := by decide +kernel
theorem run0006 : run literal 128 c0006 = some c0007 := by decide +kernel
theorem run0007 : run literal 128 c0007 = some c0008 := by decide +kernel
theorem run0008 : run literal 128 c0008 = some c0009 := by decide +kernel
theorem run0009 : run literal 128 c0009 = some c0010 := by decide +kernel
theorem run0010 : run literal 128 c0010 = some c0011 := by decide +kernel
theorem run0011 : run literal 128 c0011 = some c0012 := by decide +kernel
end M209.Startup
end

section
/-! unit: M209.Startup.S001 (from ProofSources/M209/Startup/S001.lean) -/
section
set_option maxRecDepth 100000
namespace M209.Startup
open M6.Zip
theorem run0012 : run literal 128 c0012 = some c0013 := by decide +kernel
theorem run0013 : run literal 128 c0013 = some c0014 := by decide +kernel
theorem run0014 : run literal 128 c0014 = some c0015 := by decide +kernel
theorem run0015 : run literal 128 c0015 = some c0016 := by decide +kernel
theorem run0016 : run literal 128 c0016 = some c0017 := by decide +kernel
theorem run0017 : run literal 128 c0017 = some c0018 := by decide +kernel
theorem run0018 : run literal 128 c0018 = some c0019 := by decide +kernel
theorem run0019 : run literal 128 c0019 = some c0020 := by decide +kernel
theorem run0020 : run literal 128 c0020 = some c0021 := by decide +kernel
theorem run0021 : run literal 128 c0021 = some c0022 := by decide +kernel
theorem run0022 : run literal 128 c0022 = some c0023 := by decide +kernel
theorem run0023 : run literal 128 c0023 = some c0024 := by decide +kernel
end M209.Startup
end

section
/-! unit: M209.Startup.S002 (from ProofSources/M209/Startup/S002.lean) -/
section
set_option maxRecDepth 100000
namespace M209.Startup
open M6.Zip
theorem run0024 : run literal 128 c0024 = some c0025 := by decide +kernel
theorem run0025 : run literal 128 c0025 = some c0026 := by decide +kernel
theorem run0026 : run literal 128 c0026 = some c0027 := by decide +kernel
theorem run0027 : run literal 128 c0027 = some c0028 := by decide +kernel
theorem run0028 : run literal 128 c0028 = some c0029 := by decide +kernel
theorem run0029 : run literal 128 c0029 = some c0030 := by decide +kernel
theorem run0030 : run literal 128 c0030 = some c0031 := by decide +kernel
theorem run0031 : run literal 128 c0031 = some c0032 := by decide +kernel
theorem run0032 : run literal 128 c0032 = some c0033 := by decide +kernel
theorem run0033 : run literal 128 c0033 = some c0034 := by decide +kernel
theorem run0034 : run literal 128 c0034 = some c0035 := by decide +kernel
theorem run0035 : run literal 128 c0035 = some c0036 := by decide +kernel
end M209.Startup
end

section
/-! unit: M209.Startup.S003 (from ProofSources/M209/Startup/S003.lean) -/
section
set_option maxRecDepth 100000
namespace M209.Startup
open M6.Zip
theorem run0036 : run literal 128 c0036 = some c0037 := by decide +kernel
theorem run0037 : run literal 128 c0037 = some c0038 := by decide +kernel
theorem run0038 : run literal 128 c0038 = some c0039 := by decide +kernel
theorem run0039 : run literal 128 c0039 = some c0040 := by decide +kernel
theorem run0040 : run literal 128 c0040 = some c0041 := by decide +kernel
theorem run0041 : run literal 128 c0041 = some c0042 := by decide +kernel
theorem run0042 : run literal 128 c0042 = some c0043 := by decide +kernel
theorem run0043 : run literal 128 c0043 = some c0044 := by decide +kernel
theorem run0044 : run literal 128 c0044 = some c0045 := by decide +kernel
theorem run0045 : run literal 128 c0045 = some c0046 := by decide +kernel
theorem run0046 : run literal 128 c0046 = some c0047 := by decide +kernel
theorem run0047 : run literal 128 c0047 = some c0048 := by decide +kernel
end M209.Startup
end

section
/-! unit: M209.Startup.S004 (from ProofSources/M209/Startup/S004.lean) -/
section
set_option maxRecDepth 100000
namespace M209.Startup
open M6.Zip
theorem run0048 : run literal 128 c0048 = some c0049 := by decide +kernel
theorem run0049 : run literal 128 c0049 = some c0050 := by decide +kernel
theorem run0050 : run literal 128 c0050 = some c0051 := by decide +kernel
theorem run0051 : run literal 128 c0051 = some c0052 := by decide +kernel
theorem run0052 : run literal 128 c0052 = some c0053 := by decide +kernel
theorem run0053 : run literal 128 c0053 = some c0054 := by decide +kernel
theorem run0054 : run literal 128 c0054 = some c0055 := by decide +kernel
theorem run0055 : run literal 128 c0055 = some c0056 := by decide +kernel
theorem run0056 : run literal 128 c0056 = some c0057 := by decide +kernel
theorem run0057 : run literal 128 c0057 = some c0058 := by decide +kernel
theorem run0058 : run literal 128 c0058 = some c0059 := by decide +kernel
theorem run0059 : run literal 128 c0059 = some c0060 := by decide +kernel
end M209.Startup
end

section
/-! unit: M209.Startup.S005 (from ProofSources/M209/Startup/S005.lean) -/
section
set_option maxRecDepth 100000
namespace M209.Startup
open M6.Zip
theorem run0060 : run literal 128 c0060 = some c0061 := by decide +kernel
theorem run0061 : run literal 128 c0061 = some c0062 := by decide +kernel
theorem run0062 : run literal 128 c0062 = some c0063 := by decide +kernel
theorem run0063 : run literal 128 c0063 = some c0064 := by decide +kernel
theorem run0064 : run literal 128 c0064 = some c0065 := by decide +kernel
theorem run0065 : run literal 128 c0065 = some c0066 := by decide +kernel
theorem run0066 : run literal 128 c0066 = some c0067 := by decide +kernel
theorem run0067 : run literal 128 c0067 = some c0068 := by decide +kernel
theorem run0068 : run literal 128 c0068 = some c0069 := by decide +kernel
theorem run0069 : run literal 128 c0069 = some c0070 := by decide +kernel
theorem run0070 : run literal 128 c0070 = some c0071 := by decide +kernel
theorem run0071 : run literal 128 c0071 = some c0072 := by decide +kernel
end M209.Startup
end

section
/-! unit: M209.Startup.S006 (from ProofSources/M209/Startup/S006.lean) -/
section
set_option maxRecDepth 100000
namespace M209.Startup
open M6.Zip
theorem run0072 : run literal 128 c0072 = some c0073 := by decide +kernel
theorem run0073 : run literal 128 c0073 = some c0074 := by decide +kernel
theorem run0074 : run literal 128 c0074 = some c0075 := by decide +kernel
theorem run0075 : run literal 128 c0075 = some c0076 := by decide +kernel
theorem run0076 : run literal 128 c0076 = some c0077 := by decide +kernel
theorem run0077 : run literal 128 c0077 = some c0078 := by decide +kernel
theorem run0078 : run literal 128 c0078 = some c0079 := by decide +kernel
theorem run0079 : run literal 128 c0079 = some c0080 := by decide +kernel
theorem run0080 : run literal 128 c0080 = some c0081 := by decide +kernel
theorem run0081 : run literal 128 c0081 = some c0082 := by decide +kernel
theorem run0082 : run literal 128 c0082 = some c0083 := by decide +kernel
theorem run0083 : run literal 128 c0083 = some c0084 := by decide +kernel
end M209.Startup
end

section
/-! unit: M209.Startup.S007 (from ProofSources/M209/Startup/S007.lean) -/
section
set_option maxRecDepth 100000
namespace M209.Startup
open M6.Zip
theorem run0084 : run literal 128 c0084 = some c0085 := by decide +kernel
theorem run0085 : run literal 128 c0085 = some c0086 := by decide +kernel
theorem run0086 : run literal 128 c0086 = some c0087 := by decide +kernel
theorem run0087 : run literal 128 c0087 = some c0088 := by decide +kernel
theorem run0088 : run literal 128 c0088 = some c0089 := by decide +kernel
theorem run0089 : run literal 128 c0089 = some c0090 := by decide +kernel
theorem run0090 : run literal 128 c0090 = some c0091 := by decide +kernel
theorem run0091 : run literal 128 c0091 = some c0092 := by decide +kernel
theorem run0092 : run literal 128 c0092 = some c0093 := by decide +kernel
theorem run0093 : run literal 128 c0093 = some c0094 := by decide +kernel
theorem run0094 : run literal 128 c0094 = some c0095 := by decide +kernel
theorem run0095 : run literal 128 c0095 = some c0096 := by decide +kernel
end M209.Startup
end

section
/-! unit: M209.Startup.S008 (from ProofSources/M209/Startup/S008.lean) -/
section
set_option maxRecDepth 100000
namespace M209.Startup
open M6.Zip
theorem run0096 : run literal 128 c0096 = some c0097 := by decide +kernel
theorem run0097 : run literal 128 c0097 = some c0098 := by decide +kernel
theorem run0098 : run literal 128 c0098 = some c0099 := by decide +kernel
theorem run0099 : run literal 128 c0099 = some c0100 := by decide +kernel
theorem run0100 : run literal 128 c0100 = some c0101 := by decide +kernel
theorem run0101 : run literal 128 c0101 = some c0102 := by decide +kernel
theorem run0102 : run literal 128 c0102 = some c0103 := by decide +kernel
theorem run0103 : run literal 128 c0103 = some c0104 := by decide +kernel
theorem run0104 : run literal 128 c0104 = some c0105 := by decide +kernel
theorem run0105 : run literal 128 c0105 = some c0106 := by decide +kernel
theorem run0106 : run literal 128 c0106 = some c0107 := by decide +kernel
theorem run0107 : run literal 128 c0107 = some c0108 := by decide +kernel
end M209.Startup
end

section
/-! unit: M209.Startup.S009 (from ProofSources/M209/Startup/S009.lean) -/
section
set_option maxRecDepth 100000
namespace M209.Startup
open M6.Zip
theorem run0108 : run literal 128 c0108 = some c0109 := by decide +kernel
theorem run0109 : run literal 128 c0109 = some c0110 := by decide +kernel
theorem run0110 : run literal 128 c0110 = some c0111 := by decide +kernel
theorem run0111 : run literal 128 c0111 = some c0112 := by decide +kernel
theorem run0112 : run literal 128 c0112 = some c0113 := by decide +kernel
theorem run0113 : run literal 128 c0113 = some c0114 := by decide +kernel
theorem run0114 : run literal 128 c0114 = some c0115 := by decide +kernel
theorem run0115 : run literal 128 c0115 = some c0116 := by decide +kernel
theorem run0116 : run literal 128 c0116 = some c0117 := by decide +kernel
theorem run0117 : run literal 128 c0117 = some c0118 := by decide +kernel
theorem run0118 : run literal 128 c0118 = some c0119 := by decide +kernel
theorem run0119 : run literal 128 c0119 = some c0120 := by decide +kernel
end M209.Startup
end


