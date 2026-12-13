-- Prove2me | Definitions.hex_3b.hex_7a.Def_MERTCHAIN
-- name    : MERTCHAIN
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T07:55:07.253898+00:00
-- url     : https://prove2.me/theorems/3b7a45da-5887-5d9e-9859-244f18ac06b3
-- title:
--   RSBounds mobius003 port MERTCHAIN
-- statement:
--   Mechanical port of 0 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming. MoebiusCert.Agg.small + MoebiusCert.mertens_all (M).
-- source:
--   Garald1/RSBounds @  ::

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
import Definitions.hex_08.hex_5e.Def_RRS24_0
import Definitions.hex_d3.hex_bd.Def_RS01
import Definitions.hex_dd.hex_0b.Def_RS03
import Definitions.hex_83.hex_b4.Def_RS05
import Definitions.hex_77.hex_b0.Def_RS07
import Definitions.hex_f6.hex_2e.Def_RS08
import Definitions.hex_f8.hex_b4.Def_RS10
import Definitions.hex_97.hex_62.Def_RS12
import Definitions.hex_3e.hex_23.Def_RS14
import Definitions.hex_ac.hex_20.Def_RS16
import Definitions.hex_ed.hex_2b.Def_RS18
import Definitions.hex_40.hex_64.Def_RS20
import Definitions.hex_95.hex_68.Def_RS22
import Definitions.hex_ff.hex_2a.Def_RS42
import Definitions.hex_bc.hex_c7.Def_RS44
import Definitions.hex_eb.hex_e6.Def_RS46
import Definitions.hex_b1.hex_d1.Def_RS48
import Definitions.hex_0b.hex_38.Def_RS50
import Definitions.hex_0f.hex_1a.Def_RS77
import Definitions.hex_d4.hex_85.Def_RS78A01
import Definitions.hex_bf.hex_a6.Def_RS78A02
import Definitions.hex_20.hex_b0.Def_RS78A03
import Definitions.hex_40.hex_b6.Def_RS78A04
import Definitions.hex_f9.hex_59.Def_RS78A05
import Definitions.hex_d1.hex_a8.Def_RS78A06
import Definitions.hex_71.hex_94.Def_RS78A07
import Definitions.hex_cf.hex_8a.Def_RS78A08
import Definitions.hex_df.hex_35.Def_RS78A09
import Definitions.hex_18.hex_98.Def_RS78A10
import Definitions.hex_1c.hex_b6.Def_RS78A11
import Definitions.hex_78.hex_6c.Def_ZRS25_N
import Definitions.hex_54.hex_73.Def_ZRS27_N
import Definitions.hex_a2.hex_c7.Def_ZRS29_N
import Definitions.hex_e1.hex_1f.Def_ZRS31_N
import Definitions.hex_81.hex_ce.Def_ZRS33_N
import Definitions.hex_0f.hex_40.Def_ZRS35_N
import Definitions.hex_82.hex_fd.Def_ZRS37_N
import Definitions.hex_54.hex_77.Def_ZRS39_N
import Definitions.hex_fd.hex_27.Def_ZRS40_N
import Definitions.hex_81.hex_7d.Def_ZRS52_N
import Definitions.hex_08.hex_91.Def_ZRS54_N
import Definitions.hex_75.hex_5c.Def_ZRS56_N
import Definitions.hex_fe.hex_01.Def_ZRS58_N
import Definitions.hex_32.hex_04.Def_ZRS60_N
import Definitions.hex_ef.hex_eb.Def_ZRS62_N
import Definitions.hex_0f.hex_77.Def_ZRS64_N
import Definitions.hex_ee.hex_d4.Def_ZRS66_N
import Definitions.hex_a4.hex_70.Def_ZRS68_N
import Definitions.hex_59.hex_95.Def_ZRS69_N
import Definitions.hex_9c.hex_05.Def_ZRS71_N
import Definitions.hex_bb.hex_0f.Def_ZRS73_N
import Definitions.hex_89.hex_ea.Def_ZRS74_N
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace MoebiusCert.Agg
theorem small : SegGood 1 262143 0 24 := by
  have h0 := smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_1
  have h1 := SegGood.trans_eq (T := 3) h0 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_2) (by norm_num) (by norm_num)
  have h2 := SegGood.trans_eq (T := 7) h1 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_4) (by norm_num) (by norm_num)
  have h3 := SegGood.trans_eq (T := 15) h2 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_8) (by norm_num) (by norm_num)
  have h4 := SegGood.trans_eq (T := 31) h3 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_16) (by norm_num) (by norm_num)
  have h5 := SegGood.trans_eq (T := 63) h4 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_32) (by norm_num) (by norm_num)
  have h6 := SegGood.trans_eq (T := 127) h5 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_64) (by norm_num) (by norm_num)
  have h7 := SegGood.trans_eq (T := 255) h6 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_128) (by norm_num) (by norm_num)
  have h8 := SegGood.trans_eq (T := 511) h7 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_256) (by norm_num) (by norm_num)
  have h9 := SegGood.trans_eq (T := 1023) h8 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_512) (by norm_num) (by norm_num)
  have h10 := SegGood.trans_eq (T := 2047) h9 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_1024) (by norm_num) (by norm_num)
  have h11 := SegGood.trans_eq (T := 4095) h10 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_2048) (by norm_num) (by norm_num)
  have h12 := SegGood.trans_eq (T := 8191) h11 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_4096) (by norm_num) (by norm_num)
  have h13 := SegGood.trans_eq (T := 12287) h12 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_8192) (by norm_num) (by norm_num)
  have h14 := SegGood.trans_eq (T := 16383) h13 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_12288) (by norm_num) (by norm_num)
  have h15 := SegGood.trans_eq (T := 20479) h14 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_16384) (by norm_num) (by norm_num)
  have h16 := SegGood.trans_eq (T := 24575) h15 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_20480) (by norm_num) (by norm_num)
  have h17 := SegGood.trans_eq (T := 28671) h16 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_24576) (by norm_num) (by norm_num)
  have h18 := SegGood.trans_eq (T := 32767) h17 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_28672) (by norm_num) (by norm_num)
  have h19 := SegGood.trans_eq (T := 36863) h18 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_32768) (by norm_num) (by norm_num)
  have h20 := SegGood.trans_eq (T := 40959) h19 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_36864) (by norm_num) (by norm_num)
  have h21 := SegGood.trans_eq (T := 45055) h20 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_40960) (by norm_num) (by norm_num)
  have h22 := SegGood.trans_eq (T := 49151) h21 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_45056) (by norm_num) (by norm_num)
  have h23 := SegGood.trans_eq (T := 53247) h22 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_49152) (by norm_num) (by norm_num)
  have h24 := SegGood.trans_eq (T := 57343) h23 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_53248) (by norm_num) (by norm_num)
  have h25 := SegGood.trans_eq (T := 61439) h24 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_57344) (by norm_num) (by norm_num)
  have h26 := SegGood.trans_eq (T := 65535) h25 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_61440) (by norm_num) (by norm_num)
  have h27 := SegGood.trans_eq (T := 69631) h26 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_65536) (by norm_num) (by norm_num)
  have h28 := SegGood.trans_eq (T := 73727) h27 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_69632) (by norm_num) (by norm_num)
  have h29 := SegGood.trans_eq (T := 77823) h28 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_73728) (by norm_num) (by norm_num)
  have h30 := SegGood.trans_eq (T := 81919) h29 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_77824) (by norm_num) (by norm_num)
  have h31 := SegGood.trans_eq (T := 86015) h30 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_81920) (by norm_num) (by norm_num)
  have h32 := SegGood.trans_eq (T := 90111) h31 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_86016) (by norm_num) (by norm_num)
  have h33 := SegGood.trans_eq (T := 94207) h32 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_90112) (by norm_num) (by norm_num)
  have h34 := SegGood.trans_eq (T := 98303) h33 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_94208) (by norm_num) (by norm_num)
  have h35 := SegGood.trans_eq (T := 102399) h34 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_98304) (by norm_num) (by norm_num)
  have h36 := SegGood.trans_eq (T := 106495) h35 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_102400) (by norm_num) (by norm_num)
  have h37 := SegGood.trans_eq (T := 110591) h36 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_106496) (by norm_num) (by norm_num)
  have h38 := SegGood.trans_eq (T := 114687) h37 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_110592) (by norm_num) (by norm_num)
  have h39 := SegGood.trans_eq (T := 118783) h38 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_114688) (by norm_num) (by norm_num)
  have h40 := SegGood.trans_eq (T := 122879) h39 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_118784) (by norm_num) (by norm_num)
  have h41 := SegGood.trans_eq (T := 126975) h40 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_122880) (by norm_num) (by norm_num)
  have h42 := SegGood.trans_eq (T := 131071) h41 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_126976) (by norm_num) (by norm_num)
  have h43 := SegGood.trans_eq (T := 135167) h42 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_131072) (by norm_num) (by norm_num)
  have h44 := SegGood.trans_eq (T := 139263) h43 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_135168) (by norm_num) (by norm_num)
  have h45 := SegGood.trans_eq (T := 143359) h44 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_139264) (by norm_num) (by norm_num)
  have h46 := SegGood.trans_eq (T := 147455) h45 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_143360) (by norm_num) (by norm_num)
  have h47 := SegGood.trans_eq (T := 151551) h46 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_147456) (by norm_num) (by norm_num)
  have h48 := SegGood.trans_eq (T := 155647) h47 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_151552) (by norm_num) (by norm_num)
  have h49 := SegGood.trans_eq (T := 159743) h48 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_155648) (by norm_num) (by norm_num)
  have h50 := SegGood.trans_eq (T := 163839) h49 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_159744) (by norm_num) (by norm_num)
  have h51 := SegGood.trans_eq (T := 167935) h50 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_163840) (by norm_num) (by norm_num)
  have h52 := SegGood.trans_eq (T := 172031) h51 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_167936) (by norm_num) (by norm_num)
  have h53 := SegGood.trans_eq (T := 176127) h52 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_172032) (by norm_num) (by norm_num)
  have h54 := SegGood.trans_eq (T := 180223) h53 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_176128) (by norm_num) (by norm_num)
  have h55 := SegGood.trans_eq (T := 184319) h54 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_180224) (by norm_num) (by norm_num)
  have h56 := SegGood.trans_eq (T := 188415) h55 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_184320) (by norm_num) (by norm_num)
  have h57 := SegGood.trans_eq (T := 192511) h56 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_188416) (by norm_num) (by norm_num)
  have h58 := SegGood.trans_eq (T := 196607) h57 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_192512) (by norm_num) (by norm_num)
  have h59 := SegGood.trans_eq (T := 200703) h58 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_196608) (by norm_num) (by norm_num)
  have h60 := SegGood.trans_eq (T := 204799) h59 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_200704) (by norm_num) (by norm_num)
  have h61 := SegGood.trans_eq (T := 208895) h60 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_204800) (by norm_num) (by norm_num)
  have h62 := SegGood.trans_eq (T := 212991) h61 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_208896) (by norm_num) (by norm_num)
  have h63 := SegGood.trans_eq (T := 217087) h62 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_212992) (by norm_num) (by norm_num)
  have h64 := SegGood.trans_eq (T := 221183) h63 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_217088) (by norm_num) (by norm_num)
  have h65 := SegGood.trans_eq (T := 225279) h64 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_221184) (by norm_num) (by norm_num)
  have h66 := SegGood.trans_eq (T := 229375) h65 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_225280) (by norm_num) (by norm_num)
  have h67 := SegGood.trans_eq (T := 233471) h66 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_229376) (by norm_num) (by norm_num)
  have h68 := SegGood.trans_eq (T := 237567) h67 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_233472) (by norm_num) (by norm_num)
  have h69 := SegGood.trans_eq (T := 241663) h68 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_237568) (by norm_num) (by norm_num)
  have h70 := SegGood.trans_eq (T := 245759) h69 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_241664) (by norm_num) (by norm_num)
  have h71 := SegGood.trans_eq (T := 249855) h70 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_245760) (by norm_num) (by norm_num)
  have h72 := SegGood.trans_eq (T := 253951) h71 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_249856) (by norm_num) (by norm_num)
  have h73 := SegGood.trans_eq (T := 258047) h72 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_253952) (by norm_num) (by norm_num)
  have h74 := SegGood.trans_eq (T := 262143) h73 (smallCheck_sound _ _ _ _ _ MoebiusCert.Small.seg_258048) (by norm_num) (by norm_num)
  exact h74
end MoebiusCert.Agg

namespace MoebiusCert
theorem mertens_all : SegGood 1 1000013823 0 (-146) := by
  have h0 := MoebiusCert.Agg.small
  have h1 := SegGood.trans_eq (T := 25427967) h0 (MoebiusCert.Agg.large_00) (by norm_num) (by norm_num)
  have h2 := SegGood.trans_eq (T := 50593791) h1 (MoebiusCert.Agg.large_01) (by norm_num) (by norm_num)
  have h3 := SegGood.trans_eq (T := 75759615) h2 (MoebiusCert.Agg.large_02) (by norm_num) (by norm_num)
  have h4 := SegGood.trans_eq (T := 100925439) h3 (MoebiusCert.Agg.large_03) (by norm_num) (by norm_num)
  have h5 := SegGood.trans_eq (T := 126091263) h4 (MoebiusCert.Agg.large_04) (by norm_num) (by norm_num)
  have h6 := SegGood.trans_eq (T := 151257087) h5 (MoebiusCert.Agg.large_05) (by norm_num) (by norm_num)
  have h7 := SegGood.trans_eq (T := 176422911) h6 (MoebiusCert.Agg.large_06) (by norm_num) (by norm_num)
  have h8 := SegGood.trans_eq (T := 201588735) h7 (MoebiusCert.Agg.large_07) (by norm_num) (by norm_num)
  have h9 := SegGood.trans_eq (T := 226754559) h8 (MoebiusCert.Agg.large_08) (by norm_num) (by norm_num)
  have h10 := SegGood.trans_eq (T := 251920383) h9 (MoebiusCert.Agg.large_09) (by norm_num) (by norm_num)
  have h11 := SegGood.trans_eq (T := 277086207) h10 (MoebiusCert.Agg.large_10) (by norm_num) (by norm_num)
  have h12 := SegGood.trans_eq (T := 302252031) h11 (MoebiusCert.Agg.large_11) (by norm_num) (by norm_num)
  have h13 := SegGood.trans_eq (T := 327417855) h12 (MoebiusCert.Agg.large_12) (by norm_num) (by norm_num)
  have h14 := SegGood.trans_eq (T := 352583679) h13 (MoebiusCert.Agg.large_13) (by norm_num) (by norm_num)
  have h15 := SegGood.trans_eq (T := 377749503) h14 (MoebiusCert.Agg.large_14) (by norm_num) (by norm_num)
  have h16 := SegGood.trans_eq (T := 402915327) h15 (MoebiusCert.Agg.large_15) (by norm_num) (by norm_num)
  have h17 := SegGood.trans_eq (T := 428081151) h16 (MoebiusCert.Agg.large_16) (by norm_num) (by norm_num)
  have h18 := SegGood.trans_eq (T := 453246975) h17 (MoebiusCert.Agg.large_17) (by norm_num) (by norm_num)
  have h19 := SegGood.trans_eq (T := 478412799) h18 (MoebiusCert.Agg.large_18) (by norm_num) (by norm_num)
  have h20 := SegGood.trans_eq (T := 503578623) h19 (MoebiusCert.Agg.large_19) (by norm_num) (by norm_num)
  have h21 := SegGood.trans_eq (T := 528744447) h20 (MoebiusCert.Agg.large_20) (by norm_num) (by norm_num)
  have h22 := SegGood.trans_eq (T := 553910271) h21 (MoebiusCert.Agg.large_21) (by norm_num) (by norm_num)
  have h23 := SegGood.trans_eq (T := 579076095) h22 (MoebiusCert.Agg.large_22) (by norm_num) (by norm_num)
  have h24 := SegGood.trans_eq (T := 604241919) h23 (MoebiusCert.Agg.large_23) (by norm_num) (by norm_num)
  have h25 := SegGood.trans_eq (T := 629407743) h24 (MoebiusCert.Agg.large_24) (by norm_num) (by norm_num)
  have h26 := SegGood.trans_eq (T := 654573567) h25 (MoebiusCert.Agg.large_25) (by norm_num) (by norm_num)
  have h27 := SegGood.trans_eq (T := 679739391) h26 (MoebiusCert.Agg.large_26) (by norm_num) (by norm_num)
  have h28 := SegGood.trans_eq (T := 704905215) h27 (MoebiusCert.Agg.large_27) (by norm_num) (by norm_num)
  have h29 := SegGood.trans_eq (T := 730071039) h28 (MoebiusCert.Agg.large_28) (by norm_num) (by norm_num)
  have h30 := SegGood.trans_eq (T := 755236863) h29 (MoebiusCert.Agg.large_29) (by norm_num) (by norm_num)
  have h31 := SegGood.trans_eq (T := 780402687) h30 (MoebiusCert.Agg.large_30) (by norm_num) (by norm_num)
  have h32 := SegGood.trans_eq (T := 805568511) h31 (MoebiusCert.Agg.large_31) (by norm_num) (by norm_num)
  have h33 := SegGood.trans_eq (T := 830734335) h32 (MoebiusCert.Agg.large_32) (by norm_num) (by norm_num)
  have h34 := SegGood.trans_eq (T := 855900159) h33 (MoebiusCert.Agg.large_33) (by norm_num) (by norm_num)
  have h35 := SegGood.trans_eq (T := 881065983) h34 (MoebiusCert.Agg.large_34) (by norm_num) (by norm_num)
  have h36 := SegGood.trans_eq (T := 906231807) h35 (MoebiusCert.Agg.large_35) (by norm_num) (by norm_num)
  have h37 := SegGood.trans_eq (T := 931397631) h36 (MoebiusCert.Agg.large_36) (by norm_num) (by norm_num)
  have h38 := SegGood.trans_eq (T := 956563455) h37 (MoebiusCert.Agg.large_37) (by norm_num) (by norm_num)
  have h39 := SegGood.trans_eq (T := 981729279) h38 (MoebiusCert.Agg.large_38) (by norm_num) (by norm_num)
  have h40 := SegGood.trans_eq (T := 1000013823) h39 (MoebiusCert.Agg.large_39) (by norm_num) (by norm_num)
  exact h40
end MoebiusCert


