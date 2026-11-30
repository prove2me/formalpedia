-- Prove2me | solution 1 for TaoFivePrimes.rh_batch01_new256_all_arithmetic_checked
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-10-16T17:52:49.694896+00:00
-- url     : https://prove2.me/submissions/f9edbf90-0f52-4599-9fc0-383885346099

import Mathlib.Tactic.IntervalCases
import Definitions.hex_7c.hex_d5.Def_TaoFivePrimes_RHBatch01New256CompactReference
import Theorems.hex_75.hex_ed.Thm_TaoFivePrimes_rh_batch01_new256_compact_block00
import Theorems.hex_0c.hex_db.Thm_TaoFivePrimes_rh_batch01_new256_compact_block01
import Theorems.hex_6f.hex_6f.Thm_TaoFivePrimes_rh_batch01_new256_compact_block02
import Theorems.hex_19.hex_9d.Thm_TaoFivePrimes_rh_batch01_new256_compact_block03
import Theorems.hex_c4.hex_32.Thm_TaoFivePrimes_rh_batch01_new256_compact_block04
import Theorems.hex_87.hex_4b.Thm_TaoFivePrimes_rh_batch01_new256_compact_block05
import Theorems.hex_13.hex_26.Thm_TaoFivePrimes_rh_batch01_new256_compact_block06
import Theorems.hex_b5.hex_b1.Thm_TaoFivePrimes_rh_batch01_new256_compact_block07
import Theorems.hex_85.hex_e4.Thm_TaoFivePrimes_rh_batch01_new256_compact_block08
import Theorems.hex_d1.hex_70.Thm_TaoFivePrimes_rh_batch01_new256_compact_block09
import Theorems.hex_71.hex_78.Thm_TaoFivePrimes_rh_batch01_new256_compact_block10
import Theorems.hex_f1.hex_07.Thm_TaoFivePrimes_rh_batch01_new256_compact_block11
import Theorems.hex_2f.hex_e5.Thm_TaoFivePrimes_rh_batch01_new256_compact_block12
import Theorems.hex_ee.hex_c3.Thm_TaoFivePrimes_rh_batch01_new256_compact_block13
import Theorems.hex_eb.hex_c4.Thm_TaoFivePrimes_rh_batch01_new256_compact_block14
import Theorems.hex_29.hex_29.Thm_TaoFivePrimes_rh_batch01_new256_compact_block15
import Theorems.hex_52.hex_d0.Thm_TaoFivePrimes_rh_batch01_new256_compact_block16
import Theorems.hex_29.hex_96.Thm_TaoFivePrimes_rh_batch01_new256_compact_block17
import Theorems.hex_ac.hex_c8.Thm_TaoFivePrimes_rh_batch01_new256_compact_block18
import Theorems.hex_11.hex_49.Thm_TaoFivePrimes_rh_batch01_new256_compact_block19
import Theorems.hex_82.hex_5c.Thm_TaoFivePrimes_rh_batch01_new256_compact_block20
import Theorems.hex_58.hex_17.Thm_TaoFivePrimes_rh_batch01_new256_compact_block21
import Theorems.hex_99.hex_b1.Thm_TaoFivePrimes_rh_batch01_new256_compact_block22
import Theorems.hex_ce.hex_fe.Thm_TaoFivePrimes_rh_batch01_new256_compact_block23
import Theorems.hex_2c.hex_67.Thm_TaoFivePrimes_rh_batch01_new256_compact_block24
import Theorems.hex_38.hex_16.Thm_TaoFivePrimes_rh_batch01_new256_compact_block25
import Theorems.hex_04.hex_6f.Thm_TaoFivePrimes_rh_batch01_new256_compact_block26
import Theorems.hex_61.hex_6f.Thm_TaoFivePrimes_rh_batch01_new256_compact_block27
import Theorems.hex_0f.hex_c8.Thm_TaoFivePrimes_rh_batch01_new256_compact_block28
import Theorems.hex_19.hex_fd.Thm_TaoFivePrimes_rh_batch01_new256_compact_block29
import Theorems.hex_6a.hex_ea.Thm_TaoFivePrimes_rh_batch01_new256_compact_block30
import Theorems.hex_59.hex_19.Thm_TaoFivePrimes_rh_batch01_new256_compact_block31
import Theorems.hex_38.hex_f2.Thm_TaoFivePrimes_rh_batch01_new256_compact_block32
import Theorems.hex_4e.hex_fb.Thm_TaoFivePrimes_rh_batch01_new256_compact_block33
import Theorems.hex_7b.hex_16.Thm_TaoFivePrimes_rh_batch01_new256_compact_block34
import Theorems.hex_cd.hex_19.Thm_TaoFivePrimes_rh_batch01_new256_compact_block35
import Theorems.hex_99.hex_6d.Thm_TaoFivePrimes_rh_batch01_new256_compact_block36
import Theorems.hex_0b.hex_db.Thm_TaoFivePrimes_rh_batch01_new256_compact_block37
import Theorems.hex_17.hex_a2.Thm_TaoFivePrimes_rh_batch01_new256_compact_block38
import Theorems.hex_04.hex_97.Thm_TaoFivePrimes_rh_batch01_new256_compact_block39
import Theorems.hex_c4.hex_3f.Thm_TaoFivePrimes_rh_batch01_new256_compact_block40
import Theorems.hex_11.hex_aa.Thm_TaoFivePrimes_rh_batch01_new256_compact_block41
import Theorems.hex_d0.hex_72.Thm_TaoFivePrimes_rh_batch01_new256_compact_block42
import Theorems.hex_10.hex_cf.Thm_TaoFivePrimes_rh_batch01_new256_compact_block43
import Theorems.hex_6f.hex_73.Thm_TaoFivePrimes_rh_batch01_new256_compact_block44
import Theorems.hex_e3.hex_60.Thm_TaoFivePrimes_rh_batch01_new256_compact_block45
import Theorems.hex_ad.hex_09.Thm_TaoFivePrimes_rh_batch01_new256_compact_block46
import Theorems.hex_a1.hex_c8.Thm_TaoFivePrimes_rh_batch01_new256_compact_block47
import Theorems.hex_eb.hex_ff.Thm_TaoFivePrimes_rh_batch01_new256_compact_block48
import Theorems.hex_cd.hex_a1.Thm_TaoFivePrimes_rh_batch01_new256_compact_block49
import Theorems.hex_70.hex_77.Thm_TaoFivePrimes_rh_batch01_new256_compact_block50
import Theorems.hex_c7.hex_45.Thm_TaoFivePrimes_rh_batch01_new256_compact_block51
import Theorems.hex_c5.hex_99.Thm_TaoFivePrimes_rh_batch01_new256_compact_block52
import Theorems.hex_3d.hex_fb.Thm_TaoFivePrimes_rh_batch01_new256_compact_block53
import Theorems.hex_de.hex_db.Thm_TaoFivePrimes_rh_batch01_new256_compact_block54
import Theorems.hex_dc.hex_cc.Thm_TaoFivePrimes_rh_batch01_new256_compact_block55
import Theorems.hex_03.hex_50.Thm_TaoFivePrimes_rh_batch01_new256_compact_block56
import Theorems.hex_a4.hex_45.Thm_TaoFivePrimes_rh_batch01_new256_compact_block57
import Theorems.hex_82.hex_59.Thm_TaoFivePrimes_rh_batch01_new256_compact_block58
import Theorems.hex_4e.hex_60.Thm_TaoFivePrimes_rh_batch01_new256_compact_block59
import Theorems.hex_f4.hex_78.Thm_TaoFivePrimes_rh_batch01_new256_compact_block60
import Theorems.hex_68.hex_1a.Thm_TaoFivePrimes_rh_batch01_new256_compact_block61
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace RHBatch01New256RHFastCheckedComposition256Proof
lemma member (a n:Nat) (h:RHBatch01New256CompactReference.block a n=true) (j:Nat) (hlo:a ≤ j) (hhi:j<a+n) :
 RHBatch01New256CompactReference.checked j=true := by
 have hr:j-a<n:=by omega
 have he:a+(j-a)=j:=by omega
 have hm:=List.all_eq_true.mp h (j-a) (List.mem_range.mpr hr)
 change RHBatch01New256CompactReference.checked (a+(j-a))=true at hm
 rwa [he] at hm
end RHBatch01New256RHFastCheckedComposition256Proof

theorem solution (j:Nat) (hj:j<1954) : RHBatch01New256CompactReference.checked j=true := by
 have hb:j/32<62:=by omega
 generalize he:j/32=b at hb
 interval_cases b
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 0 32 TaoFivePrimes.rh_batch01_new256_compact_block00 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 32 32 TaoFivePrimes.rh_batch01_new256_compact_block01 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 64 32 TaoFivePrimes.rh_batch01_new256_compact_block02 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 96 32 TaoFivePrimes.rh_batch01_new256_compact_block03 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 128 32 TaoFivePrimes.rh_batch01_new256_compact_block04 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 160 32 TaoFivePrimes.rh_batch01_new256_compact_block05 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 192 32 TaoFivePrimes.rh_batch01_new256_compact_block06 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 224 32 TaoFivePrimes.rh_batch01_new256_compact_block07 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 256 32 TaoFivePrimes.rh_batch01_new256_compact_block08 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 288 32 TaoFivePrimes.rh_batch01_new256_compact_block09 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 320 32 TaoFivePrimes.rh_batch01_new256_compact_block10 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 352 32 TaoFivePrimes.rh_batch01_new256_compact_block11 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 384 32 TaoFivePrimes.rh_batch01_new256_compact_block12 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 416 32 TaoFivePrimes.rh_batch01_new256_compact_block13 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 448 32 TaoFivePrimes.rh_batch01_new256_compact_block14 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 480 32 TaoFivePrimes.rh_batch01_new256_compact_block15 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 512 32 TaoFivePrimes.rh_batch01_new256_compact_block16 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 544 32 TaoFivePrimes.rh_batch01_new256_compact_block17 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 576 32 TaoFivePrimes.rh_batch01_new256_compact_block18 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 608 32 TaoFivePrimes.rh_batch01_new256_compact_block19 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 640 32 TaoFivePrimes.rh_batch01_new256_compact_block20 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 672 32 TaoFivePrimes.rh_batch01_new256_compact_block21 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 704 32 TaoFivePrimes.rh_batch01_new256_compact_block22 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 736 32 TaoFivePrimes.rh_batch01_new256_compact_block23 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 768 32 TaoFivePrimes.rh_batch01_new256_compact_block24 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 800 32 TaoFivePrimes.rh_batch01_new256_compact_block25 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 832 32 TaoFivePrimes.rh_batch01_new256_compact_block26 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 864 32 TaoFivePrimes.rh_batch01_new256_compact_block27 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 896 32 TaoFivePrimes.rh_batch01_new256_compact_block28 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 928 32 TaoFivePrimes.rh_batch01_new256_compact_block29 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 960 32 TaoFivePrimes.rh_batch01_new256_compact_block30 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 992 32 TaoFivePrimes.rh_batch01_new256_compact_block31 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1024 32 TaoFivePrimes.rh_batch01_new256_compact_block32 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1056 32 TaoFivePrimes.rh_batch01_new256_compact_block33 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1088 32 TaoFivePrimes.rh_batch01_new256_compact_block34 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1120 32 TaoFivePrimes.rh_batch01_new256_compact_block35 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1152 32 TaoFivePrimes.rh_batch01_new256_compact_block36 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1184 32 TaoFivePrimes.rh_batch01_new256_compact_block37 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1216 32 TaoFivePrimes.rh_batch01_new256_compact_block38 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1248 32 TaoFivePrimes.rh_batch01_new256_compact_block39 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1280 32 TaoFivePrimes.rh_batch01_new256_compact_block40 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1312 32 TaoFivePrimes.rh_batch01_new256_compact_block41 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1344 32 TaoFivePrimes.rh_batch01_new256_compact_block42 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1376 32 TaoFivePrimes.rh_batch01_new256_compact_block43 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1408 32 TaoFivePrimes.rh_batch01_new256_compact_block44 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1440 32 TaoFivePrimes.rh_batch01_new256_compact_block45 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1472 32 TaoFivePrimes.rh_batch01_new256_compact_block46 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1504 32 TaoFivePrimes.rh_batch01_new256_compact_block47 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1536 32 TaoFivePrimes.rh_batch01_new256_compact_block48 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1568 32 TaoFivePrimes.rh_batch01_new256_compact_block49 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1600 32 TaoFivePrimes.rh_batch01_new256_compact_block50 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1632 32 TaoFivePrimes.rh_batch01_new256_compact_block51 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1664 32 TaoFivePrimes.rh_batch01_new256_compact_block52 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1696 32 TaoFivePrimes.rh_batch01_new256_compact_block53 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1728 32 TaoFivePrimes.rh_batch01_new256_compact_block54 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1760 32 TaoFivePrimes.rh_batch01_new256_compact_block55 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1792 32 TaoFivePrimes.rh_batch01_new256_compact_block56 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1824 32 TaoFivePrimes.rh_batch01_new256_compact_block57 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1856 32 TaoFivePrimes.rh_batch01_new256_compact_block58 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1888 32 TaoFivePrimes.rh_batch01_new256_compact_block59 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1920 32 TaoFivePrimes.rh_batch01_new256_compact_block60 j (by omega) (by omega)
 · exact RHBatch01New256RHFastCheckedComposition256Proof.member 1952 2 TaoFivePrimes.rh_batch01_new256_compact_block61 j (by omega) (by omega)
#print axioms solution
