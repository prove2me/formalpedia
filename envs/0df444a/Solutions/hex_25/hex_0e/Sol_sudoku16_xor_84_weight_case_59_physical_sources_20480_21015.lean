-- Prove2me | solution 1 for sudoku16_xor_84_weight_case_59_physical_sources_20480_21015
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:03:44.916151+00:00
-- url     : https://prove2.me/submissions/d24f03cd-465a-42aa-bafc-519a231c0cb8

import Definitions.hex_74.hex_ad.Def_sudoku16_xor_84_initial_clause_check
import Definitions.hex_96.hex_3b.Def_sudoku16_xor_84_weight_case_59_clause_satisfied
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private def route20480Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x3a9b73a000010b8000010a8000010a00000109803eb22b200b7abb200f78bb2 else 0x32f9b3a02f53b3a00f5bb3a02b1fb3a03e8f33a02d1fb3a000010e0000010d8) else (if k<3 then 0x2bb0fc201fab33a02f1bb3a035abb3a036b9b3a03adb33a02b5bb3a031ebb3a else 0x12d8000012c8000012c0000012b803eb22c201f1abc203c9aac202b5abc2)) else (if k<6 then (if k<5 then 0x36b9b4a03adb34a02b5bb4a031ebb4a02e5bb4a00001300000012f802adb74a else 0x36e9b52000013d8000013d00000135801fab34a02fb1b4a02f1bb4a035abb4a) else (if k<7 then 0x35e9b5a0000152000001518034f975a000014f8032f9b5202f53b5200f5bb52 else 0x15b8035e3b62015ebb6200001588017ab7620000156803e5b35a02f53b5a))) else (if k<12 then (if k<10 then (if k<9 then 0x16380000163000001628031ebb6a035e3b6a00001600000015f8000015d8 else 0x36b9b7202b5bb72031ebb72032f9b72035e3b72000016700000166800001648) else (if k<11 then 0x3eb22fa03d32bfa03c9aafa00b7abfa0197abfa01fab37202f1bb72035abb72 else 0xe8000000a0000000600000000001b3abfa01b3abb2039b2b8201b3ab82)) else (if k<14 then (if k<13 then 0x308000002e0000002a000000248000001f8000001c80000018800000178 else 0x1b7ab02000003b8000003a800000360000003500177ab0201d7ab0200000328) else (if k<15 then 0x51001f3ab02000004d800000490000004800000043800000428039f2b02 else 0x6580000063000000628000005f000000598000005780000054000000518))))
def route20480 (i : Nat) := (route20480Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit20480 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (20480+x)) (route20480 x)
private theorem certificate20480 : (List.range 128).all audit20480=true := by decide +kernel
private theorem block20480 (j : Nat) (low : 20480≤j) (high : j<20608) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-20480<128 := by omega
  have same : 20480+(j-20480)=j := by omega
  have ok:=List.all_eq_true.mp certificate20480 (j-20480) (List.mem_range.mpr lt)
  exact ⟨route20480 (j-20480), by simpa only [audit20480,same] using ok⟩
private def route20608Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x808000007c0000007880000077800000740000006f8000006d8000006d0 else 0x900000008f8000008e0035e7a92000008a80000088003adb692036f9e12) else (if k<3 then 0x36f9e1a016f9e9a000009b80000099800000980035eba920000095000000920 else 0xa7002f5ba9a036f9a9a02f57a9a035e7a9a02f5fa1a00f5fa9a035efa1a)) else (if k<6 then (if k<5 then 0x3adf2a200000b7800000b7000000b68035efa2200000ad000000ac8034f9ea2 else 0xca800000c98035ebaa200000c4000000c3000000c2800000ba000000b98) else (if k<7 then 0xf5faaa034efaaa00000dc000000db0036f96aa034f9eaa00000d1800000cf8 else 0xf3000000f2800000f2000000f1800000e7000000e6802f57aaa035e7aaa))) else (if k<12 then (if k<10 then (if k<9 then 0x1f3a732000010500000100800000fe800000fb000000f6000000f5002f5baaa else 0x36f9e3a03a9f6ba01faf63a03acf6ba03adf63a01f3ab3201b7ab3200f7ab32) else (if k<11 then 0x2b5faba02d5faba02f5fa3a00f5faba035efa3a01fab6ba03adb6ba032f9eba else 0x2fb0f42000011680000114002f5baba035ebaba036f9aba01faf2ba03adf2ba)) else (if k<14 then (if k<13 then 0x126001f5ab420000123000001228000011e0000011d802b5eb42000011c8 else 0x2f5fa4a035cfaca035efa4a01fab6ca036b9eca03adb6ca01faf64a00001288) else (if k<15 then 0x36f9e5202f5baca035ebaca036f9aca01faf2ca02fb5aca03adf2ca02e5faca else 0x142800001420000014100000140002f57ad200f5fad2000013a8036e9ed2))))
def route20608 (i : Nat) := (route20608Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit20608 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (20608+x)) (route20608 x)
private theorem certificate20608 : (List.range 128).all audit20608=true := by decide +kernel
private theorem block20608 (j : Nat) (low : 20608≤j) (high : j<20736) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-20608<128 := by omega
  have same : 20608+(j-20608)=j := by omega
  have ok:=List.all_eq_true.mp certificate20608 (j-20608) (List.mem_range.mpr lt)
  exact ⟨route20608 (j-20608), by simpa only [audit20608,same] using ok⟩
private def route20736Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x2fb5e6a035e7ae202f57ada035edada034f9eda000014b8000014a8036f9ad2 else 0x35efa72032f9ef2036f9e7201faf672035ebaea031efaea035e7aea035efa6a) else (if k<3 then 0x36f9af201faf2f2035afaf2031efaf2035e7af202f5daf202f5fa7200f5faf2 else 0x3d72b7a00f7ab7a01d7ab7a0197eb7a000016c00000169002f5baf2035ebaf2)) else (if k<6 then (if k<5 then 0x177000001728000017200000171800001710000017080000170001b7ab7a else 0x18280000182000001818000017f0000017c8000017b80000179800001788) else (if k<7 then 0x188800001878000018680000186000001858000018400000183800001830 else 0x19400000193000001908000018e8000018e0000018d0000018a000001898))) else (if k<12 then (if k<10 then (if k<9 then 0x1a0800001a00000019f8000019e8000019c0000019b00000198800001978 else 0x1a9800001a9000001a8800001a8000001a6800001a4000001a3000001a10) else (if k<11 then 0x1b5800001b4800001b4000001b3800001b3000001b0800001ae800001ad0 else 0x1bb800001b9800001b9000001b8800001b8000001b7000001b6800001b60)) else (if k<14 then (if k<13 then 0x1c8800001c5000001c2800001c1800001c0000001bf000001be000001bc0 else 0x1d2800001d1800001d1000001d0000001cf800001cd000001ca800001ca0) else (if k<15 then 0x1e1000001dd800001dd000001dc800001dc000001d6000001d5000001d30 else 0x1ea000001e9800001e9000001e7800001e7000001e6800001e6000001e38))))
def route20736 (i : Nat) := (route20736Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit20736 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (20736+x)) (route20736 x)
private theorem certificate20736 : (List.range 128).all audit20736=true := by decide +kernel
private theorem block20736 (j : Nat) (low : 20736≤j) (high : j<20864) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-20736<128 := by omega
  have same : 20736+(j-20736)=j := by omega
  have ok:=List.all_eq_true.mp certificate20736 (j-20736) (List.mem_range.mpr lt)
  exact ⟨route20736 (j-20736), by simpa only [audit20736,same] using ok⟩
private def route20864Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x1f3800001f2800001f1000001f0000001ee000001ed800001eb800001eb0 else 0x201800001ff000001fb800001fb000001fa800001fa000001f8800001f60) else (if k<3 then 0x208000002078000020700000206800002058000020500000204800002040 else 0x21400000211800002108000020f0000020e0000020c0000020b800002090)) else (if k<6 then (if k<5 then 0x2238000022300000222000002218000021f0000021c8000021c000002168 else 0x2310000022e8000022e0000022a800002280000022700000225000002248) else (if k<7 then 0x23a000002390000023700000236800002358000023500000234000002338 else 0x25b8000025b0000025a800002578000025580000255000002548000023c8))) else (if k<12 then (if k<10 then (if k<9 then 0x2668000026580000264000002618000025e0000025d0000025c8000025c0 else 0x2748000026b8000026a8000026a000002690000026800000267800002670) else (if k<11 then 0x27e0000027c8000027a00000279000002788000027800000277800002750 else 0x29480000289800002880000028700000286800002808000027f8000027f0)) else (if k<14 then (if k<13 then 0x2a58000029b8000029a00000298800002970000029600000295800002950 else 0x2b4800002ac800002ab000002a9800002a8000002a7000002a6800002a60) else (if k<15 then 0x2ca800002c1800002c0000002bf000002be800002b7800002b6000002b50 else 0x2d6800002d6000002d5800002cf000002ce000002cd800002cd000002cc8))))
def route20864 (i : Nat) := (route20864Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit20864 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (20864+x)) (route20864 x)
private theorem certificate20864 : (List.range 128).all audit20864=true := by decide +kernel
private theorem block20864 (j : Nat) (low : 20864≤j) (high : j<20992) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-20864<128 := by omega
  have same : 20864+(j-20864)=j := by omega
  have ok:=List.all_eq_true.mp certificate20864 (j-20864) (List.mem_range.mpr lt)
  exact ⟨route20864 (j-20864), by simpa only [audit20864,same] using ok⟩
private def route20992Pages (k : Nat) : Nat := (if k<1 then 0x39f6e0200002e0800002e0000002da800002da000002d8800002d8000002d70 else (if k<2 then 0xf7aeb201f7ae3201d7aeb201f7aa82039f6a82039f2e8201f7ae0201d7ae82 else 0x1f7aafa00f7aefa01f7ae7a02f5eac201f5aec202fb4ec201f7aab201f7a6b2))
def route20992 (i : Nat) := (route20992Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit20992 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (20992+x)) (route20992 x)
private theorem certificate20992 : (List.range 24).all audit20992=true := by decide +kernel
private theorem block20992 (j : Nat) (low : 20992≤j) (high : j<21016) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-20992<24 := by omega
  have same : 20992+(j-20992)=j := by omega
  have ok:=List.all_eq_true.mp certificate20992 (j-20992) (List.mem_range.mpr lt)
  exact ⟨route20992 (j-20992), by simpa only [audit20992,same] using ok⟩
theorem solution (j : Nat) (low : 20480≤j) (high : j<21016) : ∃ route, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) route=true := by
  by_cases cut : j<20736
  ·
    by_cases cut : j<20608
    ·
      exact block20480 j (by omega) (by omega)
    ·
      exact block20608 j (by omega) (by omega)
  ·
    by_cases cut : j<20864
    ·
      exact block20736 j (by omega) (by omega)
    ·
      by_cases cut : j<20992
      ·
        exact block20864 j (by omega) (by omega)
      ·
        exact block20992 j (by omega) (by omega)
#print axioms solution
