-- Prove2me | Definitions.hex_ee.hex_e8.Def_TaoFivePrimes_RHHighAllDirichletWords
-- name    : TaoFivePrimes_RHHighAllDirichletWords
-- status  : Definition
-- author  : @raresbuhai
-- created : 2026-10-15T05:32:50.21085+00:00
-- url     : https://prove2.me/theorems/eee814a4-cbe5-4bf3-bc86-9ffe39b13be1
-- title:
--   All50000 proposed finite Dirichlet words with bounded block lookup
-- statement:
--   Collects the33 existing proposed Dirichlet-word packets and gives an index lookup through1536-term packets and512-entry rows. The total50000-word length is checked by the ordinary kernel. This definition asserts no arithmetic/analytic correctness, binning identity, sign, count or RH.
-- source:
--   Existing Platt Fourier construction, DOI10.1090/mcom/3198. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Definitions.hex_34.hex_c5.Def_TaoFivePrimes_RHHighDirichletValues00
import Definitions.hex_9c.hex_c7.Def_TaoFivePrimes_RHHighDirichletValues01
import Definitions.hex_d9.hex_ea.Def_TaoFivePrimes_RHHighDirichletValues02
import Definitions.hex_19.hex_05.Def_TaoFivePrimes_RHHighDirichletValues03
import Definitions.hex_fa.hex_28.Def_TaoFivePrimes_RHHighDirichletValues04
import Definitions.hex_f0.hex_ad.Def_TaoFivePrimes_RHHighDirichletValues05
import Definitions.hex_c9.hex_ba.Def_TaoFivePrimes_RHHighDirichletValues06
import Definitions.hex_b8.hex_70.Def_TaoFivePrimes_RHHighDirichletValues07
import Definitions.hex_66.hex_92.Def_TaoFivePrimes_RHHighDirichletValues08
import Definitions.hex_fd.hex_73.Def_TaoFivePrimes_RHHighDirichletValues09
import Definitions.hex_07.hex_68.Def_TaoFivePrimes_RHHighDirichletValues10
import Definitions.hex_4f.hex_38.Def_TaoFivePrimes_RHHighDirichletValues11
import Definitions.hex_9a.hex_44.Def_TaoFivePrimes_RHHighDirichletValues12
import Definitions.hex_2e.hex_d9.Def_TaoFivePrimes_RHHighDirichletValues13
import Definitions.hex_bb.hex_f0.Def_TaoFivePrimes_RHHighDirichletValues14
import Definitions.hex_37.hex_da.Def_TaoFivePrimes_RHHighDirichletValues15
import Definitions.hex_b4.hex_54.Def_TaoFivePrimes_RHHighDirichletValues16
import Definitions.hex_6a.hex_1d.Def_TaoFivePrimes_RHHighDirichletValues17
import Definitions.hex_18.hex_e1.Def_TaoFivePrimes_RHHighDirichletValues18
import Definitions.hex_82.hex_4c.Def_TaoFivePrimes_RHHighDirichletValues19
import Definitions.hex_62.hex_49.Def_TaoFivePrimes_RHHighDirichletValues20
import Definitions.hex_22.hex_ea.Def_TaoFivePrimes_RHHighDirichletValues21
import Definitions.hex_cd.hex_4e.Def_TaoFivePrimes_RHHighDirichletValues22
import Definitions.hex_35.hex_64.Def_TaoFivePrimes_RHHighDirichletValues23
import Definitions.hex_3c.hex_d6.Def_TaoFivePrimes_RHHighDirichletValues24
import Definitions.hex_ca.hex_e6.Def_TaoFivePrimes_RHHighDirichletValues25
import Definitions.hex_6a.hex_a9.Def_TaoFivePrimes_RHHighDirichletValues26
import Definitions.hex_86.hex_fb.Def_TaoFivePrimes_RHHighDirichletValues27
import Definitions.hex_3c.hex_b2.Def_TaoFivePrimes_RHHighDirichletValues28
import Definitions.hex_78.hex_28.Def_TaoFivePrimes_RHHighDirichletValues29
import Definitions.hex_eb.hex_27.Def_TaoFivePrimes_RHHighDirichletValues30
import Definitions.hex_56.hex_12.Def_TaoFivePrimes_RHHighDirichletValues31
import Definitions.hex_c1.hex_98.Def_TaoFivePrimes_RHHighDirichletValues32
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace RHHighAllDirichletWords
noncomputable def packets : List (List (List Nat)) := [RHHighDirichletValues00.rows,RHHighDirichletValues01.rows,RHHighDirichletValues02.rows,RHHighDirichletValues03.rows,RHHighDirichletValues04.rows,RHHighDirichletValues05.rows,RHHighDirichletValues06.rows,RHHighDirichletValues07.rows,RHHighDirichletValues08.rows,RHHighDirichletValues09.rows,RHHighDirichletValues10.rows,RHHighDirichletValues11.rows,RHHighDirichletValues12.rows,RHHighDirichletValues13.rows,RHHighDirichletValues14.rows,RHHighDirichletValues15.rows,RHHighDirichletValues16.rows,RHHighDirichletValues17.rows,RHHighDirichletValues18.rows,RHHighDirichletValues19.rows,RHHighDirichletValues20.rows,RHHighDirichletValues21.rows,RHHighDirichletValues22.rows,RHHighDirichletValues23.rows,RHHighDirichletValues24.rows,RHHighDirichletValues25.rows,RHHighDirichletValues26.rows,RHHighDirichletValues27.rows,RHHighDirichletValues28.rows,RHHighDirichletValues29.rows,RHHighDirichletValues30.rows,RHHighDirichletValues31.rows,RHHighDirichletValues32.rows]
noncomputable def values : List Nat := packets.flatten.flatten
noncomputable def word (n : Nat) : Nat :=
  let i:=n-1
  let rows:=(packets[i/1536]?).getD []
  let row:=(rows[(i%1536)/512]?).getD []
  (row[i%512]?).getD 0
theorem values_length : values.length=50000 := by decide +kernel
end RHHighAllDirichletWords
noncomputable def TaoFivePrimes_RHHighAllDirichletWords : Nat := 50000


