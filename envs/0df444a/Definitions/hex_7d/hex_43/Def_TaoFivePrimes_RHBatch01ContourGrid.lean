-- Prove2me | Definitions.hex_7d.hex_43.Def_TaoFivePrimes_RHBatch01ContourGrid
-- name    : TaoFivePrimes_RHBatch01ContourGrid
-- status  : Definition
-- author  : @raresbuhai
-- created : 2026-10-15T17:08:12.105453+00:00
-- url     : https://prove2.me/theorems/7d431b01-6a0c-43a3-a091-322a480ceb17
-- title:
--   Proposed polynomial jet tables on all four contour edges
-- statement:
--   Transparent lookup into the24 existing proposed horizontal FFT output tables and the two existing proposed vertical jet tables. Bottom coefficients are complex conjugates of upper coefficients. Lists data only and asserts no analytic accuracy, nonvanishing, winding, count or RH result.
-- source:
--   Platt Fourier polynomial DOI10.1090/mcom/3198. Attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f7.hex_24.Def_TaoFivePrimes_RHBatch01VerticalJetsLeft
import Definitions.hex_03.hex_ad.Def_TaoFivePrimes_RHBatch01VerticalJetsRight
import Definitions.hex_fd.hex_ea.Def_TaoFivePrimes_RHBatch01ContourOutput00
import Definitions.hex_53.hex_66.Def_TaoFivePrimes_RHBatch01ContourOutputUpperNeg64K01
import Definitions.hex_ce.hex_f3.Def_TaoFivePrimes_RHBatch01ContourOutputUpperNeg64K02
import Definitions.hex_bb.hex_28.Def_TaoFivePrimes_RHBatch01ContourOutputUpperNeg64K03
import Definitions.hex_55.hex_32.Def_TaoFivePrimes_RHBatch01ContourOutputUpperNeg64K04
import Definitions.hex_4d.hex_76.Def_TaoFivePrimes_RHBatch01ContourOutputUpperNeg64K05
import Definitions.hex_6c.hex_9d.Def_TaoFivePrimes_RHBatch01ContourOutputUpperNeg64K06
import Definitions.hex_d2.hex_2b.Def_TaoFivePrimes_RHBatch01ContourOutputUpperNeg64K07
import Definitions.hex_2f.hex_08.Def_TaoFivePrimes_RHBatch01ContourOutputUpperZeroK00
import Definitions.hex_cb.hex_2c.Def_TaoFivePrimes_RHBatch01ContourOutputUpperZeroK01
import Definitions.hex_11.hex_b4.Def_TaoFivePrimes_RHBatch01ContourOutputUpperZeroK02
import Definitions.hex_32.hex_58.Def_TaoFivePrimes_RHBatch01ContourOutputUpperZeroK03
import Definitions.hex_3d.hex_77.Def_TaoFivePrimes_RHBatch01ContourOutputUpperZeroK04
import Definitions.hex_57.hex_d1.Def_TaoFivePrimes_RHBatch01ContourOutputUpperZeroK05
import Definitions.hex_54.hex_6d.Def_TaoFivePrimes_RHBatch01ContourOutputUpperZeroK06
import Definitions.hex_66.hex_6a.Def_TaoFivePrimes_RHBatch01ContourOutputUpperZeroK07
import Definitions.hex_f2.hex_16.Def_TaoFivePrimes_RHBatch01ContourOutputUpperPos64K00
import Definitions.hex_65.hex_28.Def_TaoFivePrimes_RHBatch01ContourOutputUpperPos64K01
import Definitions.hex_2c.hex_77.Def_TaoFivePrimes_RHBatch01ContourOutputUpperPos64K02
import Definitions.hex_0e.hex_a3.Def_TaoFivePrimes_RHBatch01ContourOutputUpperPos64K03
import Definitions.hex_1a.hex_9a.Def_TaoFivePrimes_RHBatch01ContourOutputUpperPos64K04
import Definitions.hex_15.hex_8a.Def_TaoFivePrimes_RHBatch01ContourOutputUpperPos64K05
import Definitions.hex_b5.hex_19.Def_TaoFivePrimes_RHBatch01ContourOutputUpperPos64K06
import Definitions.hex_8b.hex_f6.Def_TaoFivePrimes_RHBatch01ContourOutputUpperPos64K07
set_option autoImplicit false
namespace RHBatch01ContourGrid
noncomputable def horizontalRows : List (List (List (List Nat))) := [[RHBatch01ContourOutput00.rows,RHBatch01ContourOutputUpperNeg64K01.rows,RHBatch01ContourOutputUpperNeg64K02.rows,RHBatch01ContourOutputUpperNeg64K03.rows,RHBatch01ContourOutputUpperNeg64K04.rows,RHBatch01ContourOutputUpperNeg64K05.rows,RHBatch01ContourOutputUpperNeg64K06.rows,RHBatch01ContourOutputUpperNeg64K07.rows],[RHBatch01ContourOutputUpperZeroK00.rows,RHBatch01ContourOutputUpperZeroK01.rows,RHBatch01ContourOutputUpperZeroK02.rows,RHBatch01ContourOutputUpperZeroK03.rows,RHBatch01ContourOutputUpperZeroK04.rows,RHBatch01ContourOutputUpperZeroK05.rows,RHBatch01ContourOutputUpperZeroK06.rows,RHBatch01ContourOutputUpperZeroK07.rows],[RHBatch01ContourOutputUpperPos64K00.rows,RHBatch01ContourOutputUpperPos64K01.rows,RHBatch01ContourOutputUpperPos64K02.rows,RHBatch01ContourOutputUpperPos64K03.rows,RHBatch01ContourOutputUpperPos64K04.rows,RHBatch01ContourOutputUpperPos64K05.rows,RHBatch01ContourOutputUpperPos64K06.rows,RHBatch01ContourOutputUpperPos64K07.rows]]
noncomputable def horizontal (j k : Nat) : Int×Int :=
 let t:=if j<2048 then 0 else if j<4096 then 1 else 2
 let rs:=(((horizontalRows[t]?).getD [])[k]?).getD []
 RHHighContourVector.decode ((((rs[(j%2048)/512]?).getD [])[j%512]?).getD 0)
noncomputable def verticalRows : List (List (List Nat)) :=
 [RHBatch01VerticalJetsRight.rows,RHBatch01VerticalJetsLeft.rows]
noncomputable def jet (e j k : Nat) : Int×Int :=
 if e=0 ∨ e=2 then
  let p:=horizontal j k
  if e=0 then (p.1,-p.2) else p
 else RHHighContourVector.decode ((((((verticalRows[if e=1 then 0 else 1]?).getD [])[j]?).getD [])[k]?).getD 0)
noncomputable def cells (e : Nat) : Nat := if e=0 ∨ e=2 then 4096 else 128
end RHBatch01ContourGrid
noncomputable def TaoFivePrimes_RHBatch01ContourGrid : Nat := 8448


