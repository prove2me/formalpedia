-- Prove2me | Definitions.hex_e5.hex_28.Def_TaoFivePrimes_RHBatch01GammaFourierTable
-- name    : TaoFivePrimes_RHBatch01GammaFourierTable
-- status  : Definition
-- author  : @raresbuhai
-- created : 2026-10-16T15:33:46.789087+00:00
-- url     : https://prove2.me/theorems/e528613c-fe33-4cb9-af22-50c494bcbe33
-- title:
--   The24 proposed signed gamma moment Fourier tables
-- statement:
--   Transparent lookup into the24 existing gamma FFT output tables, with the(-1)^j factor and scaling by2^85. Defines only proposed values, without analytic accuracy, sign, winding, count or RH assertions.
-- source:
--   Platt DOI10.1090/mcom/3198. Original attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Definitions.hex_4f.hex_ea.Def_TaoFivePrimes_RHBatch01ZetaCorrelation
import Definitions.hex_c9.hex_f3.Def_TaoFivePrimes_RHBatch01FFTPositive00
import Definitions.hex_82.hex_de.Def_TaoFivePrimes_RHBatch01FFTPositive01
import Definitions.hex_b3.hex_81.Def_TaoFivePrimes_RHBatch01FFTPositive02
import Definitions.hex_b5.hex_1f.Def_TaoFivePrimes_RHBatch01FFTPositive03
import Definitions.hex_c9.hex_e8.Def_TaoFivePrimes_RHBatch01FFTPositive04
import Definitions.hex_a5.hex_b4.Def_TaoFivePrimes_RHBatch01FFTPositive05
import Definitions.hex_61.hex_8d.Def_TaoFivePrimes_RHBatch01FFTPositive06
import Definitions.hex_21.hex_19.Def_TaoFivePrimes_RHBatch01FFTPositive07
import Definitions.hex_54.hex_06.Def_TaoFivePrimes_RHBatch01FFTPositive08
import Definitions.hex_40.hex_3c.Def_TaoFivePrimes_RHBatch01FFTPositive09
import Definitions.hex_cd.hex_0a.Def_TaoFivePrimes_RHBatch01FFTPositive10
import Definitions.hex_e4.hex_bd.Def_TaoFivePrimes_RHBatch01FFTPositive11
import Definitions.hex_0b.hex_6c.Def_TaoFivePrimes_RHBatch01FFTPositive12
import Definitions.hex_7d.hex_0e.Def_TaoFivePrimes_RHBatch01FFTPositive13
import Definitions.hex_b3.hex_87.Def_TaoFivePrimes_RHBatch01FFTPositive14
import Definitions.hex_0e.hex_08.Def_TaoFivePrimes_RHBatch01FFTPositive15
import Definitions.hex_df.hex_05.Def_TaoFivePrimes_RHBatch01FFTPositive16
import Definitions.hex_0d.hex_94.Def_TaoFivePrimes_RHBatch01FFTPositive17
import Definitions.hex_e7.hex_a5.Def_TaoFivePrimes_RHBatch01FFTPositive18
import Definitions.hex_2e.hex_40.Def_TaoFivePrimes_RHBatch01FFTPositive19
import Definitions.hex_23.hex_09.Def_TaoFivePrimes_RHBatch01FFTPositive20
import Definitions.hex_9e.hex_b6.Def_TaoFivePrimes_RHBatch01FFTPositive21
import Definitions.hex_4c.hex_15.Def_TaoFivePrimes_RHBatch01FFTPositive22
import Definitions.hex_5f.hex_4c.Def_TaoFivePrimes_RHBatch01FFTPositive23
namespace RHBatch01GammaFourierTable
noncomputable def packets : List (List Nat) := [RHBatch01FFTPositive00.rows.flatten,RHBatch01FFTPositive01.rows.flatten,RHBatch01FFTPositive02.rows.flatten,RHBatch01FFTPositive03.rows.flatten,RHBatch01FFTPositive04.rows.flatten,RHBatch01FFTPositive05.rows.flatten,RHBatch01FFTPositive06.rows.flatten,RHBatch01FFTPositive07.rows.flatten,RHBatch01FFTPositive08.rows.flatten,RHBatch01FFTPositive09.rows.flatten,RHBatch01FFTPositive10.rows.flatten,RHBatch01FFTPositive11.rows.flatten,RHBatch01FFTPositive12.rows.flatten,RHBatch01FFTPositive13.rows.flatten,RHBatch01FFTPositive14.rows.flatten,RHBatch01FFTPositive15.rows.flatten,RHBatch01FFTPositive16.rows.flatten,RHBatch01FFTPositive17.rows.flatten,RHBatch01FFTPositive18.rows.flatten,RHBatch01FFTPositive19.rows.flatten,RHBatch01FFTPositive20.rows.flatten,RHBatch01FFTPositive21.rows.flatten,RHBatch01FFTPositive22.rows.flatten,RHBatch01FFTPositive23.rows.flatten]
noncomputable def values (k : Nat) : List Nat := (packets[k]?).getD []
noncomputable def value (k j : Nat) : ℂ :=
 let p:=RHBatch01ZetaCorrelation.signed (values k) j
 ((p.1:ℂ)+(p.2:ℂ)*Complex.I)/(2:ℂ)^85
end RHBatch01GammaFourierTable
noncomputable def TaoFivePrimes_RHBatch01GammaFourierTable : Nat := 24


