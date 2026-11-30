-- Prove2me | Definitions.hex_a0.hex_77.Def_TaoFivePrimes_RHBatch01ZetaCoefficientAssembly
-- name    : TaoFivePrimes_RHBatch01ZetaCoefficientAssembly
-- status  : Definition
-- author  : @raresbuhai
-- created : 2026-10-16T15:44:49.016241+00:00
-- url     : https://prove2.me/theorems/a077516b-d20d-4907-b75d-5fae85939cc0
-- title:
--   Exact24-order Fourier coefficient assembly
-- statement:
--   Transparent linear integer program summing24 proposed correlation vectors, dividing by2^142, and setting the constant imaginary coefficient to zero. It also decodes the existing proposed Fourier polynomial coefficients. This definition asserts no equality or analytic accuracy.
-- source:
--   Existing Platt Fourier construction, DOI10.1090/mcom/3198. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Definitions.hex_4f.hex_ea.Def_TaoFivePrimes_RHBatch01ZetaCorrelation
import Definitions.hex_ec.hex_31.Def_TaoFivePrimes_RHBatch01ZetaFourierData
import Definitions.hex_e9.hex_4a.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput00
import Definitions.hex_23.hex_a2.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput01
import Definitions.hex_43.hex_ad.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput02
import Definitions.hex_8c.hex_dc.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput03
import Definitions.hex_4b.hex_9d.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput04
import Definitions.hex_3b.hex_a8.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput05
import Definitions.hex_76.hex_59.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput06
import Definitions.hex_65.hex_0f.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput07
import Definitions.hex_80.hex_bd.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput08
import Definitions.hex_d2.hex_2c.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput09
import Definitions.hex_70.hex_8f.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput10
import Definitions.hex_40.hex_7c.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput11
import Definitions.hex_35.hex_46.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput12
import Definitions.hex_ab.hex_58.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput13
import Definitions.hex_18.hex_01.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput14
import Definitions.hex_0c.hex_b9.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput15
import Definitions.hex_c7.hex_ae.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput16
import Definitions.hex_9b.hex_3e.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput17
import Definitions.hex_2f.hex_24.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput18
import Definitions.hex_fb.hex_3e.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput19
import Definitions.hex_8d.hex_21.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput20
import Definitions.hex_01.hex_ce.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput21
import Definitions.hex_85.hex_9f.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput22
import Definitions.hex_1d.hex_3a.Def_TaoFivePrimes_RHBatch01ZetaCorrelationOutput23
set_option autoImplicit false
namespace RHBatch01ZetaCoefficientAssembly
noncomputable def packets : List (List Nat) := [RHBatch01ZetaCorrelationOutput00.rows.flatten,RHBatch01ZetaCorrelationOutput01.rows.flatten,RHBatch01ZetaCorrelationOutput02.rows.flatten,RHBatch01ZetaCorrelationOutput03.rows.flatten,RHBatch01ZetaCorrelationOutput04.rows.flatten,RHBatch01ZetaCorrelationOutput05.rows.flatten,RHBatch01ZetaCorrelationOutput06.rows.flatten,RHBatch01ZetaCorrelationOutput07.rows.flatten,RHBatch01ZetaCorrelationOutput08.rows.flatten,RHBatch01ZetaCorrelationOutput09.rows.flatten,RHBatch01ZetaCorrelationOutput10.rows.flatten,RHBatch01ZetaCorrelationOutput11.rows.flatten,RHBatch01ZetaCorrelationOutput12.rows.flatten,RHBatch01ZetaCorrelationOutput13.rows.flatten,RHBatch01ZetaCorrelationOutput14.rows.flatten,RHBatch01ZetaCorrelationOutput15.rows.flatten,RHBatch01ZetaCorrelationOutput16.rows.flatten,RHBatch01ZetaCorrelationOutput17.rows.flatten,RHBatch01ZetaCorrelationOutput18.rows.flatten,RHBatch01ZetaCorrelationOutput19.rows.flatten,RHBatch01ZetaCorrelationOutput20.rows.flatten,RHBatch01ZetaCorrelationOutput21.rows.flatten,RHBatch01ZetaCorrelationOutput22.rows.flatten,RHBatch01ZetaCorrelationOutput23.rows.flatten]
noncomputable def add (xs ys : List (Int×Int)) : List (Int×Int) :=
  List.zipWith (fun a b=>(a.1+b.1,a.2+b.2)) xs ys
noncomputable def total : List (Int×Int) := packets.foldl
  (fun acc xs=>add acc (RHBatch01ZetaCorrelation.decode xs)) (List.replicate 1025 (0,0))
noncomputable def rounded : List (Int×Int) := total.zipIdx.map (fun p=>
  (p.1.1/(2:Int)^142,if p.2=0 then 0 else p.1.2/(2:Int)^142))
noncomputable def expected : List (Int×Int) := RHHighPackedFFT.decode RHBatch01ZetaFourierData.rows.flatten
end RHBatch01ZetaCoefficientAssembly
noncomputable def TaoFivePrimes_RHBatch01ZetaCoefficientAssembly : Nat := 24


