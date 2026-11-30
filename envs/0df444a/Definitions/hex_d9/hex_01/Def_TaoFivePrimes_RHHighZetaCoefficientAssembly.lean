-- Prove2me | Definitions.hex_d9.hex_01.Def_TaoFivePrimes_RHHighZetaCoefficientAssembly
-- name    : TaoFivePrimes_RHHighZetaCoefficientAssembly
-- status  : Definition
-- author  : @raresbuhai
-- created : 2026-10-15T05:48:31.1366+00:00
-- url     : https://prove2.me/theorems/d9011574-dfc3-458a-93d7-346ef1a22568
-- title:
--   Exact24-order Fourier coefficient assembly
-- statement:
--   Transparent linear integer program summing24 proposed correlation vectors, dividing by2^142, and setting the constant imaginary coefficient to zero. It also decodes the existing proposed Fourier polynomial coefficients. This definition asserts no equality or analytic accuracy.
-- source:
--   Existing Platt Fourier construction, DOI10.1090/mcom/3198. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Definitions.hex_a1.hex_81.Def_TaoFivePrimes_RHHighZetaCorrelation
import Definitions.hex_a6.hex_df.Def_TaoFivePrimes_RHHighZetaFourierData
import Definitions.hex_b8.hex_82.Def_TaoFivePrimes_RHHighZetaCorrelationOutput00
import Definitions.hex_1c.hex_8d.Def_TaoFivePrimes_RHHighZetaCorrelationOutput01
import Definitions.hex_81.hex_45.Def_TaoFivePrimes_RHHighZetaCorrelationOutput02
import Definitions.hex_f1.hex_38.Def_TaoFivePrimes_RHHighZetaCorrelationOutput03
import Definitions.hex_e6.hex_4c.Def_TaoFivePrimes_RHHighZetaCorrelationOutput04
import Definitions.hex_42.hex_e9.Def_TaoFivePrimes_RHHighZetaCorrelationOutput05
import Definitions.hex_0f.hex_38.Def_TaoFivePrimes_RHHighZetaCorrelationOutput06
import Definitions.hex_5e.hex_d4.Def_TaoFivePrimes_RHHighZetaCorrelationOutput07
import Definitions.hex_5c.hex_e6.Def_TaoFivePrimes_RHHighZetaCorrelationOutput08
import Definitions.hex_7f.hex_79.Def_TaoFivePrimes_RHHighZetaCorrelationOutput09
import Definitions.hex_7e.hex_5c.Def_TaoFivePrimes_RHHighZetaCorrelationOutput10
import Definitions.hex_5e.hex_9a.Def_TaoFivePrimes_RHHighZetaCorrelationOutput11
import Definitions.hex_7f.hex_ae.Def_TaoFivePrimes_RHHighZetaCorrelationOutput12
import Definitions.hex_8a.hex_2f.Def_TaoFivePrimes_RHHighZetaCorrelationOutput13
import Definitions.hex_e4.hex_5a.Def_TaoFivePrimes_RHHighZetaCorrelationOutput14
import Definitions.hex_e8.hex_0a.Def_TaoFivePrimes_RHHighZetaCorrelationOutput15
import Definitions.hex_73.hex_e0.Def_TaoFivePrimes_RHHighZetaCorrelationOutput16
import Definitions.hex_40.hex_3c.Def_TaoFivePrimes_RHHighZetaCorrelationOutput17
import Definitions.hex_ba.hex_53.Def_TaoFivePrimes_RHHighZetaCorrelationOutput18
import Definitions.hex_8d.hex_6d.Def_TaoFivePrimes_RHHighZetaCorrelationOutput19
import Definitions.hex_73.hex_64.Def_TaoFivePrimes_RHHighZetaCorrelationOutput20
import Definitions.hex_f9.hex_b0.Def_TaoFivePrimes_RHHighZetaCorrelationOutput21
import Definitions.hex_32.hex_7c.Def_TaoFivePrimes_RHHighZetaCorrelationOutput22
import Definitions.hex_61.hex_8b.Def_TaoFivePrimes_RHHighZetaCorrelationOutput23
set_option autoImplicit false
namespace RHHighZetaCoefficientAssembly
noncomputable def packets : List (List Nat) := [RHHighZetaCorrelationOutput00.rows.flatten,RHHighZetaCorrelationOutput01.rows.flatten,RHHighZetaCorrelationOutput02.rows.flatten,RHHighZetaCorrelationOutput03.rows.flatten,RHHighZetaCorrelationOutput04.rows.flatten,RHHighZetaCorrelationOutput05.rows.flatten,RHHighZetaCorrelationOutput06.rows.flatten,RHHighZetaCorrelationOutput07.rows.flatten,RHHighZetaCorrelationOutput08.rows.flatten,RHHighZetaCorrelationOutput09.rows.flatten,RHHighZetaCorrelationOutput10.rows.flatten,RHHighZetaCorrelationOutput11.rows.flatten,RHHighZetaCorrelationOutput12.rows.flatten,RHHighZetaCorrelationOutput13.rows.flatten,RHHighZetaCorrelationOutput14.rows.flatten,RHHighZetaCorrelationOutput15.rows.flatten,RHHighZetaCorrelationOutput16.rows.flatten,RHHighZetaCorrelationOutput17.rows.flatten,RHHighZetaCorrelationOutput18.rows.flatten,RHHighZetaCorrelationOutput19.rows.flatten,RHHighZetaCorrelationOutput20.rows.flatten,RHHighZetaCorrelationOutput21.rows.flatten,RHHighZetaCorrelationOutput22.rows.flatten,RHHighZetaCorrelationOutput23.rows.flatten]
noncomputable def add (xs ys : List (Int×Int)) : List (Int×Int) :=
  List.zipWith (fun a b=>(a.1+b.1,a.2+b.2)) xs ys
noncomputable def total : List (Int×Int) := packets.foldl
  (fun acc xs=>add acc (RHHighZetaCorrelation.decode xs)) (List.replicate 1025 (0,0))
noncomputable def rounded : List (Int×Int) := total.zipIdx.map (fun p=>
  (p.1.1/(2:Int)^142,if p.2=0 then 0 else p.1.2/(2:Int)^142))
noncomputable def expected : List (Int×Int) := RHHighPackedFFT.decode RHHighZetaFourierData.rows.flatten
end RHHighZetaCoefficientAssembly
noncomputable def TaoFivePrimes_RHHighZetaCoefficientAssembly : Nat := 24


