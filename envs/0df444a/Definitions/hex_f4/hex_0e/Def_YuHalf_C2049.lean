-- Prove2me | Definitions.hex_f4.hex_0e.Def_YuHalf_C2049
-- name    : YuHalf_C2049
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T19:24:30.950202+00:00
-- url     : https://prove2.me/theorems/f40efb27-dff7-5055-97ef-bb32d4649a02

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Group.Action.Equidecomp
import Mathlib.CategoryTheory.Abelian.NonPreadditive
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive
import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData
import Mathlib.Computability.Primrec.Basic
import Mathlib.RingTheory.FormalGroup.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.SkewMonoidAlgebra.Single
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Order.Defs.LinearOrder
import Definitions.hex_ea.hex_2c.Def_YuHalf_Cert_Data_C2_B2a_P15
import Definitions.hex_b3.hex_53.Def_YuHalf_Cert_Data_C2_B2a_P16
import Definitions.hex_b4.hex_ea.Def_YuHalf_Cert_Data_C2_B2b_P00
import Definitions.hex_f5.hex_7d.Def_YuHalf_Cert_Data_C2_B2b_P01
import Definitions.hex_46.hex_03.Def_YuHalf_Cert_Data_C2_B2b_P02
import Definitions.hex_20.hex_2b.Def_YuHalf_Cert_Data_C2_B2b_P03
import Definitions.hex_c9.hex_89.Def_YuHalf_Cert_Data_C2_B2b_P04
import Definitions.hex_bb.hex_82.Def_YuHalf_Cert_Data_C2_B2b_P05
import Definitions.hex_20.hex_f8.Def_YuHalf_Cert_Data_C2_B2b_P06
import Definitions.hex_f0.hex_69.Def_YuHalf_Cert_Data_C2_B2b_P07
import Definitions.hex_46.hex_16.Def_YuHalf_Cert_Data_C2_B2b_P08
import Definitions.hex_56.hex_4d.Def_YuHalf_Cert_Data_C2_B2b_P09
import Definitions.hex_d4.hex_29.Def_YuHalf_Cert_Data_C2_B2b_P10
import Definitions.hex_4c.hex_37.Def_YuHalf_Cert_Data_C2_B2b_P11
import Definitions.hex_a9.hex_ce.Def_YuHalf_Cert_Data_C2_B2b_P12
import Definitions.hex_59.hex_0e.Def_YuHalf_Cert_Data_C2_B2b_P13
import Definitions.hex_e0.hex_29.Def_YuHalf_Cert_Data_C2_B2b_P14
import Definitions.hex_fc.hex_b0.Def_YuHalf_Cert_Data_C2_B2b_P15
import Definitions.hex_30.hex_ee.Def_YuHalf_Cert_Data_C2_B2b_P16
import Definitions.hex_0a.hex_6e.Def_YuHalf_Cert_Data_C2_B3_P00
import Definitions.hex_52.hex_f8.Def_YuHalf_Cert_Data_C2_B3_P01
import Definitions.hex_21.hex_34.Def_YuHalf_Cert_Data_C2_B3_P02
import Definitions.hex_ca.hex_3e.Def_YuHalf_Cert_Data_C2_B3_P03
import Definitions.hex_84.hex_22.Def_YuHalf_Cert_Data_C2_B3_P04
import Definitions.hex_bc.hex_84.Def_YuHalf_Cert_Data_C2_B3_P05
import Definitions.hex_bd.hex_df.Def_YuHalf_Cert_Data_C2_B3_P06
import Definitions.hex_6d.hex_a2.Def_YuHalf_Cert_Data_C2_B3_P07
import Definitions.hex_1f.hex_eb.Def_YuHalf_Cert_Data_C2_B3_P08
import Definitions.hex_55.hex_dd.Def_YuHalf_Cert_Data_C2_B3_P09
import Definitions.hex_c0.hex_1e.Def_YuHalf_Cert_Data_C2_B3_P10
import Definitions.hex_dd.hex_44.Def_YuHalf_Cert_Data_C2_B3_P11
import Definitions.hex_ef.hex_2d.Def_YuHalf_Cert_Data_C2_B3_P12
import Definitions.hex_ba.hex_e4.Def_YuHalf_Cert_Data_C2_B3_P13
import Definitions.hex_41.hex_b2.Def_YuHalf_Cert_Data_C2_B3_P14
import Definitions.hex_87.hex_df.Def_YuHalf_Cert_Data_C2_B3_P15
import Definitions.hex_85.hex_ba.Def_YuHalf_Cert_Data_C2_B3_P16
import Definitions.hex_4a.hex_ac.Def_YuHalf_Cert_Data_C2_B4_P00
import Definitions.hex_0c.hex_9e.Def_YuHalf_Cert_Data_C2_B4_P01
import Definitions.hex_c9.hex_a7.Def_YuHalf_Cert_Data_C2_B4_P02
import Definitions.hex_43.hex_1c.Def_YuHalf_Cert_Data_C2_B4_P03
import Definitions.hex_51.hex_34.Def_YuHalf_Cert_Data_C2_B4_P04
import Definitions.hex_40.hex_46.Def_YuHalf_Cert_Data_C2_B4_P05
import Definitions.hex_b3.hex_ee.Def_YuHalf_Cert_Data_C2_B4_P06
import Definitions.hex_db.hex_51.Def_YuHalf_Cert_Data_C2_B4_P07
import Definitions.hex_fc.hex_88.Def_YuHalf_Cert_Data_C2_B4_P08
import Definitions.hex_e5.hex_f3.Def_YuHalf_Cert_Data_C2_B4_P09
import Definitions.hex_ce.hex_48.Def_YuHalf_Cert_Data_C2_B4_P10
import Definitions.hex_a9.hex_74.Def_YuHalf_Cert_Data_C2_B4_P11
import Definitions.hex_85.hex_09.Def_YuHalf_Cert_Data_C2_B5_P00
import Definitions.hex_ab.hex_0e.Def_YuHalf_Cert_Data_C2_B5_P01
import Definitions.hex_05.hex_d7.Def_YuHalf_Cert_Data_C2_B5_P02
import Definitions.hex_4a.hex_02.Def_YuHalf_Cert_Data_C2_B5_P03
import Definitions.hex_64.hex_ae.Def_YuHalf_Cert_Data_C2_B5_P04
import Definitions.hex_7b.hex_cc.Def_YuHalf_Cert_Data_C2_B5_P05
import Definitions.hex_3c.hex_37.Def_YuHalf_Cert_Data_C2_B5_P06
import Definitions.hex_1a.hex_d0.Def_YuHalf_Cert_Data_C2_B5_P07
import Definitions.hex_5c.hex_96.Def_YuHalf_Cert_Data_C2_B5_P08
import Definitions.hex_a0.hex_f5.Def_YuHalf_Cert_Data_C2_B5_P09
import Definitions.hex_7f.hex_d6.Def_YuHalf_Cert_Data_C2_B5_P10
import Definitions.hex_0d.hex_f4.Def_YuHalf_Cert_Data_C2_B5_P11
import Definitions.hex_db.hex_9b.Def_YuHalf_Cert_Data_C2_B5_P12
import Definitions.hex_b0.hex_6a.Def_YuHalf_Cert_Data_C2_B6_P00
import Definitions.hex_2e.hex_07.Def_YuHalf_Cert_Data_C2_B6_P01
import Definitions.hex_c7.hex_32.Def_YuHalf_Cert_Data_C2_B6_P02
import Definitions.hex_29.hex_eb.Def_YuHalf_Cert_Data_C2_B6_P03
import Definitions.hex_44.hex_8a.Def_YuHalf_Cert_Data_C2_B6_P04
import Definitions.hex_42.hex_03.Def_YuHalf_Cert_Data_C2_B6_P05
import Definitions.hex_94.hex_34.Def_YuHalf_Cert_Data_C2_B6_P06
import Definitions.hex_0e.hex_a1.Def_YuHalf_Cert_Data_C2_B6_P07
import Definitions.hex_50.hex_c6.Def_YuHalf_Cert_Data_C2_B6_P08
import Definitions.hex_a4.hex_63.Def_YuHalf_Cert_Data_C2_B6_P09
import Definitions.hex_ca.hex_a1.Def_YuHalf_Cert_Data_C2_B6_P10
import Definitions.hex_12.hex_20.Def_YuHalf_Cert_Data_C2_B6_P11
import Definitions.hex_c3.hex_99.Def_YuHalf_Cert_Data_C2_B6_P12
import Definitions.hex_55.hex_52.Def_YuHalf_Cert_Data_C2_B6_P13
import Definitions.hex_42.hex_70.Def_YuHalf_Cert_Data_C2_B7_P00
import Definitions.hex_8e.hex_b1.Def_YuHalf_Cert_Data_C2_B7_P01
import Definitions.hex_d8.hex_2f.Def_YuHalf_Cert_Data_C2_B7_P02
import Definitions.hex_de.hex_e2.Def_YuHalf_Cert_Data_C2_B7_P03
import Definitions.hex_a7.hex_1e.Def_YuHalf_Cert_Data_C2_B7_P04
import Definitions.hex_da.hex_b5.Def_YuHalf_Cert_Data_C2_B7_P05
import Definitions.hex_1c.hex_73.Def_YuHalf_Cert_Data_C2_B7_P06
import Definitions.hex_23.hex_96.Def_YuHalf_Cert_Data_C2_B7_P07
import Definitions.hex_ba.hex_8a.Def_YuHalf_Cert_Data_C2_B7_P08
import Definitions.hex_09.hex_8d.Def_YuHalf_Cert_Data_C2_B7_P09
import Definitions.hex_0f.hex_ba.Def_YuHalf_Cert_Data_C2_B7_P10
import Definitions.hex_f2.hex_fc.Def_YuHalf_Cert_Data_C2_B7_P11
import Definitions.hex_c9.hex_31.Def_YuHalf_Cert_Data_C2_B7_P12
import Definitions.hex_16.hex_ac.Def_YuHalf_Cert_Data_C2_B7_P13
import Definitions.hex_24.hex_d0.Def_YuHalf_Cert_Data_C2_B7_P14
import Definitions.hex_a9.hex_5f.Def_YuHalf_Cert_Data_C2_B8_P00
import Definitions.hex_60.hex_11.Def_YuHalf_Cert_Data_C2_B8_P01
import Definitions.hex_ba.hex_ea.Def_YuHalf_Cert_Data_C2_B8_P02
import Definitions.hex_a1.hex_90.Def_YuHalf_Cert_Data_C2_B8_P03
import Definitions.hex_0d.hex_12.Def_YuHalf_Cert_Data_C2_B8_P04
import Definitions.hex_75.hex_73.Def_YuHalf_Cert_Data_C2_B8_P05
import Definitions.hex_eb.hex_d8.Def_YuHalf_Cert_Data_C2_B8_P06
import Definitions.hex_99.hex_18.Def_YuHalf_Cert_Data_C2_B8_P07
import Definitions.hex_a1.hex_c2.Def_YuHalf_Cert_Data_C2_B8_P08
import Definitions.hex_20.hex_68.Def_YuHalf_Cert_Data_C2_B8_P09
import Definitions.hex_d1.hex_90.Def_YuHalf_Cert_Data_C2_B8_P10
import Definitions.hex_2e.hex_cc.Def_YuHalf_Cert_Data_C2_B8_P11
import Definitions.hex_5e.hex_18.Def_YuHalf_Cert_Data_C2_B8_P12
import Definitions.hex_30.hex_ba.Def_YuHalf_Cert_Data_C2_B8_P13
import Definitions.hex_22.hex_91.Def_YuHalf_Cert_Data_C2_B8_P14
import Definitions.hex_37.hex_8f.Def_YuHalf_Cert_Data_C2_B9_P00
import Definitions.hex_91.hex_a9.Def_YuHalf_Cert_Data_C2_B9_P01
import Definitions.hex_f4.hex_f9.Def_YuHalf_Cert_Data_C2_B9_P02
import Definitions.hex_ba.hex_ba.Def_YuHalf_Cert_Data_C2_B9_P03
import Definitions.hex_09.hex_5a.Def_YuHalf_Cert_Data_C2_B9_P04
import Definitions.hex_00.hex_5f.Def_YuHalf_Cert_Data_C2_B9_P05
import Definitions.hex_24.hex_16.Def_YuHalf_Cert_Data_C2_B9_P06
import Definitions.hex_91.hex_70.Def_YuHalf_Cert_Data_C2_B9_P07
import Definitions.hex_d6.hex_a9.Def_YuHalf_Cert_Data_C2_B9_P08
import Definitions.hex_b3.hex_2d.Def_YuHalf_Cert_Data_C2_B9_P09
import Definitions.hex_6d.hex_ff.Def_YuHalf_Cert_Data_C2_B9_P10
import Definitions.hex_5a.hex_0e.Def_YuHalf_Cert_Data_C2_B9_P11
import Definitions.hex_0e.hex_88.Def_YuHalf_Cert_Data_C2_B9_P12
import Definitions.hex_57.hex_27.Def_YuHalf_Cert_Data_C2_B9_P13
import Definitions.hex_34.hex_9e.Def_YuHalf_Cert_Data_C2_B10_P00
import Definitions.hex_18.hex_08.Def_YuHalf_Cert_Data_C2_B10_P01
import Definitions.hex_46.hex_58.Def_YuHalf_Cert_Data_C2_B10_P02
import Definitions.hex_dd.hex_1b.Def_YuHalf_Cert_Data_C2_B10_P03
import Definitions.hex_61.hex_64.Def_YuHalf_Cert_Data_C2_B10_P04
import Definitions.hex_a0.hex_2e.Def_YuHalf_Cert_Data_C2_B10_P05
import Definitions.hex_bb.hex_e2.Def_YuHalf_Cert_Data_C2_B10_P06
import Definitions.hex_b7.hex_42.Def_YuHalf_Cert_Data_C2_B10_P07
import Definitions.hex_10.hex_56.Def_YuHalf_Cert_Data_C2_B10_P08
import Definitions.hex_3a.hex_0d.Def_YuHalf_Cert_Data_C2_B10_P09
import Definitions.hex_a5.hex_a8.Def_YuHalf_Cert_Data_C2_B10_P10
import Definitions.hex_0c.hex_dc.Def_YuHalf_Cert_Data_C2_B10_P11
import Definitions.hex_1e.hex_e6.Def_YuHalf_Cert_Data_C2_B10_P12
import Definitions.hex_32.hex_d3.Def_YuHalf_Cert_Data_C2_B10_P13
import Definitions.hex_0a.hex_19.Def_YuHalf_Cert_Data_C2_B10_P14
import Definitions.hex_c2.hex_ca.Def_YuHalf_Cert_Data_C2_B10_P15
import Definitions.hex_f2.hex_40.Def_YuHalf_Cert_Data_C2_B10_P16
import Definitions.hex_16.hex_21.Def_YuHalf_Cert_Data_C2_B10_P17
import Definitions.hex_b8.hex_31.Def_YuHalf_Cert_Data_C2_B10_P18
import Definitions.hex_39.hex_69.Def_YuHalf_Cert_Data_C2_B10_P19
import Definitions.hex_eb.hex_b4.Def_YuHalf_Cert_Data_C2_B10_P20
import Definitions.hex_b2.hex_18.Def_YuHalf_Cert_Data_C2_B10_P21
import Definitions.hex_ad.hex_17.Def_YuHalf_Cert_Data_C2_B11_P00
import Definitions.hex_cd.hex_6c.Def_YuHalf_Cert_Data_C2_B11_P01
import Definitions.hex_f5.hex_07.Def_YuHalf_Cert_Data_C2_B11_P02
import Definitions.hex_61.hex_3c.Def_YuHalf_Cert_Data_C2_B11_P03
import Definitions.hex_59.hex_67.Def_YuHalf_Cert_Data_C2_B11_P04
import Definitions.hex_f5.hex_96.Def_YuHalf_Cert_Data_C2_B11_P05
import Definitions.hex_24.hex_b5.Def_YuHalf_Cert_Data_C2_B11_P06
import Definitions.hex_72.hex_2f.Def_YuHalf_Cert_Data_C2_B11_P07
import Definitions.hex_fc.hex_e2.Def_YuHalf_Cert_Data_C2_B11_P08
import Definitions.hex_ef.hex_c1.Def_YuHalf_Cert_Data_C2_B11_P09
import Definitions.hex_ae.hex_1f.Def_YuHalf_Cert_Data_C2_B11_P10
import Definitions.hex_6b.hex_e8.Def_YuHalf_Cert_Data_C2_B11_P11
import Definitions.hex_2d.hex_60.Def_YuHalf_Cert_Data_C2_B11_P12
import Definitions.hex_fb.hex_f8.Def_YuHalf_Cert_Data_C2_B11_P13
import Definitions.hex_43.hex_2c.Def_YuHalf_Cert_Data_C2_B11_P14
import Definitions.hex_07.hex_f4.Def_YuHalf_Cert_Data_C2_B11_P15
import Definitions.hex_14.hex_7a.Def_YuHalf_Cert_Data_C2_B12_P00
import Definitions.hex_21.hex_5b.Def_YuHalf_Cert_Data_C2_B12_P01
import Definitions.hex_33.hex_b9.Def_YuHalf_Cert_Data_C2_B12_P02
import Definitions.hex_02.hex_ac.Def_YuHalf_Cert_Data_C2_B12_P03
import Definitions.hex_62.hex_77.Def_YuHalf_Cert_Data_C2_B12_P04
import Definitions.hex_9b.hex_07.Def_YuHalf_Cert_Data_C2_B12_P05
import Definitions.hex_6e.hex_f4.Def_YuHalf_Cert_Data_C2_B12_P06
import Definitions.hex_3a.hex_01.Def_YuHalf_Cert_Data_C2_B12_P07
import Definitions.hex_3b.hex_7f.Def_YuHalf_Cert_Data_C2_B12_P08
import Definitions.hex_63.hex_79.Def_YuHalf_Cert_Data_C2_B12_P09
import Definitions.hex_c3.hex_59.Def_YuHalf_Cert_Data_C2_B12_P10
import Definitions.hex_58.hex_4e.Def_YuHalf_Cert_Data_C2_B13_P00
import Definitions.hex_a1.hex_e4.Def_YuHalf_Cert_Data_C2_B13_P01
import Definitions.hex_40.hex_45.Def_YuHalf_Cert_Data_C2_B13_P02
import Definitions.hex_4b.hex_1d.Def_YuHalf_Cert_Data_C2_B13_P03
import Definitions.hex_a3.hex_4b.Def_YuHalf_Cert_Data_C2_B13_P04
import Definitions.hex_61.hex_40.Def_YuHalf_Cert_Data_C2_B13_P05
import Definitions.hex_7c.hex_5e.Def_YuHalf_Cert_Data_C2_B13_P06
import Definitions.hex_fc.hex_5a.Def_YuHalf_Cert_Data_C2_B13_P07
import Definitions.hex_af.hex_04.Def_YuHalf_Cert_Data_C2_B13_P08
import Definitions.hex_0e.hex_37.Def_YuHalf_Cert_Data_C2_B13_P09
import Definitions.hex_aa.hex_22.Def_QStab_Stage2_Conditions
import Definitions.hex_14.hex_dd.Def_QStab_Stage1_FourierFacts
import Definitions.hex_40.hex_e4.Def_QStab_Stage1_LowInfluence
import Definitions.hex_86.hex_de.Def_YuHalf_Check2_Reg123_Ball
import Definitions.hex_e8.hex_e0.Def_YuHalf_Check2_Reg123_Analytic
import Definitions.hex_a2.hex_0a.Def_YuHalf_Cert_Check4Eval
import Definitions.hex_63.hex_80.Def_YuHalf_Cert_Data_C2_B0a_P00
import Definitions.hex_e2.hex_1e.Def_YuHalf_Cert_Data_C2_B0a_P01
import Definitions.hex_ed.hex_8e.Def_YuHalf_Cert_Data_C2_B0a_P02
import Definitions.hex_10.hex_63.Def_YuHalf_Cert_Data_C2_B0a_P03
import Definitions.hex_e3.hex_1e.Def_YuHalf_Cert_Data_C2_B0a_P04
import Definitions.hex_75.hex_2b.Def_YuHalf_Cert_Data_C2_B0a_P05
import Definitions.hex_2f.hex_c4.Def_YuHalf_Cert_Data_C2_B11_Base
import Definitions.hex_b0.hex_a9.Def_YuHalf_Cert_Data_C2_B12_Base
import Definitions.hex_03.hex_2b.Def_YuHalf_Cert_Data_C2_B13_Base
import Definitions.hex_39.hex_3c.Def_QStab_Stage2_Coordinate
import Definitions.hex_47.hex_e3.Def_YuHalf_C2012a
import Definitions.hex_ca.hex_52.Def_YuHalf_C2012b
import Definitions.hex_9c.hex_35.Def_YuHalf_C2013a
import Definitions.hex_52.hex_bf.Def_YuHalf_C2013b
import Definitions.hex_aa.hex_50.Def_YuHalf_C2014a
import Definitions.hex_3f.hex_06.Def_YuHalf_C2014b
import Definitions.hex_fe.hex_b6.Def_YuHalf_C2015a
import Definitions.hex_27.hex_61.Def_YuHalf_C2015b
import Definitions.hex_1a.hex_85.Def_YuHalf_C2046
import Definitions.hex_70.hex_fd.Def_YuHalf_C2047
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.YTable

theorem lookupTier0_valid (idx : Nat) : YCellValid (lookupTier0 idx) := by
  unfold lookupTier0 yt0_0_1025
  cases Nat.blt idx 512 with | false => exact yt0_512_1025_valid idx | true => exact yt0_0_512_valid idx

theorem lookupTier1_valid (idx : Nat) : YCellValid (lookupTier1 idx) := by
  unfold lookupTier1 yt1_0_1024
  cases Nat.blt idx 512 with | false => exact yt1_512_1024_valid idx | true => exact yt1_0_512_valid idx

theorem lookupTier2_valid (idx : Nat) : YCellValid (lookupTier2 idx) := by
  unfold lookupTier2 yt2_0_696
  cases Nat.blt idx 348 with | false => exact yt2_348_696_valid idx | true => exact yt2_0_348_valid idx

private theorem bsel_valid (b : Bool) {x y : YCell}
    (hx : YCellValid x) (hy : YCellValid y) : YCellValid (bsel b x y) := by
  cases b with | false => exact hy | true => exact hx

private theorem of_eq_valid {a b : YCell} (h : a = b) (hb : YCellValid b) : YCellValid a :=
  h ▸ hb

private theorem lookupYCell_def (p : B) :
    lookupYCell p =
      (let off96 := Nat.sub p.M B.cO
       bsel (B.lt p c9_256)
         (lookupTier0 (B.natMin 1024 (Nat.sub (Nat.shiftRight off96 81) 127)))
         (bsel (B.lt p c41_256)
           (lookupTier1 (B.natMin 1023 (Nat.sub (Nat.shiftRight off96 83) 288)))
           (lookupTier2 (B.natMin 695 (Nat.sub (Nat.shiftRight off96 85) 328))))) := rfl

theorem lookupYCell_valid (p : B) : YCellValid (lookupYCell p) :=
  of_eq_valid (lookupYCell_def p)
    (bsel_valid (B.lt p c9_256)
      (lookupTier0_valid _)
      (bsel_valid (B.lt p c41_256) (lookupTier1_valid _) (lookupTier2_valid _)))

end YuHalf.Cert.YTable


