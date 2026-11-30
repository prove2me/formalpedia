-- Prove2me | solution 1 for BS2_b3ba934b_Cert_40_Representative3
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-27T07:09:42.441003+00:00
-- url     : https://prove2.me/submissions/3ac0c71b-27df-45a7-a692-47906bc17799

import Definitions.hex_d9.hex_f4.Def_BS2_b3ba934b_Endpoint40NumericData
import Definitions.hex_ab.hex_61.Def_BS2_b3ba934b_Cert_40_Aux3
import Theorems.hex_03.hex_f1.Thm_BS2_b3ba934b_Cert_40_RawPair3_0
import Theorems.hex_93.hex_c9.Thm_BS2_b3ba934b_Cert_40_RawPair3_1
import Theorems.hex_90.hex_6f.Thm_BS2_b3ba934b_Cert_40_RawPair3_2
import Theorems.hex_59.hex_26.Thm_BS2_b3ba934b_Cert_40_RawPair3_3
import Theorems.hex_e1.hex_90.Thm_BS2_b3ba934b_Cert_40_RawPair3_4
import Theorems.hex_0c.hex_55.Thm_BS2_b3ba934b_Cert_40_RawPair3_5
import Theorems.hex_b3.hex_8e.Thm_BS2_b3ba934b_Cert_40_RawPair3_6
import Theorems.hex_84.hex_f2.Thm_BS2_b3ba934b_Cert_40_RawPair3_7
import Theorems.hex_5b.hex_20.Thm_BS2_b3ba934b_Cert_40_RawPair3_8
import Mathlib.Tactic.FinCases
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
open ThreeBoundNumeric ThreeBoundFullProfile
open ThreeBoundNumeric.Endpoint40

theorem solution (k : Fin 9) :
    (rawAExpr 40 caps records (recipe 3 (BS2_b3ba934b_Cert_40_Aux3.representative3 k).1)
      (recipe 3 (BS2_b3ba934b_Cert_40_Aux3.representative3 k).2)).eval profile3≤BS2_b3ba934b_Cert_40_Aux3.representativeBound3 k := by
  fin_cases k
  · exact BS2_b3ba934b_Cert_40_RawPair3_0
  · exact BS2_b3ba934b_Cert_40_RawPair3_1
  · exact BS2_b3ba934b_Cert_40_RawPair3_2
  · exact BS2_b3ba934b_Cert_40_RawPair3_3
  · exact BS2_b3ba934b_Cert_40_RawPair3_4
  · exact BS2_b3ba934b_Cert_40_RawPair3_5
  · exact BS2_b3ba934b_Cert_40_RawPair3_6
  · exact BS2_b3ba934b_Cert_40_RawPair3_7
  · exact BS2_b3ba934b_Cert_40_RawPair3_8
