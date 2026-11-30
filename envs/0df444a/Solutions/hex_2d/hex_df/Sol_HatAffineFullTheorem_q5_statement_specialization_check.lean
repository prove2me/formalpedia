-- Prove2me | solution 1 for HatAffineFullTheorem.q5_statement_specialization_check
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T10:17:54.120267+00:00
-- url     : https://prove2.me/submissions/e46a76c0-cdb5-4ade-91f1-18b74d86d46f

import Definitions.hex_84.hex_08.Def_HatAffineFullTheorem_LeadingClassification
import Definitions.hex_0c.hex_c2.Def_HatAffineOffsets_TypeI
import Definitions.hex_87.hex_c8.Def_HatAffineOffsets_TypeII
import Definitions.hex_94.hex_4e.Def_HatAffineFullTheorem_GeneralNoGo
import Theorems.hex_2d.hex_b9.Thm_HatAffineFullTheorem_generalNoGoStatement
import Theorems.hex_b1.hex_75.Thm_HatAffineGeneral_q5_statement_specialization


set_option autoImplicit true
open scoped BigOperators
open HatAffineFullTheorem
universe u
attribute [local instance] HatAffineFullTheorem._p2m_local_instance_f43eda1e4a_11
namespace HatAffineFullTheorem
theorem _root_.solution :
    HatAffineGeneral.Q5M4NoGoStatement :=
  HatAffineGeneral.q5_statement_specialization generalNoGoStatement
end HatAffineFullTheorem
