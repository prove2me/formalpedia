-- Prove2me | Definitions.hex_0a.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_MinimalHyp2
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_MinimalHyp2
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T00:31:05.617625+00:00
-- url     : https://prove2.me/theorems/0a24c147-c44e-54b5-aeee-bbb9411c781f
-- title:
--   Minimal Hyp2
-- statement:
--   Definitions and structural lemmas for Minimal Hyp2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/MinimalHyp2.lean

import Definitions.hex_f8.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_MinimalHyps
import Definitions.hex_81.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_GelfandKazhdanReal
import Definitions.hex_01.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_PCuspSS
import Definitions.hex_e0.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_ExistsContRep
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_0a.hex_cb.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_sign
import Theorems.hex_df.hex_ca.Thm_Formalism_MainNotions_G_Joints_HomD_sign
import Theorems.hex_7a.hex_db.Thm_Formalism_MainNotions_LemmaBAlt_HomD_sign
import Theorems.hex_bc.hex_22.Thm_GlobalTheory_NRows_Inputs_bc
import Theorems.hex_5f.hex_88.Thm_GlobalTheory_ZM_CycBase_cyc
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace UpperTheory.V.Af
open UpperTheory.V.Published
structure MinimalHyp2 : Prop where
  litN : GlobalTheory.Mem.LiteralAutomorphy.LitN
  cohC : ClozelCohC
  cohR : ClozelCohR
  conjC : ClozelConjC
  conjR : ClozelConjR
  borelC : BorelInjC
  borelR : BorelInjR
  galR : GaloisRepReal
  smoR : StrongMultOneReal
  bc : QuadBaseChange
  thorne : ThorneAdjoint
  descU : DescentUnitary
  types : TypesNZero
  sign : SignCsd
  cyc : CyclicBaseChange
  jl : JacquetLanglands
  finR : FormsFiniteReal
end UpperTheory.V.Af


