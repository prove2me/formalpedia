-- Prove2me | Definitions.hex_ef.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_MinimalHyp5
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_MinimalHyp5
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T01:32:23.179369+00:00
-- url     : https://prove2.me/theorems/ef8d6bc2-e64e-50e3-8dd5-f8b49f06b13e
-- title:
--   Minimal Hyp5
-- statement:
--   Definitions and structural lemmas for Minimal Hyp5, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/MinimalHyp5.lean

import Definitions.hex_0a.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_MinimalHyp2
import Definitions.hex_e4.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_QuadBCwOfQuadBC0
import Definitions.hex_83.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_StrongMultOneReal
import Definitions.hex_a5.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_ClozelCohC
import Theorems.hex_5f.hex_88.Thm_GlobalTheory_ZM_CycBase_cyc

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
structure MinimalHyp5 : Prop where
  litN : GlobalTheory.Mem.LiteralAutomorphy.LitN
  conjC : ClozelConjC
  borelC : BorelInjC
  galR : GaloisRepReal
  thorne : ThorneAdjoint
  descU : DescentUnitary
  types : TypesNZero
  cyc : CyclicBaseChange
  jl : JacquetLanglands
end UpperTheory.V.Af


