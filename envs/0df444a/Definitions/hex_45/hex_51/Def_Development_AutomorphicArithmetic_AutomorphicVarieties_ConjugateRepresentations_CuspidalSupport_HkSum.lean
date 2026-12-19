-- Prove2me | Definitions.hex_45.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_HkSum
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_HkSum
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:39:08.173516+00:00
-- url     : https://prove2.me/theorems/45517960-5bba-52cc-8ae2-85f4c1ff58af
-- title:
--   Hk Sum
-- statement:
--   Definitions and structural lemmas for Hk Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/CuspidalSupport/HkSum.lean

import Definitions.hex_fd.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_HeckeLocalBlock
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.LFun Formalism.UG Formalism.UG.P Formalism.L2.Host
open GlobalTheory.PRep (fixed)
namespace UpperTheory.V.Cj.S
end UpperTheory.V.Cj.S


