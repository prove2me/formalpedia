-- Prove2me | Definitions.hex_5d.hex_7c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_ExistsGlRep
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_ExistsGlRep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:51:38.196405+00:00
-- url     : https://prove2.me/theorems/5d7c9d05-37a5-57a9-968f-7a402912c753
-- title:
--   Exists Gl Rep
-- statement:
--   Definitions and structural lemmas for Exists Gl Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/ExistsGlRep.lean

import Definitions.hex_cf.hex_4b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CrysCopy
import Definitions.hex_b6.hex_53.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_AdmCrys
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc CrystallineSemistableComparison Module
namespace UpperTheory.Ru.crystallineComparison
noncomputable def actRep {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (M : Model l K) (n : ℕ) :
    Representation ℚ_[l] K.fixingSubgroup (M.V n) :=
  (GlobalTheory.EtC.galHQ l (PadicAlgCl l) M.q n 0).comp (IntermediateField.fixingSubgroupEquiv K).toMonoidHom
end UpperTheory.Ru.crystallineComparison


