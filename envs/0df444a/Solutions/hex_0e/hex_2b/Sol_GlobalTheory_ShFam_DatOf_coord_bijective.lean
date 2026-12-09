-- Prove2me | solution 1 for GlobalTheory.ShFam.DatOf.coord_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:39:23.802768+00:00
-- url     : https://prove2.me/submissions/6ee2150b-43bf-4994-9a29-9e2658143333

import Mathlib
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_82.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmulMemBase
import Theorems.hex_3f.hex_7a.Thm_GlobalTheory_ShFam_DatOf_lat_fin
import Theorems.hex_a8.hex_d0.Thm_GlobalTheory_ShFam_DatOf_exists_smul_mem_lat
import Theorems.hex_e8.hex_df.Thm_Formalism_L2_Pj_DatLin_theta_bijective
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.DatOf
open NumberField Formalism.BasicNotions Formalism.L2.Pj Formalism.L2.Pj.DatLin
open scoped TensorProduct Pointwise nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open ComplexConjugate Matrix
attribute [local instance] Classical.propDecidable
attribute [local semireducible] coord

namespace GlobalTheory.ShFam.DatOf
theorem _root_.solution (D : D7) (S : HSpace D.host.E) : Function.Bijective (coord D S) :=
  theta_bijective _ _ (cm_type_mem_iff_conj_not_mem D) (lat_fin D S) (exists_smul_mem_lat D S)
end GlobalTheory.ShFam.DatOf
