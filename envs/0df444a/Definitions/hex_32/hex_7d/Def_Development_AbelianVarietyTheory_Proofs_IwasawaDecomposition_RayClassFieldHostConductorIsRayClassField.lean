-- Prove2me | Definitions.hex_32.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldHostConductorIsRayClassField
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldHostConductorIsRayClassField
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T20:09:01.688379+00:00
-- url     : https://prove2.me/theorems/327d5347-54ca-5254-90ee-aa3217a1b32a
-- title:
--   Ray Class Field Host Conductor Is Ray Class Field
-- statement:
--   Definitions and structural lemmas for Ray Class Field Host Conductor Is Ray Class Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RayClassFieldHostConductorIsRayClassField.lean

import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_df.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOfFinOrderFbar
import Definitions.hex_1a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotDvdDiscrIffRamificationIdx
import Definitions.hex_46.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LeOfFiniteSplitNotSplitBauer
import Definitions.hex_39.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldSplitsInOfIsRayPrimeStatement
import Definitions.hex_ef.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSpanEqOneModOfSplitsInRayClassFieldStatement
import Definitions.hex_63.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulGaloisConjEqPrimeImagQuadraticStatement
import Definitions.hex_cc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitsCompletelyOverIntermediateOfSplitsOverRatStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
namespace GlobalTheory.ParRayMax
@[reducible] def algQb (D : D7) (jE : D.host.E →+* Qb) : Algebra D.host.K Qb :=
  (jE.comp (algebraMap D.host.K D.host.E)).toAlgebra
def toIF (D : D7) (jE : D.host.E →+* Qb) (L : Fld) (h : KQbar D jE ≤ L) :
    @IntermediateField D.host.K Qb _ _ (algQb D jE) :=
  letI := algQb D jE
  { L.toSubfield with algebraMap_mem' := fun x => h ⟨x.1, x.2, rfl⟩ }
end GlobalTheory.ParRayMax
end


