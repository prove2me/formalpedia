-- Prove2me | Definitions.hex_bd.hex_04.Def_CompanionTheory_AutomorphicTheory_SiegelWeilFiniteness_AdelicCovolumeFinite
-- name    : CompanionTheory_AutomorphicTheory_SiegelWeilFiniteness_AdelicCovolumeFinite
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T14:35:43.004159+00:00
-- url     : https://prove2.me/theorems/bd0479a6-fb2c-58d1-90b8-45bac496b176
-- title:
--   Adelic Covolume Finite
-- statement:
--   Definitions and structural lemmas for Adelic Covolume Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SiegelWeilFiniteness/AdelicCovolumeFinite.lean

import Definitions.hex_58.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_MainOf
import Definitions.hex_29.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PTorusEmbedding
import Definitions.hex_62.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLineEigenvalue
import Definitions.hex_24.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PTorusModulus
import Definitions.hex_0c.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PSemidirectHaar
import Definitions.hex_be.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnipotentCoordProper
import Definitions.hex_c6.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnipotentHorizontal
import Definitions.hex_ca.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnipotentCentral
import Definitions.hex_8c.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnitsInvHaar
import Definitions.hex_c8.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PComplementArchCocompact
import Definitions.hex_c0.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PImaginaryLatticeCocompact
import Definitions.hex_ac.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PRadicalTorusModulus
import Definitions.hex_c3.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PRationalUnipotent
import Definitions.hex_dc.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnipRadicalOfRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace CompanionTheory.SWFin
open NumberField GroundTheory.Automorphic Module GroundTheory.Heights₂.Heights.FiniteCovolume
universe u
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
section steps
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (h : HermitianForm F E W) (v : Basis ι E W)
end steps
end CompanionTheory.SWFin


