-- Prove2me | Definitions.hex_67.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideRationalHeckeData
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideRationalHeckeData
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T10:54:29.591502+00:00
-- url     : https://prove2.me/theorems/6701c191-6611-5140-be9a-62d6377859c1
-- title:
--   Side Rational Hecke Data
-- statement:
--   Definitions and structural lemmas for Side Rational Hecke Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideRationalHeckeData.lean

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_89.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideRationalEigenDataStatement
import Definitions.hex_62.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideRationalLevelDataStatement
import Definitions.hex_ab.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocBrOfAutSpec
import Definitions.hex_2e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideRationalCharacterDataStatement
import Definitions.hex_fe.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeVISupIndep
import Definitions.hex_88.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerMapRep
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
namespace GlobalTheory.HeightCounting
end GlobalTheory.HeightCounting
end


