-- Prove2me | Definitions.hex_e6.hex_ed.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalCyclic_8da670892b0dac9c
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalCyclic_8da670892b0dac9c
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:52:37.295057+00:00
-- url     : https://prove2.me/theorems/e6edc0af-8df4-538c-8e21-511f24e929ee
-- title:
--   Local Cyclic
-- statement:
--   Definitions and structural lemmas for Local Cyclic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/LocalCyclic.lean

import Mathlib
import Definitions.hex_f0.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ArthurClozelLocalSC_e3bf950f2ef3bca3
import Definitions.hex_9e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LbcOfCharOne
import Definitions.hex_6d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NcardPrimesOverThreeZ
import Definitions.hex_13.hex_b0.Def_GroundTheory_GlobalFields_CompletionAtPlace_Galois
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdicCompletionTraceNormContinuous
import Definitions.hex_c7.hex_22.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSmallStable
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.FunExt
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.Published.LocalSCModel
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {v : HeightOneSpectrum (𝓞 K)} {u : HeightOneSpectrum (𝓞 L)}
end GlobalTheory.Published.LocalSCModel
end


