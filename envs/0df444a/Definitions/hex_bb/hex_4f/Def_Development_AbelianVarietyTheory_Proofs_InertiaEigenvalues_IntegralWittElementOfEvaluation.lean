-- Prove2me | Definitions.hex_bb.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralWittElementOfEvaluation
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralWittElementOfEvaluation
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T09:53:44.128591+00:00
-- url     : https://prove2.me/theorems/bb4f5581-ace5-55b5-b933-446e724e609a
-- title:
--   Integral Witt Element Of Evaluation
-- statement:
--   Definitions and structural lemmas for Integral Witt Element Of Evaluation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralWittElementOfEvaluation.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_c7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFlatRadiusIdealFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
noncomputable section
namespace GlobalTheory.BSP.HeightSInt
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}
variable (bk : BK K)
def e0 : bk.S →+* OCb l := WittVector.constantCoeff.comp bk.ev
end GlobalTheory.BSP.HeightSInt
namespace GlobalTheory.BSP.HeightSInt
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l} (bk : BK K)
end GlobalTheory.BSP.HeightSInt


