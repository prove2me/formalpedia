-- Prove2me | Definitions.hex_16.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleSaturatedExactnessCrystalline
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleSaturatedExactnessCrystalline
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T15:17:11.10968+00:00
-- url     : https://prove2.me/theorems/1667d541-4520-500f-a7ee-0c4e953da83a
-- title:
--   Wach Module Saturated Exactness Crystalline
-- statement:
--   Definitions and structural lemmas for Wach Module Saturated Exactness Crystalline, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachModuleSaturatedExactnessCrystalline.lean

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_cd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineAndDecompletion
import Definitions.hex_73.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SaturatedAndIsogenyInvariant
import Definitions.hex_18.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachNOfMapMemSaturatedStatement
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNCokernelKilledByPowerStatement
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
namespace GlobalTheory.NL.Exact
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
end Generic
end GlobalTheory.NL.Exact


