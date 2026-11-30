-- Prove2me | Definitions.hex_77.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationFrobeniusMemUpToQPower
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationFrobeniusMemUpToQPower
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T17:59:38.166737+00:00
-- url     : https://prove2.me/theorems/77ea9836-790f-5283-94d2-186a3ff39822
-- title:
--   Wach Saturation Frobenius Mem Up To QPower
-- statement:
--   Definitions and structural lemmas for Wach Saturation Frobenius Mem Up To QPower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachSaturationFrobeniusMemUpToQPower.lean

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_78.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSatMOfSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
namespace GlobalTheory.NL.PhiSat
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
end GlobalTheory.NL.PhiSat


