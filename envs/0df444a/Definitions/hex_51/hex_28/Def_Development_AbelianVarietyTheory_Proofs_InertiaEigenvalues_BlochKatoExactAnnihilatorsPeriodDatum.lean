-- Prove2me | Definitions.hex_51.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoExactAnnihilatorsPeriodDatum
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoExactAnnihilatorsPeriodDatum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:28:59.445568+00:00
-- url     : https://prove2.me/theorems/512832c9-80bb-5ed0-acec-cd0b41ee7596
-- title:
--   Bloch Kato Exact Annihilators Period Datum
-- statement:
--   Definitions and structural lemmas for Bloch Kato Exact Annihilators Period Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlochKatoExactAnnihilatorsPeriodDatum.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_83.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankH1DualPairStatement
import Definitions.hex_7a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CupProductFiniteClassesCoboundaryStatement
import Definitions.hex_6b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDualityDegreeOneContinuousCocyclesStatement
import Definitions.hex_7f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankH1fDeRhamStatement
import Definitions.hex_2d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFiltrationDualityStatement
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
namespace GlobalTheory.BlochKatoAnn
section Abstract
variable {k Z Z' : Type} [Field k] [AddCommGroup Z] [Module k Z] [AddCommGroup Z'] [Module k Z']
  [FiniteDimensional k Z] [FiniteDimensional k Z']
def rorth (β : Z →ₗ[k] Z' →ₗ[k] k) (W : Submodule k Z) : Submodule k Z' :=
  (W.map β).dualCoannihilator
end Abstract
end GlobalTheory.BlochKatoAnn
namespace GlobalTheory.BlochKatoAnn
section Concrete
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] {O : Type} [CommRing O]
    [Algebra O LL]
end Concrete
end GlobalTheory.BlochKatoAnn
namespace GlobalTheory.BlochKatoAnn
end GlobalTheory.BlochKatoAnn


