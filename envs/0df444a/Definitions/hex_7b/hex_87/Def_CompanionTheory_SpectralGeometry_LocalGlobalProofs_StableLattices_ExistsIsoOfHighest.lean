-- Prove2me | Definitions.hex_7b.hex_87.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsIsoOfHighest
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsIsoOfHighest
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-30T16:30:36.695206+00:00
-- url     : https://prove2.me/theorems/7b87a769-e6a5-5bbe-94fd-a6fe1e3dd462
-- title:
--   Exists Iso Of Highest
-- statement:
--   Definitions and structural lemmas for Exists Iso Of Highest, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsIsoOfHighest.lean

import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_9e.hex_96.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOnePOf
import Theorems.hex_57.hex_68.Thm_CompanionTheory_D_LK_cyc_stab
import Theorems.hex_4b.hex_be.Thm_CompanionTheory_D_LK_hMultAlg
import Theorems.hex_31.hex_92.Thm_CompanionTheory_D_LK_mem_cyc
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace GlobalTheory.CompanionTheory.LowestDataIso
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight)
open PI.UpqRep (lowK)
open CompanionTheory.D.DSIC (KUnit KStab)
open CompanionTheory.D.LK (LocFin IsMin Cyc mem_cyc cyc_stab hMultAlg)
variable {n : ℕ} {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
def fstL (V V' : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup V']
    [InnerProductSpace ℂ V'] : WithLp 2 (V × V') →ₗ[ℂ] V :=
  LinearMap.fst ℂ V V' ∘ₗ (WithLp.linearEquiv 2 ℂ (V × V')).toLinearMap
def sndL (V V' : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup V']
    [InnerProductSpace ℂ V'] : WithLp 2 (V × V') →ₗ[ℂ] V' :=
  LinearMap.snd ℂ V V' ∘ₗ (WithLp.linearEquiv 2 ℂ (V × V')).toLinearMap
def pair (x : V) (y : V') : WithLp 2 (V × V') := WithLp.toLp 2 (x, y)
def sumE (E : Fin n → Fin n → Module.End ℂ V) (E' : Fin n → Fin n → Module.End ℂ V') (a b : Fin n) :
    Module.End ℂ (WithLp 2 (V × V')) :=
  (WithLp.linearEquiv 2 ℂ (V × V')).symm.toLinearMap ∘ₗ (E a b).prodMap (E' a b) ∘ₗ
    (WithLp.linearEquiv 2 ℂ (V × V')).toLinearMap
variable {E : Fin n → Fin n → Module.End ℂ V} {E' : Fin n → Fin n → Module.End ℂ V'}
end GlobalTheory.CompanionTheory.LowestDataIso


