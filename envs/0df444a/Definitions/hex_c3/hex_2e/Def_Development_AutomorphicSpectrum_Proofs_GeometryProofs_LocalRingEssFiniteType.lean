-- Prove2me | Definitions.hex_c3.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingEssFiniteType
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingEssFiniteType
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:05:46.53598+00:00
-- url     : https://prove2.me/theorems/c32e9709-db5e-5f44-88ae-36a49cd712f2
-- title:
--   Local Ring Ess Finite Type
-- statement:
--   Definitions and structural lemmas for Local Ring Ess Finite Type, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalRingEssFiniteType.lean

import Mathlib
import Definitions.hex_72.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeIsMaximalOfIsFractionRing
import Theorems.hex_4a.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Closed_Inter_regularityLocalFlat_holds_83340c0a2582
import Theorems.hex_5b.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_X_15a021df7335
import Theorems.hex_c1.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_chartMono_3e4635141f83
import Theorems.hex_91.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_aeval_chartMono_8ffc3c0351be
import Theorems.hex_df.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_isMultiHomog_chartMono_078570dcb3b2
import Theorems.hex_8f.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_X_fe254689e74a
import Theorems.hex_eb.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_aeval_chartMono_8c0de3177c79
import Theorems.hex_01.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isMultiHomog_chartMono_c4a5b89c464f
import Theorems.hex_b7.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalFlat_holds_homog_X_910d45ab2133
import Theorems.hex_d8.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_chartMono_notMem_e27d82674c5e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.FunctionField GroundTheory.Heights₂.Heights.Inter IsLocalRing GlobalTheory.CompanionTheory.Ar.GeoDeg
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.GeoDeg
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointChart (chartMono_notMem)
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionsNonzero (chartMono isMultiHomog_chartMono aeval_chartMono)
open GroundTheory.Heights₂.Heights.Inter.regularityLocalFlat_holds (homog_X mem_locRing_iff div_mem_locRing fracHom fracHom_eq_zero_iff isUnit_iff)
end GlobalTheory.CompanionTheory.Ar.GeoDeg


