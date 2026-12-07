-- Prove2me | Definitions.hex_d3.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CmHeckeCharacterInfinityType
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_CmHeckeCharacterInfinityType
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:58:38.463254+00:00
-- url     : https://prove2.me/theorems/d3a2a729-7e39-56e3-b040-c06190c5485e
-- title:
--   Cm Hecke Character Infinity Type
-- statement:
--   Definitions and structural lemmas for Cm Hecke Character Infinity Type, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/CmHeckeCharacterInfinityType.lean

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Definitions.hex_32.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousIdeleCircle
import Definitions.hex_28.hex_c9.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsArch
import Definitions.hex_1f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousInfIdele
import Definitions.hex_01.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCMTypeOfEmbeddingsCardEqFinrank
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds GlobalTheory.HeckeEps GlobalTheory.CompanionTheory.HeckeBridge GroundTheory.Global GroundTheory.LocalField GroundTheory.Global.IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar)
open Formalism.L2.Host (unif atFin unif_spec)
noncomputable section
namespace GlobalTheory.CompanionTheory.HeckeArch
open InfinitePlace.Completion
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.CompanionTheory.HeckeArch


