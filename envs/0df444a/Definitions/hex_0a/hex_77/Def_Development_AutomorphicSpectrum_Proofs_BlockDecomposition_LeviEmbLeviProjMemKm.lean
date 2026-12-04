-- Prove2me | Definitions.hex_0a.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviEmbLeviProjMemKm
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviEmbLeviProjMemKm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T17:58:35.367596+00:00
-- url     : https://prove2.me/theorems/0a777c66-d478-503e-b954-edf4737ab7c2
-- title:
--   Levi Emb Levi Proj Mem Km
-- statement:
--   Definitions and structural lemmas for Levi Emb Levi Proj Mem Km, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviEmbLeviProjMemKm.lean

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_26.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorExists
import Definitions.hex_cf.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorJacquetEigenRight
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_36.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsJLeviMulJPlus
import Theorems.hex_c3.hex_77.Thm_Formalism_FrobeniusOrbits_Principal_one_ne
import Theorems.hex_d0.hex_63.Thm_GlobalTheory_CompanionTheory_HeckeJacquet_mem_Km_iff
import Theorems.hex_7a.hex_b7.Thm_GlobalTheory_CompanionTheory_HeckeJacquet_val_unif_lt_one
import Theorems.hex_cc.hex_fd.Thm_GlobalTheory_CompanionTheory_HeckeKm_mem_Km_iff
import Theorems.hex_06.hex_3d.Thm_GlobalTheory_LocGL_IwahoriFactor_one_ne
import Theorems.hex_15.hex_2d.Thm_GlobalTheory_LocGL_IwahoriFactor_one_same

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
namespace GlobalTheory.CompanionTheory.KmIwahori
open GlobalTheory.CompanionTheory.HeckeJacquet (mem_Km_iff val_unif_lt_one)
open GlobalTheory.LocGL.IwahoriFactor (one_same one_ne)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {α : Type} {μ : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (μ a)]
  [∀ a, DecidableEq (μ a)]
end GlobalTheory.CompanionTheory.KmIwahori
end


