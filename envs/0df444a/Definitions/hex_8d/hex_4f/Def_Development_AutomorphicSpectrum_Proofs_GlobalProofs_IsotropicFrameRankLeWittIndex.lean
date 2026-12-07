-- Prove2me | Definitions.hex_8d.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsotropicFrameRankLeWittIndex
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsotropicFrameRankLeWittIndex
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:39:53.230745+00:00
-- url     : https://prove2.me/theorems/8d4feb5b-1510-5ab6-915c-a1e2c6040059
-- title:
--   Isotropic Frame Rank Le Witt Index
-- statement:
--   Definitions and structural lemmas for Isotropic Frame Rank Le Witt Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsotropicFrameRankLeWittIndex.lean

import Mathlib
import Definitions.hex_bb.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CTFrameMatMulGram
import Definitions.hex_b1.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousConjBlockEmbedding
import Theorems.hex_d8.hex_01.Thm_GlobalTheory_AutFunCompare_hT_col
import Theorems.hex_eb.hex_c2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UEmb_hT_col_4bd8d94ee6c5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Slice
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UEmb (hT_col)
open Formalism.UG (cT)
variable {D : D7} {V V' : HSp D} {ι : V'.V →ₗ[D.host.E] V.V}
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Slice
end


