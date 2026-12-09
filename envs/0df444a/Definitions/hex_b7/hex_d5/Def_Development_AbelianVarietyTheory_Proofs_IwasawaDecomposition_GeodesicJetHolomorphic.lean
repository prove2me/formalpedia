-- Prove2me | Definitions.hex_b7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeodesicJetHolomorphic
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeodesicJetHolomorphic
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-09T00:20:46.300637+00:00
-- url     : https://prove2.me/theorems/b7d5c732-2ebd-5e9b-92ac-ae8d296bbaf2
-- title:
--   Geodesic Jet Holomorphic
-- statement:
--   Definitions and structural lemmas for Geodesic Jet Holomorphic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeodesicJetHolomorphic.lean

import Mathlib
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates
namespace GlobalTheory.ChernReg
variable {d : ℕ}
def jetsDeriv {m : ℕ} (G : (Fin (m + 1) → V d) → V d) (x : Fin (m + 2) → V d) : V d :=
  fderiv ℂ G (fun i : Fin (m + 1) => x i.castSucc) (fun i : Fin (m + 1) => x i.succ)
variable {U : Set (V d)} {b : V d → Matrix (Fin d) (Fin d) ℂ} {z ξ : V d} {u : ℝ → V d}
end GlobalTheory.ChernReg


