-- Prove2me | solution 1 for GlobalTheory.ShFam.ConjMet.mixDual_map_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:09:34.526929+00:00
-- url     : https://prove2.me/submissions/32cedd7a-3c26-4c3d-99b1-51cc4b6b3171

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
import Theorems.hex_62.hex_63.Thm_GlobalTheory_ShFam_ConjMet_mix_map_conj
import Theorems.hex_6e.hex_0a.Thm_GlobalTheory_ShFam_ConjMet_dualGram_map_conj
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.ConjMet
open ReciprocityTheory.ChartRestriction.G.PullbackSections GlobalTheory.ShFam.FlagCpt
open scoped ComplexOrder
namespace GlobalTheory.ShFam.ConjMet
theorem _root_.solution {m : ℕ} (s : ℝ) (M₀ M : Matrix (Fin m) (Fin m) ℂ) :
    mixDual s (M₀.map (starRingEnd ℂ)) (M.map (starRingEnd ℂ)) = (mixDual s M₀ M).map (starRingEnd ℂ) := by
  rw [mixDual, mixDual, dualGram_map_conj, dualGram_map_conj, mix_map_conj, dualGram_map_conj]
end GlobalTheory.ShFam.ConjMet
