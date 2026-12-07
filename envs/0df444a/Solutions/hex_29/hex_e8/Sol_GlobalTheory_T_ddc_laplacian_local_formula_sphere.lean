-- Prove2me | solution 1 for GlobalTheory.T.ddc_laplacian_local_formula_sphere
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:35:36.981053+00:00
-- url     : https://prove2.me/submissions/ccb7f6ad-2467-4724-8160-e5e2d0b6a652

import Mathlib
import Definitions.hex_6f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLaplacianLocalFormulaSphere
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_a4.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLaplacianLocalFormulaSphereStatement
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_90.hex_a9.Thm_GlobalTheory_BcUnique_loc_ddc_snd
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (M : Type) [TopologicalSpace M] (A : HolAtlas M 1) (φ : ℂ → ℝ), ContDiff ℝ ∞ φ → ∀ (j : A.ι) (x : V (1 + 1)), x ∈ ((famAtlas A).e (j, sphFin)).target → (famAtlas A).loc ((famAtlas A).ddc ((famAtlas A).fn fun y => y.2.elim 0 φ)) (j, sphFin) x = ((Laplacian.laplacian φ (x (Fin.last 1)) / (4 * π) : ℝ) : ℂ) • ((Complex.I / 2) • (dz (Fin.last 1) * dzb (Fin.last 1))) := by
  first | exact @GlobalTheory.BcUnique.loc_ddc_snd | exact GlobalTheory.BcUnique.loc_ddc_snd | (intros; apply GlobalTheory.BcUnique.loc_ddc_snd <;> assumption)
end _root_.GlobalTheory.T
