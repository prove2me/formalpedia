-- Prove2me | solution 1 for GlobalTheory.ShFam.Cell.InCell.map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:17:53.338022+00:00
-- url     : https://prove2.me/submissions/9dacec3a-7539-4296-ae20-92384ec4a6c2

import Mathlib
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellOpenLe
import Definitions.hex_a1.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfIsLowInv
import Theorems.hex_d5.hex_d6.Thm_GlobalTheory_ShFam_Cell_upMat_map
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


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
open CategoryTheory AlgebraicGeometry Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Cell
variable {R : Type} [CommRing R] {m : ℕ}
namespace GlobalTheory.ShFam.Cell
namespace InCell
theorem _root_.solution {S : Type} [CommRing S] (f : R →+* S) {M : Matrix (Fin m) (Fin m) R} {w : Equiv.Perm (Fin m)}
    {a : Above m → R} (h : InCell M w a) : InCell (M.map f) w (f ∘ a) := by
  obtain ⟨L, hL, e⟩ := h
  refine ⟨L.map f, hL.map f, ?_⟩
  rw [← upMat_map, ← Matrix.map_mul, ← e]
  rfl
end InCell
end GlobalTheory.ShFam.Cell
