-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.exists_mem_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:58:15.534275+00:00
-- url     : https://prove2.me/submissions/0b4cc6df-20b4-482a-bcb4-cb1bef0061da

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_1a.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfDiv
import Theorems.hex_08.hex_dd.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_exists_pow_mul_mem
import Theorems.hex_e3.hex_8b.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_lat_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
theorem _root_.solution {m : ℕ} (x : Fin m → F) : ∃ M, x ∈ lat F m M := by
  choose M hM using fun i => exists_pow_mul_mem (x i)
  refine ⟨Finset.univ.sup M, fun i => ?_⟩
  exact lat_mono (m := 1) (F := F) (Finset.le_sup (f := M) (Finset.mem_univ i))
    (show (fun _ => x i) ∈ lat F 1 (M i) from fun _ => hM i) 0
end GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
