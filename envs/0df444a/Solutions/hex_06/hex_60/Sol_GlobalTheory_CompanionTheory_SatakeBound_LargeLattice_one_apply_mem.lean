-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.one_apply_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:52:40.050966+00:00
-- url     : https://prove2.me/submissions/440a4260-6778-4341-beba-dd2f3946ae4a

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_1a.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfDiv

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
theorem _root_.solution {ι : Type} [DecidableEq ι] (i j : ι) :
    (1 : Matrix ι ι F) i j ∈ 𝒪[F] := by
  rw [Matrix.one_apply]
  split_ifs
  · exact Subring.one_mem _
  · exact Subring.zero_mem _
end GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
