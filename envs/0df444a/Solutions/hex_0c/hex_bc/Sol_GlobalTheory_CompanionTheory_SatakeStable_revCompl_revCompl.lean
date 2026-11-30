-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeStable.revCompl_revCompl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:54:39.597228+00:00
-- url     : https://prove2.me/submissions/d9c61ae9-a83c-4730-92e2-c3e2164909ab

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_fb.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipCMemIntegralGL
import Theorems.hex_87.hex_e6.Thm_GlobalTheory_CompanionTheory_SatakeStable_mem_revCompl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeStable
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
attribute [local instance] GlobalTheory.CompanionTheory.SatakeStable.fintypeResidueStable
namespace GlobalTheory.CompanionTheory.SatakeStable
theorem _root_.solution (S : Finset (Fin n)) : revCompl (revCompl S) = S := by
  ext i
  rw [mem_revCompl, mem_revCompl, Fin.rev_rev, not_not]
end GlobalTheory.CompanionTheory.SatakeStable
