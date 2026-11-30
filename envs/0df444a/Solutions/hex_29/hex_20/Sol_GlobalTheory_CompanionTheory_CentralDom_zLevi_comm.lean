-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CentralDom.zLevi_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:31:37.095339+00:00
-- url     : https://prove2.me/submissions/ceaa03db-0bde-4fbb-810a-2947b367b7a1

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_53.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerPowTendstoZero
import Definitions.hex_7d.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralStrictlyDominantExists
import Theorems.hex_c2.hex_8a.Thm_GlobalTheory_CompanionTheory_CentralDom_coe_zLevi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CentralDom
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {N : ℕ}
variable {h : ℕ}
namespace GlobalTheory.CompanionTheory.CentralDom
theorem _root_.solution (d : Fin h → ℕ) (w : Fin h → ℤ) (x : Levi k (Bl d)) :
    zLevi d w * x = x * zLevi d w := by
  funext b
  apply Units.ext
  show ((zLevi d w b : GL (Fin (d b)) k) : Matrix (Fin (d b)) (Fin (d b)) k) * (x b : GL (Fin (d b)) k) =
    ((x b : GL (Fin (d b)) k) : Matrix (Fin (d b)) (Fin (d b)) k) * (zLevi d w b : GL (Fin (d b)) k)
  rw [coe_zLevi]
  exact Matrix.scalar_commute _ (fun r => Commute.all _ r) _
end GlobalTheory.CompanionTheory.CentralDom
