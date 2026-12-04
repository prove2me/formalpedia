-- Prove2me | solution 1 for GlobalTheory.GO.SpIdx.eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:06:56.690177+00:00
-- url     : https://prove2.me/submissions/23452e98-9b36-4b48-b782-82dcfc0da382

import Mathlib
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumFibreEqSumOrbits
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_2f.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SpKerColToEqColCpl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField Formalism.L2.Col Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker
variable {K : Type} [Field K] [NumberField K] [StarRing K]
attribute [instance] MemOn.grpG MemOn.actD
open GlobalTheory.GO.SpIdx
variable {β : ℕ → Type} {n m i : ℕ}
namespace GlobalTheory.GO.SpIdx
theorem _root_.solution (hm : n + 1 < m) (h : i = m) (b : SpIdx β n m i) : b = .top h := by
  rcases b with ⟨_, h'⟩ | h' | _
  · omega
  · omega
  · rfl
end GlobalTheory.GO.SpIdx
