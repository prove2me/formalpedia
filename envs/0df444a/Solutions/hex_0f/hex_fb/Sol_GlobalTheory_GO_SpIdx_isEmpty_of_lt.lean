-- Prove2me | solution 1 for GlobalTheory.GO.SpIdx.isEmpty_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:07:03.036218+00:00
-- url     : https://prove2.me/submissions/d6469723-e5e7-4195-ae07-06e1084966af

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
theorem _root_.solution (hm : n + 1 < m) (h : m < i) : IsEmpty (SpIdx β n m i) :=
  ⟨fun b => by rcases b with ⟨_, h'⟩ | h' | h' <;> omega⟩
end GlobalTheory.GO.SpIdx
