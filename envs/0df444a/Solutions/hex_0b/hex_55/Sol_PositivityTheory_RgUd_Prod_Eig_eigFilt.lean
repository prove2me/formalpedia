-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Eig.eigFilt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:48:26.303135+00:00
-- url     : https://prove2.me/submissions/53099327-e528-439c-82aa-05f268e87c80

import Mathlib
import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_4e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralCharacterEqProdSupercuspidalSupport
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductTwoRepsEquivTwoBlockInduction
import Definitions.hex_9c.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_EigenInjectivity_SubInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir.Leib
open scoped TensorProduct
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Eig
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Prod.Eig
theorem _root_.solution : EigFilt k := by
  intro n V _ _ ρ ℓ F hF h0 hℓ x c v hv hvc
  classical
  have hex : ∃ j, v ∉ (F (j + 1)).toSubmodule := ⟨ℓ, by
    rw [hℓ]
    intro h
    exact hv ((Submodule.mem_bot ℂ).1 h)⟩
  set j := Nat.find hex with hjdef
  have hj : v ∉ (F (j + 1)).toSubmodule := Nat.find_spec hex
  have hvj : v ∈ (F j).toSubmodule := by
    rcases hjj : j with _ | j'
    · rw [h0]; exact Submodule.mem_top
    · have := Nat.find_min hex (show j' < Nat.find hex by omega)
      push Not at this
      exact this
  refine ⟨j, Nat.find_min' hex (show v ∉ (F (ℓ + 1)).toSubmodule from ?_), ?_⟩
  · rw [hℓ]; intro h; exact hv ((Submodule.mem_bot ℂ).1 h)
  refine ⟨Submodule.Quotient.mk ⟨v, hvj⟩, fun h => hj (Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h)), ?_⟩
  rw [← Submodule.Quotient.mk_smul]
  show Submodule.Quotient.mk (⟨ρ (sc n x) v, _⟩ : (F j).toSubmodule) = _
  congr 1
  exact Subtype.ext hvc
end PositivityTheory.RgUd.Prod.Eig
