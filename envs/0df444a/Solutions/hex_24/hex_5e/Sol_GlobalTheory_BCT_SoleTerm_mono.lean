-- Prove2me | solution 1 for GlobalTheory.BCT.SoleTerm.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:30:55.620488+00:00
-- url     : https://prove2.me/submissions/b4645696-b896-42ff-a325-40069dd27fbc

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_65.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocCompIffEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open scoped Classical TensorProduct
open GlobalTheory GlobalTheory.BCT
namespace GlobalTheory.BCT
namespace SoleTerm
theorem _root_.solution {ι : Type} {C : ι → ℂ} {p q p' q' : ι → Prop} (h : SoleTerm C p q) (hp : ∀ i, p i → p' i)
    (hq : ∀ i, q' i → q i) : SoleTerm C p' q' := by
  obtain ⟨i, h0, h1, hu⟩ := h
  exact ⟨i, h0, hp i h1, fun j hj hj' => hu j hj (hq j hj')⟩
end SoleTerm
end GlobalTheory.BCT
