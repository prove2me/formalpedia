-- Prove2me | solution 1 for GlobalTheory.ThetaLatImage.pt_smulK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:40:21.663445+00:00
-- url     : https://prove2.me/submissions/acab75f2-0527-43bf-a810-984ec9599f2b

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLattice
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.ThetaLatImage
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ}
namespace GlobalTheory.ThetaLatImage
theorem _root_.solution (c : D.host.K) (A : Matrix (Fin N') (Fin N) D.host.E) :
    (δ * D.host.φ₀ (c : D.host.E)) • embV D (tor0 D cc δ) A =
      pt D (tor0 D cc δ) δ ((c : D.host.E) • A) := by
  funext τ i j
  change (δ * D.host.φ₀ (c : D.host.E)) * embT D τ (A i j) = δ * embT D τ ((c : D.host.E) * A i j)
  rw [map_mul, (GlobalTheory.InducedType.induced_type D).1.1 τ c, mul_assoc]
end GlobalTheory.ThetaLatImage
