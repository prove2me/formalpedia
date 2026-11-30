-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.Hten_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:02:12.05113+00:00
-- url     : https://prove2.me/submissions/8326d22e-2c3a-45ec-b97f-a344eada09bf

import Definitions.hex_84.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsLatticeMapSubIff
import Definitions.hex_af.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsRingChange
import Theorems.hex_bf.hex_8c.Thm_Formalism_MainNotions_flipOneThree_Pf_invariant_sections_ring_change
import Theorems.hex_6c.hex_76.Thm_Formalism_MainNotions_flipOneThree_Pf_tensorLat_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {p n' : ℕ} {R₁ R₂ : RS p n'} (I : RSIso R₁ R₂)
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ) (Λ : Fin n' → Submodule R₁.O (Fin (m + 1) → R₁.Kf))
    (P : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) R₁.Kf) (hP : P ∈ Hten R₁.O lam0 Λ) :
    I.JO.pm P ∈ Hten R₂.O lam0 (fun s => mapSub I.JO (Λ s)) := by
  unfold Hten at hP ⊢
  exact tensorLat_tr I.JO _ _ (fun s F hF => invariant_sections_ring_change I.JO m _ _ F hF) P hP
end Formalism.MainNotions.flipOneThree.Pf
