-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.prod_mem_Hten
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:56:01.505653+00:00
-- url     : https://prove2.me/submissions/f71dbecb-8612-448b-a34a-e3e150554ede

import Definitions.hex_0f.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LamPolySmulRight
import Definitions.hex_00.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ProdMemHten
import Theorems.hex_b7.hex_36.Thm_Formalism_MainNotions_G_LatticeSystems_lb_zpow_sum
import Theorems.hex_d7.hex_58.Thm_Formalism_MainNotions_flipOneThree_Pf_Ar_one
import Theorems.hex_16.hex_f2.Thm_Formalism_MainNotions_flipOneThree_Pf_prod_bE_smul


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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
variable {Kf : Type} [Field Kf] {n' m : ℕ}
variable {O : Type} [CommRing O] [Algebra O Kf]
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (X : Fin n' → Fin (m + 1) → ℤ) (gs : Fin n' → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (c : Kf)
    (hc : c ≠ 0) (f : Fin n' → MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf)
    (hf : ∀ s, (c ^ (lamAt X s 0)) • f s ∈ H0 O m (lamAt X s) (colSpan O (gs s * lb_D _ 1 c))) :
    (c ^ Ar 1 X) • ∏ s, blockEmb Kf s (f s) ∈ Hten O X (famD O gs c) := by
  have hX : c ^ Ar 1 X = ∏ s, c ^ lamAt X s 0 := by
    rw [Ar_one, Formalism.MainNotions.G.LatticeSystems.lb_zpow_sum c hc]
  rw [hX, ← prod_bE_smul (fun s => c ^ lamAt X s 0) f]
  unfold Hten tensorLat
  exact Submodule.subset_span ⟨fun s => c ^ lamAt X s 0 • f s, hf, rfl⟩
end Formalism.MainNotions.flipOneThree.Pf
