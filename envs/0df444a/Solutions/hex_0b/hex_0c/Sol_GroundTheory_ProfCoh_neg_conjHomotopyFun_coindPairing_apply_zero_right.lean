-- Prove2me | solution 1 for GroundTheory.ProfCoh.neg_conjHomotopyFun_coindPairing_apply_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:14:32.045943+00:00
-- url     : https://prove2.me/submissions/cc93360c-48b7-49f0-a920-57a6f43ba30b

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_dd.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConjHomotopyFunCupCochainZeroRight
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Theorems.hex_f7.hex_11.Thm_GroundTheory_ProfCoh_hom_conjHomotopyFun
import Theorems.hex_4a.hex_23.Thm_GroundTheory_ProfCoh_cupCochain_neg_left
import Theorems.hex_53.hex_6b.Thm_GroundTheory_ProfCoh_coindPairing_cupCochain_comp_apply
import Theorems.hex_7f.hex_e1.Thm_GroundTheory_ProfCoh_conjCochainFun_comp_apply
import Theorems.hex_cf.hex_91.Thm_GroundTheory_ProfCoh_conjHomotopyFun_cupCochain_zero_right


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
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory TensorProduct GroundTheory.GroupCoh
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (V : Subgroup G) {N₁ N₂ N₃ : Rep.{u} k V} (μ : N₁ ⊗ N₂ ⟶ N₃)
namespace GroundTheory.ProfCoh
theorem _root_.solution (ι : H →* G) (x : G) {r m : ℕ}
    (h : r + 1 + 0 = m + 1) (A : (Fin (r + 1) → G) → Rep.coind V.subtype N₁)
    (Z : (Fin 0 → G) → Rep.coind V.subtype N₂) (σ : Fin m → mackeySubgroup V ι x) :
    -(conjHomotopyFun (Rep.coind V.subtype N₃) x⁻¹ m
        (fun γ => (coindPairing V μ).hom (cupCochain h A Z γ))
        (⇑ι ∘ ⇑(mackeySubgroup V ι x).subtype ∘ σ)).1 x =
      ((Rep.resFunctor (mackeyConj V ι x)).map μ).hom
          (cupCochain (G := mackeySubgroup V ι x) (A := Rep.res (mackeyConj V ι x) N₁)
            (B := Rep.res (mackeyConj V ι x) N₂) (show r + 0 = m by omega)
            (fun τ => -(conjHomotopyFun (Rep.coind V.subtype N₁) x⁻¹ r A
              (⇑ι ∘ ⇑(mackeySubgroup V ι x).subtype ∘ τ)).1 x)
            (fun τ => (Z (⇑V.subtype ∘ ⇑(mackeyConj V ι x) ∘ τ)).1 1) σ) := by
  rw [← hom_conjHomotopyFun, conjHomotopyFun_cupCochain_zero_right, cupCochain_neg_left, map_neg]
  congr 1
  rw [coindPairing_cupCochain_comp_apply]
  congr 2
  funext τ
  exact conjCochainFun_comp_apply V ι x Z τ
end GroundTheory.ProfCoh
