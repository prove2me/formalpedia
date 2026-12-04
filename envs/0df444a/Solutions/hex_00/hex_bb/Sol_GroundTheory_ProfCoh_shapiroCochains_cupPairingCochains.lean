-- Prove2me | solution 1 for GroundTheory.ProfCoh.shapiroCochains_cupPairingCochains
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:29.366635+00:00
-- url     : https://prove2.me/submissions/5b0ef482-1b20-4372-9b3e-bedf3dab871c

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_dd.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConjHomotopyFunCupCochainZeroRight
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Theorems.hex_60.hex_0d.Thm_GroundTheory_ProfCoh_coindPairing_tmul_apply
import Theorems.hex_1e.hex_0c.Thm_GroundTheory_ProfCoh_partialProd_comp_monoidHom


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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] (V : OpenSubgroup G) {N₁ N₂ N₃ : Rep.{u} k (V : Subgroup G)} [IsDiscreteRep N₁]
  [IsDiscreteRep N₂] [IsDiscreteRep N₃] (μ : N₁ ⊗ N₂ ⟶ N₃)
namespace GroundTheory.ProfCoh
theorem _root_.solution {r s n : ℕ} (h : r + s = n)
    (x : (cochainsComplex (Rep.coind (V : Subgroup G).subtype N₁)).X r)
    (z : (cochainsComplex (Rep.coind (V : Subgroup G).subtype N₂)).X s) :
    ((shapiroCochains V N₃).f n).hom (cupPairingCochains (coindPairing (V : Subgroup G) μ) h x z) =
      cupPairingCochains μ h (((shapiroCochains V N₁).f r).hom x)
        (((shapiroCochains V N₂).f s).hom z) := by
  apply cochainOf_injective
  funext σ
  change ((coindPairing (V : Subgroup G) μ).hom (cupCochain h (cochainOf _ x) (cochainOf _ z)
      (⇑(V : Subgroup G).subtype ∘ σ))).1 1 =
    μ.hom (cupCochain h (fun τ => (cochainOf _ x (⇑(V : Subgroup G).subtype ∘ τ)).1 1)
      (fun τ => (cochainOf _ z (⇑(V : Subgroup G).subtype ∘ τ)).1 1) σ)
  rw [cupCochain_apply, cupCochain_apply, coindPairing_tmul_apply, partialProd_comp_monoidHom]
  congr 2
  change (cochainOf _ z _).1 (1 * (V : Subgroup G).subtype (Fin.partialProd σ ⟨r, by omega⟩)) =
    N₂.ρ (Fin.partialProd σ ⟨r, by omega⟩) ((cochainOf _ z _).1 1)
  rw [one_mul, ← mul_one ((V : Subgroup G).subtype _), (cochainOf _ z _).2]
  rfl
end GroundTheory.ProfCoh
