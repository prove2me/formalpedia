-- Prove2me | Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
-- name    : GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:11:12.140966+00:00
-- url     : https://prove2.me/theorems/c23fbfd5-f366-54b0-b7fe-bb3471ff2cfc
-- title:
--   Mackey Cup
-- statement:
--   Definitions and structural lemmas for Mackey Cup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_dd.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConjHomotopyFunCupCochainZeroRight
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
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
namespace GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory TensorProduct GroundTheory.GroupCoh
universe u
section Pairing
variable {k G : Type u} [CommRing k] [Group G] (V : Subgroup G) {N₁ N₂ N₃ : Rep.{u} k V}
  (μ : N₁ ⊗ N₂ ⟶ N₃)
def coindPairingFun (f : Rep.coind V.subtype N₁) (g : Rep.coind V.subtype N₂) :
    Rep.coind V.subtype N₃ :=
  ⟨fun y => μ.hom (f.1 y ⊗ₜ[k] g.1 y), fun u y => by
    change μ.hom (f.1 (V.subtype u * y) ⊗ₜ[k] g.1 (V.subtype u * y)) =
      N₃.ρ u (μ.hom (f.1 y ⊗ₜ[k] g.1 y))
    rw [f.2 u y, g.2 u y]
    exact Rep.hom_comm_apply μ u (f.1 y ⊗ₜ[k] g.1 y)⟩
def coindPairing :
    Rep.coind V.subtype N₁ ⊗ Rep.coind V.subtype N₂ ⟶ Rep.coind V.subtype N₃ :=
  Rep.ofHom ⟨TensorProduct.lift (LinearMap.mk₂ k (coindPairingFun V μ)
      (fun f f' g => Subtype.ext (funext fun y => by
        change μ.hom ((f.1 y + f'.1 y) ⊗ₜ[k] g.1 y) =
          μ.hom (f.1 y ⊗ₜ[k] g.1 y) + μ.hom (f'.1 y ⊗ₜ[k] g.1 y)
        rw [add_tmul, map_add]))
      (fun c f g => Subtype.ext (funext fun y => by
        change μ.hom ((c • f.1 y) ⊗ₜ[k] g.1 y) = c • μ.hom (f.1 y ⊗ₜ[k] g.1 y)
        rw [← smul_tmul', map_smul]))
      (fun f g g' => Subtype.ext (funext fun y => by
        change μ.hom (f.1 y ⊗ₜ[k] (g.1 y + g'.1 y)) =
          μ.hom (f.1 y ⊗ₜ[k] g.1 y) + μ.hom (f.1 y ⊗ₜ[k] g'.1 y)
        rw [tmul_add, map_add]))
      (fun c f g => Subtype.ext (funext fun y => by
        change μ.hom (f.1 y ⊗ₜ[k] (c • g.1 y)) = c • μ.hom (f.1 y ⊗ₜ[k] g.1 y)
        rw [tmul_smul, map_smul]))),
    fun σ => TensorProduct.ext' fun f g => rfl⟩
end Pairing
section Shapiro
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] (V : OpenSubgroup G) {N₁ N₂ N₃ : Rep.{u} k (V : Subgroup G)} [IsDiscreteRep N₁]
  [IsDiscreteRep N₂] [IsDiscreteRep N₃] (μ : N₁ ⊗ N₂ ⟶ N₃)
end Shapiro
section MackeyFun
variable {k G H : Type u} [CommRing k] [Group G] [Group H] (V : Subgroup G)
  {N₁ N₂ N₃ : Rep.{u} k V} (μ : N₁ ⊗ N₂ ⟶ N₃)
end MackeyFun
section Cochains
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)]
  [∀ v, TopologicalSpace (Hv v)] [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)]
  (V : OpenSubgroup G) (φ : ∀ v, Hv v →ₜ* G)
variable {N₁ N₂ N₃ : Rep.{u} k (V : Subgroup G)} [IsDiscreteRep N₁] [IsDiscreteRep N₂]
  [IsDiscreteRep N₃] (μ : N₁ ⊗ N₂ ⟶ N₃)
noncomputable abbrev coindLocalCup : LeibnizPairing
    (piComplex fun v => cochainsComplex
      (Rep.res (φ v).toMonoidHom (Rep.coind (V : Subgroup G).subtype N₁)))
    (piComplex fun v => cochainsComplex
      (Rep.res (φ v).toMonoidHom (Rep.coind (V : Subgroup G).subtype N₂)))
    (piComplex fun v => cochainsComplex
      (Rep.res (φ v).toMonoidHom (Rep.coind (V : Subgroup G).subtype N₃))) :=
  LeibnizPairing.pi fun v =>
    cupLeibniz (A := Rep.res (φ v).toMonoidHom (Rep.coind (V : Subgroup G).subtype N₁))
      (B := Rep.res (φ v).toMonoidHom (Rep.coind (V : Subgroup G).subtype N₂))
      (C := Rep.res (φ v).toMonoidHom (Rep.coind (V : Subgroup G).subtype N₃))
      ((Rep.resFunctor (φ v).toMonoidHom).map (coindPairing (V : Subgroup G) μ))
noncomputable abbrev mackeyLocalCup : LeibnizPairing
    (piComplex fun p => cochainsComplex (mackeyCoeff V φ N₁ p))
    (piComplex fun p => cochainsComplex (mackeyCoeff V φ N₂ p))
    (piComplex fun p => cochainsComplex (mackeyCoeff V φ N₃ p)) :=
  LeibnizPairing.pi fun p =>
    cupLeibniz (A := mackeyCoeff V φ N₁ p) (B := mackeyCoeff V φ N₂ p) (C := mackeyCoeff V φ N₃ p)
      ((Rep.resFunctor (mackeyFamily V φ p).toMonoidHom).map μ)
end Cochains
section PrismFun
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (V : Subgroup G) {N₁ N₂ N₃ : Rep.{u} k V} (μ : N₁ ⊗ N₂ ⟶ N₃)
end PrismFun
section Leibniz
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)]
  [∀ v, TopologicalSpace (Hv v)] [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)]
  (V : OpenSubgroup G) (φ : ∀ v, Hv v →ₜ* G)
variable {N₁ N₂ N₃ : Rep.{u} k (V : Subgroup G)} [IsDiscreteRep N₁] [IsDiscreteRep N₂]
  [IsDiscreteRep N₃] (μ : N₁ ⊗ N₂ ⟶ N₃)
end Leibniz
end GroundTheory.ProfCoh


