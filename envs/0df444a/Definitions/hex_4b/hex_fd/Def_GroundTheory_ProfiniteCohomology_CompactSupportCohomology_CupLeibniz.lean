-- Prove2me | Definitions.hex_4b.hex_fd.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CupLeibniz
-- name    : GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CupLeibniz
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T09:38:09.03627+00:00
-- url     : https://prove2.me/theorems/4bfd73a4-b365-5b48-ac4b-5f0c00241908
-- title:
--   Cup Leibniz
-- statement:
--   Definitions and structural lemmas for Cup Leibniz, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/CupLeibniz.lean

import Mathlib
import Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomologyMapPiLiftPiHomologyIsoHom
import Definitions.hex_28.hex_70.Def_GroundTheory_ProfiniteCohomology_CupProducts_Pairing
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Theorems.hex_fc.hex_1d.Thm_GroundTheory_GroupCoh_d_cupCochain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory Limits MonoidalCategory groupCohomology GroundTheory.GroupCoh
universe u
section Global
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
noncomputable def cupPairingCochains (μ : A ⊗ B ⟶ C) {r s n : ℕ} (h : r + s = n) :
    (cochainsComplex A).X r →ₗ[k] (cochainsComplex B).X s →ₗ[k] (cochainsComplex C).X n :=
  (cupLocallyConstant h).compr₂ ((cochainsMap μ).f n).hom
theorem d_cupLocallyConstant {r s n : ℕ} (h : r + s = n) (x : (cochainsComplex A).X r)
    (y : (cochainsComplex B).X s) :
    ((cochainsComplex (A ⊗ B)).d n (n + 1)).hom (cupLocallyConstant h x y) =
      cupLocallyConstant (by omega) (((cochainsComplex A).d r (r + 1)).hom x) y +
        (-1 : k) ^ r • cupLocallyConstant (by omega) x (((cochainsComplex B).d s (s + 1)).hom y) := by
  apply cochainOf_injective
  rw [cochainOf_add, cochainOf_smul]
  exact (cochainOf_d _).trans ((d_cupCochain h _ _).trans (by
    rw [← cochainOf_d, ← cochainOf_d]
    rfl))
noncomputable def cupLeibniz (μ : A ⊗ B ⟶ C) :
    LeibnizPairing (cochainsComplex A) (cochainsComplex B) (cochainsComplex C) where
  μ h := cupPairingCochains μ h
  leibniz {r s n} h x y := by
    change ((cochainsComplex C).d n (n + 1)).hom
        (((cochainsMap μ).f n).hom (cupLocallyConstant h x y)) =
      ((cochainsMap μ).f (n + 1)).hom
          (cupLocallyConstant (by omega) (((cochainsComplex A).d r (r + 1)).hom x) y) +
        (-1 : k) ^ r • ((cochainsMap μ).f (n + 1)).hom
          (cupLocallyConstant (by omega) x (((cochainsComplex B).d s (s + 1)).hom y))
    rw [hom_apply_hom_apply_eq_of_comp_eq ((cochainsMap μ).comm n (n + 1)),
      d_cupLocallyConstant, map_add, map_smul]
end Global
namespace LeibnizPairing
variable {k : Type u} [CommRing k] {ι : Type u} {K N P : ι → CochainComplex (ModuleCat.{u} k) ℕ}
  (μs : ∀ v, LeibnizPairing (K v) (N v) (P v))
noncomputable def pi : LeibnizPairing (piComplex K) (piComplex N) (piComplex P) where
  μ {r s n} h := LinearMap.mk₂ k
    (fun (x : ∀ v, (K v).X r) (y : ∀ v, (N v).X s) =>
      (show (piComplex P).X n from fun v => (μs v).μ h (x v) (y v)))
    (fun x x' y => funext fun v => LinearMap.map_add₂ _ _ _ _)
    (fun c x y => funext fun v => LinearMap.map_smul₂ _ _ _ _)
    (fun x y y' => funext fun v => map_add _ _ _)
    (fun c x y => funext fun v => map_smul _ _ _)
  leibniz {r s n} h x y := funext fun v => by
    rw [piComplex_d_hom_apply]
    change ((P v).d n (n + 1)).hom ((μs v).μ h (x v) (y v)) =
      (μs v).μ (by omega) (((piComplex K).d r (r + 1)).hom x v) (y v) +
        (-1 : k) ^ r • (μs v).μ (by omega) (x v) (((piComplex N).d s (s + 1)).hom y v)
    rw [piComplex_d_hom_apply, piComplex_d_hom_apply]
    exact (μs v).leibniz h (x v) (y v)
end LeibnizPairing
section Local
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
  {Aᵥ Bᵥ Cᵥ : ∀ v, Rep.{u} k (H v)} [∀ v, IsDiscreteRep (Aᵥ v)] [∀ v, IsDiscreteRep (Bᵥ v)]
  [∀ v, IsDiscreteRep (Cᵥ v)] {a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v}
  {b : ∀ v, Rep.res (φ v).toMonoidHom B ⟶ Bᵥ v} {c : ∀ v, Rep.res (φ v).toMonoidHom C ⟶ Cᵥ v}
end Local
end GroundTheory.ProfCoh


