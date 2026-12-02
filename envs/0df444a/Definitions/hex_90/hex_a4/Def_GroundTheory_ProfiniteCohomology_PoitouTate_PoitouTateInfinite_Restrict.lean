-- Prove2me | Definitions.hex_90.hex_a4.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PoitouTateInfinite_Restrict
-- name    : GroundTheory_ProfiniteCohomology_PoitouTate_PoitouTateInfinite_Restrict
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T09:40:14.663323+00:00
-- url     : https://prove2.me/theorems/90a4fcdc-2f1a-58d3-a379-d94f47e4dec4
-- title:
--   Restrict
-- statement:
--   Definitions and structural lemmas for Restrict, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/PoitouTateInfinite/Restrict.lean

import Mathlib
import Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Theorems.hex_79.hex_77.Thm_GroundTheory_ProfCoh_maxUnramifiedOutside_mono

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
open NumberField IsDedekindDomain
noncomputable section
universe u
variable {K Ω : Type u} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  {S T U : Set (HeightOneSpectrum (𝓞 K))}
def gsAutExtend (S : Set (HeightOneSpectrum (𝓞 K))) (σ : galUnramifiedOutside K Ω S) : Gal(Ω/K) :=
  (AlgEquiv.restrictNormalHom_surjective (K₁ := maxUnramifiedOutside K Ω S) Ω σ).choose
theorem gsAutExtend_apply (σ : galUnramifiedOutside K Ω S) (y : maxUnramifiedOutside K Ω S) :
    gsAutExtend S σ (y : Ω) = ((σ y : maxUnramifiedOutside K Ω S) : Ω) := by
  have h := (AlgEquiv.restrictNormalHom_surjective (K₁ := maxUnramifiedOutside K Ω S) Ω σ).choose_spec
  conv_rhs => rw [← h]
  exact (AlgEquiv.restrictNormal_commutes (gsAutExtend S σ) (maxUnramifiedOutside K Ω S) y).symm
def gsResFun (T : Set (HeightOneSpectrum (𝓞 K))) (σ : galUnramifiedOutside K Ω S) :
    galUnramifiedOutside K Ω T :=
  AlgEquiv.restrictNormalHom (maxUnramifiedOutside K Ω T) (gsAutExtend S σ)
theorem gsResFun_apply (h : T ⊆ S) (σ : galUnramifiedOutside K Ω S) (x : maxUnramifiedOutside K Ω T) :
    ((gsResFun T σ x : maxUnramifiedOutside K Ω T) : Ω) =
      ((σ ⟨x, maxUnramifiedOutside_mono h x.2⟩ : maxUnramifiedOutside K Ω S) : Ω) := by
  rw [gsResFun, AlgEquiv.restrictNormalHom_apply]
  exact gsAutExtend_apply σ ⟨x, maxUnramifiedOutside_mono h x.2⟩
def gsRes (h : T ⊆ S) : galUnramifiedOutside K Ω S →* galUnramifiedOutside K Ω T where
  toFun := gsResFun T
  map_one' := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.val_injective
    rw [gsResFun_apply h, AlgEquiv.one_apply, AlgEquiv.one_apply]
  map_mul' σ τ := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.val_injective
    have e : (⟨((gsResFun T τ x : maxUnramifiedOutside K Ω T) : Ω),
        maxUnramifiedOutside_mono h (gsResFun T τ x).2⟩ : maxUnramifiedOutside K Ω S) =
        τ ⟨x, maxUnramifiedOutside_mono h x.2⟩ :=
      Subtype.val_injective (gsResFun_apply h τ x)
    rw [AlgEquiv.mul_apply (gsResFun T σ), gsResFun_apply h (σ * τ) x,
      gsResFun_apply h σ (gsResFun T τ x), e, AlgEquiv.mul_apply]
theorem gsRes_apply (h : T ⊆ S) (σ : galUnramifiedOutside K Ω S) (x : maxUnramifiedOutside K Ω T) :
    ((gsRes h σ x : maxUnramifiedOutside K Ω T) : Ω) =
      ((σ ⟨x, maxUnramifiedOutside_mono h x.2⟩ : maxUnramifiedOutside K Ω S) : Ω) :=
  gsResFun_apply h σ x
theorem gsRes_restrictNormalHom (h : T ⊆ S) (σ : Gal(Ω/K)) :
    gsRes h (AlgEquiv.restrictNormalHom (maxUnramifiedOutside K Ω S) σ) =
      AlgEquiv.restrictNormalHom (maxUnramifiedOutside K Ω T) σ := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.val_injective
  rw [gsRes_apply, AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply]
theorem continuous_gsRes (h : T ⊆ S) : Continuous (gsRes (Ω := Ω) h) := by
  have hq : Topology.IsQuotientMap
      (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) (maxUnramifiedOutside K Ω S)) :=
    (InfiniteGalois.restrictNormalHom_continuous _).isClosedMap.isQuotientMap
      (InfiniteGalois.restrictNormalHom_continuous _) (AlgEquiv.restrictNormalHom_surjective Ω)
  rw [hq.continuous_iff]
  have e : ⇑(gsRes h) ∘ ⇑(AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) (maxUnramifiedOutside K Ω S)) =
      ⇑(AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) (maxUnramifiedOutside K Ω T)) :=
    funext (gsRes_restrictNormalHom h)
  rw [e]
  exact InfiniteGalois.restrictNormalHom_continuous _
def gsResCont (h : T ⊆ S) : galUnramifiedOutside K Ω S →ₜ* galUnramifiedOutside K Ω T :=
  ⟨gsRes h, continuous_gsRes h⟩
section Local
variable {Kv Ωv : Type u} [Field Kv] [Field Ωv] [Algebra K Kv] [Algebra Kv Ωv] [Algebra K Ωv]
  [IsScalarTower K Kv Ωv]
end Local
end
end GroundTheory.ProfCoh


