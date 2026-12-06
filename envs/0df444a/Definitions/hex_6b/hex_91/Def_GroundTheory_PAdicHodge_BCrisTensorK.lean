-- Prove2me | Definitions.hex_6b.hex_91.Def_GroundTheory_PAdicHodge_BCrisTensorK
-- name    : GroundTheory_PAdicHodge_BCrisTensorK
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:42:48.237084+00:00
-- url     : https://prove2.me/theorems/6b91d9ba-01ff-5fc9-a4cd-85b633b03a26
-- title:
--   BCris Tensor K
-- statement:
--   Definitions and structural lemmas for BCris Tensor K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisTensorK.lean

import Mathlib
import Definitions.hex_55.hex_a1.Def_GroundTheory_PAdicHodge_BCrisTensorKAlg
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Theorems.hex_0a.hex_3c.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap
import Theorems.hex_43.hex_16.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_injective
import Theorems.hex_ea.hex_ad.Thm_GroundTheory_PAdicHodge_ACris_mem_fracBCris_of_mem_maxUnramified
import Theorems.hex_ec.hex_72.Thm_GroundTheory_PAdicHodge_ACris_unramifiedClosure_le
import Theorems.hex_68.hex_0f.Thm_GroundTheory_PAdicHodge_gal_mem_unramifiedClosure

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
namespace GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
section MaxUnramified
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
instance algebraMaxUnramified : Algebra (maxUnramified p K) K :=
  (IntermediateField.inclusion (inf_le_left : maxUnramified p K ≤ K)).toRingHom.toAlgebra
instance isScalarTower_maxUnramified_algCl :
    IsScalarTower (maxUnramified p K) K (PadicAlgCl p) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
instance isScalarTower_padic_maxUnramified :
    IsScalarTower ℚ_[p] (maxUnramified p K) K :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
instance finiteDimensional_maxUnramified [FiniteDimensional ℚ_[p] K] :
    FiniteDimensional (maxUnramified p K) K :=
  Module.Finite.of_restrictScalars_finite ℚ_[p] (maxUnramified p K) K
def unramifiedOver : IntermediateField (maxUnramified p K) (PadicAlgCl p) :=
  IntermediateField.extendScalars (inf_le_right : maxUnramified p K ≤ unramifiedClosure p)
instance isAlgClosure_maxUnramified : IsAlgClosure (maxUnramified p K) (PadicAlgCl p) :=
  ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) (maxUnramified p K)⟩
instance normal_unramifiedOver : Normal (maxUnramified p K) (unramifiedOver K) := by
  refine IntermediateField.normal_iff_forall_map_le'.2 fun σ x hx => ?_
  obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map _).1 hx
  exact gal_mem_unramifiedClosure (σ.restrictScalars ℚ_[p]) hy
end MaxUnramified
namespace ACris
open scoped TensorProduct
section Tensor
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
def unramifiedToBCrisPlus : unramifiedClosure p →ₐ[ℚ_[p]] BCrisPlus ℂ_[p] p :=
  ((AlgEquiv.ofInjective (iotaPlusAlg (p := p))
      fun _ _ h => iotaPlus_injective (K := ℂ_[p]) (p := p) h).symm :
      (iotaPlusAlg (p := p)).range →ₐ[ℚ_[p]] BCrisPlus ℂ_[p] p).comp
    (((algClToBdR p).comp (unramifiedClosure p).val).codRestrict _ fun u => unramifiedClosure_le u.2)
theorem iotaPlus_unramifiedToBCrisPlus (u : unramifiedClosure p) :
    iotaPlus ℂ_[p] p (unramifiedToBCrisPlus u) = algClToBdR p u :=
  congrArg Subtype.val ((AlgEquiv.ofInjective (iotaPlusAlg (p := p)) fun _ _ h =>
    iotaPlus_injective (K := ℂ_[p]) (p := p) h).apply_symm_apply
      ⟨algClToBdR p u, unramifiedClosure_le u.2⟩)
instance algebraMaxUnramifiedBCrisPlus : Algebra (maxUnramified p K) (BCrisPlus ℂ_[p] p) :=
  (unramifiedToBCrisPlus.comp (IntermediateField.inclusion
    (inf_le_right : maxUnramified p K ≤ unramifiedClosure p))).toRingHom.toAlgebra
instance moduleMaxUnramifiedBCrisPlus : Module (maxUnramified p K) (BCrisPlus ℂ_[p] p) :=
  Algebra.toModule
theorem iotaPlus_algebraMap_maxUnramified (k : maxUnramified p K) :
    iotaPlus ℂ_[p] p (algebraMap (maxUnramified p K) (BCrisPlus ℂ_[p] p) k) = algClToBdR p k :=
  iotaPlus_unramifiedToBCrisPlus _
instance algebraMaxUnramifiedBdRPlus : Algebra (maxUnramified p K) 𝔹 :=
  ((algClToBdR p).comp (maxUnramified p K).val).toRingHom.toAlgebra
def algToBdRPlus : K →ₐ[maxUnramified p K] 𝔹 :=
  { (algClToBdR p).toRingHom.comp (algebraMap K (PadicAlgCl p)) with commutes' := fun _ => rfl }
def iotaPlusMaxUnramified : BCrisPlus ℂ_[p] p →ₐ[maxUnramified p K] 𝔹 :=
  { iotaPlus ℂ_[p] p with commutes' := iotaPlus_algebraMap_maxUnramified K }
def tensorBCrisPlusToBdRPlus :
    K ⊗[maxUnramified p K] BCrisPlus ℂ_[p] p →ₐ[maxUnramified p K] 𝔹 :=
  Algebra.TensorProduct.lift (algToBdRPlus K) (iotaPlusMaxUnramified K) fun _ _ => Commute.all _ _
def algClToBdRFieldMaxUnramified : PadicAlgCl p →ₐ[maxUnramified p K] 𝔹dR :=
  { algClToBdRField p with commutes' := fun _ => rfl }
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
def iotaBMaxUnramified : BCris hε →ₐ[maxUnramified p K] 𝔹dR :=
  { iotaB hε hζ with
    commutes' := fun k => by
      change iotaB hε hζ (algebraMap (maxUnramified p K) (BCris hε) k) = _
      rw [IsScalarTower.algebraMap_apply (maxUnramified p K) (BCrisPlus ℂ_[p] p) (BCris hε),
        iotaB_algebraMap, iotaPlus_algebraMap_maxUnramified]
      rfl }
def tensorBCrisToBdR : K ⊗[maxUnramified p K] BCris hε →ₐ[maxUnramified p K] 𝔹dR :=
  Algebra.TensorProduct.lift ((algClToBdRFieldMaxUnramified K).comp
    (IsScalarTower.toAlgHom (maxUnramified p K) K (PadicAlgCl p))) (iotaBMaxUnramified K hε hζ)
    fun _ _ => Commute.all _ _
def fracBCrisOver : IntermediateField (maxUnramified p K) 𝔹dR :=
  (fracBCris hε hζ).toIntermediateField fun k => (mem_fracBCris_of_mem_maxUnramified hε hζ k.2).1
def tensorFracBCrisToBdR :
    K ⊗[maxUnramified p K] fracBCrisOver K hε hζ →ₐ[maxUnramified p K] 𝔹dR :=
  Algebra.TensorProduct.lift ((algClToBdRFieldMaxUnramified K).comp
    (IsScalarTower.toAlgHom (maxUnramified p K) K (PadicAlgCl p))) (fracBCrisOver K hε hζ).val
    fun _ _ => Commute.all _ _
variable [FiniteDimensional ℚ_[p] K]
end Tensor
end ACris
end GroundTheory.PAdicHodge


