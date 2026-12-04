-- Prove2me | Definitions.hex_fc.hex_94.Def_GroundTheory_PAdicHodge_FundamentalSeq
-- name    : GroundTheory_PAdicHodge_FundamentalSeq
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T15:15:32.462567+00:00
-- url     : https://prove2.me/theorems/fc94005a-e30e-55dd-b155-b34ff122f308
-- title:
--   Fundamental Seq
-- statement:
--   Definitions and structural lemmas for Fundamental Seq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeq.lean

import Mathlib
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
namespace ACris
section Packaging
variable (k : Type*) {B : Type*} (D E : Type*) [Field k] [CommRing B] [Algebra k B] [CommRing D]
  [CommRing E] [Algebra k D] [Algebra D E] [Algebra k E] [IsScalarTower k D E]
variable {k} in

def fixedSubspace (φ : B →+* B) (hφ : ∀ q : k, φ (algebraMap k B q) = algebraMap k B q) :
    Submodule k B where
  carrier := {x | φ x = x}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [map_add, hx, hy]
  zero_mem' := map_zero φ
  smul_mem' q x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [Algebra.smul_def, map_mul, hφ, hx]
def imageSubspace : Submodule k E :=
  LinearMap.range (IsScalarTower.toAlgHom k D E).toLinearMap
variable {k D E}
def fixedIncl (φ : B →+* B) (hφ : ∀ q : k, φ (algebraMap k B q) = algebraMap k B q) :
    k →ₗ[k] fixedSubspace φ hφ :=
  LinearMap.codRestrict (fixedSubspace φ hφ) (Algebra.linearMap k B) hφ
def linearOfRingHom (ι : B →+* E) (hι : ∀ q : k, ι (algebraMap k B q) = algebraMap k E q) :
    B →ₗ[k] E where
  toFun := ι
  map_add' := map_add ι
  map_smul' q x := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hι, RingHom.id_apply]
variable (D) in

def fixedToQuot (φ : B →+* B) (hφ : ∀ q : k, φ (algebraMap k B q) = algebraMap k B q)
    (ι : B →+* E) (hι : ∀ q : k, ι (algebraMap k B q) = algebraMap k E q) :
    fixedSubspace φ hφ →ₗ[k] E ⧸ imageSubspace k D E :=
  (imageSubspace k D E).mkQ ∘ₗ linearOfRingHom ι hι ∘ₗ (fixedSubspace φ hφ).subtype
end Packaging
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
end ACris
end GroundTheory.PAdicHodge


