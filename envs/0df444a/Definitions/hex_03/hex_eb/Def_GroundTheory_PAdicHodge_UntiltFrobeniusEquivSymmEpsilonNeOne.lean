-- Prove2me | Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
-- name    : GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T04:42:35.466636+00:00
-- url     : https://prove2.me/theorems/03eb193d-8511-5d40-b68d-9be4399ff622
-- title:
--   Untilt Frobenius Equiv Symm Epsilon Ne One
-- statement:
--   Definitions and structural lemmas for Untilt Frobenius Equiv Symm Epsilon Ne One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/UntiltFrobeniusEquivSymmEpsilonNeOne.lean

import Mathlib
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_ae.hex_20.Def_GroundTheory_PAdicHodge_BdRSeries
import Definitions.hex_67.hex_80.Def_GroundTheory_PAdicHodge_BdRLattice
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_63.hex_d7.Def_GroundTheory_PAdicHodge_AInfXi
import Definitions.hex_fd.hex_39.Def_GroundTheory_PAdicHodge_TateCpTwist
import Theorems.hex_fc.hex_b3.Thm_GroundTheory_PAdicHodge_AInf_fontaineTheta_mu
import Theorems.hex_28.hex_85.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_isAdicComplete_maximalIdeal_bDeRhamPlus
import Theorems.hex_28.hex_1b.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_thetaBDeRhamPlusField_wittToBDeRhamPlus
import Theorems.hex_89.hex_cb.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_untilt_ofCompatible
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open Ideal WittVector IsLocalRing
namespace GroundTheory.PAdicHodge
namespace IsPerfectoidField
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
instance instIsAdicCompleteMaximalIdealBdR :
    IsAdicComplete (maximalIdeal (BDeRhamPlus (normInteger K) p)) (BDeRhamPlus (normInteger K) p) :=
  isAdicComplete_maximalIdeal_bDeRhamPlus
end IsPerfectoidField
section Cp
variable {p : ℕ} [Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger ℂ_[p]) p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)
variable (p) in

def muBdR (ε : PreTilt (normInteger ℂ_[p]) p) : BDeRhamPlus (normInteger ℂ_[p]) p :=
  wittToBDeRhamPlus 𝒪 p (AInf.mu ε)
theorem muBdR_mem {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1) : muBdR p ε ∈ 𝔪 := by
  rw [IsPerfectoidField.maximalIdeal_bDeRhamPlus, RingHom.mem_ker, muBdR,
    IsPerfectoidField.thetaBDeRhamPlusField_wittToBDeRhamPlus, AInf.fontaineTheta_mu hε]
  rfl
def fontaineT (ε : PreTilt (normInteger ℂ_[p]) p) (hε : PreTilt.untilt ε = 1) :
    BDeRhamPlus (normInteger ℂ_[p]) p :=
  logOnePlus 𝔪 (muBdR p ε) (muBdR_mem hε)
theorem exists_isPrimitiveRoot_p : ∃ ζ : ℂ_[p], IsPrimitiveRoot ζ p := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] p
variable (p) in

def rootSeq : ℕ → ℂ_[p]
  | 0 => 1
  | 1 => (exists_isPrimitiveRoot_p (p := p)).choose
  | (n + 2) => (IsAlgClosed.exists_pow_nat_eq (rootSeq (n + 1)) (Fact.out : p.Prime).pos).choose
theorem rootSeq_succ_pow (n : ℕ) : rootSeq p (n + 1) ^ p = rootSeq p n := by
  rcases n with _ | n
  · exact (exists_isPrimitiveRoot_p (p := p)).choose_spec.pow_eq_one
  · exact (IsAlgClosed.exists_pow_nat_eq (rootSeq p (n + 1)) (Fact.out : p.Prime).pos).choose_spec
theorem rootSeq_pow (n : ℕ) : rootSeq p n ^ p ^ n = 1 := by
  induction n with
  | zero => simp [rootSeq]
  | succ n ih => rw [pow_succ, pow_mul', rootSeq_succ_pow, ih]
theorem norm_rootSeq (n : ℕ) : ‖rootSeq p n‖ = 1 := by
  have h := congrArg norm (rootSeq_pow (p := p) n)
  rw [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).1 h
variable (p) in

def rootSeqInt (n : ℕ) : normInteger ℂ_[p] :=
  ⟨rootSeq p n, mem_normInteger.2 (norm_rootSeq n).le⟩
theorem rootSeqInt_succ_pow (n : ℕ) : rootSeqInt p (n + 1) ^ p = rootSeqInt p n :=
  Subtype.ext (by simp [rootSeqInt, rootSeq_succ_pow])
variable (p) in

def epsilon : PreTilt (normInteger ℂ_[p]) p :=
  IsPerfectoidField.ofCompatible p (rootSeqInt p) rootSeqInt_succ_pow
theorem untilt_epsilon : PreTilt.untilt (epsilon p) = 1 := by
  rw [epsilon, IsPerfectoidField.untilt_ofCompatible]
  exact Subtype.ext (by simp [rootSeqInt, rootSeq])
variable (p) in

def tBdR : BDeRhamPlus (normInteger ℂ_[p]) p := fontaineT (epsilon p) untilt_epsilon
end Cp
end GroundTheory.PAdicHodge


