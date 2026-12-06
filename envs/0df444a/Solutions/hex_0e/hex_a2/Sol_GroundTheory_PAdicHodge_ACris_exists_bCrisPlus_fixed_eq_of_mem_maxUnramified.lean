-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_bCrisPlus_fixed_eq_of_mem_maxUnramified
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:53:12.82357+00:00
-- url     : https://prove2.me/submissions/52ee7678-72d4-4662-9159-ae6106c97755

import Mathlib
import Definitions.hex_84.hex_8d.Def_GroundTheory_PAdicHodge_FontaineLemma
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Theorems.hex_0a.hex_3c.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap
import Theorems.hex_7b.hex_52.Thm_GroundTheory_PAdicHodge_ACris_iotaB_injective
import Theorems.hex_df.hex_63.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_gal_smul
import Theorems.hex_43.hex_16.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_injective
import Theorems.hex_fe.hex_ea.Thm_GroundTheory_PAdicHodge_ACris_mem_algClInBCrisPlus
import Theorems.hex_ec.hex_72.Thm_GroundTheory_PAdicHodge_ACris_unramifiedClosure_le
import Theorems.hex_73.hex_55.Thm_GroundTheory_PAdicHodge_gal_smul_algClToBdR
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1600000

section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
namespace ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "φW" => WittVector.frobeniusEquiv p (PreTilt (normInteger ℂ_[p]) p)
section Invariants
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable [FiniteDimensional ℚ_[p] K]
omit [FiniteDimensional ℚ_[p] K]
theorem exists_bCrisPlus_fixed {k : PadicAlgCl p} (hk : k ∈ maxUnramified p K) :
    ∃ x : BCrisPlus ℂ_[p] p, (∀ σ : Gal(PadicAlgCl p/K), σ • x = x) ∧
      iotaPlus ℂ_[p] p x = algClToBdR p k := by
  obtain ⟨x, hx⟩ := (mem_algClInBCrisPlus (p := p)).1 (unramifiedClosure_le hk.2)
  refine ⟨x, fun σ => iotaPlus_injective (K := ℂ_[p]) (p := p) ?_, hx⟩
  rw [iotaPlus_gal_smul, hx, gal_smul_algClToBdR]
  congr 1
  exact σ.commutes ⟨k, hk.1⟩
end Invariants
end ACris
end GroundTheory.PAdicHodge
end
end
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
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
include hζ
set_option maxHeartbeats 1600000
theorem solution {x : BCris hε} {k : PadicAlgCl p}
    (hk : k ∈ maxUnramified p K) (hx : iotaB hε hζ x = algebraMap 𝔹 𝔹dR (algClToBdR p k)) :
    ∃ y' : BCrisPlus ℂ_[p] p, (∀ σ : Gal(PadicAlgCl p/K), σ • y' = y') ∧
      algebraMap (BCrisPlus ℂ_[p] p) (BCris hε) y' = x := by
  obtain ⟨y', hyfix, hy'⟩ := exists_bCrisPlus_fixed hk
  exact ⟨y', hyfix, iotaB_injective hε hζ
    ((iotaB_algebraMap hε hζ y').trans ((congrArg _ hy').trans hx.symm))⟩
