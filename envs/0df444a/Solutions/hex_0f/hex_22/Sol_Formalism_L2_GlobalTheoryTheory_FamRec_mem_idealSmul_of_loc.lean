-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.mem_idealSmul_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:45:45.913697+00:00
-- url     : https://prove2.me/submissions/42a0b90a-19d3-4a7f-b0c5-7dc61b92c451

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_0e.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_mem_of_loc
import Theorems.hex_21.hex_8f.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_int_smul__d0ec9294b898
import Theorems.hex_b5.hex_57.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_wUnit_erase
import Theorems.hex_b2.hex_c2.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_idealPow_split
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_d5.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_idealPow_ne_zero
import Theorems.hex_43.hex_6e.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_idealSmul_coeIdeal
import Theorems.hex_c8.hex_c5.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_smul_mem_idealSmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K)) K
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (τ : slopeLatticeData.FinPl K →₀ ℤ) (hτ : ∀ w, 0 ≤ τ w) (M : Submodule (𝓞 K) V) (x : V)
    (h : ∀ w : slopeLatticeData.FinPl K, ∃ s : 𝓞 K, s ∉ w.1 ∧ s • x ∈ (w.1 ^ (τ w).toNat) • M) :
    x ∈ HermitianLatticesTheory.idealSmul ((slopeLatticeData.idealPow τ : FI) : Submodule (𝓞 K) K) M := by
  refine mem_of_loc _ x (fun w => ?_)
  have := w.2.isPrime
  obtain ⟨s, hs, hsx⟩ := h w
  obtain ⟨-, -, t, ht, htJ⟩ := wUnit_erase w τ
  have hJ0 : slopeLatticeData.idealPow (τ.erase w) ≠ 0 := slopeLatticeData.idealPow_ne_zero _

  have htmem : algebraMap (𝓞 K) K t ∈ slopeLatticeData.idealPow (τ.erase w) := by
    have : algebraMap (𝓞 K) K t ∈ (slopeLatticeData.idealPow (τ.erase w))⁻¹⁻¹ := by
      rw [FractionalIdeal.mem_inv_iff (inv_ne_zero hJ0)]
      intro y hy
      obtain ⟨z, hz⟩ := htJ y hy
      rw [← hz]
      exact (FractionalIdeal.mem_one_iff _).2 ⟨z, rfl⟩
    rwa [inv_inv] at this
  refine ⟨t * s, fun hts => (w.2.isPrime.mem_or_mem hts).elim ht hs, ?_⟩
  rw [mul_smul, int_smul' t]
  have hsx' : s • x ∈ HermitianLatticesTheory.idealSmul (((w.1 ^ (τ w).toNat : Ideal (𝓞 K)) : FI) : Submodule (𝓞 K) K) M := by
    rw [slopeLatticeData.idealSmul_coeIdeal]; exact hsx
  refine slopeLatticeData.smul_mem_idealSmul _ (fun c hc => ?_) hsx'
  rw [idealPow_split w τ]
  have hc' : c ∈ ((w.1 : FI) ^ (τ w)) := by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hτ w)
    rw [hn, zpow_natCast, ← FractionalIdeal.coeIdeal_pow]
    rw [hn, Int.toNat_natCast] at hc
    exact hc
  rw [mul_comm (algebraMap (𝓞 K) K t) c]
  exact FractionalIdeal.mul_mem_mul hc' htmem
end Formalism.L2.GlobalTheoryTheory.FamRec
