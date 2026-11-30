-- Prove2me | solution 1 for GlobalTheory.BK.PhiMod.pow_smul_phi_mem_MM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:41:04.393669+00:00
-- url     : https://prove2.me/submissions/64a588a8-f47c-468e-a21b-9bf393389c4b

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_56.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulPhiMemMM
import Theorems.hex_62.hex_87.Thm_GlobalTheory_BK_A_le_S
import Theorems.hex_0b.hex_d7.Thm_GlobalTheory_BK_PhiMod_bas_mem_M
import Theorems.hex_b7.hex_95.Thm_GlobalTheory_BK_PhiMod_phi_mem_L
import Theorems.hex_31.hex_b6.Thm_GlobalTheory_BK_PhiMod_phi_mem_ext
import Theorems.hex_90.hex_e0.Thm_GlobalTheory_BK_PhiMod_phi_smul
import Theorems.hex_14.hex_3c.Thm_GlobalTheory_BK_PhiMod_smul_mem_Mext_of_basis
import Theorems.hex_06.hex_46.Thm_GlobalTheory_BK_Raises_pow_mem
import Theorems.hex_43.hex_75.Thm_GlobalTheory_BK_exists_mul_frob_E
import Theorems.hex_e2.hex_dc.Thm_GlobalTheory_BK_frob_mem_S


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BK PowerSeries
open GlobalTheory GlobalTheory.BK
namespace GlobalTheory.BK
namespace PhiMod
theorem _root_.solution (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K]
    [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime]
    [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] (P : PhiMod O K l e a ι) (η : ℕ)
    (h : ∀ m ∈ P.L, E K l e ^ η • m ∈ P.M) :
    ∀ m ∈ P.MM, (l : K) ^ η • P.phi m ∈ P.MM := by
  intro m hm
  have h1 : E K l e ^ η • m ∈ P.Mext (S O K e) :=
    P.smul_mem_Mext_of_basis (fun i => h _ (P.phi_mem_L (P.bas_mem_M i))) (A_le_S l e) hm
  have h2 := P.phi_mem_ext (fun _ => frob_mem_S l) h1
  obtain ⟨c, hc, hcE⟩ := exists_mul_frob_E (O := O) (K := K) l e
  have h3 := (P.ext (S O K e)).smul_mem (⟨c ^ η, pow_mem hc η⟩ : S O K e) h2
  rw [Subalgebra.smul_def, P.phi_smul, smul_smul, map_pow, ← mul_pow, hcE] at h3
  have h4 : ((l : K⟦X⟧) ^ η) • P.phi m = (l : K) ^ η • P.phi m := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  rwa [h4] at h3
end PhiMod
end GlobalTheory.BK
