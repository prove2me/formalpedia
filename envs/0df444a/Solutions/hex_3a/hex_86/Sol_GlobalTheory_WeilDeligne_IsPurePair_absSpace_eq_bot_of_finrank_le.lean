-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.IsPurePair.absSpace_eq_bot_of_finrank_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:23:57.617531+00:00
-- url     : https://prove2.me/submissions/a099362c-695d-4fe8-bef7-722ed61dcc7d

import Mathlib
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_1b.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TemperedFrobeniusEigenvalueSizes
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.WeilDeligne
namespace GlobalTheory.WeilDeligne
namespace IsPurePair
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {q : ℝ} {f N : End ℂ V} (hp : IsPurePair q f N) (hN : IsNilpotent N)
    {i : ℤ} (hi : (finrank ℂ V : ℤ) ≤ |i|) : absSpace f (q ^ ((i : ℝ) / 2)) = ⊥ := by
  have h0 : N ^ finrank ℂ V = 0 := by
    have h1 := LinearMap.aeval_self_charpoly N
    rwa [hN.charpoly_eq_X_pow_finrank, map_pow, aeval_X] at h1
  have hk : ∀ k : ℕ, finrank ℂ V ≤ k → N ^ k = 0 := fun k hk => pow_eq_zero_of_le hk h0
  rw [eq_bot_iff]
  intro v hv
  rcases le_total 0 i with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have hv' : v ∈ absSpace f (q ^ ((k : ℝ) / 2)) := by simpa using hv
    obtain ⟨u, -, hu⟩ := (hp.2 k).2.2 hv'
    rw [hk k (by simpa using hi)] at hu
    simpa using hu.symm
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = -(k : ℤ) := ⟨(-i).toNat, by omega⟩
    have hv' : v ∈ absSpace f (q ^ (-(k : ℝ) / 2)) := by simpa using hv
    have := (hp.2 k).2.1 hv' (zero_mem _) (by simp [hk k (by simpa using hi)])
    simpa using this
end IsPurePair
end GlobalTheory.WeilDeligne
