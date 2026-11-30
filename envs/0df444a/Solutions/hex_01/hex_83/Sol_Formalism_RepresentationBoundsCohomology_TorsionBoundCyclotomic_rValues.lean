-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.rValues
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:39:10.9178+00:00
-- url     : https://prove2.me/submissions/8373e4f2-6acf-4dfd-b63f-b5bc6e104bba

import Definitions.hex_94.hex_82.Def_Formalism_WachLatticeTwists_HodgeTateChains_StatCharSum
import Definitions.hex_25.hex_d6.Def_Formalism_WindowSums_AnnihilatorPolynomials_ZpowVal
import Definitions.hex_12.hex_77.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_GeomFact
import Theorems.hex_11.hex_dd.Thm_Formalism_WindowSums_valuation_zpow_sub_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatRValues := by
  intro ℓ _ u s hs h2 hu e he abelian₂ _ _ L _ _ V β hV ω
  obtain ⟨hne, hval⟩ := Formalism.WindowSums.valuation_zpow_sub_one ℓ u s hs h2 hu (e : ℤ) (by omega)
  rw [zpow_natCast, padicValInt.of_nat] at hval
  rw [zpow_natCast] at hne
  obtain ⟨c, hc⟩ : ∃ c : ℤ_[ℓ]ˣ, (((u ^ e : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1)
      = (c : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ (s + padicValNat ℓ e) := by
    have h := PadicInt.unitCoeff_spec hne
    rw [hval] at h
    exact ⟨_, h⟩
  obtain ⟨la, hla1, hla⟩ := hV (fun j =>
    ((ℓ : ℤ_[ℓ]) ^ ((e + 1) * (s - 1) - e * (s - j) - (if j = 1 then s - 1 else s - j + 1))) •
      (β j).symm (((c⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • ω j))
  refine ⟨la, fun j hj1 hjs => ?_⟩
  have hVj : V j la = ((ℓ : ℤ_[ℓ]) ^ ((e + 1) * (s - 1) - e * (s - j))) •
      (β j).symm (((c⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • ω j) := by
    by_cases h1 : j = 1
    · subst h1
      rw [hla1, if_pos rfl, smul_smul, ← pow_add]
      congr 2
      have : (e + 1) * (s - 1) = e * (s - 1) + (s - 1) := by ring
      omega
    · rw [hla j (by omega) hjs, if_neg h1, smul_smul, ← pow_add]
      congr 2
      obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hjs
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
      have e1 : j' + 2 + p - (j' + 2) = p := by omega
      have e2 : j' + 2 + p - 1 = j' + p + 1 := by omega
      rw [e1, e2]
      have e3 : (e + 1) * (j' + p + 1) = e * p + (p + 1) + (e * j' + e + j') := by ring
      omega
  have hle : e * (s - j) ≤ (e + 1) * (s - 1) := by
    calc e * (s - j) ≤ e * (s - 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ (e + 1) * (s - 1) := Nat.mul_le_mul_right _ (by omega)
  rw [hVj, map_smul, LinearEquiv.apply_symm_apply, hc, smul_smul, smul_smul, smul_smul]
  congr 1
  have hexp : (e + 1) * (s - 1) + s + padicValNat ℓ e
      = (s + padicValNat ℓ e) + (e * (s - j) + ((e + 1) * (s - 1) - e * (s - j))) := by omega
  rw [hexp, pow_add, pow_add]
  have hcc : (c : ℤ_[ℓ]) * ((c⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1 := Units.mul_inv c
  linear_combination ((ℓ : ℤ_[ℓ]) ^ (s + padicValNat ℓ e) * ((ℓ : ℤ_[ℓ]) ^ (e * (s - j)) *
    (ℓ : ℤ_[ℓ]) ^ ((e + 1) * (s - 1) - e * (s - j)))) * hcc
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
