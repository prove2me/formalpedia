-- Prove2me | solution 1 for UpperTheory.V.HV.vsOrd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:59:42.432121+00:00
-- url     : https://prove2.me/submissions/7b1193db-3831-4394-bb8c-c09f525b6b62

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_02.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostComp
import Definitions.hex_29.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CmDatumCharTwoAdicOrderBounds
import Definitions.hex_2b.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompCond
import Definitions.hex_51.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompAlg
import Definitions.hex_2a.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PowTotientConductor
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_2b.hex_bd.Thm_UpperTheory_V_HV_cmDatum_char_two_adic_order_bounds
import Theorems.hex_25.hex_eb.Thm_UpperTheory_V_HV_compAlg
import Theorems.hex_1d.hex_1f.Thm_UpperTheory_V_HV_compCond
import Theorems.hex_48.hex_2d.Thm_UpperTheory_V_HV_hostComp
import Theorems.hex_18.hex_3e.Thm_UpperTheory_V_HV_hostIndex
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV
private theorem pow_totient_conductor {O : Type} [CommRing O] {N : ℕ} [NeZero N] (χ : DirichletCharacter O N) :
    χ ^ Nat.totient χ.conductor = 1 := by
  obtain ⟨hd, χ₀, e⟩ := χ.factorsThrough_conductor
  have h0 : χ₀ ^ Nat.totient χ.conductor = 1 := by
    refine MulChar.ext (fun a => ?_)
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, ← map_pow, ← Units.val_pow_eq_pow_val,
      ZMod.pow_totient, Units.val_one, map_one]
  have h1 : DirichletCharacter.changeLevel hd χ₀ ^ Nat.totient χ.conductor = 1 := by
    rw [← map_pow, h0, map_one]
  rwa [← e] at h1
private theorem totient_two_pow_dvd (c : ℕ) : Nat.totient (2 ^ c) ∣ 2 ^ c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · rw [Nat.totient_prime_pow Nat.prime_two hc]
    simpa using Nat.pow_dvd_pow 2 (Nat.sub_le c 1)
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV
namespace UpperTheory.V.HV
theorem _root_.solution :
    ∀ (h : Host) (O : Type) [CommRing O] [IsDomain O] (ψ : DirichletCharacter O h.N), h.IsChar ψ → ∀ l, l.Prime → l ≠ 2 → 2 ^ c2 ψ < h.R1 l ψ →
      orderOf ψ ≤ 2 * h.o * (16 * h.o * (l * h.q) ^ 2 * l ^ (2 * Nat.totient (4 * h.o))) := by
  intro h O _ _ ψ hψ l hl hl2 hlt
  obtain ⟨-, -, -, hR1, -⟩ := cmDatum_char_two_adic_order_bounds h O ψ hψ l hl hl2
  obtain ⟨-, -, -, hopos, -⟩ := hostIndex h
  have hc2 : comp 2 ψ ^ (2 ^ c2 ψ) = 1 := by
    obtain ⟨-, -, -, hpow2, -⟩ := compCond O h.N ψ 2 Nat.prime_two
    have ht := pow_totient_conductor (comp 2 ψ)
    rw [show (comp 2 ψ).conductor = 2 ^ c2 ψ from hpow2.symm] at ht
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one ht).trans (totient_two_pow_dvd _))
  have hall : ψ ^ (2 * h.o * 2 ^ c2 ψ) = 1 := by
    apply (compAlg O h.N 2 Nat.prime_two).2.2.2.2.2.2.2 ψ
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h2p : p = 2
    · subst h2p
      rw [mul_comm, pow_mul, hc2, one_pow]
    · have hd := ((hostComp h O ψ hψ).2.2 p hpp h2p).1
      rw [pow_mul, orderOf_dvd_iff_pow_eq_one.mp hd, one_pow]
  have hmpos : 0 < 2 * h.o * 2 ^ c2 ψ := by positivity
  calc orderOf ψ ≤ 2 * h.o * 2 ^ c2 ψ := Nat.le_of_dvd hmpos (orderOf_dvd_of_pow_eq_one hall)
    _ ≤ _ := Nat.mul_le_mul_left _ (hlt.le.trans hR1)
end UpperTheory.V.HV
