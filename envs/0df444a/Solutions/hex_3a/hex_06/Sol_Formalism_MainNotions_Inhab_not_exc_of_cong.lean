-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.not_exc_of_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:01:23.561152+00:00
-- url     : https://prove2.me/submissions/d781680e-1651-405c-a6e7-84789cbbdad8

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField
open scoped Pointwise
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {M l g e c : ℕ} (hl : l.Prime) (hM : l ^ 4 ∣ M) (hM0 : 0 < M)
    (hg : g = 1 + M + M ^ 2 * c) (hbig : M ^ 7 ≤ g) (h1 : 1 ≤ e) (h9 : e ≤ 9) : ¬ Formalism.CyclotomicNorms.Exc g e l := by
  rintro ⟨-, hlt⟩
  have : Fact l.Prime := ⟨hl⟩
  set x : ℕ := M * (1 + M * c) with hx
  have hgx : g = x + 1 := by rw [hg, hx]; ring
  set S : ℕ := ∑ i ∈ Finset.range e, (x + 1) ^ i with hS
  have hgeo : S * x + 1 = g ^ e := by rw [hgx]; exact geom_sum_mul_add x e
  have hSe : S ≡ e [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    rw [hS, hx]
    push_cast
    simp
  have h16 : 16 ≤ l ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ l ^ 4 := Nat.pow_le_pow_left hl.two_le 4
  have hnd : ¬ l ^ 4 ∣ S := by
    intro hd
    have := Nat.le_of_dvd (by omega) ((hSe.dvd_iff hM).1 hd)
    omega
  have hS0 : S ≠ 0 := by rintro h; exact hnd (h ▸ dvd_zero _)
  have hvS : padicValNat l S ≤ 3 := by
    by_contra hc
    exact hnd ((pow_dvd_pow l (by omega)).trans pow_padicValNat_dvd)
  have hlM : l ∣ M := (dvd_pow_self l (by norm_num)).trans hM
  have hv1 : padicValNat l (1 + M * c) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    exact hl.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_left (hlM.mul_right c)).1 hd))
  have hval : padicValNat l (g ^ e - 1) = padicValNat l S + padicValNat l M := by
    rw [← hgeo, Nat.add_sub_cancel, hx, padicValNat.mul hS0 (by positivity),
      padicValNat.mul hM0.ne' (by positivity), hv1, add_zero]
  have hle : l ^ (4 * padicValNat l (g ^ e - 1)) ≤ M ^ 7 := by
    have a1 : l ^ padicValNat l M ≤ M := Nat.le_of_dvd hM0 pow_padicValNat_dvd
    have a2 : l ^ 4 ≤ M := Nat.le_of_dvd hM0 hM
    calc l ^ (4 * padicValNat l (g ^ e - 1)) ≤ l ^ (4 * 3 + 4 * padicValNat l M) :=
          Nat.pow_le_pow_right hl.pos (by rw [hval]; omega)
      _ = (l ^ 4) ^ 3 * (l ^ padicValNat l M) ^ 4 := by rw [pow_add, ← pow_mul, ← pow_mul, mul_comm 4 (padicValNat l M)]
      _ ≤ M ^ 3 * M ^ 4 := Nat.mul_le_mul (Nat.pow_le_pow_left a2 3) (Nat.pow_le_pow_left a1 4)
      _ = M ^ 7 := by ring
  have hge : g ≤ g ^ e := Nat.le_self_pow (by omega) g
  omega
end Formalism.MainNotions.Inhab
