-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.value_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T11:52:07.659633+00:00
-- url     : https://prove2.me/submissions/dd721498-4100-4fb5-a3c7-9d39a3bd01e2

import Definitions.hex_bc.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DecompositionOfThreeParts
import Definitions.hex_ae.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_Proposition5OfThreeParts
import Theorems.hex_77.hex_6c.Thm_Formalism_MainNotions_Proposition5Numerics_asm_add
import Theorems.hex_c0.hex_7f.Thm_Formalism_MainNotions_Proposition5Numerics_asm_coefGe
import Theorems.hex_4a.hex_f8.Thm_Formalism_MainNotions_Proposition5Numerics_ph_coefGe
import Theorems.hex_44.hex_30.Thm_Formalism_MainNotions_Proposition5Numerics_ph_mem_pol
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_e5.hex_e5.Thm_Formalism_MainNotions_G_Joints_fock_add_right
import Theorems.hex_2e.hex_7d.Thm_Formalism_MainNotions_Pf14_ValLe_mono
import Theorems.hex_76.hex_3a.Thm_Formalism_MainNotions_Pf14_asm
import Theorems.hex_12.hex_49.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_add
import Theorems.hex_86.hex_a3.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_mono
import Theorems.hex_ba.hex_47.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_monomial
import Theorems.hex_0b.hex_c5.Thm_Formalism_MainNotions_Proposition5Numerics_exists_alg_of_geQ
import Theorems.hex_8f.hex_d8.Thm_Formalism_MainNotions_Proposition5Numerics_fock_add_right
import Theorems.hex_da.hex_0f.Thm_Formalism_MainNotions_Proposition5Numerics_geQ_fock
import Theorems.hex_71.hex_61.Thm_Formalism_MainNotions_Proposition5Numerics_geQ_mono
import Theorems.hex_38.hex_97.Thm_Formalism_MainNotions_Proposition5Numerics_geQ_scale
import Theorems.hex_79.hex_39.Thm_Formalism_MainNotions_Proposition5Numerics_geQ_sub
import Theorems.hex_be.hex_5b.Thm_Formalism_MainNotions_Proposition5Numerics_leQ_add_of_lt
import Theorems.hex_e1.hex_f6.Thm_Formalism_MainNotions_Proposition5Numerics_leQ_mono
import Theorems.hex_b4.hex_9e.Thm_Formalism_MainNotions_Proposition5Numerics_leQ_mul
import Theorems.hex_4c.hex_9a.Thm_Formalism_MainNotions_Proposition5Numerics_leQ_scale
import Theorems.hex_65.hex_fe.Thm_Formalism_MainNotions_TestSideCounting_valLe_of_vK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution {p : ℕ} [hpF : Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (S : UniformizedDVR p O) {n' r K m : ℕ} [NeZero n'] [NeZero r] (hk : m + 1 = r + K) (F : Frames n' r) {J : ℕ} [NeZero J]
    (Dt : SignedChainData p O r J) (dPl : TL J Dt.nL r → ℕ) (rho : TL J Dt.nL r × Fin (r + K) → ℕ)
    (F2 : MvPolynomial (TL J Dt.nL r × Fin r) (KK O)) (N0 : MvPolynomial (TL J Dt.nL r × Fin K) (KK O)) (k0 : KK O)
    (d : Fin n' → ℕ) (cP : ℕ) (CDn CDm large₂ : ℝ) (G : MvPolynomial (TV n' (m + 1)) (KK O))
    (hdeg : HasMultideg G d) (hGint : CoefGe p G 0) (hdd : Dt.d = dPl) (hc : Dt.c = (cP : ℝ))
    (n2 : 4 * (Dt.Dm + Dt.Dl + 3 * Dt.kp) < Dt.c) (n3 : 0 ≤ Dt.kp) (n4 : Dt.Dm + Dt.Dl + 3 * Dt.kp ≤ CDm * large₂)
    (hκ : (kapFl p (m + 1) d : ℝ) ≤ CDm * large₂) (hbig : (CDn + 3 * CDm) * large₂ < (cP : ℝ)) (hN0 : CoefGe p N0 0)
    (hk0 : leQ (vK p k0) (twiceValuationFactorialProduct p d - Dt.n0 + CDn * large₂))
    (hval : ∀ A ∈ Pol (KK O) r dPl, CoefGe p A 0 →
      geQ (vK p (fock G (asm F p O hk Dt.nL rho A N0) - k0 * Dt.Bform F2 A))
        ((cP : ℝ) + twiceValuationFactorialProduct p d - (kapFl p (m + 1) d : ℕ)))
    (Gp R : MvPolynomial (ML J Dt.nL r × Fin r) (KK O)) (g1 : CoefGe p Gp 0) (g3 : CoefGe p R (Dt.c - Dt.EE 2))
    (g4 : ∀ mo ∈ Gp.support ∪ R.support, Dt.ph (monomial mo 1) ∈ Pol (KK O) r Dt.d)
    (g6 : leQ (vK p (Dt.Bform F2 (Dt.ph (Gp + R)))) (Dt.EE 2 + 2 * Dt.kp + Dt.n0 - Dt.kp)) :
    ValLe (Kf := KK O) (p : O) ⌈(CDn + 2 * CDm) * large₂⌉₊
      ((p : KK O) ^ (kapFl p (m + 1) d) * fock G (asm F p O hk Dt.nL rho (Dt.ph Gp) N0) /
        (((∏ s, (d s).factorial : ℕ) : ℕ) : KK O)) := by
  have hEE : Dt.EE 2 ≤ Dt.Dm + Dt.Dl + 3 * Dt.kp := by unfold SignedChainData.EE; linarith
  have hEE' : Dt.EE 2 = Dt.Dm + Dt.Dl + 2 * Dt.kp := rfl
  have hRpos : 0 ≤ Dt.c - Dt.EE 2 := by
    have := Dt.one_le_c
    linarith
  have hApol : Dt.ph (Gp + R) ∈ Pol (KK O) r dPl := by
    rw [← hdd]
    exact ph_mem_pol Dt _ fun mo hmo => g4 mo (MvPolynomial.support_add hmo)
  have hAint : CoefGe p (Dt.ph (Gp + R)) 0 := ph_coefGe Dt (CoefGe.add g1 (CoefGe.mono hRpos g3))
  have e1 := hval _ hApol hAint
  have e2 : geQ (vK p (fock G (asm F p O hk Dt.nL rho (Dt.ph R) N0)))
      (Dt.c - Dt.EE 2 + twiceValuationFactorialProduct p d - (kapFl p (m + 1) d : ℝ)) :=
    geQ_fock S d G _ hdeg hGint (asm_coefGe F p O hk Dt.nL rho (ph_coefGe Dt g3) hN0)
  have hmain : leQ (vK p (k0 * Dt.Bform F2 (Dt.ph (Gp + R)))) (twiceValuationFactorialProduct p d + (CDn + CDm) * large₂) := by
    refine leQ_mono ?_ (leQ_mul _ _ hk0 g6)
    rw [hEE']
    linarith
  have hsplit : fock G (asm F p O hk Dt.nL rho (Dt.ph Gp) N0) =
      k0 * Dt.Bform F2 (Dt.ph (Gp + R)) +
        ((fock G (asm F p O hk Dt.nL rho (Dt.ph (Gp + R)) N0) - k0 * Dt.Bform F2 (Dt.ph (Gp + R))) -
          fock G (asm F p O hk Dt.nL rho (Dt.ph R) N0)) := by
    rw [map_add, asm_add, fock_add_right]; ring
  have hκ0 : (0 : ℝ) ≤ (kapFl p (m + 1) d : ℝ) := Nat.cast_nonneg _
  have herr : geQ (vK p ((fock G (asm F p O hk Dt.nL rho (Dt.ph (Gp + R)) N0) - k0 * Dt.Bform F2 (Dt.ph (Gp + R))) -
          fock G (asm F p O hk Dt.nL rho (Dt.ph R) N0)))
          ((cP : ℝ) - CDm * large₂ + twiceValuationFactorialProduct p d - (kapFl p (m + 1) d : ℝ)) := by
    refine geQ_sub _ _ (geQ_mono ?_ e1) (geQ_mono ?_ e2)
    · linarith
    · rw [hc]; linarith
  have hx : leQ (vK p (fock G (asm F p O hk Dt.nL rho (Dt.ph Gp) N0))) (twiceValuationFactorialProduct p d + (CDn + CDm) * large₂) := by
    rw [hsplit]
    refine leQ_add_of_lt _ _ hmain herr ?_
    linarith
  have hD0 : (∏ s, (d s).factorial) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => Nat.factorial_ne_zero _
  have hx1 := leQ_scale hpF.out S _ (kapFl p (m + 1) d) _ hD0 hx
  have hx2 := geQ_scale hpF.out S _ (kapFl p (m + 1) d) _ hD0
    (geQ_fock S d G _ hdeg hGint (asm_coefGe F p O hk Dt.nL rho (ph_coefGe Dt g1) hN0))
  obtain ⟨o', ho'⟩ := exists_alg_of_geQ S _ (geQ_mono (by unfold twiceValuationFactorialProduct; linarith) hx2)
  rw [ho']
  apply valLe_of_vK S
  rw [← ho']
  refine leQ_mono ?_ hx1
  have h5 := Nat.le_ceil ((CDn + 2 * CDm) * large₂)
  unfold twiceValuationFactorialProduct
  linarith
end Formalism.MainNotions.Proposition5Numerics
