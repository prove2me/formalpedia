-- Prove2me | Definitions.hex_23.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_SplitZeroGBd
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_SplitZeroGBd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T19:14:31.400772+00:00
-- url     : https://prove2.me/theorems/23fadc2d-7809-5eac-9c8a-eae8e85f416d
-- title:
--   Split Zero GBd
-- statement:
--   Definitions and structural lemmas for Split Zero GBd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SplitZeroClosedness/SplitZeroGBd.lean

import Definitions.hex_4b.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_ZcFacts
import Theorems.hex_d7.hex_35.Thm_PI_BeDiagZp_Asm_ccX
import Theorems.hex_86.hex_0e.Thm_PI_BeDiagZp_Asm_int0
import Theorems.hex_1c.hex_e6.Thm_PI_BeDiagZp_Asm_intX
import Theorems.hex_db.hex_cb.Thm_PI_BeDiagZp_Asm_simeq_congr
import Theorems.hex_48.hex_f3.Thm_PI_BeDiagZp_ContPf_cc_C
import Theorems.hex_4f.hex_07.Thm_PI_BeDiagZp_ContPf_cc_add
import Theorems.hex_b4.hex_cc.Thm_PI_BeDiagZp_ContPf_cc_const
import Theorems.hex_68.hex_a2.Thm_PI_BeDiagZp_ContPf_cc_mul
import Theorems.hex_b3.hex_39.Thm_PI_BeDiagZp_ContPf_cc_sub
import Theorems.hex_35.hex_27.Thm_PI_BeDiagZp_ContPf_cc_subst
import Theorems.hex_45.hex_66.Thm_PI_BeDiagZp_ContPf_constantCoeff_powerSeries_subst_eq_zero_diagonal_padic_substitution
import Theorems.hex_ae.hex_98.Thm_PI_BeDiagZp_IdentW_ident_holds
import Theorems.hex_33.hex_33.Thm_PI_BeDiagZp_OpsW_substOps_holds
import Theorems.hex_3f.hex_41.Thm_PI_BeDiagZp_intSubst_holds
import Theorems.hex_f9.hex_4d.Thm_PI_BeDiagZp_power_series_diagonal_linear
import Theorems.hex_b8.hex_5e.Thm_PI_BeDiagZp_simeq_add
import Theorems.hex_10.hex_b1.Thm_PI_BeDiagZp_simeq_refl
import Theorems.hex_5e.hex_50.Thm_PI_BeDiagZp_simeq_symm
import Theorems.hex_37.hex_40.Thm_PI_BeDiagZp_simeq_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
namespace PI.SZGW
open PI.BeDiagZp PI.BeDiagZp.Asm PI.BeDiagZp.ContPf
theorem Scale {p : ℕ} [Fact p.Prime] (hZS : ZpSimeq)
    (zMul : ∀ a b : ℤ_[p], zc (a * b) = zc a * zc b) (zOne : zc (1 : ℤ_[p]) = 1)
    {τ : Type} (F : MvPowerSeries τ ℂ_[p]) (u : ℤ_[p]) (hu : IsUnit u)
    (H : Simeq (MvPowerSeries.C (zc u) * F) 0) : Simeq F 0 := by
  have hN : ∀ n : ℕ, Simeq ((fun c : ℂ_[p] => MvPowerSeries.C c * (MvPowerSeries.C (zc u) * F)) (n : ℂ_[p])) 0 := by
    intro n
    induction n with
    | zero => simp only [Nat.cast_zero, map_zero, zero_mul]; exact simeq_refl 0
    | succ n ih =>
      have H2 := simeq_add ih H
      refine simeq_congr ?_ H2
      simp only [Nat.cast_succ, map_add, map_one, add_mul, one_mul, add_zero, sub_zero]
  have hGs : CC fun c : ℂ_[p] => MvPowerSeries.C c * (MvPowerSeries.C (zc u) * F) := cc_mul cc_C (cc_const _)
  obtain ⟨w, hw⟩ := hu.exists_left_inv
  have H3 := hZS p τ _ hGs hN w
  have e : zc w * zc u = 1 := by rw [← zMul, hw, zOne]
  refine simeq_congr ?_ H3
  show MvPowerSeries.C (zc w) * (MvPowerSeries.C (zc u) * F) - 0 = F - 0
  rw [← mul_assoc, ← map_mul, e, map_one, one_mul]
section Steps
variable {p : ℕ} [Fact p.Prime] {l ex ph : PowerSeries ℂ_[p]}
  (hex : PowerSeries.constantCoeff ex = 0) (hlex : PowerSeries.subst ex l = PowerSeries.X)
include hex hlex
theorem hl0 : PowerSeries.constantCoeff l = 0 := (IdentW.ident_holds p l ex hex hlex).1
theorem cA {σ : Type} (a b : MvPowerSeries σ ℂ_[p]) (ha : MvPowerSeries.constantCoeff a = 0)
    (hb : MvPowerSeries.constantCoeff b = 0) : MvPowerSeries.constantCoeff (add l ex a b) = 0 :=
  ((IdentW.ident_holds p l ex hex hlex).2 _ a b ha hb).1
theorem cM {σ : Type} (c : ℂ_[p]) (a : MvPowerSeries σ ℂ_[p]) (ha : MvPowerSeries.constantCoeff a = 0) :
    MvPowerSeries.constantCoeff (mulBy l ex c a) = 0 :=
  ((IdentW.ident_holds p l ex hex hlex).2 _ a a ha ha).2.1 c
theorem comm {σ : Type} (a b : MvPowerSeries σ ℂ_[p]) (ha : MvPowerSeries.constantCoeff a = 0)
    (hb : MvPowerSeries.constantCoeff b = 0) : add l ex a b = add l ex b a :=
  ((IdentW.ident_holds p l ex hex hlex).2 _ a b ha hb).2.2.1
theorem addM {σ : Type} (a : MvPowerSeries σ ℂ_[p]) (ha : MvPowerSeries.constantCoeff a = 0) (c d : ℂ_[p]) :
    add l ex (mulBy l ex c a) (mulBy l ex d a) = mulBy l ex (c + d) a :=
  ((IdentW.ident_holds p l ex hex hlex).2 _ a a ha ha).2.2.2.2.1 c d
theorem addS {σ : Type} (a : MvPowerSeries σ ℂ_[p]) (ha : MvPowerSeries.constantCoeff a = 0) (c : ℂ_[p]) :
    add l ex (mulBy l ex c a) a = mulBy l ex (c + 1) a :=
  ((IdentW.ident_holds p l ex hex hlex).2 _ a a ha ha).2.2.2.2.2.1 c
theorem mul1 {σ : Type} (a : MvPowerSeries σ ℂ_[p]) (ha : MvPowerSeries.constantCoeff a = 0) :
    mulBy l ex 1 a = a :=
  ((IdentW.ident_holds p l ex hex hlex).2 _ a a ha ha).2.2.2.2.2.2.1
theorem mul0 {σ : Type} (a : MvPowerSeries σ ℂ_[p]) (ha : MvPowerSeries.constantCoeff a = 0) :
    mulBy l ex 0 a = 0 :=
  ((IdentW.ident_holds p l ex hex hlex).2 _ a a ha ha).2.2.2.2.2.2.2
theorem bsym {σ : Type} (a b : MvPowerSeries σ ℂ_[p]) (ha : MvPowerSeries.constantCoeff a = 0)
    (hb : MvPowerSeries.constantCoeff b = 0) : be l ex ph a b = be l ex ph b a := by
  simp only [be]
  rw [comm hex hlex a b ha hb]
  abel
theorem addZ {σ : Type} (a : MvPowerSeries σ ℂ_[p]) (ha : MvPowerSeries.constantCoeff a = 0) :
    add l ex a 0 = a := by
  have e := addM hex hlex a ha 1 0
  rw [mul1 hex hlex a ha, mul0 hex hlex a ha, add_zero, mul1 hex hlex a ha] at e
  exact e
theorem K2 (hbi : Simeq (be l ex ph (add l ex (Xv 0) (Xv 1)) (Xv 2) : MvPowerSeries (Fin 3) ℂ_[p])
      (be l ex ph (Xv 0) (Xv 2) + be l ex ph (Xv 1) (Xv 2)))
    {τ : Type} (a b c : MvPowerSeries τ ℂ_[p]) (ha : MvPowerSeries.constantCoeff a = 0)
    (hb : MvPowerSeries.constantCoeff b = 0) (hc : MvPowerSeries.constantCoeff c = 0)
    (ia : IntegralMv a) (ib : IntegralMv b) (ic : IntegralMv c) :
    Simeq (be l ex ph (add l ex a b) c) (be l ex ph a c + be l ex ph b c) := by
  have hs : ∀ i, MvPowerSeries.constantCoeff (![a, b, c] i) = 0 := by
    intro i; fin_cases i <;> simpa
  have is : ∀ i, IntegralMv (![a, b, c] i) := by
    intro i; fin_cases i <;> simpa
  have H := power_series_diagonal_linear p (Fin 3) τ _ _ ![a, b, c] hs is hbi
  obtain ⟨hsX, -, hsA, hr⟩ := OpsW.substOps_holds p l ex ph hex (hl0 hex hlex) (Fin 3) τ ![a, b, c] hs
  have e1 := (hr _ _ (cA hex hlex _ _ (ccX (0 : Fin 3)) (ccX (1 : Fin 3))) (ccX (2 : Fin 3))).2.2.2.2
  have e2 := (hr _ _ (ccX (0 : Fin 3)) (ccX (1 : Fin 3))).2.1
  have e3 := (hr _ _ (ccX (0 : Fin 3)) (ccX (2 : Fin 3))).2.2.2.2
  have e4 := (hr _ _ (ccX (1 : Fin 3)) (ccX (2 : Fin 3))).2.2.2.2
  simp only [hsA, e1, e2, e3, e4, hsX] at H
  simpa using H
theorem Nint (hgrp : IntegralMv (add l ex (Xv 0) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]))
    {τ : Type} (a : MvPowerSeries τ ℂ_[p]) (ha : MvPowerSeries.constantCoeff a = 0) (ia : IntegralMv a)
    (n : ℕ) : IntegralMv (mulBy l ex (n : ℂ_[p]) a) := by
  induction n with
  | zero => rw [Nat.cast_zero, mul0 hex hlex a ha]; exact int0
  | succ n ih =>
    rw [Nat.cast_succ, ← addS hex hlex a ha]
    have hs : ∀ i, MvPowerSeries.constantCoeff (![mulBy l ex (n : ℂ_[p]) a, a] i) = 0 := by
      intro i; fin_cases i
      · simpa using cM hex hlex (n : ℂ_[p]) a ha
      · simpa using ha
    have is : ∀ i, IntegralMv (![mulBy l ex (n : ℂ_[p]) a, a] i) := by
      intro i; fin_cases i
      · simpa using ih
      · simpa using ia
    have H := intSubst_holds p (Fin 2) τ _ _ hs is hgrp
    obtain ⟨hsX, -, -, hr⟩ := OpsW.substOps_holds p l ex 0 hex (hl0 hex hlex) (Fin 2) τ _ hs
    rw [(hr _ _ (ccX (0 : Fin 2)) (ccX (1 : Fin 2))).2.1, hsX, hsX] at H
    simpa using H
theorem Lnat (hgrp : IntegralMv (add l ex (Xv 0) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]))
    (hbi : Simeq (be l ex ph (add l ex (Xv 0) (Xv 1)) (Xv 2) : MvPowerSeries (Fin 3) ℂ_[p])
      (be l ex ph (Xv 0) (Xv 2) + be l ex ph (Xv 1) (Xv 2))) (n : ℕ) :
    Simeq (be l ex ph (mulBy l ex (n : ℂ_[p]) (Xv 0)) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p])
      (MvPowerSeries.C (n : ℂ_[p]) * be l ex ph (Xv 0) (Xv 1)) := by
  have c0 : MvPowerSeries.constantCoeff (Xv 0 : MvPowerSeries (Fin 2) ℂ_[p]) = 0 := ccX 0
  have c1 : MvPowerSeries.constantCoeff (Xv 1 : MvPowerSeries (Fin 2) ℂ_[p]) = 0 := ccX 1
  induction n with
  | zero =>
    have H := simeq_symm (K2 hex hlex hbi (0 : MvPowerSeries (Fin 2) ℂ_[p]) 0 (Xv 1) (map_zero _) (map_zero _) c1
      int0 int0 (intX 1))
    refine simeq_congr ?_ H
    rw [Nat.cast_zero, mul0 hex hlex _ c0, map_zero, zero_mul, sub_zero,
      addZ hex hlex (0 : MvPowerSeries (Fin 2) ℂ_[p]) (map_zero _)]
    abel
  | succ n ih =>
    have cN := cM hex hlex (n : ℂ_[p]) _ c0
    rw [Nat.cast_succ, ← addS hex hlex _ c0]
    have H := K2 hex hlex hbi _ _ _ cN c0 c1 (Nint hex hlex hgrp _ c0 (intX 0) n) (intX 0) (intX 1)
    refine simeq_trans H ?_
    have H2 := simeq_add ih (simeq_refl (be l ex ph (Xv 0) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]))
    refine simeq_congr ?_ H2
    rw [map_add, map_one, add_mul, one_mul]
theorem Lzp (hZS : ZpSimeq) (hgrp : IntegralMv (add l ex (Xv 0) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]))
    (hbi : Simeq (be l ex ph (add l ex (Xv 0) (Xv 1)) (Xv 2) : MvPowerSeries (Fin 3) ℂ_[p])
      (be l ex ph (Xv 0) (Xv 2) + be l ex ph (Xv 1) (Xv 2))) (c : ℤ_[p]) :
    Simeq (be l ex ph (mulBy l ex (zc c) (Xv 0)) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p])
      (MvPowerSeries.C (zc c) * be l ex ph (Xv 0) (Xv 1)) := by
  have hl := hl0 hex hlex
  have c0 : MvPowerSeries.constantCoeff (Xv 0 : MvPowerSeries (Fin 2) ℂ_[p]) = 0 := ccX 0
  have c1 : MvPowerSeries.constantCoeff (Xv 1 : MvPowerSeries (Fin 2) ℂ_[p]) = 0 := ccX 1
  have hlx : MvPowerSeries.constantCoeff (PowerSeries.subst (Xv 0 : MvPowerSeries (Fin 2) ℂ_[p]) l) = 0 :=
    constantCoeff_powerSeries_subst_eq_zero_diagonal_padic_substitution _ c0 l hl
  have hly : MvPowerSeries.constantCoeff (PowerSeries.subst (Xv 1 : MvPowerSeries (Fin 2) ℂ_[p]) l) = 0 :=
    constantCoeff_powerSeries_subst_eq_zero_diagonal_padic_substitution _ c1 l hl
  have hM0 : ∀ c : ℂ_[p], MvPowerSeries.constantCoeff (mulBy l ex c (Xv 0 : MvPowerSeries (Fin 2) ℂ_[p])) = 0 :=
    fun c => cM hex hlex c _ c0
  have hM : CC fun c : ℂ_[p] => mulBy l ex c (Xv 0 : MvPowerSeries (Fin 2) ℂ_[p]) := by
    apply cc_subst ex (fun c => by simp [hlx]) (cc_mul cc_C (cc_const _))
  have hA0 : ∀ c : ℂ_[p], MvPowerSeries.constantCoeff
      (add l ex (mulBy l ex c (Xv 0)) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]) = 0 :=
    fun c => cA hex hlex _ _ (hM0 c) c1
  have hA : CC fun c : ℂ_[p] => (add l ex (mulBy l ex c (Xv 0)) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]) := by
    apply cc_subst ex (fun c => by simp [constantCoeff_powerSeries_subst_eq_zero_diagonal_padic_substitution _ (hM0 c) l hl, hly])
    exact cc_add (cc_subst l hM0 hM) (cc_const _)
  have hG : CC fun c : ℂ_[p] => (be l ex ph (mulBy l ex c (Xv 0)) (Xv 1) -
      MvPowerSeries.C c * be l ex ph (Xv 0) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]) := by
    refine cc_sub ?_ (cc_mul cc_C (cc_const _))
    unfold be phAt
    exact cc_sub (cc_sub (cc_subst ph hA0 hA) (cc_subst ph hM0 hM)) (cc_const _)
  have H := hZS p (Fin 2) _ hG (fun n => simeq_congr (by rw [sub_zero]) (Lnat hex hlex hgrp hbi n)) c
  exact simeq_congr (by rw [sub_zero]) H
theorem Lzp2 (hZS : ZpSimeq) (hgrp : IntegralMv (add l ex (Xv 0) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]))
    (hbi : Simeq (be l ex ph (add l ex (Xv 0) (Xv 1)) (Xv 2) : MvPowerSeries (Fin 3) ℂ_[p])
      (be l ex ph (Xv 0) (Xv 2) + be l ex ph (Xv 1) (Xv 2))) (c : ℤ_[p]) :
    Simeq (be l ex ph (Xv 0) (mulBy l ex (zc c) (Xv 1)) : MvPowerSeries (Fin 2) ℂ_[p])
      (MvPowerSeries.C (zc c) * be l ex ph (Xv 0) (Xv 1)) := by
  have c0 : MvPowerSeries.constantCoeff (Xv 0 : MvPowerSeries (Fin 2) ℂ_[p]) = 0 := ccX 0
  have c1 : MvPowerSeries.constantCoeff (Xv 1 : MvPowerSeries (Fin 2) ℂ_[p]) = 0 := ccX 1
  have hs : ∀ i, MvPowerSeries.constantCoeff
      (![(Xv 1 : MvPowerSeries (Fin 2) ℂ_[p]), Xv 0] i) = 0 := by
    intro i; fin_cases i
    · simpa using c1
    · simpa using c0
  have is : ∀ i, IntegralMv (![(Xv 1 : MvPowerSeries (Fin 2) ℂ_[p]), Xv 0] i) := by
    intro i; fin_cases i
    · simpa using (intX 1 : IntegralMv (Xv 1 : MvPowerSeries (Fin 2) ℂ_[p]))
    · simpa using (intX 0 : IntegralMv (Xv 0 : MvPowerSeries (Fin 2) ℂ_[p]))
  have H := power_series_diagonal_linear p (Fin 2) (Fin 2) _ _ _ hs is (Lzp hex hlex hZS hgrp hbi c)
  obtain ⟨hsX, hsC, -, hr⟩ := OpsW.substOps_holds p l ex ph hex (hl0 hex hlex) (Fin 2) (Fin 2) _ hs
  have e1 := (hr _ _ (cM hex hlex (zc c) _ c0) c1).2.2.2.2
  have e2 := (hr _ _ c0 c0).2.2.1 (zc c)
  have e3 := (hr _ _ c0 c1).2.2.2.2
  rw [hsC, e1, e2, e3] at H
  simp only [hsX, Matrix.cons_val_zero, Matrix.cons_val_one] at H
  rw [bsym hex hlex _ _ (cM hex hlex _ _ c1) c0, bsym hex hlex _ _ c1 c0] at H
  exact H
theorem hB (hZS : ZpSimeq) (hZC : ZcFacts) (hp2 : p ≠ 2)
    (hgrp : IntegralMv (add l ex (Xv 0) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]))
    (hbi : Simeq (be l ex ph (add l ex (Xv 0) (Xv 1)) (Xv 2) : MvPowerSeries (Fin 3) ℂ_[p])
      (be l ex ph (Xv 0) (Xv 2) + be l ex ph (Xv 1) (Xv 2))) (a b : ℤ_[p]) (hu : IsUnit (a - b))
    (hc : Simeq (be l ex ph (mulBy l ex (zc a) (Xv 0)) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p])
      (be l ex ph (Xv 0) (mulBy l ex (zc b) (Xv 1)))) :
    Simeq (be l ex ph (Xv 0) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]) 0 := by
  obtain ⟨zMul, zSub, zOne, -, -, -⟩ := hZC p hp2
  have D : Simeq (MvPowerSeries.C (zc (a - b)) * be l ex ph (Xv 0) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]) 0 := by
    have H := simeq_trans (simeq_trans (simeq_symm (Lzp hex hlex hZS hgrp hbi a)) hc) (Lzp2 hex hlex hZS hgrp hbi b)
    refine simeq_congr ?_ H
    rw [zSub, map_sub, sub_mul, sub_zero]
  exact Scale hZS zMul zOne _ (a - b) hu D
end Steps
section Bridge
variable {p : ℕ} [Fact p.Prime] {σ : Type} (l ex ph : PowerSeries ℂ_[p])
end Bridge
end PI.SZGW


