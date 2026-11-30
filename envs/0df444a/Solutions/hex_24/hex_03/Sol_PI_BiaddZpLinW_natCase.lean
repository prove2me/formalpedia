-- Prove2me | solution 1 for PI.BiaddZpLinW.natCase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:16:05.225787+00:00
-- url     : https://prove2.me/submissions/15174fa8-7682-4a84-9cfa-69601cff1188

import Definitions.hex_fd.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BiadditivePadicLinear_Cont2
import Definitions.hex_02.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DiagonalPadicSubstitution_CoeffPowMulPowEqZeroOfLt
import Definitions.hex_3f.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DiagonalPadicSubstitution_PowerSeriesDiagonalLinear
import Definitions.hex_7c.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DiagonalPadicSubstitution_SubstOpsHolds
import Definitions.hex_45.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DiagonalPadicSubstitution_CoeffOneLNeZero
import Definitions.hex_ae.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BiadditivePadicLinear_BiaddZpLinOf
import Theorems.hex_2d.hex_f1.Thm_PI_BiaddZpLinW_t0
import Theorems.hex_1e.hex_8d.Thm_PI_BiaddZpLinW_t1
import Theorems.hex_cf.hex_f5.Thm_PI_BiaddZpLinW_t2
import Theorems.hex_98.hex_6b.Thm_PI_BiaddZpLinW_t3
import Theorems.hex_8f.hex_b8.Thm_PI_BiaddZpLinW_t5
import Theorems.hex_9d.hex_a5.Thm_PI_BiaddZpLinW_simeq_congr
import Theorems.hex_6a.hex_31.Thm_PI_BiaddZpLinW_intX
import Theorems.hex_5f.hex_65.Thm_PI_BiaddZpLinW_int0
import Theorems.hex_33.hex_9d.Thm_PI_BiaddZpLinW_ccX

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
open PI PI.BiaddZpLinW
open PI.BiaddZpLin
variable {p : ℕ} [Fact p.Prime]
namespace PI.BiaddZpLinW
theorem _root_.solution (l ex ph : PowerSeries ℂ_[p]) (hex : PowerSeries.constantCoeff ex = 0)
    (hlex : PowerSeries.subst ex l = PowerSeries.X)
    (hgrp : IntegralMv (add l ex (Xv 0) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]))
    (hbi : Simeq (be l ex ph (add l ex (Xv 0) (Xv 1)) (Xv 2) : MvPowerSeries (Fin 3) ℂ_[p])
      (be l ex ph (Xv 0) (Xv 2) + be l ex ph (Xv 1) (Xv 2))) (n : ℕ) :
    IntegralMv (mulBy l ex (n : ℂ_[p]) (Xv 0) : MvPowerSeries (Fin 2) ℂ_[p]) ∧
    Simeq (be l ex ph (mulBy l ex (n : ℂ_[p]) (Xv 0)) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p])
      (MvPowerSeries.C (n : ℂ_[p]) * be l ex ph (Xv 0) (Xv 1)) := by
  obtain ⟨hl0, hI⟩ := t3 p l ex hex hlex
  have symm' : ∀ {σ : Type} {f g : MvPowerSeries σ ℂ_[p]}, Simeq f g → Simeq g f :=
    fun {σ} {f g} h => (t0 p σ f g g g g).2.1 h
  have trans' : ∀ {σ : Type} {f g k : MvPowerSeries σ ℂ_[p]}, Simeq f g → Simeq g k → Simeq f k :=
    fun {σ} {f g k} a b => (t0 p σ f g k f f).2.2.1 a b
  have add' : ∀ {σ : Type} {f g f' g' : MvPowerSeries σ ℂ_[p]}, Simeq f g → Simeq f' g' →
      Simeq (f + f') (g + g') :=
    fun {σ} {f g f' g'} a b => (t0 p σ f g f f' g').2.2.2 a b
  have rfl' : ∀ {σ : Type} (f : MvPowerSeries σ ℂ_[p]), Simeq f f := fun f => (t0 p _ f f f f f).1
  have cA : ∀ {σ : Type} (a b : MvPowerSeries σ ℂ_[p]), MvPowerSeries.constantCoeff a = 0 →
      MvPowerSeries.constantCoeff b = 0 → MvPowerSeries.constantCoeff (add l ex a b) = 0 :=
    fun a b ha hb => (hI _ a b ha hb).1
  have cM : ∀ {σ : Type} (c : ℂ_[p]) (a : MvPowerSeries σ ℂ_[p]), MvPowerSeries.constantCoeff a = 0 →
      MvPowerSeries.constantCoeff (mulBy l ex c a) = 0 :=
    fun c a ha => (hI _ a a ha ha).2.1 c
  have comm : ∀ {σ : Type} (a b : MvPowerSeries σ ℂ_[p]), MvPowerSeries.constantCoeff a = 0 →
      MvPowerSeries.constantCoeff b = 0 → add l ex a b = add l ex b a :=
    fun a b ha hb => (hI _ a b ha hb).2.2.1
  have addM : ∀ {σ : Type} (a : MvPowerSeries σ ℂ_[p]), MvPowerSeries.constantCoeff a = 0 →
      ∀ c d, add l ex (mulBy l ex c a) (mulBy l ex d a) = mulBy l ex (c + d) a :=
    fun a ha => (hI _ a a ha ha).2.2.2.2.1
  have addS : ∀ {σ : Type} (a : MvPowerSeries σ ℂ_[p]), MvPowerSeries.constantCoeff a = 0 →
      ∀ c, add l ex (mulBy l ex c a) a = mulBy l ex (c + 1) a :=
    fun a ha => (hI _ a a ha ha).2.2.2.2.2.1
  have mul1 : ∀ {σ : Type} (a : MvPowerSeries σ ℂ_[p]), MvPowerSeries.constantCoeff a = 0 →
      mulBy l ex 1 a = a :=
    fun a ha => (hI _ a a ha ha).2.2.2.2.2.2.1
  have mul0 : ∀ {σ : Type} (a : MvPowerSeries σ ℂ_[p]), MvPowerSeries.constantCoeff a = 0 →
      mulBy l ex 0 a = 0 :=
    fun a ha => (hI _ a a ha ha).2.2.2.2.2.2.2
  have addZ : ∀ {σ : Type} (a : MvPowerSeries σ ℂ_[p]), MvPowerSeries.constantCoeff a = 0 →
      add l ex a 0 = a := by
    intro σ a ha
    have e := addM a ha 1 0
    rw [mul1 a ha, mul0 a ha, add_zero, mul1 a ha] at e
    exact e

  have K2 : ∀ a b c : MvPowerSeries (Fin 2) ℂ_[p], MvPowerSeries.constantCoeff a = 0 →
      MvPowerSeries.constantCoeff b = 0 → MvPowerSeries.constantCoeff c = 0 →
      IntegralMv a → IntegralMv b → IntegralMv c →
      Simeq (be l ex ph (add l ex a b) c) (be l ex ph a c + be l ex ph b c) := by
    intro a b c ha hb hc ia ib ic
    have hs : ∀ i, MvPowerSeries.constantCoeff (![a, b, c] i) = 0 := by
      intro i; fin_cases i <;> simpa
    have is : ∀ i, IntegralMv (![a, b, c] i) := by
      intro i; fin_cases i <;> simpa
    have H := t1 p (Fin 3) (Fin 2) _ _ ![a, b, c] hs is hbi
    obtain ⟨hsX, -, hsA, hr⟩ := t2 p l ex ph hex hl0 (Fin 3) (Fin 2) ![a, b, c] hs
    have e1 := (hr _ _ (cA _ _ (ccX (0 : Fin 3)) (ccX (1 : Fin 3))) (ccX (2 : Fin 3))).2.2.2.2
    have e2 := (hr _ _ (ccX (0 : Fin 3)) (ccX (1 : Fin 3))).2.1
    have e3 := (hr _ _ (ccX (0 : Fin 3)) (ccX (2 : Fin 3))).2.2.2.2
    have e4 := (hr _ _ (ccX (1 : Fin 3)) (ccX (2 : Fin 3))).2.2.2.2
    simp only [hsA, e1, e2, e3, e4, hsX] at H
    simpa using H
  have c0 : MvPowerSeries.constantCoeff (Xv 0 : MvPowerSeries (Fin 2) ℂ_[p]) = 0 := ccX 0
  have c1 : MvPowerSeries.constantCoeff (Xv 1 : MvPowerSeries (Fin 2) ℂ_[p]) = 0 := ccX 1
  induction n with
  | zero =>
    rw [Nat.cast_zero, mul0 _ c0]
    refine ⟨int0, ?_⟩
    have H := symm' (K2 0 0 0 (map_zero _) (map_zero _) (map_zero _) int0 int0 int0)
    have z00 : add l ex (0 : MvPowerSeries (Fin 2) ℂ_[p]) 0 = 0 := addZ 0 (map_zero _)
    have z01 : add l ex (0 : MvPowerSeries (Fin 2) ℂ_[p]) (Xv 1) = Xv 1 := by
      rw [comm _ _ (map_zero _) c1, addZ _ c1]
    refine simeq_congr ?_ H
    rw [map_zero, zero_mul, sub_zero]
    simp only [be, z00, z01]
    abel
  | succ n ih =>
    obtain ⟨iN, hN⟩ := ih
    have cN := cM (n : ℂ_[p]) _ c0
    have eS : mulBy l ex ((n + 1 : ℕ) : ℂ_[p]) (Xv 0) =
        add l ex (mulBy l ex (n : ℂ_[p]) (Xv 0)) (Xv 0 : MvPowerSeries (Fin 2) ℂ_[p]) := by
      rw [addS _ c0, Nat.cast_succ]
    rw [eS]
    refine ⟨?_, ?_⟩
    · have hs : ∀ i, MvPowerSeries.constantCoeff
          (![mulBy l ex (n : ℂ_[p]) (Xv 0), (Xv 0 : MvPowerSeries (Fin 2) ℂ_[p])] i) = 0 := by
        intro i; fin_cases i <;> simpa
      have is : ∀ i, IntegralMv
          (![mulBy l ex (n : ℂ_[p]) (Xv 0), (Xv 0 : MvPowerSeries (Fin 2) ℂ_[p])] i) := by
        intro i; fin_cases i
        · simpa using iN
        · simpa using (intX 0 : IntegralMv (Xv 0 : MvPowerSeries (Fin 2) ℂ_[p]))
      have H := t5 p (Fin 2) (Fin 2) _ _ hs is hgrp
      obtain ⟨hsX, -, -, hr⟩ := t2 p l ex ph hex hl0 (Fin 2) (Fin 2) _ hs
      rw [(hr _ _ (ccX (0 : Fin 2)) (ccX (1 : Fin 2))).2.1, hsX, hsX] at H
      simpa using H
    · have H := K2 _ _ _ cN c0 c1 iN (intX 0) (intX 1)
      have H2 := trans' H (add' hN (rfl' (be l ex ph (Xv 0) (Xv 1))))
      have e : MvPowerSeries.C (n : ℂ_[p]) * be l ex ph (Xv 0) (Xv 1) + be l ex ph (Xv 0) (Xv 1) =
          (MvPowerSeries.C ((n + 1 : ℕ) : ℂ_[p]) * be l ex ph (Xv 0) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]) := by
        rw [Nat.cast_succ, map_add, map_one, add_mul, one_mul]
      rw [e] at H2
      exact H2
end PI.BiaddZpLinW
