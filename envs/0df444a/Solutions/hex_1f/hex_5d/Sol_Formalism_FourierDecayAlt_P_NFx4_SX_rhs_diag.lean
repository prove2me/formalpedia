-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.rhs_diag
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:38:15.475671+00:00
-- url     : https://prove2.me/submissions/322ce81b-e39b-4511-8f0d-26d1411bf8c7

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF

namespace Aux
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {d : Q.NFData P A}

theorem pj_eq (ρ : M.Ty P) : Pj d.κ ρ = d.κ (fun σ => if σ = ρ then 1 else 0) := rfl

theorem kpj (g : M.Ty P → ℂ) (ρ : M.Ty P) : d.κ g * Pj d.κ ρ = g ρ • Pj d.κ ρ := by
  rw [pj_eq, ← map_mul, ← map_smul]
  congr 1
  funext σ
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [h]
  · rw [mul_zero, mul_zero]

theorem pjk (g : M.Ty P → ℂ) (ρ : M.Ty P) : Pj d.κ ρ * d.κ g = g ρ • Pj d.κ ρ := by
  rw [← kpj, pj_eq, ← map_mul, ← map_mul, mul_comm]

theorem pjpj (ρ σ : M.Ty P) : Pj d.κ ρ * Pj d.κ σ = if ρ = σ then Pj d.κ σ else 0 := by
  rw [pj_eq ρ, kpj]
  by_cases h : ρ = σ
  · rw [if_pos h, if_pos h.symm, one_smul]
  · rw [if_neg h, if_neg (Ne.symm h), zero_smul]

theorem sum_pj : ∑ ρ : M.Ty P, Pj d.κ ρ = 1 := by
  simp only [pj_eq]
  rw [← map_sum, ← map_one d.κ]
  congr 1
  funext σ
  rw [Finset.sum_apply]
  simp

theorem pj_star (hd : Hyp d) (ρ : M.Ty P) : star (Pj d.κ ρ) = Pj d.κ ρ := by
  rw [pj_eq, hd.kstar]
  congr 1
  funext σ
  split_ifs <;> simp

theorem up_right {l : ℕ} {a b c : M.Ty P} (h : M.Up P l a b) (h' : M.Up P l a c) : b = c := by
  funext i
  apply Fin.ext
  rw [h i, h' i]

theorem up_left {l : ℕ} {a b c : M.Ty P} (h : M.Up P l a c) (h' : M.Up P l b c) : a = b := by
  funext i
  apply Fin.ext
  have e1 := h i
  have e2 := h' i
  omega

theorem pS (hd : Hyp d) {m : ℕ} {τ ρ : M.Ty P} (h : M.Up P m τ ρ) : Pj d.κ ρ * d.SS m = d.SS m * Pj d.κ τ := by
  rw [pj_eq, pj_eq]
  refine hd.rai m _ _ (fun a b hab => ?_)
  by_cases e : a = τ
  · subst e
    rw [if_pos rfl, if_pos (up_right hab h)]
  · rw [if_neg e, if_neg]
    intro eb
    subst eb
    exact e (up_left hab h)

theorem pS0 (hd : Hyp d) {m : ℕ} {ρ : M.Ty P} (h : ¬ ∃ τ, M.Up P m τ ρ) : Pj d.κ ρ * d.SS m = 0 := by
  have : d.κ (fun σ => if σ = ρ then (1:ℂ) else 0) * d.SS m = d.SS m * d.κ 0 := by
    refine hd.rai m _ _ (fun a b hab => ?_)
    rw [if_neg]
    · rfl
    intro eb
    subst eb
    exact h ⟨a, hab⟩
  rw [pj_eq, this, map_zero, mul_zero]

theorem Sp (hd : Hyp d) {m : ℕ} {τ ρ : M.Ty P} (h : M.Up P m τ ρ) : star (d.SS m) * Pj d.κ ρ = Pj d.κ τ * star (d.SS m) := by
  have := congrArg star (pS hd h)
  rwa [star_mul, star_mul, pj_star hd, pj_star hd] at this

theorem Sp0 (hd : Hyp d) {m : ℕ} {ρ : M.Ty P} (h : ¬ ∃ τ, M.Up P m τ ρ) : star (d.SS m) * Pj d.κ ρ = 0 := by
  have := congrArg star (pS0 hd h)
  rwa [star_mul, pj_star hd, star_zero] at this

theorem pSp_zero (hd : Hyp d) {m : ℕ} {τ ρ : M.Ty P} (h : ¬ M.Up P m τ ρ) : Pj d.κ ρ * d.SS m * Pj d.κ τ = 0 := by
  by_cases he : ∃ t, M.Up P m t ρ
  · obtain ⟨t, ht⟩ := he
    have ne : t ≠ τ := fun e => h (e ▸ ht)
    rw [pS hd ht, mul_assoc, pjpj, if_neg ne, mul_zero]
  · rw [pS0 hd he, zero_mul]

theorem off_up {l : ℕ} {ρ σ : M.Ty P} : Off (-ee l) ρ σ ↔ M.Up P l σ ρ := by
  unfold Off M.Up
  refine forall_congr' (fun i => ?_)
  unfold ee
  simp only [Pi.neg_apply]
  split_ifs <;> omega

theorem suppSS (hd : Hyp d) (l : ℕ) : Supp d.κ (-ee l) (star (d.SS l)) := by
  intro ρ σ h
  rw [off_up] at h
  have := congrArg star (pSp_zero hd h)
  rwa [star_mul, star_mul, pj_star hd, pj_star hd, star_zero, ← mul_assoc] at this

theorem suppkSS (hd : Hyp d) (m : ℕ) (g : M.Ty P → ℂ) : Supp d.κ (-ee m + 0) (d.κ g * star (d.SS m)) := by
  rw [add_zero]
  intro ρ σ h
  rw [← mul_assoc (Pj d.κ σ), pjk, smul_mul_assoc, smul_mul_assoc, suppSS hd m ρ σ h, smul_zero]

theorem termdn (hd : Hyp d) {i m : ℕ} {τ ρ : M.Ty P} (hτ : M.Up P m τ ρ) (σ : M.Ty P) (g h : M.Ty P → ℂ) :
    Pj d.κ σ * (d.SS i * d.κ g * (d.κ h * star (d.SS m))) * Pj d.κ ρ =
      (g τ * h τ) • (Pj d.κ σ * (d.SS i * star (d.SS m)) * Pj d.κ ρ) := by
  have e1 : (d.SS i * d.κ g * (d.κ h * star (d.SS m))) * Pj d.κ ρ
      = (g τ * h τ) • ((d.SS i * star (d.SS m)) * Pj d.κ ρ) := by
    calc (d.SS i * d.κ g * (d.κ h * star (d.SS m))) * Pj d.κ ρ
        = d.SS i * (d.κ g * d.κ h) * (star (d.SS m) * Pj d.κ ρ) := by simp only [mul_assoc]
      _ = d.SS i * (d.κ (g * h) * Pj d.κ τ) * star (d.SS m) := by rw [Sp hd hτ, ← map_mul]; simp only [mul_assoc]
      _ = (g τ * h τ) • (d.SS i * (Pj d.κ τ * star (d.SS m))) := by
          rw [kpj, mul_smul_comm, smul_mul_assoc, mul_assoc]; rfl
      _ = _ := by rw [← Sp hd hτ, mul_assoc]
  rw [mul_assoc, e1, mul_smul_comm, ← mul_assoc]

theorem t1221 (hd : Hyp d) (ρ : M.Ty P) (m i : ℕ) (hm : m ∈ Icc 1 (P.k - 1)) (g h : M.Ty P → ℂ) :
    Pj d.κ ρ * (d.κ g * star (d.SS m) * (d.SS i * d.κ h)) * Pj d.κ ρ
      = if m = i then (g ρ * h ρ) • (star (d.SS m) * d.SS m * Pj d.κ ρ) else 0 := by
  have e1 : Pj d.κ ρ * (d.κ g * star (d.SS m) * (d.SS i * d.κ h)) * Pj d.κ ρ
      = (g ρ * h ρ) • (Pj d.κ ρ * (star (d.SS m) * d.SS i) * Pj d.κ ρ) := by
    calc Pj d.κ ρ * (d.κ g * star (d.SS m) * (d.SS i * d.κ h)) * Pj d.κ ρ
        = (Pj d.κ ρ * d.κ g) * (star (d.SS m) * d.SS i) * (d.κ h * Pj d.κ ρ) := by simp only [mul_assoc]
      _ = _ := by rw [pjk, kpj, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [e1]
  split_ifs with hmi
  · subst hmi
    rw [hd.nrm m hm, mul_assoc, kpj, mul_smul_comm, pjpj, if_pos rfl]
  · have z : Pj d.κ ρ * (star (d.SS m) * d.SS i) * Pj d.κ ρ = 0 := by
      have : Pj d.κ ρ * (star (d.SS m) * d.SS i) * Pj d.κ ρ
          = ∑ σ : M.Ty P, (Pj d.κ ρ * star (d.SS m) * Pj d.κ σ) * (Pj d.κ σ * d.SS i * Pj d.κ ρ) := by
        have : ∀ σ : M.Ty P, (Pj d.κ ρ * star (d.SS m) * Pj d.κ σ) * (Pj d.κ σ * d.SS i * Pj d.κ ρ)
            = Pj d.κ ρ * star (d.SS m) * Pj d.κ σ * (d.SS i * Pj d.κ ρ) := by
          intro σ
          have pp : Pj d.κ σ * Pj d.κ σ = Pj d.κ σ := by rw [pjpj, if_pos rfl]
          calc (Pj d.κ ρ * star (d.SS m) * Pj d.κ σ) * (Pj d.κ σ * d.SS i * Pj d.κ ρ)
              = Pj d.κ ρ * star (d.SS m) * (Pj d.κ σ * Pj d.κ σ) * (d.SS i * Pj d.κ ρ) := by simp only [mul_assoc]
            _ = _ := by rw [pp]
        rw [Finset.sum_congr rfl (fun σ _ => this σ), ← Finset.sum_mul, ← Finset.mul_sum, sum_pj, mul_one]
        simp only [mul_assoc]
      rw [this]
      refine Finset.sum_eq_zero (fun σ _ => ?_)
      by_cases hu : M.Up P i ρ σ
      · have hz : Pj d.κ ρ * star (d.SS m) * Pj d.κ σ = 0 := by
          refine suppSS hd m σ ρ (fun ho => ?_)
          rw [off_up] at ho
          obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.1 hm
          have hlt : m - 1 < P.k - 1 := by omega
          have a := ho ⟨m - 1, hlt⟩
          have b := hu ⟨m - 1, hlt⟩
          simp only at a b
          rw [if_pos (by omega)] at a
          rw [if_neg (by omega)] at b
          omega
        rw [hz, zero_mul]
      · rw [pSp_zero hd hu, mul_zero]
    rw [z, smul_zero]

theorem t2112 (hd : Hyp d) (ρ : M.Ty P) (i m : ℕ) (hm : m ∈ Icc 1 (P.k - 1)) (g : M.Ty P → ℂ) (h : M.Ty P → ℂ) :
    Pj d.κ ρ * (d.SS i * d.κ g * (d.κ h * star (d.SS m))) * Pj d.κ ρ
      = if i = m then (if e : ∃ τ, M.Up P m τ ρ then g e.choose * h e.choose else 0)
          • (d.SS m * star (d.SS m) * Pj d.κ ρ) else 0 := by
  by_cases e : ∃ τ, M.Up P m τ ρ
  · rw [dif_pos e]
    have hτ := e.choose_spec
    rw [termdn hd hτ]
    split_ifs with him
    · subst him
      congr 1
      have c : d.SS i * star (d.SS i) * Pj d.κ ρ = Pj d.κ ρ * (d.SS i * star (d.SS i)) := by
        rw [mul_assoc, Sp hd hτ, ← mul_assoc, ← pS hd hτ, mul_assoc]
      rw [mul_assoc, c, ← mul_assoc, pjpj, if_pos rfl]
    · have z : Pj d.κ ρ * (d.SS i * star (d.SS m)) * Pj d.κ ρ = 0 := by
        have hu : ¬ M.Up P i e.choose ρ := by
          intro hu
          obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.1 hm
          have hlt : m - 1 < P.k - 1 := by omega
          have a := hτ ⟨m - 1, hlt⟩
          have b := hu ⟨m - 1, hlt⟩
          simp only at a b
          rw [if_pos (by omega)] at a
          rw [if_neg (by omega)] at b
          omega
        calc Pj d.κ ρ * (d.SS i * star (d.SS m)) * Pj d.κ ρ
            = Pj d.κ ρ * d.SS i * (star (d.SS m) * Pj d.κ ρ) := by simp only [mul_assoc]
          _ = (Pj d.κ ρ * d.SS i * Pj d.κ e.choose) * star (d.SS m) := by rw [Sp hd hτ]; simp only [mul_assoc]
          _ = 0 := by rw [pSp_zero hd hu, zero_mul]
      rw [z, smul_zero]
  · have z : (d.SS i * d.κ g * (d.κ h * star (d.SS m))) * Pj d.κ ρ = 0 := by
      simp only [mul_assoc]
      rw [Sp0 hd e]
      simp only [mul_zero]
    rw [mul_assoc, z, mul_zero]
    split_ifs <;> simp
end Aux
namespace Aux
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {d : Q.NFData P A}

theorem gap1 (hP : P.OK) (π : M.Ty P) (i : ℕ) (h1 : 1 ≤ i) (h2 : i + 1 ≤ P.k - 1) :
    M.rho P π (i+1) + 1 ≤ M.rho P π i := by
  unfold M.rho
  rw [dif_pos ⟨by omega, h2⟩, dif_pos ⟨h1, by omega⟩]
  have hg := hP.gap (i+1) (Finset.mem_Icc.2 ⟨by omega, h2⟩)
  have key : ∀ a : Fin (P.k - 1), (a : ℕ) = i → ((π a : Fin _) : ℕ) ≤ P.wid (i+1) := by
    intro a ha
    have h1 := Nat.lt_succ_iff.1 (π a).isLt
    have h2 : P.wid ((a : ℕ) + 1) = P.wid (i+1) := congrArg (fun n => P.wid (n + 1)) ha
    exact le_trans h1 (le_of_eq h2)
  have hw := key ⟨i + 1 - 1, by omega⟩ (by simp)
  generalize (⟨i + 1 - 1, by omega⟩ : Fin (P.k - 1)) = a at hw ⊢
  generalize (⟨i - 1, by omega⟩ : Fin (P.k - 1)) = b
  have h3 : (((π a : Fin _) : ℕ) : ℝ) ≤ P.hi (i+1) - P.lo (i+1) := by
    have : (((π a : Fin _) : ℕ) : ℝ) ≤ (P.wid (i+1) : ℝ) := by exact_mod_cast hw
    refine this.trans ?_
    unfold M.Par.wid
    exact Nat.floor_le (sub_nonneg.2 hg)
  have h4 : P.hi (i+1) ≤ P.u (i+1) - 1/2 := by
    unfold M.Par.hi
    exact sub_le_sub_right (min_le_left _ _) _
  have h5 : P.u (i+1) + 1/2 ≤ P.lo i := by
    unfold M.Par.lo
    exact add_le_add_left (le_max_left _ _) _
  have h6 : (0:ℝ) ≤ (((π b : Fin _) : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

theorem gapn (hP : P.OK) (π : M.Ty P) (i i' : ℕ) (h1 : 1 ≤ i) (h : i < i') (h2 : i' ≤ P.k - 1) :
    M.rho P π i' + 1 ≤ M.rho P π i := by
  induction i', (show i + 1 ≤ i' by omega) using Nat.le_induction with
  | base => exact gap1 hP π i h1 h2
  | succ n hn ih =>
    have a := ih (by omega) (by omega)
    have b := gap1 hP π n (by omega) h2
    linarith

theorem upleft (hd : Hyp d) (v : ℂ) (ρ : M.Ty P) :
    Pj d.κ ρ * d.QQ v 0 0 * Pj d.κ ρ = M.wC P ρ v • (d.L.GGi * Pj d.κ ρ) +
      M.xC P ρ v • (d.L.GG * d.L.m0 v * d.L.l0 v * Pj d.κ ρ) := by
  have cg : ∀ f, Commute (d.κ f) d.L.GG := fun f => (hd.kc f).2.2.2.2.1
  have cgi : ∀ f, Commute (d.κ f) d.L.GGi := fun f => (hd.kc f).2.2.2.2.2
  have cm : ∀ (f : M.Ty P → ℂ) (w : ℂ), Commute (d.κ f) (d.L.m0 w) := by
    intro f w
    unfold Formalism.FourierDecayAlt.R.LevelData.m0
    exact (hd.kc f).2.1.neg_right.sub_right ((Algebra.commute_algebraMap_right _ _).mul_right
      ((hd.kc f).2.2.1.mul_right (hd.kc f).2.2.2.2.2))
  have cl : ∀ (f : M.Ty P → ℂ) (w : ℂ), Commute (d.κ f) (d.L.l0 w) := by
    intro f w
    unfold Formalism.FourierDecayAlt.R.LevelData.l0
    exact (hd.kc f).1.neg_right.sub_right ((Algebra.commute_algebraMap_right _ _).mul_right
      ((hd.kc f).2.2.2.1.mul_right (hd.kc f).2.2.2.2.2))
  have pp : Pj d.κ ρ * Pj d.κ ρ = Pj d.κ ρ := by rw [pjpj, if_pos rfl]
  have noS : ∀ m ∈ Icc 1 (P.k - 1), Pj d.κ ρ * d.SS m * Pj d.κ ρ = 0 := by
    intro m hm
    refine pSp_zero hd (fun hu => ?_)
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.1 hm
    have hlt : m - 1 < P.k - 1 := by omega
    have a := hu ⟨m - 1, hlt⟩
    simp only at a
    rw [if_pos (by omega)] at a
    omega
  have noSs : ∀ m ∈ Icc 1 (P.k - 1), Pj d.κ ρ * star (d.SS m) * Pj d.κ ρ = 0 := by
    intro m hm
    have := congrArg star (noS m hm)
    rwa [star_mul, star_mul, pj_star hd, star_zero, ← mul_assoc] at this
  have T1 : Pj d.κ ρ * (d.L.GGi * (d.κ fun ρ => M.wC P ρ v)) * Pj d.κ ρ = M.wC P ρ v • (d.L.GGi * Pj d.κ ρ) := by
    have c : Commute (Pj d.κ ρ) d.L.GGi := by rw [pj_eq]; exact cgi _
    rw [← mul_assoc, c.eq, mul_assoc d.L.GGi, pjk, mul_smul_comm, smul_mul_assoc, mul_assoc, pp]
  have T2 : Pj d.κ ρ * (d.L.GG * d.x v * d.L.m0 v * d.L.l0 v) * Pj d.κ ρ
      = M.xC P ρ v • (d.L.GG * d.L.m0 v * d.L.l0 v * Pj d.κ ρ) := by
    have e : d.L.GG * d.x v * d.L.m0 v * d.L.l0 v = (d.L.GG * d.L.m0 v * d.L.l0 v) * d.x v := by
      unfold Formalism.FourierDecayAlt.Q.NFData.x
      have c1 : Commute (d.κ fun ρ => M.xC P ρ v) (d.L.m0 v * d.L.l0 v) := (cm _ v).mul_right (cl _ v)
      calc d.L.GG * (d.κ fun ρ => M.xC P ρ v) * d.L.m0 v * d.L.l0 v
          = d.L.GG * ((d.κ fun ρ => M.xC P ρ v) * (d.L.m0 v * d.L.l0 v)) := by simp only [mul_assoc]
        _ = _ := by rw [c1.eq]; simp only [mul_assoc]
    have c : Commute (Pj d.κ ρ) (d.L.GG * d.L.m0 v * d.L.l0 v) := by
      rw [pj_eq]; exact ((cg _).mul_right (cm _ v)).mul_right (cl _ v)
    have xp : d.x v * Pj d.κ ρ = M.xC P ρ v • Pj d.κ ρ := by
      unfold Formalism.FourierDecayAlt.Q.NFData.x; rw [kpj]
    rw [e]
    calc Pj d.κ ρ * (d.L.GG * d.L.m0 v * d.L.l0 v * d.x v) * Pj d.κ ρ
        = (Pj d.κ ρ * (d.L.GG * d.L.m0 v * d.L.l0 v)) * (d.x v * Pj d.κ ρ) := by simp only [mul_assoc]
      _ = _ := by rw [c.eq, xp, mul_smul_comm, mul_assoc, pp]
  have T3 : Pj d.κ ρ * (d.L.GG * d.L.m0 v * d.L.GGi * d.weightedSumBis v) * Pj d.κ ρ = 0 := by
    have c : Commute (Pj d.κ ρ) (d.L.GG * d.L.m0 v * d.L.GGi) := by
      rw [pj_eq]; exact ((cg _).mul_right (cm _ v)).mul_right (cgi _)
    have z : Pj d.κ ρ * d.weightedSumBis v * Pj d.κ ρ = 0 := by
      unfold Formalism.FourierDecayAlt.Q.NFData.weightedSumBis
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero (fun m hm => ?_)
      rw [mul_assoc, mul_assoc, kpj, mul_smul_comm, mul_smul_comm, ← mul_assoc, noS m hm, smul_zero]
    calc Pj d.κ ρ * (d.L.GG * d.L.m0 v * d.L.GGi * d.weightedSumBis v) * Pj d.κ ρ
        = (Pj d.κ ρ * (d.L.GG * d.L.m0 v * d.L.GGi)) * d.weightedSumBis v * Pj d.κ ρ := by simp only [mul_assoc]
      _ = (d.L.GG * d.L.m0 v * d.L.GGi) * (Pj d.κ ρ * d.weightedSumBis v * Pj d.κ ρ) := by rw [c.eq]; simp only [mul_assoc]
      _ = 0 := by rw [z, mul_zero]
  have T4 : Pj d.κ ρ * (d.S12 v * d.L.l0 v) * Pj d.κ ρ = 0 := by
    have c : Commute (Pj d.κ ρ) (d.L.l0 v) := by rw [pj_eq]; exact cl _ v
    have z : Pj d.κ ρ * d.S12 v * Pj d.κ ρ = 0 := by
      unfold Formalism.FourierDecayAlt.Q.NFData.S12
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero (fun m hm => ?_)
      rw [← mul_assoc, pjk, smul_mul_assoc, smul_mul_assoc, noSs m hm, smul_zero]
    calc Pj d.κ ρ * (d.S12 v * d.L.l0 v) * Pj d.κ ρ = Pj d.κ ρ * d.S12 v * (d.L.l0 v * Pj d.κ ρ) := by simp only [mul_assoc]
      _ = (Pj d.κ ρ * d.S12 v * Pj d.κ ρ) * d.L.l0 v := by rw [← c.eq]; simp only [mul_assoc]
      _ = 0 := by rw [z, zero_mul]
  have T5 : Pj d.κ ρ * (d.L.GGi * d.S4 v) * Pj d.κ ρ = 0 := by
    have c : Commute (Pj d.κ ρ) d.L.GGi := by rw [pj_eq]; exact cgi _
    have z : Pj d.κ ρ * d.S4 v * Pj d.κ ρ = 0 := by
      unfold Formalism.FourierDecayAlt.Q.NFData.S4
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero (fun l hl => ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hne : l ≠ j := (Finset.ne_of_mem_erase hj).symm
      have h := t1221 hd ρ l j hl 1 (fun σ => M.xEx P {l, j} σ v)
      rw [if_neg hne, map_one, one_mul] at h
      rw [mul_assoc (star (d.SS l))]
      exact h
    calc Pj d.κ ρ * (d.L.GGi * d.S4 v) * Pj d.κ ρ = (Pj d.κ ρ * d.L.GGi) * d.S4 v * Pj d.κ ρ := by simp only [mul_assoc]
      _ = d.L.GGi * (Pj d.κ ρ * d.S4 v * Pj d.κ ρ) := by rw [c.eq]; simp only [mul_assoc]
      _ = 0 := by rw [z, mul_zero]
  have eq00 : d.QQ v 0 0 = d.L.GGi * (d.κ fun ρ => M.wC P ρ v) + d.L.GG * d.x v * d.L.m0 v * d.L.l0 v +
      d.L.GG * d.L.m0 v * d.L.GGi * d.weightedSumBis v + d.S12 v * d.L.l0 v + d.L.GGi * d.S4 v := rfl
  rw [eq00]
  simp only [mul_add, add_mul]
  try simp only [mul_add, add_mul] at T1 T2 T3 T4 T5
  rw [T1, T2, T3, T4, T5, add_zero, add_zero, add_zero]
end Aux
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
theorem _root_.solution (u v : ℂ) (ρ : M.Ty P) :
    Pj d.κ ρ * (d.QQ u 1 1 * d.QQ v 0 0) * Pj d.κ ρ = (M.xC P ρ u * M.wC P ρ v) • Pj d.κ ρ +
      (M.xC P ρ u * M.xC P ρ v) • (d.L.GG * d.L.GG * (d.L.m0 v * d.L.l0 v) * Pj d.κ ρ)  := by
  have cg : ∀ f, Commute (d.κ f) d.L.GG := fun f => (hd.kc f).2.2.2.2.1
  have q11 : d.QQ u 1 1 = d.L.GG * d.x u := rfl
  have cP : Commute (Pj d.κ ρ) d.L.GG := by rw [Aux.pj_eq]; exact cg _
  have e1 : Pj d.κ ρ * (d.QQ u 1 1 * d.QQ v 0 0) * Pj d.κ ρ
      = M.xC P ρ u • (d.L.GG * (Pj d.κ ρ * d.QQ v 0 0 * Pj d.κ ρ)) := by
    have px : Pj d.κ ρ * d.x u = M.xC P ρ u • Pj d.κ ρ := by
      unfold Formalism.FourierDecayAlt.Q.NFData.x; rw [Aux.pjk]
    have c : Pj d.κ ρ * d.L.GG = d.L.GG * Pj d.κ ρ := cP.eq
    have cx : Commute (d.x u) d.L.GG := cg _
    rw [q11, ← cx.eq]
    calc Pj d.κ ρ * (d.x u * d.L.GG * d.QQ v 0 0) * Pj d.κ ρ
        = (Pj d.κ ρ * d.x u) * d.L.GG * d.QQ v 0 0 * Pj d.κ ρ := by simp only [mul_assoc]
      _ = M.xC P ρ u • (Pj d.κ ρ * d.L.GG * d.QQ v 0 0 * Pj d.κ ρ) := by rw [px]; simp only [smul_mul_assoc]
      _ = _ := by rw [c]; simp only [mul_assoc]
  rw [e1, Aux.upleft hd, mul_add, mul_smul_comm, mul_smul_comm, smul_add, smul_smul, smul_smul]
  have g1 : d.L.GG * (d.L.GGi * Pj d.κ ρ) = Pj d.κ ρ := by rw [← mul_assoc, d.L.GG_GGi, one_mul]
  have g2 : d.L.GG * (d.L.GG * d.L.m0 v * d.L.l0 v * Pj d.κ ρ)
      = d.L.GG * d.L.GG * (d.L.m0 v * d.L.l0 v) * Pj d.κ ρ := by simp only [mul_assoc]
  rw [g1, g2]

