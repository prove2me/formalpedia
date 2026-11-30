-- Prove2me | Definitions.hex_72.hex_de.Def_GevreyGibbsSep_QLibAlg
-- name    : GevreyGibbsSep_QLibAlg
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T13:32:18.049923+00:00
-- url     : https://prove2.me/theorems/72de1cd3-97a4-589c-bbb6-4f6396df34aa
-- title:
--   The global quantum sampler and its per-instance analysis
-- statement:
--   The full quantum algorithm: copies indexed by (offset level $\kappa$ descending, round, Grover depth $2^l-1$), all copies run in parallel, post-processing outputs the jittered cell of the first successful copy.
--
--   The output law equals $\sum_w\prod_c|\varphi_c(w_c)|^2\,\mathrm{firstSucc}(w)$, with query count $\le K_cR\,2^{L+2}M$. Per instance, if the quadrature values satisfy $Q_i\le\log\alpha+\eta$, $-Q_i\le\log\alpha+\eta$ and $Q_i-Q_j\le\log\alpha+2\eta$, then for every set $S$ the output probability differs from $\pi(S)$ by at most $|\text{grid}(S)-\pi(S)|+2^{-R}$.
-- source:
--   arXiv:2608.24527, Provable Quantum-Classical Separation for Continuous Gibbs Sampling (STOC 2027 paper 68), Theorem 2 / Eq. (8): quantum upper bound via Grover-amplified rejection sampling; supporting library for the child theorem GevreyGibbsSep.quantum_upper_bound

import Definitions.hex_6a.hex_b4.Def_GevreyGibbsSep_QLibCopy
import Definitions.hex_ff.hex_24.Def_GevreyGibbsSep_QLibGrid
import Definitions.hex_fb.hex_c6.Def_GevreyGibbsSep_QLibAux


section
open MeasureTheory
open scoped ENNReal

namespace GevreyGibbsSep.QA

open GevreyGibbsSep.QI GevreyGibbsSep.QC GevreyGibbsSep.QG

variable {d G M : ℕ}

def slotA {Kc R L : ℕ} (c : Fin (Kc * (R * (L + 1)))) : Fin Kc := (finProdFinEquiv.symm c).1

def slotL {Kc R L : ℕ} (c : Fin (Kc * (R * (L + 1)))) : Fin (L + 1) :=
  (finProdFinEquiv.symm (finProdFinEquiv.symm c).2).2

theorem slotA_idx {Kc R L : ℕ} (a : Fin Kc) (r : Fin R) (l : Fin (L + 1)) :
    slotA (idx a r l) = a := by simp [slotA, idx]
theorem slotL_idx {Kc R L : ℕ} (a : Fin Kc) (r : Fin R) (l : Fin (L + 1)) :
    slotL (idx a r l) = l := by simp [slotL, idx]

theorem slotA_le {Kc R L : ℕ} (c : Fin (Kc * (R * (L + 1)))) (a : ℕ)
    (hc : c.val < (a + 1) * (R * (L + 1))) : (slotA c).val ≤ a := by
  have h := finProdFinEquiv_apply_val (finProdFinEquiv.symm c)
  rw [Equiv.apply_symm_apply] at h
  unfold slotA
  by_contra hne
  push Not at hne
  have h1 : (R * (L + 1)) * (a + 1) ≤ (R * (L + 1)) * (finProdFinEquiv.symm c).1.val :=
    Nat.mul_le_mul_left _ hne
  have h2 : (a + 1) * (R * (L + 1)) = (R * (L + 1)) * (a + 1) := Nat.mul_comm _ _
  omega

noncomputable def ampK (Qv : (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ) (κ : ℕ) :
    (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ := fun i arr => ampl (Qv i arr) κ

theorem ampK_mem (Qv : (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ) (κ : ℕ) :
    ∀ i a, 0 ≤ ampK Qv κ i a ∧ ampK Qv κ i a ≤ 1 := by
  intro i a
  have := ampl_mem (Qv i a) κ
  exact ⟨this.1, by unfold ampK; linarith [this.2]⟩

def kap {Kc R L : ℕ} (c : Fin (Kc * (R * (L + 1)))) : ℕ := Kc - 1 - (slotA c).val

def jdep {Kc R L : ℕ} (c : Fin (Kc * (R * (L + 1)))) : ℕ := 2 ^ (slotL c).val - 1

noncomputable def copyF (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ))
    (Qv : (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ) {Kc R L : ℕ}
    (c : Fin (Kc * (R * (L + 1)))) (E : (Fin d → ℝ) → ℝ) :
    QH d (W1 d G M) ≃ₗᵢ[ℂ] QH d (W1 d G M) :=
  (AE q (ampK Qv (kap c)) (ampK_mem Qv (kap c)) E).trans
    (ltpow (groverIter (AE q (ampK Qv (kap c)) (ampK_mem Qv (kap c)) E) (startS d G M)
      (suppSub (goodP (d := d) (G := G) (M := M)))) (jdep c))

noncomputable def outC (hG : 1 ≤ G) (z : Reg d G M) : ProbabilityMeasure (Torus d) :=
  QT.jitter d G hG z.2.2.1

noncomputable def garbC (hG : 1 ≤ G) : ProbabilityMeasure (Torus d) :=
  QT.jitter d G hG (fun _ => ⟨0, hG⟩)

open Classical in
noncomputable def postG (hG : 1 ≤ G) {C : ℕ} (z : QReg d (Fin C → Reg d G M)) :
    ProbabilityMeasure (Torus d) :=
  firstSucc (goodP (d := d) (G := G) (M := M)) (outC hG) (garbC hG) z.2.2

def Ttot (M Kc R L : ℕ) : ℕ :=
  ((List.finRange (Kc * (R * (L + 1)))).map (fun c => M + jdep c * (2 * M))).sum

theorem Ttot_le (M Kc R L : ℕ) : Ttot M Kc R L ≤ Kc * R * 2 ^ (L + 2) * M := by
  unfold Ttot
  rw [← Fin.sum_univ_def]

  rw [← (finProdFinEquiv (m := Kc) (n := R * (L + 1))).sum_comp]
  rw [Fintype.sum_prod_type]
  have inner : ∀ a : Fin Kc, ∑ y : Fin (R * (L + 1)),
      (M + jdep (finProdFinEquiv (a, y)) * (2 * M)) ≤ R * (2 ^ (L + 2) * M) := by
    intro a
    rw [← (finProdFinEquiv (m := R) (n := L + 1)).sum_comp, Fintype.sum_prod_type]
    have : ∀ r : Fin R, ∑ l : Fin (L + 1),
        (M + jdep (finProdFinEquiv (a, finProdFinEquiv (r, l)) : Fin (Kc * (R * (L + 1)))) * (2 * M))
          ≤ 2 ^ (L + 2) * M := by
      intro r
      have e : ∀ l : Fin (L + 1), jdep (finProdFinEquiv (a, finProdFinEquiv (r, l)) :
          Fin (Kc * (R * (L + 1)))) = 2 ^ l.val - 1 := by
        intro l; unfold jdep; rw [show (finProdFinEquiv (a, finProdFinEquiv (r, l)) :
          Fin (Kc * (R * (L + 1)))) = idx a r l from rfl, slotL_idx]
      simp only [e]
      have hb : ∀ l : Fin (L + 1), M + (2 ^ l.val - 1) * (2 * M) ≤ 2 ^ (l.val + 1) * M := by
        intro l
        have : 1 ≤ 2 ^ l.val := Nat.one_le_two_pow
        rw [Nat.sub_mul, pow_succ]
        have h2 : 1 * (2 * M) ≤ 2 ^ l.val * (2 * M) := Nat.mul_le_mul_right _ this
        have : 2 ^ l.val * 2 * M = 2 ^ l.val * (2 * M) := by ring
        omega
      calc ∑ l : Fin (L + 1), (M + (2 ^ l.val - 1) * (2 * M))
          ≤ ∑ l : Fin (L + 1), 2 ^ (l.val + 1) * M := Finset.sum_le_sum (fun l _ => hb l)
        _ = (∑ l ∈ Finset.range (L + 1), 2 ^ (l + 1)) * M := by
            rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun l => 2 ^ (l + 1))]
        _ ≤ 2 ^ (L + 2) * M := by
            apply Nat.mul_le_mul_right
            have : ∀ N, ∑ l ∈ Finset.range N, 2 ^ (l + 1) + 2 = 2 ^ (N + 1) := by
              intro N; induction N with
              | zero => simp
              | succ N ih => rw [Finset.sum_range_succ]; rw [pow_succ 2 (N + 1)]; omega
            have := this (L + 1); rw [show L + 1 + 1 = L + 2 from rfl] at this; omega
    calc _ ≤ ∑ _r : Fin R, 2 ^ (L + 2) * M := Finset.sum_le_sum (fun r _ => this r)
      _ = R * (2 ^ (L + 2) * M) := by simp
  calc _ ≤ ∑ _a : Fin Kc, R * (2 ^ (L + 2) * M) := Finset.sum_le_sum (fun a _ => inner a)
    _ = Kc * R * 2 ^ (L + 2) * M := by simp; ring

theorem copyF_realizes' (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ))
    (Qv : ℝ → (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ) (β : ℝ) {Kc R L : ℕ}
    (c : Fin (Kc * (R * (L + 1)))) :
    Realizes (M + jdep c * (2 * M)) (fun E => copyF q (Qv β) c E) :=
  copyF_realizes q (ampK (Qv β) (kap c)) (ampK_mem (Qv β) (kap c)) (jdep c)

theorem global_alg (hG : 1 ≤ G) (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ))
    (Qv : ℝ → (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ) (Kc R L : ℕ) :
    ∃ A : ℝ → FirstOrderQAlg d (Fin (Kc * (R * (L + 1))) → Reg d G M) (Ttot M Kc R L),
      ∀ β E (S : Set (Torus d)), MeasurableSet S →
        qOutputLaw (A β) E S = ∑' w : Fin (Kc * (R * (L + 1))) → Reg d G M,
          (∏ c, ENNReal.ofReal (‖(copyState q (ampK (Qv β) (kap c)) (ampK_mem (Qv β) (kap c))
              (jdep c) E : Reg d G M → ℂ) (w c)‖ ^ 2)) *
            ((firstSucc (goodP (d := d) (G := G) (M := M)) (outC hG) (garbC hG) w :
              ProbabilityMeasure (Torus d)) : Measure (Torus d)) S := by
  classical
  set C := Kc * (R * (L + 1))
  have hR : ∀ β : ℝ, Realizes (W := Fin C → Reg d G M) (Ttot M Kc R L)
      (fun E => globL (fun c => copyF q (Qv β) c E) (List.finRange C)) := fun β =>
    globL_realizes (fun c E => copyF q (Qv β) c E) (fun c => M + jdep c * (2 * M))
      (fun c => copyF_realizes' q Qv β c) (List.finRange C)
  have hs : ‖prodAll (fun _ : Fin C => startS d G M)‖ = 1 :=
    norm_prodAll _ (fun _ => norm_startS hG)
  choose A hApost hAfin using fun β : ℝ =>
    (hR β).toAlg (prodAll (fun _ : Fin C => startS d G M)) hs (postG hG (M := M) (C := C))
  refine ⟨A, fun β E S hS => ?_⟩
  have hfin : finalState (A β) E = prodAll (fun c => copyState q (ampK (Qv β) (kap c))
      (ampK_mem (Qv β) (kap c)) (jdep c) E) := by
    rw [hAfin β E, globL_full]
    congr 1; funext c
    exact copyF_start q _ _ (jdep c) E
  rw [qOutputLaw_prodAll (A β) E _ (fun c => norm_copyState hG q _ _ _ E) hfin
    (fun w => firstSucc (goodP (d := d) (G := G) (M := M)) (outC hG) (garbC hG) w)
    (fun z => by rw [hApost β]; rfl) S hS]

end GevreyGibbsSep.QA
end

section
open MeasureTheory
open scoped ENNReal

namespace GevreyGibbsSep.QA

open GevreyGibbsSep.QI GevreyGibbsSep.QC GevreyGibbsSep.QG

variable {d G M : ℕ}

theorem sumExp_pos' (hG : 1 ≤ G) (Q : (Fin d → Fin G) → ℝ) : 0 < ∑ i, Real.exp (-Q i) :=
  Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨fun _ => ⟨0, hG⟩, Finset.mem_univ _⟩

theorem gridLaw_apply' (hG : 1 ≤ G) (Q : (Fin d → Fin G) → ℝ) (S : Set (Torus d)) :
    QT.gridLaw d G hG Q S = ∑ i, ENNReal.ofReal (Real.exp (-Q i) / ∑ i', Real.exp (-Q i')) *
      (QT.jitter d G hG i : Measure (Torus d)) S := by
  simp [QT.gridLaw, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]

theorem gridLaw_prob (hG : 1 ≤ G) (Q : (Fin d → Fin G) → ℝ) :
    IsProbabilityMeasure (QT.gridLaw d G hG Q) := by
  constructor
  rw [gridLaw_apply']
  simp only [measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), ← Finset.sum_div,
    div_self (sumExp_pos' hG Q).ne', ENNReal.ofReal_one]

theorem card_grid (d G : ℕ) : (Fintype.card (Fin d → Fin G) : ℝ) = (G : ℝ) ^ d := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; ring

theorem inst_bound (hG : 1 ≤ G) (q : Fin M → (Fin d → Fin G) → (Fin d → ℝ))
    (Qv' : (Fin d → Fin G) → (Fin M → (Fin d → ℝ)) → ℝ) (Kc R L : ℕ) (E : (Fin d → ℝ) → ℝ)
    (π : Measure (Torus d)) [IsProbabilityMeasure π]
    (α η : ℝ) (hα : 1 ≤ α) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hup : ∀ i, Qv' i (arrE q E i) ≤ Real.log α + η)
    (hlow : ∀ i, -Qv' i (arrE q E i) ≤ Real.log α + η)
    (hspread : ∀ i j, Qv' i (arrE q E i) - Qv' j (arrE q E j) ≤ Real.log α + 2 * η)
    (hKc : ⌈Real.log α⌉₊ + 2 ≤ Kc) (hL : 1 + 4 * Real.sqrt α ≤ 2 ^ (L + 1))
    (S : Set (Torus d)) :
    |(∑' w : Fin (Kc * (R * (L + 1))) → Reg d G M,
          (∏ c, ENNReal.ofReal (‖(copyState q (ampK Qv' (kap c)) (ampK_mem Qv' (kap c))
              (jdep c) E : Reg d G M → ℂ) (w c)‖ ^ 2)) *
            ((firstSucc (goodP (d := d) (G := G) (M := M)) (outC hG) (garbC hG) w :
              ProbabilityMeasure (Torus d)) : Measure (Torus d)) S).toReal - (π S).toReal|
      ≤ |(QT.gridLaw d G hG (fun i => Qv' i (arrE q E i)) S).toReal - (π S).toReal|
        + (1 / 2 : ℝ) ^ R := by
  classical
  set Qg : (Fin d → Fin G) → ℝ := fun i => Qv' i (arrE q E i) with hQg
  haveI := gridLaw_prob hG Qg
  set m : Fin (Kc * (R * (L + 1))) → Reg d G M → ℝ≥0∞ := fun c z =>
    ENNReal.ofReal (‖(copyState q (ampK Qv' (kap c)) (ampK_mem Qv' (kap c))
              (jdep c) E : Reg d G M → ℂ) z‖ ^ 2) with hm_def
  have hm : ∀ c, ∑' z, m c z = 1 := by
    intro c
    simp only [hm_def]
    rw [ennsum_eq, norm_copyState hG]; simp

  set κs := kstar Qg with hκs_def
  have hlogα : 0 ≤ Real.log α := Real.log_nonneg hα
  have hκs : κs + 1 ≤ Kc := by
    have h1 := kstar_upper Qg (Real.log α + η) hlow
    rw [max_eq_right (by linarith)] at h1
    have h2 := Nat.le_ceil (Real.log α)
    have h3 : (κs : ℝ) < (⌈Real.log α⌉₊ : ℝ) + 2 := by linarith
    have h4 : κs < ⌈Real.log α⌉₊ + 2 := by exact_mod_cast h3
    omega
  set astar : Fin Kc := ⟨Kc - 1 - κs, by omega⟩ with hastar
  set c₀ := (astar.val + 1) * (R * (L + 1)) with hc₀
  have hc₀C : c₀ ≤ Kc * (R * (L + 1)) := Nat.mul_le_mul_right _ (by simp [hastar]; omega)
  have hex : ∀ κ : ℕ, κs ≤ κ → ∀ i, 0 ≤ Qg i + κ := fun κ hκ i => kstar_spec Qg κ hκ i

  have hgood : ∀ c : Fin (Kc * (R * (L + 1))), c.val < c₀ →
      (∑' z, if goodP z then m c z * ((outC hG z : ProbabilityMeasure (Torus d)) : Measure (Torus d)) S else 0)
        = (∑' z, if goodP z then m c z else 0) * QT.gridLaw d G hG Qg S := by
    intro c hc
    have hsl := slotA_le c astar.val hc
    have hk : κs ≤ kap c := by
      unfold kap; simp only [hastar] at hsl; omega
    have hpos : 0 < ∑ i, ampK Qv' (kap c) i (arrE q E i) := by
      apply Finset.sum_pos (fun i _ => ?_) ⟨fun _ => ⟨0, hG⟩, Finset.mem_univ _⟩
      show 0 < ampl (Qg i) (kap c)
      rw [ampl_exact _ _ (hex _ hk i)]; positivity
    have e1 := copy_good_law_measure hG q (ampK Qv' (kap c)) (ampK_mem Qv' (kap c)) (jdep c) E
      (QT.jitter d G hG) S hpos
    have e2 := copy_good_mass hG q (ampK Qv' (kap c)) (ampK_mem Qv' (kap c)) (jdep c) E
    simp only [hm_def, outC]
    rw [e1, e2, gridLaw_apply']
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    exact ampl_ratio Qg (kap c) (hex _ hk) i
  have htv := firstSucc_tv (goodP (d := d) (G := G) (M := M)) (outC hG) (garbC hG) m hm S c₀ hc₀C
    (QT.gridLaw d G hG Qg) π hgood
  refine le_trans htv (add_le_add_right ?_ _)

  set P : Fin (Kc * (R * (L + 1))) → ℝ := fun c => (∑' z, if goodP z then m c z else 0).toReal
    with hPdef
  have hPval : ∀ c, P c = Real.sin ((2 * (jdep c : ℕ) + 1) * Real.arcsin (Real.sqrt
      (pSucc q (ampK Qv' (kap c)) E))) ^ 2 := by
    intro c
    simp only [hPdef, hm_def]
    rw [copy_good_mass hG, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hP : ∀ c, 0 ≤ P c ∧ P c ≤ 1 := by
    intro c; rw [hPval]; exact ⟨sq_nonneg _, Real.sin_sq_le_one _⟩

  set p := pSucc q (ampK Qv' κs) E with hp
  have hGd : (0 : ℝ) < (G : ℝ) ^ d := by
    have : (0 : ℝ) < G := by exact_mod_cast hG
    positivity
  have hp2 : p ≤ 1 / 2 := by
    rw [hp, pSucc, div_le_iff₀ hGd]
    calc ∑ i, ampK Qv' κs i (arrE q E i) ≤ ∑ _i : Fin d → Fin G, (1 / 2 : ℝ) :=
          Finset.sum_le_sum (fun i _ => (ampl_mem _ _).2)
      _ = 1 / 2 * (G : ℝ) ^ d := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_grid]; ring
  have hp1 : 1 / (2 * Real.exp (1 + 2 * η) * α) ≤ p := by
    have hlow1 : ∀ i, 1 / (2 * Real.exp (1 + 2 * η) * α) ≤ ampK Qv' κs i (arrE q E i) := by
      intro i
      have hD := kstar_top Qg (Real.log α + η) (by linarith) (Real.log α + 2 * η) hup hspread
        (by linarith) i
      have := ampl_lower (Qg i) κs (Real.log α + 2 * η + 1) (hex κs le_rfl i) (by linarith)
      have e : (1 / 2) * Real.exp (-(Real.log α + 2 * η + 1)) = 1 / (2 * Real.exp (1 + 2 * η) * α) := by
        rw [show -(Real.log α + 2 * η + 1) = -(Real.log α + (1 + 2 * η)) by ring, Real.exp_neg,
          Real.exp_add, Real.exp_log (by linarith)]
        field_simp
      rw [← e]; exact this
    rw [hp, pSucc, le_div_iff₀ hGd]
    calc 1 / (2 * Real.exp (1 + 2 * η) * α) * (G : ℝ) ^ d
        = ∑ _i : Fin d → Fin G, 1 / (2 * Real.exp (1 + 2 * η) * α) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_grid]; ring
      _ ≤ ∑ i, ampK Qv' κs i (arrE q E i) := Finset.sum_le_sum (fun i _ => hlow1 i)
  obtain ⟨hθ0, hθ4, hθL⟩ := theta_bounds p α η hα hη0 hη hp1 hp2 L hL
  have hblock : ∀ r : Fin R, ∃ l : Fin (L + 1), 1 / 2 ≤ P (idx astar r l) := by
    intro r
    obtain ⟨l, hlL, hl⟩ := schedule _ hθ0 hθ4 L hθL
    let l' : Fin (L + 1) := ⟨l, Nat.lt_succ_of_le hlL⟩
    refine ⟨l', ?_⟩
    rw [hPval]
    have hk : kap (idx astar r l') = κs := by
      unfold kap; rw [slotA_idx]; simp only [hastar]; omega
    have hj : jdep (idx astar r l') = 2 ^ l - 1 := by
      unfold jdep; rw [slotL_idx]
    rw [hk, hj]
    exact hl
  exact prod_block_bound P hP astar hblock

end GevreyGibbsSep.QA
end


