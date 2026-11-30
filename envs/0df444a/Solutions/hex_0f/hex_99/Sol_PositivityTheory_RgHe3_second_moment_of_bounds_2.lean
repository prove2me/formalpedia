-- Prove2me | solution 2 for PositivityTheory.RgHe3.second_moment_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T16:20:01.075413+00:00
-- url     : https://prove2.me/submissions/3f052988-3878-4a31-9cdb-0bafc8e4ee4f

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_27.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_KhwLowKSubRootEqZero
import Definitions.hex_8b.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_TraceSingleMoments_SecondMomentOfBounds
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
set_option maxHeartbeats 1600000
open Mom2Aux
theorem nsq_add_aux {m : ℕ} (x y : Fin m → ℝ) :
    ReciprocityTheory.ChartRestriction.DS.nsq (x + y) =
      ReciprocityTheory.ChartRestriction.DS.nsq x + 2 * ReciprocityTheory.ChartRestriction.DS.dot x y +
        ReciprocityTheory.ChartRestriction.DS.nsq y := by
  simp only [ReciprocityTheory.ChartRestriction.DS.nsq, ReciprocityTheory.ChartRestriction.DS.dot,
    Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem dot_add_smul_aux {m : ℕ} (x y z : Fin m → ℝ) (t : ℝ) :
    ReciprocityTheory.ChartRestriction.DS.dot (x + t • y) z =
      ReciprocityTheory.ChartRestriction.DS.dot x z + t * ReciprocityTheory.ChartRestriction.DS.dot y z := by
  simp only [ReciprocityTheory.ChartRestriction.DS.dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem actM_single_aux {m : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
    (E : Fin m → Fin m → Module.End ℂ M) (i j : Fin m) :
    ReciprocityTheory.ChartRestriction.DS.actM E (Matrix.single i j 1) = E i j := by
  unfold ReciprocityTheory.ChartRestriction.DS.actM
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Matrix.single_apply, Ne.symm hb]
  · simp
  · intro a _ ha; refine Finset.sum_eq_zero fun b _ => ?_; simp [Matrix.single_apply, Ne.symm ha]
  · simp

theorem trace_dg_aux {m : ℕ} (d : Fin m → ℝ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    (dg d * Z).trace = ∑ c, (d c : ℂ) * Z c c := by
  simp [Matrix.trace, dg, Matrix.diagonal_mul]

theorem blk0_single_aux {m : ℕ} (e : Fin m ⊕ Unit ≃ Fin (m + 1)) (a b : Fin m) :
    blk0 e (Matrix.single a b 1) = Matrix.single (e (Sum.inl a)) (e (Sum.inl b)) 1 := by
  ext i j
  obtain ⟨i', rfl⟩ := e.surjective i
  obtain ⟨j', rfl⟩ := e.surjective j
  simp only [blk0, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.single_apply, e.injective.eq_iff]
  rcases i' with i' | i' <;> rcases j' with j' | j' <;> simp [Matrix.fromBlocks, Matrix.single_apply]
theorem solution : RootBd → MatBd → AdEq → Mom2 := by
  intro hRB hMB hAd n ε e lam d d' g hov
  classical
  set lam' : Fin (n + 1) → ℝ := lam + rhoN ε - rhoC ε with hlam'
  let Z : Fin n → Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun a b =>
    um g⁻¹ * blk0 e (Matrix.single a b 1) * um g
  let S : Fin n → Fin n → ℝ := fun a b => ∑ i, ∑ j, ‖Z a b i j‖
  let B : Fin n → Fin n → ℂ := fun a b => ∑ c, Z a b c c * (lam' c : ℂ)
  set Q : ℝ := (∑ i, ∑ j, (|lam' i - lam' j| + |d i - d j|)) + |2 * dot lam (rhoN ε)| +
    |2 * dot d (rhoN ε)| + |nsq (rhoN ε) - nsq (rhoC ε) + nsq (rho (n + 1))| with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set C : ℝ := (∑ a, ∑ b, (2 * S a b ^ 2 * Q + 2 * ‖B a b‖ ^ 2)) + 1 with hC
  have hC0 : 0 < C := by
    have : 0 ≤ ∑ a, ∑ b, (2 * S a b ^ 2 * Q + 2 * ‖B a b‖ ^ 2) := by positivity
    linarith
  refine ⟨C, hC0, fun t ht H _ _ _ π hπ v hv1 hKHW hcas => ?_⟩
  have ht0 : 0 ≤ t := by linarith
  have hDer : IsDerivedOn ε π (smD ε π) (smE ε π) :=
    ((exists_smoothDerived ε π).choose_spec.choose_spec.2 hπ).2
  have hGl := hDer.glRep
  have hIU := ReciprocityTheory.ChartRestriction.DS.isInfUnitary_of_isDerivedOn hπ hDer
  set Λ := lowK ε (lam + t • d) with hΛ
  have hΛc : ∀ c, Λ c = lam' c + t * d c := by
    intro c; simp only [hΛ, hlam', lowK, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hRBv := hRB (n + 1) ε (smD ε π) (smE ε π) hGl hIU Λ (casVal (lam + t • d)) v hKHW hcas
  have hfac : ∀ a b, |Λ a - Λ b| + |casValK ε Λ - casVal (lam + t • d)| ≤ Q * t := by
    intro a b
    have e1 : Λ a - Λ b = (lam' a - lam' b) + t * (d a - d b) := by rw [hΛc, hΛc]; ring
    have e2 : Λ + rhoC ε = (lam + t • d) + rhoN ε := by
      funext c; simp only [Pi.add_apply, hΛc, hlam', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have e3 : casValK ε Λ - casVal (lam + t • d) =
        2 * dot lam (rhoN ε) + t * (2 * dot d (rhoN ε)) + (nsq (rhoN ε) - nsq (rhoC ε) + nsq (rho (n + 1))) := by
      simp only [casValK, casVal]
      rw [e2, nsq_add_aux, dot_add_smul_aux]; ring
    have hP : |lam' a - lam' b| + |d a - d b| ≤ ∑ i, ∑ j, (|lam' i - lam' j| + |d i - d j|) := by
      have h1 : |lam' a - lam' b| + |d a - d b| ≤ ∑ j, (|lam' a - lam' j| + |d a - d j|) :=
        Finset.single_le_sum (f := fun j => |lam' a - lam' j| + |d a - d j|) (fun _ _ => by positivity)
          (Finset.mem_univ b)
      have h2 : ∑ j, (|lam' a - lam' j| + |d a - d j|) ≤ ∑ i, ∑ j, (|lam' i - lam' j| + |d i - d j|) :=
        Finset.single_le_sum (f := fun i => ∑ j, (|lam' i - lam' j| + |d i - d j|))
          (fun _ _ => by positivity) (Finset.mem_univ a)
      linarith
    rw [e1, e3]
    have a1 := abs_add_le (lam' a - lam' b) (t * (d a - d b))
    have a2 := abs_add_le (2 * dot lam (rhoN ε) + t * (2 * dot d (rhoN ε)))
      (nsq (rhoN ε) - nsq (rhoC ε) + nsq (rho (n + 1)))
    have a3 := abs_add_le (2 * dot lam (rhoN ε)) (t * (2 * dot d (rhoN ε)))
    rw [abs_mul t, abs_of_nonneg ht0] at a1
    rw [abs_mul t, abs_of_nonneg ht0] at a3
    have q0 : 0 ≤ ∑ i, ∑ j, (|lam' i - lam' j| + |d i - d j|) := by positivity
    have b1 : 0 ≤ |2 * dot lam (rhoN ε)| := abs_nonneg _
    have b2 : 0 ≤ |2 * dot d (rhoN ε)| := abs_nonneg _
    have b3 : 0 ≤ |nsq (rhoN ε) - nsq (rhoC ε) + nsq (rho (n + 1))| := abs_nonneg _
    have b4 : 0 ≤ |d a - d b| := abs_nonneg _
    have b5 : 0 ≤ |lam' a - lam' b| := abs_nonneg _
    rw [hQ]
    nlinarith [mul_le_mul_of_nonneg_left ht b1, mul_le_mul_of_nonneg_left ht b3,
      mul_le_mul_of_nonneg_left ht b5, mul_le_mul_of_nonneg_left ht q0,
      mul_le_mul_of_nonneg_left hP ht0]
  set A := Real.sqrt (Q * t) with hAdef
  have hA : ∀ a b, a ≠ b → ‖smE ε π a b v‖ ≤ A * ‖v‖ := by
    intro a b hab
    have h1 := hRBv a b hab
    rw [hv1, one_pow, mul_one] at h1
    rw [hv1, mul_one]
    exact Real.le_sqrt_of_sq_le (h1.trans (hfac a b))
  have hMBv := hMB (n + 1) ε (smD ε π) (smE ε π) hGl hIU Λ A v hKHW.1 (Real.sqrt_nonneg _) hA
  obtain ⟨T', hT'1, hT'2⟩ := hAd (n + 1) ε H π hπ (um g) g.2
  have hTn : ∀ w, ‖T' w‖ = ‖w‖ := fun w => by
    show ‖((T' w : smD ε π) : H)‖ = ‖(w : H)‖
    rw [hT'1]; exact hπ.2.1 _ g.2 _
  have hu : um g * um g⁻¹ = 1 := Units.mul_inv (g : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ˣ)
  have hu' : um g⁻¹ * um g = 1 := Units.inv_mul (g : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ˣ)
  have hinv : (um g)⁻¹ = um g⁻¹ := Matrix.inv_eq_right_inv hu
  refine ⟨T' v, by rw [hTn, hv1], ?_⟩
  have hterm : ∀ a b, ‖smE ε π (e (Sum.inl a)) (e (Sum.inl b)) (T' v) -
      (if a = b then ((t * d' a : ℝ) : ℂ) else 0) • T' v‖ ^ 2 ≤ (2 * S a b ^ 2 * Q + 2 * ‖B a b‖ ^ 2) * t := by
    intro a b
    have hconj : smE ε π (e (Sum.inl a)) (e (Sum.inl b)) (T' v) = T' (actM (smE ε π) (Z a b) v) := by
      have hZ : um g * Z a b * (um g)⁻¹ = Matrix.single (e (Sum.inl a)) (e (Sum.inl b)) 1 := by
        show um g * (um g⁻¹ * blk0 e (Matrix.single a b 1) * um g) * (um g)⁻¹ = _
        rw [hinv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul, Matrix.mul_assoc, hu,
          Matrix.mul_one, blk0_single_aux]
      rw [hT'2, hZ, actM_single_aux]
    have hdiag : (∑ c, Z a b c c * (Λ c : ℂ)) = B a b + (if a = b then ((t * d' a : ℝ) : ℂ) else 0) := by
      have hO := hov (Matrix.single a b 1)
      rw [trace_dg_aux, trace_dg_aux] at hO
      have hsd : ∑ c, (d' c : ℂ) * (Matrix.single a b (1 : ℂ)) c c = if a = b then (d' a : ℂ) else 0 := by
        split_ifs with h
        · subst h; rw [Finset.sum_eq_single a]
          · simp
          · intro c _ hc; rw [Matrix.single_apply, if_neg (fun h' => hc h'.1.symm), mul_zero]
          · simp
        · refine Finset.sum_eq_zero fun c _ => ?_
          rw [Matrix.single_apply, if_neg (fun h' => h (h'.1.trans h'.2.symm)), mul_zero]
      calc (∑ c, Z a b c c * (Λ c : ℂ)) = ∑ c, (Z a b c c * (lam' c : ℂ) + (t : ℂ) * ((d c : ℂ) * Z a b c c)) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [hΛc]; push_cast; ring
        _ = B a b + (t : ℂ) * ∑ c, (d c : ℂ) * Z a b c c := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = B a b + (if a = b then ((t * d' a : ℝ) : ℂ) else 0) := by
            have hO' : (∑ c, (d c : ℂ) * Z a b c c) = ∑ c, (d' c : ℂ) * (Matrix.single a b (1 : ℂ)) c c := hO
            rw [hO', hsd]
            split_ifs <;> push_cast <;> ring
    rw [hconj, show (if a = b then ((t * d' a : ℝ) : ℂ) else 0) • T' v =
      T' ((if a = b then ((t * d' a : ℝ) : ℂ) else 0) • v) from (map_smul T' _ _).symm, ← map_sub, hTn]
    have hsplit : actM (smE ε π) (Z a b) v - (if a = b then ((t * d' a : ℝ) : ℂ) else 0) • v =
        (actM (smE ε π) (Z a b) v - (∑ c, Z a b c c * (Λ c : ℂ)) • v) + B a b • v := by
      rw [hdiag, add_smul]; abel
    rw [hsplit]
    have hmb := hMBv (Z a b)
    rw [hv1, mul_one] at hmb
    have hn1 : ‖B a b • v‖ = ‖B a b‖ := by rw [norm_smul, hv1, mul_one]
    have htri := norm_add_le (actM (smE ε π) (Z a b) v - (∑ c, Z a b c c * (Λ c : ℂ)) • v) (B a b • v)
    rw [hn1] at htri
    have hS0 : 0 ≤ S a b := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    have hSA : 0 ≤ S a b * A := mul_nonneg hS0 (Real.sqrt_nonneg _)
    have hA2 : A ^ 2 = Q * t := Real.sq_sqrt (mul_nonneg hQ0 ht0)
    have hle : ‖actM (smE ε π) (Z a b) v - (∑ c, Z a b c c * (Λ c : ℂ)) • v + B a b • v‖ ≤ S a b * A + ‖B a b‖ :=
      htri.trans (by linarith)
    have hsq : ‖actM (smE ε π) (Z a b) v - (∑ c, Z a b c c * (Λ c : ℂ)) • v + B a b • v‖ ^ 2 ≤
        (S a b * A + ‖B a b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hB0 : 0 ≤ ‖B a b‖ ^ 2 := by positivity
    nlinarith [sq_nonneg (S a b * A - ‖B a b‖), mul_le_mul_of_nonneg_left ht hB0]
  calc (∑ a, ∑ b, ‖smE ε π (e (Sum.inl a)) (e (Sum.inl b)) (T' v) -
        (if a = b then ((t * d' a : ℝ) : ℂ) else 0) • T' v‖ ^ 2)
      ≤ ∑ a, ∑ b, (2 * S a b ^ 2 * Q + 2 * ‖B a b‖ ^ 2) * t :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
    _ = (∑ a, ∑ b, (2 * S a b ^ 2 * Q + 2 * ‖B a b‖ ^ 2)) * t := by simp only [Finset.sum_mul]
    _ ≤ C * t := by rw [hC]; nlinarith

