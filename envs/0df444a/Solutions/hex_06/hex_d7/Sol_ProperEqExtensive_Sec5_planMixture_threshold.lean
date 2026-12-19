-- Prove2me | solution 1 for ProperEqExtensive.Sec5.planMixture_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:31:08.710359+00:00
-- url     : https://prove2.me/submissions/f71a8ef0-013d-497c-aca2-34774410282d

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_f8.hex_b6.Thm_ProperEqExtensive_Sec5_planMixture_nash_proper
import Theorems.hex_27.hex_3d.Thm_ProperEqExtensive_PPADRed_intpoly_sign_const

namespace ProperEqExtensive.PMT

open ProperEqExtensive Polynomial

/-- unnormalized plan mixture as an integer polynomial in `η` -/
noncomputable def NP {m : ℕ} (π0 : Fin m ≃ Fin m) (b0 : Fin m → Fin m → ℝ) (τ : Fin m) : ℤ[X] :=
  ∑ σ, (open Classical in if b0 σ τ = 1 then X ^ (π0 σ : ℕ) else 0)

lemma NP_nonneg {m : ℕ} (π0 : Fin m ≃ Fin m) (b0 : Fin m → Fin m → ℝ) (τ : Fin m) (n : ℕ) :
    0 ≤ (NP π0 b0 τ).coeff n := by
  unfold NP
  rw [finset_sum_coeff]
  refine Finset.sum_nonneg fun σ _ => ?_
  split_ifs
  · rw [coeff_X_pow]; split_ifs <;> norm_num
  · simp

lemma NP_eval_one {m : ℕ} (π0 : Fin m ≃ Fin m) (b0 : Fin m → Fin m → ℝ) (τ : Fin m) :
    (NP π0 b0 τ).eval 1 ≤ m := by
  unfold NP
  rw [eval_finsetSum]
  calc ∑ σ : Fin m, eval 1 (open Classical in if b0 σ τ = 1 then X ^ (π0 σ : ℕ) else (0 : ℤ[X]))
      ≤ ∑ _σ : Fin m, (1 : ℤ) := Finset.sum_le_sum fun σ _ => by split_ifs <;> simp
    _ = m := by simp

lemma eval_NP {m : ℕ} (π0 : Fin m ≃ Fin m) (b0 : Fin m → Fin m → ℝ)
    (hb0 : ∀ σ τ, b0 σ τ = 0 ∨ b0 σ τ = 1) (τ : Fin m) (η : ℝ) :
    ((NP π0 b0 τ).map (Int.castRingHom ℝ)).eval η = ∑ σ, η ^ (π0 σ : ℕ) * b0 σ τ := by
  unfold NP
  rw [Polynomial.map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases hb0 σ τ with h | h
  · rw [h]; simp
  · rw [h]; simp

lemma coeff_le_eval_one (p : ℤ[X]) (hp : ∀ n, 0 ≤ p.coeff n) (n : ℕ) : p.coeff n ≤ p.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases hn : n ≤ p.natDegree
  · exact Finset.single_le_sum (fun i _ => hp i) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hn)]
    exact Finset.sum_nonneg fun i _ => hp i

lemma prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (h : ∀ i n, 0 ≤ (f i).coeff n) :
    ∀ n, 0 ≤ (∏ i ∈ s, f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; rw [Finset.prod_empty, coeff_one]; split_ifs <;> norm_num
  | insert a s ha ih =>
    intro n
    rw [Finset.prod_insert ha, coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (h a _) (ih _)

lemma list_coeff_bound {α : Type*} (l : List α) (F : α → ℤ[X]) (B : ℕ)
    (h : ∀ t ∈ l, ∀ n, |(F t).coeff n| ≤ B) : ∀ n, |((l.map F).sum).coeff n| ≤ (l.length * B : ℕ) := by
  induction l with
  | nil => intro n; simp
  | cons a l ih =>
    intro n
    rw [List.map_cons, List.sum_cons, coeff_add, List.length_cons]
    have h1 := h a List.mem_cons_self n
    have h2 := ih (fun t ht => h t (List.mem_cons_of_mem a ht)) n
    calc |(F a).coeff n + ((l.map F).sum).coeff n|
        ≤ |(F a).coeff n| + |((l.map F).sum).coeff n| := abs_add_le _ _
      _ ≤ B + (l.length * B : ℕ) := add_le_add h1 h2
      _ = ((l.length + 1) * B : ℕ) := by push_cast; ring

lemma lsub {α : Type*} (l : List α) (f g : α → ℤ[X]) :
    (l.map f).sum - (l.map g).sum = (l.map (fun t => f t - g t)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; abel

lemma U_scale (Γ : EFG) (i : Fin Γ.n) (c : Fin Γ.n → ℝ) (x : Γ.Profile) :
    Γ.U i (fun j τ => c j * x j τ) = (∏ j, c j) * Γ.U i x := by
  unfold EFG.U
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [Finset.prod_mul_distrib]; ring

/-- utility polynomial of a profile of integer mixture vectors (payoffs scaled by `Q`) -/
noncomputable def UPz (Γ : EFG) (Q : ℕ) (i : Fin Γ.n) (N : ∀ j, Fin (Γ.T j).m → ℤ[X]) : ℤ[X] :=
  (Γ.terms.map (fun t => C ⌊(Q : ℚ) * t.pay i⌋ * ∏ j, N j (t.seq j))).sum

lemma eval_UPz (Γ : EFG) (Q P : ℕ)
    (hpay : ∀ t ∈ Γ.terms, ∀ i, ∃ z : ℤ, (Q : ℚ) * t.pay i = z ∧ |z| ≤ P)
    (i : Fin Γ.n) (N : ∀ j, Fin (Γ.T j).m → ℤ[X]) (η : ℝ) :
    ((UPz Γ Q i N).map (Int.castRingHom ℝ)).eval η =
      Q * Γ.U i (fun j τ => ((N j τ).map (Int.castRingHom ℝ)).eval η) := by
  unfold UPz EFG.U
  rw [← Polynomial.coe_mapRingHom, map_list_sum, ← Polynomial.coe_evalRingHom, map_list_sum,
    List.map_map, List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨z, hz, -⟩ := hpay t ht i
  simp only [Function.comp, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_prod, eval_mul, eval_prod, map_C,
    eval_C]
  rw [hz, Int.floor_intCast]
  have : ((z : ℤ) : ℝ) = (Q : ℝ) * (t.pay i : ℝ) := by
    have h2 : ((Q : ℚ) * t.pay i : ℚ) = (z : ℚ) := hz
    have h3 : (((Q : ℚ) * t.pay i : ℚ) : ℝ) = ((z : ℚ) : ℝ) := by rw [h2]
    push_cast at h3; rw [← h3]
  simp only [eq_intCast, this]
  ring

lemma coeff_UPz_sub (Γ : EFG) (Q P : ℕ)
    (hpay : ∀ t ∈ Γ.terms, ∀ i, ∃ z : ℤ, (Q : ℚ) * t.pay i = z ∧ |z| ≤ P)
    (i : Fin Γ.n) (N N' : ∀ j, Fin (Γ.T j).m → ℤ[X])
    (hN : ∀ j τ n, 0 ≤ (N j τ).coeff n) (hN1 : ∀ j τ, (N j τ).eval 1 ≤ (Γ.T j).m)
    (hN' : ∀ j τ n, 0 ≤ (N' j τ).coeff n) (hN1' : ∀ j τ, (N' j τ).eval 1 ≤ (Γ.T j).m) (n : ℕ) :
    |(UPz Γ Q i N' - UPz Γ Q i N).coeff n| ≤ (Γ.terms.length * (P * ∏ j, (Γ.T j).m) : ℕ) := by
  unfold UPz
  rw [lsub]
  refine list_coeff_bound Γ.terms _ _ (fun t ht n => ?_) n
  obtain ⟨z, hz, hzP⟩ := hpay t ht i
  rw [hz, Int.floor_intCast, ← mul_sub, coeff_C_mul, abs_mul, coeff_sub]
  have hb : ∀ M : ∀ j, Fin (Γ.T j).m → ℤ[X], (∀ j τ n, 0 ≤ (M j τ).coeff n) →
      (∀ j τ, (M j τ).eval 1 ≤ (Γ.T j).m) →
      0 ≤ (∏ j, M j (t.seq j)).coeff n ∧ (∏ j, M j (t.seq j)).coeff n ≤ ∏ j, ((Γ.T j).m : ℤ) := by
    intro M hM hM1
    have hnn := prod_nonneg Finset.univ (fun j => M j (t.seq j)) (fun j n => hM j _ n)
    refine ⟨hnn n, ?_⟩
    calc (∏ j, M j (t.seq j)).coeff n ≤ (∏ j, M j (t.seq j)).eval 1 := coeff_le_eval_one _ hnn n
      _ = ∏ j, (M j (t.seq j)).eval 1 := eval_prod _ _ _
      _ ≤ ∏ j, ((Γ.T j).m : ℤ) := Finset.prod_le_prod
          (fun j _ => by
            have := coeff_le_eval_one _ (hM j (t.seq j)) 0
            exact le_trans (hM j (t.seq j) 0) this)
          (fun j _ => hM1 j _)
  obtain ⟨a0, a1⟩ := hb N' hN' hN1'
  obtain ⟨b0, b1⟩ := hb N hN hN1
  have hd : |(∏ j, N' j (t.seq j)).coeff n - (∏ j, N j (t.seq j)).coeff n| ≤
      ∏ j, ((Γ.T j).m : ℤ) := by
    rw [abs_sub_le_iff]; constructor <;> linarith
  push_cast
  exact mul_le_mul hzP hd (abs_nonneg _) (by positivity)

lemma pure01 (T : TFDP) (s : Fin T.m → ℝ) (hs : s ∈ T.pure) (τ : Fin T.m) : s τ = 0 ∨ s τ = 1 := by
  unfold TFDP.pure at hs
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hs
  unfold TFDP.toReal
  split_ifs <;> simp

theorem main (Γ : EFG) (π : ∀ i, Fin (Γ.T i).m ≃ Fin (Γ.T i).m)
    (b : ∀ i, Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ) (hb : ∀ i σ, b i σ ∈ (Γ.T i).pureThrough σ)
    (Q P : ℕ) (hQ : 0 < Q)
    (hpay : ∀ t ∈ Γ.terms, ∀ i, ∃ z : ℤ, (Q : ℚ) * t.pay i = z ∧ |z| ≤ P)
    (η : ℝ) (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (hηs : η * ((Γ.terms.length * (P * ∏ j, (Γ.T j).m) : ℕ) + 1) < 1)
    (hnd : ∀ i (π' : Fin (Γ.T i).m ≃ Fin (Γ.T i).m) (b' : Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ),
        (∀ σ, b' σ ∈ (Γ.T i).pureThrough σ) →
        Γ.U i (Function.update
            (fun j τ => (∑ σ, η ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, η ^ (π j σ : ℕ)) i
            (fun τ => (∑ σ, η ^ (π' σ : ℕ) * b' σ τ) / ∑ σ, η ^ (π' σ : ℕ))) ≤
          Γ.U i (fun j τ => (∑ σ, η ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, η ^ (π j σ : ℕ))) :
    Γ.IsEpsSeqProperEq (2 * η)
        (fun j τ => (∑ σ, η ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, η ^ (π j σ : ℕ)) ∧
      Γ.IsNFProperEqPoint (fun i => b i ((π i).symm ⟨0, Fin.pos (Γ.T i).root⟩)) := by
  have key := Sec5.planMixture_nash_proper Γ π b hb
  refine ⟨key.1 η hη hη2 hnd, ?_⟩
  set H : ℕ := Γ.terms.length * (P * ∏ j, (Γ.T j).m) with hH
  have hH1 : (0 : ℝ) < (H : ℝ) + 1 := by positivity
  refine key.2 (1 / ((H : ℝ) + 1)) (by positivity) ?_
  intro η' hη' hη'lt i π' b' hb'
  have hη's : η' * ((H : ℝ) + 1) < 1 := by
    rw [lt_div_iff₀ hH1] at hη'lt; linarith
  have h01 : ∀ (T : TFDP) (c : Fin T.m → Fin T.m → ℝ), (∀ σ, c σ ∈ T.pureThrough σ) →
      ∀ σ τ, c σ τ = 0 ∨ c σ τ = 1 := fun T c hc σ τ =>
    pure01 T (c σ) (Finset.mem_filter.1 (hc σ)).1 τ
  -- the integer polynomials
  set N : ∀ j, Fin (Γ.T j).m → ℤ[X] := fun j => NP (π j) (b j) with hNdef
  set N' : ∀ j, Fin (Γ.T j).m → ℤ[X] := Function.update N i (NP π' b') with hN'def
  have hNn : ∀ j τ n, 0 ≤ (N j τ).coeff n := fun j τ n => NP_nonneg _ _ _ _
  have hN1 : ∀ j τ, (N j τ).eval 1 ≤ (Γ.T j).m := fun j τ => NP_eval_one _ _ _
  have hNn' : ∀ j τ n, 0 ≤ (N' j τ).coeff n := by
    intro j τ n
    by_cases h : j = i
    · subst h; simp only [hN'def, Function.update_self]; exact NP_nonneg _ _ _ _
    · simp only [hN'def, Function.update_of_ne h]; exact hNn j τ n
  have hN1' : ∀ j τ, (N' j τ).eval 1 ≤ (Γ.T j).m := by
    intro j τ
    by_cases h : j = i
    · subst h; simp only [hN'def, Function.update_self]; exact NP_eval_one _ _ _
    · simp only [hN'def, Function.update_of_ne h]; exact hN1 j τ
  set D : ℤ[X] := UPz Γ Q i N' - UPz Γ Q i N with hD
  have hDc : ∀ n, |D.coeff n| ≤ (H : ℤ) := fun n => by
    have := coeff_UPz_sub Γ Q P hpay i N N' hNn hN1 hNn' hN1' n
    rw [hD]; simpa [hH] using this
  -- evaluation of `D`
  have hevalD : ∀ x : ℝ, 0 < x →
      (D.map (Int.castRingHom ℝ)).eval x =
        Q * (∏ j, ∑ k : Fin (Γ.T j).m, x ^ (k : ℕ)) *
          (Γ.U i (Function.update
            (fun j τ => (∑ σ, x ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, x ^ (π j σ : ℕ)) i
            (fun τ => (∑ σ, x ^ (π' σ : ℕ) * b' σ τ) / ∑ σ, x ^ (π' σ : ℕ))) -
          Γ.U i (fun j τ => (∑ σ, x ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, x ^ (π j σ : ℕ))) := by
    intro x hx
    have hZ : ∀ j (π0 : Fin (Γ.T j).m ≃ Fin (Γ.T j).m),
        ∑ σ, x ^ (π0 σ : ℕ) = ∑ k : Fin (Γ.T j).m, x ^ (k : ℕ) :=
      fun j π0 => Equiv.sum_comp π0 (fun k => x ^ (k : ℕ))
    have hZpos : ∀ j, 0 < ∑ k : Fin (Γ.T j).m, x ^ (k : ℕ) := fun j =>
      Finset.sum_pos (fun k _ => pow_pos hx _) ⟨⟨0, Fin.pos (Γ.T j).root⟩, Finset.mem_univ _⟩
    have hvec : ∀ j (π0 : Fin (Γ.T j).m ≃ Fin (Γ.T j).m) (c : Fin (Γ.T j).m → Fin (Γ.T j).m → ℝ),
        (∀ σ, c σ ∈ (Γ.T j).pureThrough σ) → ∀ τ,
        ((NP π0 c τ).map (Int.castRingHom ℝ)).eval x =
          (∑ k : Fin (Γ.T j).m, x ^ (k : ℕ)) *
            ((∑ σ, x ^ (π0 σ : ℕ) * c σ τ) / ∑ σ, x ^ (π0 σ : ℕ)) := by
      intro j π0 c hc τ
      rw [eval_NP π0 c (h01 _ c hc) τ x, ← hZ j π0, mul_div_cancel₀]
      rw [hZ j π0]; exact (hZpos j).ne'
    have e1 : (fun j τ => ((N j τ).map (Int.castRingHom ℝ)).eval x) =
        fun j τ => (∑ k : Fin (Γ.T j).m, x ^ (k : ℕ)) *
          ((∑ σ, x ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, x ^ (π j σ : ℕ)) := by
      funext j τ; exact hvec j (π j) (b j) (hb j) τ
    have e2 : (fun j τ => ((N' j τ).map (Int.castRingHom ℝ)).eval x) =
        fun j τ => (∑ k : Fin (Γ.T j).m, x ^ (k : ℕ)) *
          (Function.update
            (fun j τ => (∑ σ, x ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, x ^ (π j σ : ℕ)) i
            (fun τ => (∑ σ, x ^ (π' σ : ℕ) * b' σ τ) / ∑ σ, x ^ (π' σ : ℕ))) j τ := by
      funext j τ
      by_cases h : j = i
      · subst h
        simp only [hN'def, Function.update_self]
        exact hvec j π' b' hb' τ
      · simp only [hN'def, Function.update_of_ne h]
        exact hvec j (π j) (b j) (hb j) τ
    rw [hD, Polynomial.map_sub, eval_sub, eval_UPz Γ Q P hpay, eval_UPz Γ Q P hpay, e1, e2,
      U_scale, U_scale]
    ring
  have hpos : ∀ x : ℝ, 0 < x → 0 < (Q : ℝ) * ∏ j, ∑ k : Fin (Γ.T j).m, x ^ (k : ℕ) := by
    intro x hx
    refine mul_pos (by exact_mod_cast hQ) (Finset.prod_pos fun j _ => ?_)
    exact Finset.sum_pos (fun k _ => pow_pos hx _) ⟨⟨0, Fin.pos (Γ.T j).root⟩, Finset.mem_univ _⟩
  have hDη : ¬ 0 < (D.map (Int.castRingHom ℝ)).eval η := by
    rw [hevalD η hη, not_lt]
    exact mul_nonpos_of_nonneg_of_nonpos (hpos η hη).le (by linarith [hnd i π' b' hb'])
  have hDη' : (D.map (Int.castRingHom ℝ)).eval η' ≤ 0 := by
    by_cases hD0 : D = 0
    · rw [hD0]; simp
    · have := PPADRed.intpoly_sign_const D hD0 H hDc η η' hη (by simpa [hH] using hηs) hη' hη's
      exact not_lt.1 (fun h => hDη (this.2 h))
  rw [hevalD η' hη'] at hDη'
  by_contra hcon
  have hgt := sub_pos.2 (not_le.1 hcon)
  linarith [mul_pos (hpos η' hη') hgt]

end ProperEqExtensive.PMT

open ProperEqExtensive in
theorem solution (Γ : EFG) (π : ∀ i, Fin (Γ.T i).m ≃ Fin (Γ.T i).m)
    (b : ∀ i, Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ) (hb : ∀ i σ, b i σ ∈ (Γ.T i).pureThrough σ)
    (Q P : ℕ) (hQ : 0 < Q)
    (hpay : ∀ t ∈ Γ.terms, ∀ i, ∃ z : ℤ, (Q : ℚ) * t.pay i = z ∧ |z| ≤ P)
    (η : ℝ) (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (hηs : η * ((Γ.terms.length * (P * ∏ j, (Γ.T j).m) : ℕ) + 1) < 1)
    (hnd : ∀ i (π' : Fin (Γ.T i).m ≃ Fin (Γ.T i).m) (b' : Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ),
        (∀ σ, b' σ ∈ (Γ.T i).pureThrough σ) →
        Γ.U i (Function.update
            (fun j τ => (∑ σ, η ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, η ^ (π j σ : ℕ)) i
            (fun τ => (∑ σ, η ^ (π' σ : ℕ) * b' σ τ) / ∑ σ, η ^ (π' σ : ℕ))) ≤
          Γ.U i (fun j τ => (∑ σ, η ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, η ^ (π j σ : ℕ))) :
    Γ.IsEpsSeqProperEq (2 * η)
        (fun j τ => (∑ σ, η ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, η ^ (π j σ : ℕ)) ∧
      Γ.IsNFProperEqPoint (fun i => b i ((π i).symm ⟨0, Fin.pos (Γ.T i).root⟩)) :=
  ProperEqExtensive.PMT.main Γ π b hb Q P hQ hpay η hη hη2 hηs hnd
