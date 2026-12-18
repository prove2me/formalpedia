-- Prove2me | solution 1 for QThermalClassical.theorem_1_a
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T03:18:44.359015+00:00
-- url     : https://prove2.me/submissions/9d5e8329-57b7-48fb-a10b-cd2b80cb1042

import Mathlib
import Definitions.hex_75.hex_04.Def_QThermalClassical_ham
import Definitions.hex_ed.hex_63.Def_QThermalClassical_gibbs
import Definitions.hex_7c.hex_eb.Def_QThermalClassical_IsSeparable
import Definitions.hex_bd.hex_a6.Def_QThermalClassical_IsLongRangePauli
import Definitions.hex_98.hex_12.Def_QThermalClassical_IsCommutingPauli
import Definitions.hex_cb.hex_0b.Def_QThermalClassical_betaSep
import Definitions.hex_2d.hex_18.Def_QThermalClassical_ent35Coeff
import Definitions.hex_56.hex_5c.Def_QThermalClassical_restrictTouching
import Definitions.hex_73.hex_1b.Def_QThermalClassical_propagator
import Definitions.hex_9e.hex_e1.Def_QThermalClassical_Sampler
import Definitions.hex_4b.hex_e4.Def_QThermalClassical_Config
import Definitions.hex_e1.hex_d2.Def_QThermalClassical_IsPauliProd
import Theorems.hex_5f.hex_1b.Thm_QThermalClassical_lemma_9
import Theorems.hex_c3.hex_df.Thm_QThermalClassical_lemma_14
import Theorems.hex_6c.hex_c5.Thm_QThermalClassical_theorem_35
import Theorems.hex_6f.hex_63.Thm_QThermalClassical_theorem_35_long_range

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open QThermalClassical
open scoped Matrix

namespace G1

section Part1

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma exp_mul_exp_neg {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  rw [← Matrix.exp_add_of_commute X (-X) ((Commute.refl X).neg_right), add_neg_cancel,
    NormedSpace.exp_zero]

lemma lr_restrict (s k : ℝ) (c : PauliWord Q → ℝ) (hc : IsLongRangePauli s k c) (S : Finset Q) :
    IsLongRangePauli s k (restrictIn c S) := by
  refine ⟨?_, fun P hP => ?_, fun x => ?_⟩
  · simp [restrictIn, hc.1]
  · unfold restrictIn at hP
    split_ifs at hP with h
    · exact hc.2.1 P hP
    · exact absurd rfl hP
  · refine le_trans (Finset.sum_le_sum fun P _ => ?_) (hc.2.2 x)
    unfold restrictIn; split_ifs <;> simp

lemma touch_eq (c : PauliWord Q → ℝ) (S K : Finset Q) :
    touching (restrictIn c S) K = restrictTouching c S K := by
  funext P
  unfold touching restrictIn restrictTouching
  by_cases h1 : (pauliSupport P ∩ K).Nonempty <;> by_cases h2 : pauliSupport P ⊆ S <;> simp [h1, h2]

noncomputable def trivSampler (P₀ : PauliWord Q) : Sampler Q where
  w t := if t = 0 then 1 else 0
  N _ := 1
  q _ _ := 1
  o _ _ := ⟨0, listProd [P₀], [P₀]⟩
  w_nonneg t := by split_ifs <;> norm_num
  w_sum := hasSum_ite_eq 0 1
  q_nonneg _ _ := zero_le_one
  q_sum _ _ := by simp

lemma part1 (n : ℕ) (s k : ℝ) (hs : 0 < s) (hk : 0 < k) (c : PauliWord (Fin n) → ℝ)
    (hc : IsLongRangePauli s k c) (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (72 * s * k)) :
    IsSeparable (gibbs (ham c) β) := by
  have hv : 0 < 6 * k * s := by positivity
  refine QThermalClassical.lemma_14 c hc.1 (6 * k * s) β hv hβ0
    (by rw [show 12 * (6 * k * s) = 72 * s * k by ring]; exact hβ) ?_
  intro S hne a hca hmeet
  have hc' := lr_restrict s k c hc S
  have hK : ((pauliSupport a).card : ℝ) ≤ k := hc.2.1 a hca
  by_cases hm : ∃ P, restrictIn c S P ≠ 0 ∧ (pauliSupport P ∩ pauliSupport a).Nonempty
  · obtain ⟨_, σ, hσ, hexp⟩ := QThermalClassical.lemma_9 s k hs hk (restrictIn c S) hc'
      (pauliSupport a) hK hm (β / 2) (by positivity)
    refine ⟨σ, fun t j => ?_, ?_⟩
    · obtain ⟨hlen, hlen1, hterms, hpp, hb⟩ := hσ t j
      refine ⟨hpp, fun b hb' => ?_, hlen1, ?_⟩
      · have h := hterms b hb'
        unfold restrictIn at h
        split_ifs at h with hsub
        · exact ⟨h, hsub⟩
        · exact absurd rfl h
      · calc |(σ.o t j).b| ≤ (β / 2 * 6 * k * s) ^ (σ.o t j).C.length := hb
          _ = (β * (6 * k * s) / 2) ^ (σ.o t j).C.length := by ring_nf
    · rw [← touch_eq]; exact hexp
  · obtain ⟨P₀, hP₀c, hP₀S⟩ := hne
    refine ⟨trivSampler P₀, fun t j => ⟨⟨1, [P₀], Or.inl rfl, List.Perm.refl _, by simp [trivSampler]⟩,
      fun b hb => ?_, by simp [trivSampler], ?_⟩, ?_⟩
    · simp only [trivSampler, List.mem_singleton] at hb
      rw [hb]; exact ⟨hP₀c, hP₀S⟩
    · simp only [trivSampler, abs_zero]; positivity
    · have hTa : ham (restrictTouching c S (pauliSupport a)) = 0 := by
        unfold ham
        refine Finset.sum_eq_zero fun P _ => ?_
        unfold restrictTouching
        split_ifs with h
        · by_cases hcP : c P = 0
          · simp [hcP]
          · exact absurd ⟨P, by simp [restrictIn, h.1, hcP], h.2⟩ hm
        · simp
      have hprop : propagator (ham (restrictIn c S)) (ham (restrictTouching c S (pauliSupport a)))
          (β / 2) = 1 := by
        unfold propagator
        rw [hTa, sub_zero]
        have h := exp_mul_exp_neg ((((-(β / 2)) : ℝ) : ℂ) • ham (restrictIn c S))
        rwa [← neg_smul, ← Complex.ofReal_neg, neg_neg] at h
      rw [hprop]
      unfold Sampler.HasExpect
      have h := hasSum_ite_eq (0 : ℕ) (1 : Op (Fin n))
      have hfun : (fun t => (trivSampler P₀).w t • ∑ j, (trivSampler P₀).q t j •
          ((1 : Op (Fin n)) + ((((trivSampler P₀).o t j).b : ℝ) : ℂ) • ((trivSampler P₀).o t j).E)) =
          fun t => if t = 0 then (1 : Op (Fin n)) else 0 := by
        funext t
        show (if t = 0 then (1 : ℝ) else 0) • ∑ j : Fin 1, (1 : ℝ) •
          ((1 : Op (Fin n)) + (((0 : ℝ)) : ℂ) • listProd [P₀]) = if t = 0 then 1 else 0
        by_cases ht : t = 0 <;> simp [ht]
      rw [hfun]; exact h

end Part1

end G1

namespace G1

section Transport

variable {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]

def bmap (e : Q ≃ R) : (Q → Bool) ≃ (R → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)

def rx (e : Q ≃ R) (A : Op Q) : Op R := Matrix.reindex (bmap e) (bmap e) A

lemma rx_apply (e : Q ≃ R) (A : Op Q) (x y : R → Bool) :
    rx e A x y = A (fun q => x (e q)) (fun q => y (e q)) := by
  simp [rx, bmap, Matrix.reindex_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply]
  rfl

lemma rx_tensorOp (e : Q ≃ R) (M : Q → Matrix Bool Bool ℂ) :
    rx e (tensorOp M) = tensorOp (fun r => M (e.symm r)) := by
  ext x y
  rw [rx_apply]
  simp only [tensorOp, Matrix.of_apply]
  exact Fintype.prod_equiv e (fun q => M q (x (e q)) (y (e q))) (fun r => M (e.symm r) (x r) (y r))
    (fun q => by simp)

lemma rx_pauliOp (e : Q ≃ R) (P : PauliWord R) : rx e (pauliOp (P ∘ e)) = pauliOp P := by
  unfold pauliOp; rw [rx_tensorOp]; congr 1; funext r; simp

def cT (e : Q ≃ R) (c : PauliWord Q → ℝ) : PauliWord R → ℝ := fun P => c (P ∘ e)

lemma rx_add (e : Q ≃ R) (A B : Op Q) : rx e (A + B) = rx e A + rx e B := by
  ext x y; simp [rx_apply]

lemma rx_smulC (e : Q ≃ R) (r : ℂ) (A : Op Q) : rx e (r • A) = r • rx e A := by
  ext x y; simp [rx_apply]

lemma rx_smulR (e : Q ≃ R) (r : ℝ) (A : Op Q) : rx e (r • A) = r • rx e A := by
  ext x y; simp [rx_apply]

lemma rx_sum (e : Q ≃ R) {ι : Type} (s : Finset ι) (f : ι → Op Q) :
    rx e (∑ i ∈ s, f i) = ∑ i ∈ s, rx e (f i) := by
  ext x y; simp [rx_apply, Matrix.sum_apply]

lemma rx_mul (e : Q ≃ R) (A B : Op Q) : rx e (A * B) = rx e A * rx e B := by
  simp only [rx, Matrix.reindex_apply]
  exact (Matrix.submatrix_mul_equiv A B _ _ _).symm

lemma rx_one (e : Q ≃ R) : rx e (1 : Op Q) = 1 := by
  simp only [rx, Matrix.reindex_apply]
  exact Matrix.submatrix_one_equiv _

lemma rx_pow (e : Q ≃ R) (A : Op Q) (n : ℕ) : rx e (A ^ n) = (rx e A) ^ n := by
  induction n with
  | zero => simp [rx_one]
  | succ n ih => rw [pow_succ, rx_mul, ih, pow_succ]

lemma hasSum_rx (e : Q ≃ R) {f : ℕ → Op Q} {A : Op Q} (h : HasSum f A) :
    HasSum (fun n => rx e (f n)) (rx e A) := by
  refine Pi.hasSum.mpr fun x => Pi.hasSum.mpr fun y => ?_
  simp only [rx_apply]
  exact Pi.hasSum.mp (Pi.hasSum.mp h _) _

set_option backward.isDefEq.respectTransparency false in
lemma exp_hasSum {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) (NormedSpace.exp X) :=
  open scoped Matrix.Norms.Operator in NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X

lemma rx_exp (e : Q ≃ R) (A : Op Q) : rx e (NormedSpace.exp A) = NormedSpace.exp (rx e A) := by
  have h1 := hasSum_rx e (exp_hasSum A)
  simp only [rx_smulC, rx_pow] at h1
  exact h1.unique (exp_hasSum (rx e A))

lemma trace_rx (e : Q ≃ R) (A : Op Q) : (rx e A).trace = A.trace := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, rx_apply]
  exact Fintype.sum_equiv (bmap e).symm _ _ (fun x => by simp [bmap, Equiv.arrowCongr_symm]; rfl)

def wmap (e : Q ≃ R) : PauliWord Q ≃ PauliWord R := Equiv.arrowCongr e (Equiv.refl _)

lemma rx_ham (e : Q ≃ R) (c : PauliWord Q → ℝ) : rx e (ham c) = ham (cT e c) := by
  unfold ham
  rw [rx_sum]
  simp only [rx_smulC]
  refine Fintype.sum_equiv (wmap e) _ _ (fun P' => ?_)
  have h1 : (wmap e P') ∘ e = P' := by funext q; simp [wmap]
  have h2 := rx_pauliOp e (wmap e P')
  rw [h1] at h2
  simp only [cT, h1, h2]

lemma rx_gibbs (e : Q ≃ R) (H : Op Q) (β : ℝ) : rx e (gibbs H β) = gibbs (rx e H) β := by
  unfold gibbs
  simp only []
  rw [rx_smulC, rx_exp, rx_smulC, ← trace_rx e (NormedSpace.exp (((-β : ℝ) : ℂ) • H)), rx_exp, rx_smulC]

lemma sep_of_rx (e : Q ≃ R) (ρ : Op Q) (h : IsSeparable (rx e ρ)) : IsSeparable ρ := by
  let f : Op R →ₗ[ℝ] Op Q :=
    { toFun := rx e.symm, map_add' := rx_add e.symm, map_smul' := fun r A => rx_smulR e.symm r A }
  have hρ : ρ = f (rx e ρ) := by
    ext x y
    show ρ x y = rx e.symm (rx e ρ) x y
    rw [rx_apply, rx_apply]
    simp
  rw [hρ]
  unfold QThermalClassical.IsSeparable at h ⊢
  have hmem := Set.mem_image_of_mem f h
  rw [LinearMap.image_convexHull] at hmem
  refine convexHull_mono ?_ hmem
  rintro _ ⟨σ, ⟨ρs, hρs, rfl⟩, rfl⟩
  refine ⟨fun q => ρs (e q), fun q => hρs (e q), ?_⟩
  show rx e.symm (tensorOp ρs) = _
  rw [rx_tensorOp]
  simp

lemma lr_cT (e : Q ≃ R) (s k : ℝ) (c : PauliWord Q → ℝ) (h : IsLongRangePauli s k c) :
    IsLongRangePauli s k (cT e c) := by
  refine ⟨h.1, fun P hP => ?_, fun x => ?_⟩
  · have hs : pauliSupport P = (pauliSupport (P ∘ e)).map e.toEmbedding := by
      ext r
      simp only [pauliSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding, Function.comp_apply]
      constructor
      · intro hr; exact ⟨e.symm r, by simpa using hr, by simp⟩
      · rintro ⟨q, hq, rfl⟩; exact hq
    rw [hs, Finset.card_map]
    exact h.2.1 (P ∘ e) hP
  · rw [Finset.sum_filter]
    refine le_trans (le_of_eq ?_) (h.2.2 (e.symm x))
    rw [Finset.sum_filter]
    refine Fintype.sum_equiv (wmap e).symm _ _ (fun P => ?_)
    have h1 : (wmap e).symm P = P ∘ e := by funext q; simp [wmap]
    rw [h1]
    simp [cT, pauliSupport]

lemma comm_cT (e : Q ≃ R) (c : PauliWord Q → ℝ) (h : IsCommutingPauli c) :
    IsCommutingPauli (cT e c) := by
  intro P P' hP hP'
  have h1 := h (P ∘ e) (P' ∘ e) hP hP'
  have h2 := congrArg (rx e) h1.eq
  rw [rx_mul, rx_mul, rx_pauliOp, rx_pauliOp] at h2
  exact h2

end Transport

end G1

namespace G1

lemma part2 (k : ℕ) (hk : 2 ≤ k) (hev : Even k) (s : ℝ) (hs : 0 < s) :
    ∃ (n : ℕ) (c : PauliWord (Fin n) → ℝ), IsLongRangePauli s (k : ℝ) c ∧
      IsCommutingPauli c ∧
      ∀ β : ℝ, 2 / s * Real.artanh (3 / ((k : ℝ) + 2)) < β →
        ¬ IsSeparable (gibbs (ham c) β) := by
  have hm : 2 ≤ k / 2 + 1 := by omega
  have h2m : ((k / 2 + 1 : ℕ) : ℝ) * 2 = (k : ℝ) + 2 := by
    obtain ⟨r, hr⟩ := hev
    have : k / 2 = r := by omega
    rw [this]; rw [hr]; push_cast; ring
  obtain ⟨hcomm, _, hent⟩ := QThermalClassical.theorem_35 1 1 (k / 2 + 1) hm (s / 2) (by positivity)
    (fun _ _ => 0) (fun _ _ => rfl) (fun _ _ => le_refl 0)
  let e := Fintype.equivFin (Ent35Qubit 1 1 (k / 2 + 1))
  refine ⟨Fintype.card (Ent35Qubit 1 1 (k / 2 + 1)), cT e (ent35Coeff 1 1 (k / 2 + 1) (s / 2) (fun _ _ => 0)),
    lr_cT e s k _ (QThermalClassical.theorem_35_long_range 1 1 k hk s hs), comm_cT e _ hcomm,
    fun β hβ => ?_⟩
  have hy0 : (0 : ℝ) < 3 / ((k : ℝ) + 2) := by positivity
  have hy1 : 3 / ((k : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hlt : Real.artanh (3 / ((k : ℝ) + 2)) < β * (s / 2) := by
    have := mul_lt_mul_of_pos_right hβ (by positivity : (0 : ℝ) < s / 2)
    have e2 : 2 / s * Real.artanh (3 / ((k : ℝ) + 2)) * (s / 2) = Real.artanh (3 / ((k : ℝ) + 2)) := by
      field_simp
    linarith
  have htanh : 3 / ((k : ℝ) + 2) < Real.tanh (β * (s / 2)) := by
    have hmem : Real.tanh (β * (s / 2)) ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
    rw [← Real.artanh_lt_artanh_iff ⟨by linarith, hy1⟩ hmem, Real.artanh_tanh]
    exact hlt
  have hns : ¬ IsSeparable (gibbs (ham (ent35Coeff 1 1 (k / 2 + 1) (s / 2) (fun _ _ => 0))) β) := by
    refine hent β ⟨fun _ => ⟨0, by norm_num⟩, ?_⟩
    simp only [Finset.sum_const_zero, add_zero]
    have h3 : ((k / 2 + 1 : ℕ) : ℝ) * (3 / ((k : ℝ) + 2)) = 3 / 2 := by
      rw [← h2m]; field_simp
    have hpos : (0 : ℝ) < ((k / 2 + 1 : ℕ) : ℝ) := by positivity
    have := mul_lt_mul_of_pos_left htanh hpos
    linarith
  intro hsep
  apply hns
  apply sep_of_rx e
  rw [rx_gibbs, rx_ham]
  exact hsep

lemma lr_mono (s k k' : ℝ) (hkk : k ≤ k') {n : ℕ} (c : PauliWord (Fin n) → ℝ)
    (h : IsLongRangePauli s k c) : IsLongRangePauli s k' c :=
  ⟨h.1, fun P hP => (h.2.1 P hP).trans hkk, h.2.2⟩

lemma artanh_le (y : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ 3 / 4) : Real.artanh y ≤ 4 * y := by
  rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩]
  have h1 : 0 < 1 - y := by linarith
  have hpos : 0 < (1 + y) / (1 - y) := by positivity
  have hlog := Real.log_le_sub_one_of_pos hpos
  have h2 : (1 + y) / (1 - y) - 1 = 2 * y / (1 - y) := by field_simp; ring
  have h3 : 2 * y / (1 - y) ≤ 8 * y := by
    rw [div_le_iff₀ h1]; nlinarith
  linarith

lemma part3 : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ s : ℝ, 0 < s → ∀ k : ℕ, 2 ≤ k →
      C₁ / (s * k) ≤ betaSep s (k : ℝ) ∧ betaSep s (k : ℝ) ≤ C₂ / (s * k) := by
  refine ⟨1 / 72, 24, by norm_num, by norm_num, fun s hs k hk => ?_⟩
  obtain ⟨k', hk'2, hk'ev, hk'le, hk'ge⟩ : ∃ k' : ℕ, 2 ≤ k' ∧ Even k' ∧ k' ≤ k ∧ k ≤ k' + 1 := by
    rcases Nat.even_or_odd k with he | ho
    · exact ⟨k, hk, he, le_refl _, by omega⟩
    · obtain ⟨r, hr⟩ := ho
      exact ⟨2 * r, by omega, even_two_mul r, by omega, by omega⟩
  obtain ⟨n, c, hlr, _, hent⟩ := part2 k' hk'2 hk'ev s hs
  set β₀ := 2 / s * Real.artanh (3 / ((k' : ℝ) + 2)) with hβ₀
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hbdd : ∀ r ∈ {r : ℝ | 0 ≤ r ∧ ∀ (n : ℕ) (c : PauliWord (Fin n) → ℝ),
      IsLongRangePauli s (k : ℝ) c → ∀ β : ℝ, 0 ≤ β → β ≤ r → IsSeparable (gibbs (ham c) β)}, r ≤ β₀ := by
    rintro r ⟨hr0, hr⟩
    by_contra hlt
    push_neg at hlt
    exact hent r hlt (hr n c (lr_mono s k' k (by exact_mod_cast hk'le) c hlr) r hr0 (le_refl r))
  have hmem : 1 / (72 * s * k) ∈ {r : ℝ | 0 ≤ r ∧ ∀ (n : ℕ) (c : PauliWord (Fin n) → ℝ),
      IsLongRangePauli s (k : ℝ) c → ∀ β : ℝ, 0 ≤ β → β ≤ r → IsSeparable (gibbs (ham c) β)} :=
    ⟨by positivity, fun n c hc β hβ0 hβ => part1 n s k hs hkpos c hc β hβ0 hβ⟩
  unfold betaSep
  constructor
  · have h := le_csSup ⟨β₀, hbdd⟩ hmem
    calc 1 / 72 / (s * k) = 1 / (72 * s * k) := by field_simp
      _ ≤ _ := h
  · refine (csSup_le ⟨_, hmem⟩ hbdd).trans ?_
    have hk'pos : (2 : ℝ) ≤ k' := by exact_mod_cast hk'2
    have hy0 : (0 : ℝ) ≤ 3 / ((k' : ℝ) + 2) := by positivity
    have hy1 : 3 / ((k' : ℝ) + 2) ≤ 3 / 4 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have ha := artanh_le _ hy0 hy1
    have hkk : (k : ℝ) ≤ (k' : ℝ) + 2 := by
      have : (k : ℝ) ≤ (k' : ℝ) + 1 := by exact_mod_cast hk'ge
      linarith
    calc β₀ = 2 / s * Real.artanh (3 / ((k' : ℝ) + 2)) := rfl
      _ ≤ 2 / s * (4 * (3 / ((k' : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left ha (by positivity)
      _ = 24 / (s * ((k' : ℝ) + 2)) := by field_simp; ring
      _ ≤ 24 / (s * k) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          exact mul_le_mul_of_nonneg_left hkk hs.le

end G1

open QThermalClassical G1 in
theorem solution :
    (∀ (n : ℕ) (s k : ℝ), 0 < s → 0 < k → ∀ c : PauliWord (Fin n) → ℝ,
      IsLongRangePauli s k c → ∀ β : ℝ, 0 ≤ β → β ≤ 1 / (72 * s * k) →
        IsSeparable (gibbs (ham c) β)) ∧
    (∀ k : ℕ, 2 ≤ k → Even k → ∀ s : ℝ, 0 < s →
      ∃ (n : ℕ) (c : PauliWord (Fin n) → ℝ), IsLongRangePauli s (k : ℝ) c ∧
        IsCommutingPauli c ∧
        ∀ β : ℝ, 2 / s * Real.artanh (3 / ((k : ℝ) + 2)) < β →
          ¬ IsSeparable (gibbs (ham c) β)) ∧
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ s : ℝ, 0 < s → ∀ k : ℕ, 2 ≤ k →
      C₁ / (s * k) ≤ betaSep s (k : ℝ) ∧ betaSep s (k : ℝ) ≤ C₂ / (s * k)) := by
  refine ⟨fun n s k hs hk c hc β hβ0 hβ => part1 n s k hs hk c hc β hβ0 hβ, part2, part3⟩
