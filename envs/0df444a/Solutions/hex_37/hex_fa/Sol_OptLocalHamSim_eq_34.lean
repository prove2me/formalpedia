-- Prove2me | solution 1 for OptLocalHamSim.eq_34
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:10:29.489252+00:00
-- url     : https://prove2.me/submissions/dfdd8cf9-c409-4d58-ac73-86f4252989ea

import Mathlib
import Definitions.hex_ad.hex_bb.Def_OptLocalHamSim_LCUData

section
set_option autoImplicit false

open scoped Matrix.Norms.L2Operator
open MeasureTheory

namespace OptLocalHamSim.Dev.Eq34

variable {n : Type} [Fintype n] [DecidableEq n] {A : ℕ} (c : Fin A → ℂ) (ω : Fin A → ℝ)
  (P : Fin A → Matrix n n ℂ) (p : ℕ)

/-- Total degree of a word. -/
def deg {k : ℕ} (w : Fin k → Fin A × ℕ) : ℕ := ∑ i, (p + (w i).2 + 1)

/-- Slot coefficient without the `h` power and the denominator. -/
noncomputable def sa (v : Fin A × ℕ) : ℂ :=
  -Complex.I * c v.1 * (Complex.I * (ω v.1 : ℂ)) ^ (p + v.2) / ((p + v.2).factorial : ℂ)

/-- Word term. -/
noncomputable def T {k : ℕ} (w : Fin k → Fin A × ℕ) (h : ℝ) : Matrix n n ℂ :=
  dysonTerm c ω P p h ⟨k, (fun i => (w i).1, fun i => (w i).2)⟩

noncomputable def Cw {k : ℕ} (w : Fin k → Fin A × ℕ) : ℂ :=
  ∏ i, sa c ω p (w i) /
    ((∑ a ∈ Finset.univ.filter (fun a => a ≤ i), (p + (w a).2 + 1) : ℕ) : ℂ)

def Mw {k : ℕ} (w : Fin k → Fin A × ℕ) : Matrix n n ℂ :=
  (List.ofFn fun i => P (w i).1).reverse.prod

lemma T_eq {k : ℕ} (w : Fin k → Fin A × ℕ) (h : ℝ) :
    T c ω P p w h = (Cw c ω p w * (h : ℂ) ^ deg p w) • Mw P w := by
  unfold T dysonTerm Cw Mw deg sa
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only
  ring

lemma filt_castSucc {k : ℕ} (f : Fin (k + 1) → ℕ) (i : Fin k) :
    (∑ a ∈ Finset.univ.filter (fun a => a ≤ i.castSucc), f a)
      = ∑ a ∈ Finset.univ.filter (fun a => a ≤ i), f a.castSucc := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  have : ¬ Fin.last k ≤ i.castSucc := by
    simp [Fin.le_def, i.isLt]
  simp [this]

lemma deg_snoc {k : ℕ} (w : Fin k → Fin A × ℕ) (v : Fin A × ℕ) :
    deg p (Fin.snoc w v : Fin (k+1) → Fin A × ℕ) = deg p w + (p + v.2 + 1) := by
  unfold deg
  rw [Fin.sum_univ_castSucc]
  simp

lemma Cw_snoc {k : ℕ} (w : Fin k → Fin A × ℕ) (v : Fin A × ℕ) :
    Cw c ω p (Fin.snoc w v : Fin (k+1) → Fin A × ℕ)
      = Cw c ω p w * (sa c ω p v / ((deg p w + (p + v.2 + 1) : ℕ) : ℂ)) := by
  unfold Cw
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [filt_castSucc]
    simp
  · have : Finset.univ.filter (fun a : Fin (k+1) => a ≤ Fin.last k) = Finset.univ := by
      ext a; simp [Fin.le_last]
    rw [this, ← deg_snoc]
    simp [deg]

lemma Mw_snoc {k : ℕ} (w : Fin k → Fin A × ℕ) (v : Fin A × ℕ) :
    Mw P (Fin.snoc w v : Fin (k+1) → Fin A × ℕ) = P v.1 * Mw P w := by
  unfold Mw
  rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
  simp

noncomputable def F (v : Fin A × ℕ) (s : ℝ) : Matrix n n ℂ :=
  (sa c ω p v * (s : ℂ) ^ (p + v.2)) • P v.1

lemma cont_T {k : ℕ} (w : Fin k → Fin A × ℕ) : Continuous (T c ω P p w) := by
  have : T c ω P p w = fun h : ℝ => (Cw c ω p w * (h : ℂ) ^ deg p w) • Mw P w :=
    funext fun h => T_eq c ω P p w h
  rw [this]
  fun_prop

lemma cont_F (v : Fin A × ℕ) : Continuous (F c ω P p v) := by
  unfold F; fun_prop

lemma T_snoc {k : ℕ} (w : Fin k → Fin A × ℕ) (v : Fin A × ℕ) (h : ℝ) :
    T c ω P p (Fin.snoc w v : Fin (k+1) → Fin A × ℕ) h
      = ∫ s in (0:ℝ)..h, F c ω P p v s * T c ω P p w s := by
  have e : (fun s : ℝ => F c ω P p v s * T c ω P p w s)
      = fun s : ℝ => (((s ^ (p + v.2 + deg p w) : ℝ)) : ℂ) •
          ((sa c ω p v * Cw c ω p w) • (P v.1 * Mw P w)) := by
    funext s
    rw [T_eq, F, smul_mul_smul_comm, smul_smul]
    congr 1
    push_cast
    ring
  rw [e, intervalIntegral.integral_smul_const, intervalIntegral.integral_ofReal, integral_pow,
    T_eq, Cw_snoc, Mw_snoc, deg_snoc, smul_smul]
  congr 1
  have h1 : p + v.2 + deg p w + 1 = deg p w + (p + v.2 + 1) := by omega
  rw [h1, zero_pow (by omega), sub_zero]
  have h2 : ((p + v.2 + deg p w : ℕ) : ℝ) + 1 = ((deg p w + (p + v.2 + 1) : ℕ) : ℝ) := by
    push_cast; ring
  rw [h2]
  push_cast
  ring

noncomputable def β (h : ℝ) (v : Fin A × ℕ) : ℝ :=
  ‖c v.1‖ * (|ω v.1| * h) ^ (p + v.2) * h * ‖P v.1‖ / ((p + v.2).factorial : ℝ)

lemma β_nonneg {h : ℝ} (hh : 0 ≤ h) (v : Fin A × ℕ) : 0 ≤ β c ω P p h v := by
  unfold β; positivity

lemma norm_sa (v : Fin A × ℕ) :
    ‖sa c ω p v‖ = ‖c v.1‖ * |ω v.1| ^ (p + v.2) / ((p + v.2).factorial : ℝ) := by
  simp [sa, norm_pow, Complex.norm_real]

lemma norm_F {h s : ℝ} (hh : 0 < h) (hs : |s| ≤ h) (v : Fin A × ℕ) :
    ‖F c ω P p v s‖ ≤ β c ω P p h v / h := by
  have e : β c ω P p h v / h = ‖sa c ω p v‖ * h ^ (p + v.2) * ‖P v.1‖ := by
    rw [norm_sa, β, mul_pow]
    field_simp
  rw [e, F, norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  gcongr

lemma norm_T {h : ℝ} (hh : 0 < h) {k : ℕ} (w : Fin k → Fin A × ℕ) {s : ℝ} (hs : |s| ≤ h) :
    ‖T c ω P p w s‖ ≤ (∏ i, β c ω P p h (w i)) / (k.factorial : ℝ) := by
  -- bound the three factors separately
  have key : ∀ (k : ℕ) (w : Fin k → Fin A × ℕ),
      k ≤ deg p w ∧ ‖Cw c ω p w‖ * h ^ deg p w * ‖Mw P w‖
        ≤ (∏ i, β c ω P p h (w i)) / (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro w
      refine ⟨Nat.zero_le _, ?_⟩
      have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
        rcases isEmpty_or_nonempty n with hn | hn
        · rw [Subsingleton.elim (1 : Matrix n n ℂ) 0, norm_zero]; exact zero_le_one
        · exact le_of_eq norm_one
      simpa [Cw, Mw, deg] using h1
    | succ k ih =>
      intro w
      obtain ⟨w', v, rfl⟩ : ∃ w' : Fin k → Fin A × ℕ, ∃ v, w = Fin.snoc w' v :=
        ⟨Fin.init w, w (Fin.last k), (Fin.snoc_init_self w).symm⟩
      obtain ⟨hd, hb⟩ := ih w'
      have hD : k + 1 ≤ deg p w' + (p + v.2 + 1) := by omega
      refine ⟨by rw [deg_snoc]; exact hD, ?_⟩
      rw [Cw_snoc, deg_snoc, Mw_snoc, norm_mul, norm_div, Complex.norm_natCast, pow_add]
      have hM : ‖P v.1 * Mw P w'‖ ≤ ‖P v.1‖ * ‖Mw P w'‖ := norm_mul_le _ _
      have hP : (∏ i, β c ω P p h ((Fin.snoc w' v : Fin (k+1) → Fin A × ℕ) i))
          = (∏ i, β c ω P p h (w' i)) * β c ω P p h v := by
        rw [Fin.prod_univ_castSucc]; simp
      rw [hP]
      set D : ℕ := deg p w' + (p + v.2 + 1) with hDdef
      have hDk : ((k:ℝ) + 1) ≤ (D : ℝ) := by exact_mod_cast hD
      have hβ : β c ω P p h v = ‖sa c ω p v‖ * h ^ (p + v.2 + 1) * ‖P v.1‖ := by
        rw [norm_sa, β, mul_pow, pow_succ h]
        ring
      calc ‖Cw c ω p w'‖ * (‖sa c ω p v‖ / (D:ℝ)) * (h ^ deg p w' * h ^ (p + v.2 + 1))
              * ‖P v.1 * Mw P w'‖
          ≤ ‖Cw c ω p w'‖ * (‖sa c ω p v‖ / ((k:ℝ)+1)) * (h ^ deg p w' * h ^ (p + v.2 + 1))
              * (‖P v.1‖ * ‖Mw P w'‖) := by gcongr
        _ = (‖Cw c ω p w'‖ * h ^ deg p w' * ‖Mw P w'‖) * β c ω P p h v / ((k:ℝ)+1) := by
              rw [hβ]; ring
        _ ≤ ((∏ i, β c ω P p h (w' i)) / (k.factorial : ℝ)) * β c ω P p h v / ((k:ℝ)+1) := by
              have := β_nonneg c ω P p hh.le v
              gcongr
        _ = (∏ i, β c ω P p h (w' i)) * β c ω P p h v / ((k+1).factorial : ℝ) := by
              rw [Nat.factorial_succ]; push_cast
              field_simp
  refine le_trans ?_ (key k w).2
  rw [T_eq, norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  gcongr

lemma summable_β {h : ℝ} (hh : 0 ≤ h) : Summable (β c ω P p h) := by
  rw [summable_prod_of_nonneg (fun v => β_nonneg c ω P p hh v)]
  refine ⟨fun l => ?_, Summable.of_finite⟩
  have hs : Summable (fun J : ℕ => (|ω l| * h) ^ (J + p) / ((J + p).factorial : ℝ)) :=
    (summable_nat_add_iff p).2 (Real.summable_pow_div_factorial (|ω l| * h))
  refine (hs.mul_left (‖c l‖ * h * ‖P l‖)).congr fun J => ?_
  rw [β, Nat.add_comm J p]
  ring

attribute [local irreducible] β in
lemma summable_prod_β {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    Summable (fun w : Fin k → Fin A × ℕ => ∏ i, β c ω P p h (w i)) ∧
      ∑' w : Fin k → Fin A × ℕ, ∏ i, β c ω P p h (w i) = (∑' v, β c ω P p h v) ^ k := by
  induction k with
  | zero => exact ⟨Summable.of_finite, by simp⟩
  | succ k ih =>
    have hb := summable_β c ω P p hh
    have h2 : Summable (fun x : (Fin A × ℕ) × (Fin k → Fin A × ℕ) =>
        β c ω P p h x.1 * ∏ i, β c ω P p h (x.2 i)) :=
      Summable.mul_of_nonneg (f := β c ω P p h)
        (g := fun w : Fin k → Fin A × ℕ => ∏ i, β c ω P p h (w i)) hb ih.1
        (fun v => β_nonneg c ω P p hh v)
        (fun w => Finset.prod_nonneg fun i _ => β_nonneg c ω P p hh _)
    have e : (fun x : (Fin A × ℕ) × (Fin k → Fin A × ℕ) =>
        β c ω P p h x.1 * ∏ i, β c ω P p h (x.2 i))
        = (fun w : Fin (k+1) → Fin A × ℕ => ∏ i, β c ω P p h (w i))
            ∘ (Fin.snocEquiv fun _ : Fin (k+1) => Fin A × ℕ) := by
      funext x
      simp [Fin.snocEquiv, Fin.prod_univ_castSucc, mul_comm]
    refine ⟨?_, ?_⟩
    · rw [e] at h2
      exact (Equiv.summable_iff _).1 h2
    · rw [← (Fin.snocEquiv fun _ : Fin (k+1) => Fin A × ℕ).tsum_eq]
      have : ∀ x : (Fin A × ℕ) × (Fin k → Fin A × ℕ),
          (∏ i, β c ω P p h ((Fin.snocEquiv fun _ : Fin (k+1) => Fin A × ℕ) x i))
            = β c ω P p h x.1 * ∏ i, β c ω P p h (x.2 i) := fun x => (congrFun e x).symm
      rw [tsum_congr this, ← Summable.tsum_mul_tsum (f := β c ω P p h)
        (g := fun w : Fin k → Fin A × ℕ => ∏ i, β c ω P p h (w i)) hb ih.1 h2, ih.2, pow_succ']

lemma summable_normT {h : ℝ} (hh : 0 < h) {s : ℝ} (hs : |s| ≤ h) (k : ℕ) :
    Summable (fun w : Fin k → Fin A × ℕ => ‖T c ω P p w s‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => norm_T c ω P p hh w hs)
    ((summable_prod_β c ω P p hh.le k).1.div_const _)

attribute [local irreducible] T β F in
noncomputable def S (k : ℕ) (s : ℝ) : Matrix n n ℂ := ∑' w : Fin k → Fin A × ℕ, T c ω P p w s

lemma S_zero (s : ℝ) : S c ω P p 0 s = 1 := by
  rw [S, tsum_eq_single (default : Fin 0 → Fin A × ℕ)]
  · rw [T_eq]; simp [Cw, deg, Mw]
  · exact fun b hb => absurd (Subsingleton.elim b default) hb

lemma contOn_S {h : ℝ} (hh : 0 < h) (k : ℕ) : ContinuousOn (S c ω P p k) (Set.Icc 0 h) := by
  refine continuousOn_tsum (fun w => (cont_T c ω P p w).continuousOn)
    ((summable_prod_β c ω P p hh.le k).1.div_const (k.factorial : ℝ)) fun w x hx => ?_
  exact norm_T c ω P p hh w (by rw [abs_of_nonneg hx.1]; exact hx.2)

attribute [local irreducible] T β F in
lemma S_succ (E : ℝ → Matrix n n ℂ) (hE : SolvesResidual c ω P p E) {h : ℝ} (hh : 0 < h)
    (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hsh : s ≤ h) :
    S c ω P p (k+1) s
      = ∫ t in (0:ℝ)..s, (-(Complex.I • tableGen c ω P t)) * S c ω P p k t := by
  let e := Fin.snocEquiv fun _ : Fin (k+1) => Fin A × ℕ
  let G : (Fin A × ℕ) × (Fin k → Fin A × ℕ) → C(ℝ, Matrix n n ℂ) := fun x =>
    ⟨fun t => F c ω P p x.1 t * T c ω P p x.2 t,
      (cont_F c ω P p x.1).mul (cont_T c ω P p x.2)⟩
  have h1 : S c ω P p (k+1) s = ∑' x, ∫ t in (0:ℝ)..s, G x t := by
    rw [S, ← e.tsum_eq]
    exact tsum_congr fun x => T_snoc c ω P p x.2 x.1 s
  have hmem : ∀ t ∈ Set.uIcc (0:ℝ) s, |t| ≤ h := by
    intro t ht
    rw [Set.uIcc_of_le hs0] at ht
    rw [abs_of_nonneg ht.1]; exact ht.2.trans hsh
  have hb := summable_β c ω P p hh.le
  have hpk := (summable_prod_β c ω P p hh.le k).1.div_const (k.factorial : ℝ)
  have hsum : Summable (fun x =>
      ‖(G x).restrict (⟨Set.uIcc 0 s, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖) := by
    have h2 : Summable (fun x : (Fin A × ℕ) × (Fin k → Fin A × ℕ) =>
        (β c ω P p h x.1 / h) * ((∏ i, β c ω P p h (x.2 i)) / (k.factorial : ℝ))) :=
      Summable.mul_of_nonneg (f := fun v => β c ω P p h v / h)
        (g := fun w : Fin k → Fin A × ℕ => (∏ i, β c ω P p h (w i)) / (k.factorial : ℝ))
        (hb.div_const h) hpk
        (fun v => div_nonneg (β_nonneg c ω P p hh.le v) hh.le)
        (fun w => div_nonneg (Finset.prod_nonneg fun i _ => β_nonneg c ω P p hh.le _)
          (Nat.cast_nonneg _))
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) h2
    have hnn : 0 ≤ (β c ω P p h x.1 / h) * ((∏ i, β c ω P p h (x.2 i)) / (k.factorial : ℝ)) :=
      mul_nonneg (div_nonneg (β_nonneg c ω P p hh.le _) hh.le)
        (div_nonneg (Finset.prod_nonneg fun i _ => β_nonneg c ω P p hh.le _) (Nat.cast_nonneg _))
    rw [ContinuousMap.norm_le _ hnn]
    rintro ⟨t, ht⟩
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_F c ω P p hh (hmem t ht) _)
      (norm_T c ω P p hh _ (hmem t ht)) (norm_nonneg _)
      (div_nonneg (β_nonneg c ω P p hh.le _) hh.le))
  rw [h1, intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hsum]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have hF : Summable (fun v => ‖F c ω P p v t‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => norm_F c ω P p hh (hmem t ht) v)
      (hb.div_const h)
  have hT := summable_normT c ω P p hh (hmem t ht) k
  change ∑' x : (Fin A × ℕ) × (Fin k → Fin A × ℕ), F c ω P p x.1 t * T c ω P p x.2 t = _
  rw [← tsum_mul_tsum_of_summable_norm hF hT]
  congr 1
  have hFs : Summable (fun v => F c ω P p v t) := hF.of_norm
  have hK := (hE.2.2 t).const_smul (-Complex.I)
  rw [← neg_smul]
  refine HasSum.unique ?_ hK
  have hcomm : HasSum (fun x : ℕ × Fin A => F c ω P p (x.2, x.1) t) (∑' v, F c ω P p v t) :=
    (Equiv.prodComm ℕ (Fin A)).hasSum_iff.2 hFs.hasSum
  refine hcomm.prod_fiberwise fun j => ?_
  have : -Complex.I • ∑ l, (c l * (Complex.I * (ω l : ℂ)) ^ (j + p) /
      ((j + p).factorial : ℂ) * (t : ℂ) ^ (j + p)) • P l = ∑ l, F c ω P p (l, j) t := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, F, sa, Nat.add_comm j p]
    congr 1
    ring
  rw [this]
  exact hasSum_fintype _

end OptLocalHamSim.Dev.Eq34

namespace OptLocalHamSim

open Dev.Eq34

theorem chk_eq_34 {n : Type} [Fintype n] [DecidableEq n] (A : ℕ) (c : Fin A → ℂ) (ω : Fin A → ℝ)
    (P : Fin A → Matrix n n ℂ) (p : ℕ) (E : ℝ → Matrix n n ℂ) (hE : SolvesResidual c ω P p E)
    (h : ℝ) (hh : 0 < h) :
    Summable (fun x => ‖dysonTerm c ω P p h x‖) ∧ HasSum (dysonTerm c ω P p h) (E h) := by
  have habs : |h| ≤ h := le_of_eq (abs_of_pos hh)
  let e : (Σ k : ℕ, Fin k → Fin A × ℕ) ≃ (Σ k : ℕ, (Fin k → Fin A) × (Fin k → ℕ)) :=
    Equiv.sigmaCongrRight fun k => Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Fin A) (fun _ => ℕ)
  have hsig : Summable (fun x : Σ k : ℕ, Fin k → Fin A × ℕ => ‖T c ω P p x.2 h‖) := by
    rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun k => summable_normT c ω P p hh habs k, ?_⟩
    refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun _ => norm_nonneg _) (fun k => ?_)
      (Real.summable_pow_div_factorial (∑' v, β c ω P p h v))
    have h1 := (summable_normT c ω P p hh habs k).tsum_le_tsum
      (fun w => norm_T c ω P p hh w habs)
      ((summable_prod_β c ω P p hh.le k).1.div_const (k.factorial : ℝ))
    rw [tsum_div_const, (summable_prod_β c ω P p hh.le k).2] at h1
    exact h1
  have hsum : Summable (fun x => ‖dysonTerm c ω P p h x‖) := (Equiv.summable_iff e).1 hsig
  refine ⟨hsum, ?_⟩
  have hsig' : Summable (fun x : Σ k : ℕ, Fin k → Fin A × ℕ => T c ω P p x.2 h) := hsig.of_norm
  suffices hS : HasSum (fun x : Σ k : ℕ, Fin k → Fin A × ℕ => T c ω P p x.2 h) (E h) from
    (Equiv.hasSum_iff e).1 hS
  -- the remainders
  set K : ℝ → Matrix n n ℂ := fun t => -(Complex.I • tableGen c ω P t) with hKdef
  have hKc : Continuous K := by
    rw [hKdef]; unfold tableGen; fun_prop
  have hEc : Continuous E := continuous_iff_continuousAt.2 fun s => (hE.2.1 s).continuousAt
  obtain ⟨KM, hKM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := h)).exists_bound_of_continuousOn
    hKc.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := h)).exists_bound_of_continuousOn
    hEc.continuousOn
  have h0mem : (0:ℝ) ∈ Set.Icc 0 h := ⟨le_rfl, hh.le⟩
  have hKM0 : 0 ≤ KM := (norm_nonneg _).trans (hKM 0 h0mem)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h0mem)
  set R : ℕ → ℝ → Matrix n n ℂ := fun N s => E s - ∑ k ∈ Finset.range N, S c ω P p k s with hRdef
  have hsub : ∀ s ∈ Set.Icc (0:ℝ) h, Set.uIcc 0 s ⊆ Set.Icc 0 h := by
    intro s hs
    rw [Set.uIcc_of_le hs.1]
    exact Set.Icc_subset_Icc le_rfl hs.2
  have hint : ∀ s ∈ Set.Icc (0:ℝ) h, ∀ f : ℝ → Matrix n n ℂ, ContinuousOn f (Set.Icc 0 h) →
      IntervalIntegrable (fun t => K t * f t) volume 0 s := fun s hs f hf =>
    (hKc.continuousOn.mul hf).mono (hsub s hs) |>.intervalIntegrable
  have hrec : ∀ N, ∀ s ∈ Set.Icc (0:ℝ) h, R (N+1) s = ∫ t in (0:ℝ)..s, K t * R N t := by
    intro N s hs
    have hFTC : (∫ t in (0:ℝ)..s, K t * E t) = E s - 1 := by
      rw [← hE.1]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ?_)
        (hint s hs E hEc.continuousOn)
      have := hE.2.1 t
      rw [hKdef]
      simpa [neg_mul, smul_mul_assoc] using this
    have hsumS : ContinuousOn (fun t => ∑ k ∈ Finset.range N, S c ω P p k t) (Set.Icc 0 h) :=
      continuousOn_finsetSum _ fun k _ => contOn_S c ω P p hh k
    have h1 : (∫ t in (0:ℝ)..s, K t * R N t)
        = (E s - 1) - ∑ k ∈ Finset.range N, S c ω P p (k+1) s := by
      have e1 : (fun t => K t * R N t)
          = fun t => K t * E t - ∑ k ∈ Finset.range N, K t * S c ω P p k t := by
        funext t; rw [hRdef]; simp only [mul_sub, Finset.mul_sum]
      have hI : ∀ k ∈ Finset.range N,
          IntervalIntegrable (fun t => K t * S c ω P p k t) volume 0 s := fun k _ =>
        hint s hs _ (contOn_S c ω P p hh k)
      have hI2 : IntervalIntegrable (fun t => ∑ k ∈ Finset.range N, K t * S c ω P p k t)
          volume 0 s := by
        have := hint s hs _ hsumS
        simpa only [Finset.mul_sum] using this
      rw [e1, intervalIntegral.integral_sub (hint s hs E hEc.continuousOn) hI2, hFTC,
        intervalIntegral.integral_finsetSum hI]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [S_succ c ω P p E hE hh k hs.1 hs.2]
    rw [h1, hRdef]
    simp only [Finset.sum_range_succ', S_zero]
    abel
  have hbound : ∀ N, ∀ s ∈ Set.Icc (0:ℝ) h, ‖R N s‖ ≤ B * (KM ^ N * s ^ N / (N.factorial : ℝ)) := by
    intro N
    induction N with
    | zero =>
      intro s hs
      simpa [hRdef] using hB s hs
    | succ N ih =>
      intro s hs
      rw [hrec N s hs]
      have hg : IntervalIntegrable
          (fun t : ℝ => KM * (B * (KM ^ N * t ^ N / (N.factorial : ℝ)))) volume 0 s :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      refine (intervalIntegral.norm_integral_le_of_norm_le hs.1 ?_ hg).trans (le_of_eq ?_)
      · refine Filter.Eventually.of_forall fun t ht => ?_
        have htm : t ∈ Set.Icc (0:ℝ) h := ⟨ht.1.le, ht.2.trans hs.2⟩
        exact (norm_mul_le _ _).trans (mul_le_mul (hKM t htm) (ih t htm) (norm_nonneg _) hKM0)
      · have e2 : (fun t : ℝ => KM * (B * (KM ^ N * t ^ N / (N.factorial : ℝ))))
            = fun t : ℝ => (B * KM ^ (N+1) / (N.factorial : ℝ)) * t ^ N := by
          funext t; rw [pow_succ]; ring
        rw [e2, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero N),
          sub_zero, Nat.factorial_succ]
        push_cast
        field_simp
  have hhm : h ∈ Set.Icc (0:ℝ) h := ⟨hh.le, le_rfl⟩
  have hR0 : Filter.Tendsto (fun N => R N h) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun N => hbound N h hhm) ?_
    have := (FloorSemiring.tendsto_pow_div_factorial_atTop (KM * h)).const_mul B
    simpa [mul_pow] using this
  have hpart : Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, S c ω P p k h) Filter.atTop
      (nhds (E h)) := by
    have := (tendsto_const_nhds (x := E h)).sub hR0
    simpa [hRdef] using this
  have hfib : HasSum (fun k => S c ω P p k h)
      (∑' x : Σ k : ℕ, Fin k → Fin A × ℕ, T c ω P p x.2 h) :=
    hsig'.hasSum.sigma fun k => (summable_normT c ω P p hh habs k).of_norm.hasSum
  have := tendsto_nhds_unique hfib.tendsto_sum_nat hpart
  rw [← this]
  exact hsig'.hasSum

end OptLocalHamSim
end

theorem solution : type_of% @OptLocalHamSim.chk_eq_34 := @OptLocalHamSim.chk_eq_34
