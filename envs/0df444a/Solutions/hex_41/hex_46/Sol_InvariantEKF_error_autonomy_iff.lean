-- Prove2me | solution 1 for InvariantEKF.error_autonomy_iff
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:42:20.156019+00:00
-- url     : https://prove2.me/submissions/e3292c5b-344d-4bb7-a812-d1a45ca5e633

import Mathlib
import Definitions.hex_68.hex_7e.Def_InvariantEKF_Basic

open MeasureTheory Matrix Filter Topology

namespace InvariantEKF

theorem _root_.solution {N : ℕ} {U : Type*} (G : Set (Matrix (Fin N) (Fin N) ℝ))
    (hG : IsMatrixLieGroup G) (f : U → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (u : ℝ → U)
    (hexist : ∀ t, 0 < t → ∀ a ∈ G, ∃ χ, IsTrajectory G f u (Set.Ioi 0) χ ∧ χ t = a) :
    (ErrorAutonomous true G f u ↔ ErrorAutonomous false G f u) ∧
    (ErrorAutonomous false G f u ↔
      ∀ t, 0 < t → ∀ a ∈ G, ∀ b ∈ G,
        f (u t) (a * b) = f (u t) a * b + a * f (u t) b - a * f (u t) 1 * b) ∧
    ((∀ t, 0 < t → ∀ a ∈ G, ∀ b ∈ G,
        f (u t) (a * b) = f (u t) a * b + a * f (u t) b - a * f (u t) 1 * b) →
      ∀ χ χbar : ℝ → Matrix (Fin N) (Fin N) ℝ,
        IsTrajectory G f u (Set.Ioi 0) χ → IsTrajectory G f u (Set.Ioi 0) χbar →
        ∀ t, 0 < t →
          HasMatDerivAt (fun s => invError true (χ s) (χbar s))
            (errField true f (u t) (invError true (χ t) (χbar t))) t ∧
          HasMatDerivAt (fun s => invError false (χ s) (χbar s))
            (errField false f (u t) (invError false (χ t) (χbar t))) t) := by
  have cwa_sum : ∀ {α : Type} (S : Set ℝ) (t : ℝ) (s : Finset α) (g : α → ℝ → ℝ),
      (∀ a ∈ s, ContinuousWithinAt (g a) S t) →
      ContinuousWithinAt (fun r => ∑ a ∈ s, g a r) S t := by
    intro α S t s g hg
    induction s using Finset.cons_induction with
    | empty => simp [continuousWithinAt_const]
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact (hg a (Finset.mem_cons_self a s)).add (ih fun b hb => hg b (Finset.mem_cons_of_mem hb))
  have cwa_prod : ∀ {α : Type} (S : Set ℝ) (t : ℝ) (s : Finset α) (g : α → ℝ → ℝ),
      (∀ a ∈ s, ContinuousWithinAt (g a) S t) →
      ContinuousWithinAt (fun r => ∏ a ∈ s, g a r) S t := by
    intro α S t s g hg
    induction s using Finset.cons_induction with
    | empty => simp [continuousWithinAt_const]
    | cons a s ha ih =>
      simp only [Finset.prod_cons]
      exact (hg a (Finset.mem_cons_self a s)).mul (ih fun b hb => hg b (Finset.mem_cons_of_mem hb))
  have hdwa_sum : ∀ {α : Type} (S : Set ℝ) (t : ℝ) (s : Finset α) (g : α → ℝ → ℝ) (g' : α → ℝ),
      (∀ a ∈ s, HasDerivWithinAt (g a) (g' a) S t) →
      HasDerivWithinAt (fun r => ∑ a ∈ s, g a r) (∑ a ∈ s, g' a) S t := by
    intro α S t s g g' hg
    induction s using Finset.cons_induction with
    | empty => simp [hasDerivWithinAt_const]
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact (hg a (Finset.mem_cons_self a s)).add (ih fun b hb => hg b (Finset.mem_cons_of_mem hb))
  have h_det_cont : ∀ (S : Set ℝ) (t : ℝ) (Y : ℝ → Matrix (Fin N) (Fin N) ℝ),
      (∀ i j, ContinuousWithinAt (fun s => Y s i j) S t) →
      ContinuousWithinAt (fun s => (Y s).det) S t := by
    intro S t Y hY
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine cwa_sum S t (Finset.univ : Finset (Equiv.Perm (Fin N))) _ fun σ _ => ?_
    exact continuousWithinAt_const.mul (cwa_prod S t (Finset.univ : Finset (Fin N)) _ fun i _ => hY (σ i) i)
  have h_inv_cont : ∀ (S : Set ℝ) (t : ℝ) (Y : ℝ → Matrix (Fin N) (Fin N) ℝ),
      IsUnit (Y t).det → (∀ i j, ContinuousWithinAt (fun s => Y s i j) S t) →
      ∀ i j, ContinuousWithinAt (fun s => (Y s)⁻¹ i j) S t := by
    intro S t Y hdet hY i j
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
      Matrix.adjugate_apply]
    refine ((h_det_cont S t Y hY).inv₀ hdet.ne_zero).mul ?_
    refine h_det_cont S t _ fun a b => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact continuousWithinAt_const
    · exact hY a b
  have h_mul_zero : ∀ (S : Set ℝ) (t : ℝ) (f g : ℝ → ℝ) (f' : ℝ),
      HasDerivWithinAt f f' S t → f t = 0 → ContinuousWithinAt g S t →
      HasDerivWithinAt (fun s => f s * g s) (f' * g t) S t := by
    intro S t f g f' hf hft hg
    rw [hasDerivWithinAt_iff_tendsto_slope] at hf ⊢
    have hslope : slope (fun s => f s * g s) t = fun s => slope f t s * g s := by
      ext s
      simp only [slope, vsub_eq_sub, smul_eq_mul, hft]
      ring
    rw [hslope]
    exact hf.mul (hg.mono Set.diff_subset)
  have mat_mul_deriv : ∀ (S : Set ℝ) (t : ℝ) (X Y : ℝ → Matrix (Fin N) (Fin N) ℝ)
      (DX DY : Matrix (Fin N) (Fin N) ℝ),
      HasMatDerivWithinAt X DX S t → HasMatDerivWithinAt Y DY S t →
      HasMatDerivWithinAt (fun s => X s * Y s) (DX * Y t + X t * DY) S t := by
    intro S t X Y DX DY hX hY i j
    simp only [Matrix.mul_apply, Matrix.add_apply]
    rw [← Finset.sum_add_distrib]
    exact hdwa_sum S t (Finset.univ : Finset (Fin N)) (fun k s => X s i k * Y s k j)
      (fun k => DX i k * Y t k j + X t i k * DY k j)
      (fun k _ => (hX i k).mul (hY k j))
  have mat_inv_deriv : ∀ (S : Set ℝ) (t : ℝ), t ∈ S →
      ∀ (X : ℝ → Matrix (Fin N) (Fin N) ℝ) (DX : Matrix (Fin N) (Fin N) ℝ),
      (∀ s ∈ S, IsUnit (X s).det) → HasMatDerivWithinAt X DX S t →
      HasMatDerivWithinAt (fun s => (X s)⁻¹) (- (X t)⁻¹ * DX * (X t)⁻¹) S t := by
    intro S t ht X DX hX_unit hX
    have hinv_sub : ∀ s ∈ S, (X s)⁻¹ = (X t)⁻¹ - (X t)⁻¹ * (X s - X t) * (X s)⁻¹ := by
      intro s hs
      have ht_inv := Matrix.nonsing_inv_mul (X t) (hX_unit t ht)
      have hs_inv := Matrix.mul_nonsing_inv (X s) (hX_unit s hs)
      calc (X s)⁻¹
          = (X t)⁻¹ * (X s * (X s)⁻¹) - (X t)⁻¹ * (X s - X t) * (X s)⁻¹ -
              ((X t)⁻¹ * X t - 1) * (X s)⁻¹ := by noncomm_ring
        _ = (X t)⁻¹ * 1 - (X t)⁻¹ * (X s - X t) * (X s)⁻¹ - (1 - 1) * (X s)⁻¹ := by
            rw [hs_inv, ht_inv]
        _ = (X t)⁻¹ - (X t)⁻¹ * (X s - X t) * (X s)⁻¹ := by noncomm_ring
    have hM_deriv : HasMatDerivWithinAt (fun s => (X t)⁻¹ * (X s - X t)) ((X t)⁻¹ * DX) S t := by
      have h1 : HasMatDerivWithinAt (fun _ => (X t)⁻¹) 0 S t :=
        fun i j => hasDerivWithinAt_const t S ((X t)⁻¹ i j)
      have h2 : HasMatDerivWithinAt (fun s => X s - X t) DX S t :=
        fun i j => by simpa using (hX i j).sub_const (X t i j)
      have h3 := mat_mul_deriv S t (fun _ => (X t)⁻¹) (fun s => X s - X t) 0 DX h1 h2
      simpa using h3
    have hY_cont : ∀ i j, ContinuousWithinAt (fun s => (X s)⁻¹ i j) S t :=
      h_inv_cont S t X (hX_unit t ht) (fun i j => (hX i j).continuousWithinAt)
    have hMY_deriv : HasMatDerivWithinAt (fun s => (X t)⁻¹ * (X s - X t) * (X s)⁻¹)
        ((X t)⁻¹ * DX * (X t)⁻¹) S t := by
      intro i j
      simp only [Matrix.mul_apply]
      refine hdwa_sum S t (Finset.univ : Finset (Fin N))
        (fun k s => (∑ l, (X t)⁻¹ i l * (X s - X t) l k) * (X s)⁻¹ k j)
        (fun k => (∑ l, (X t)⁻¹ i l * DX l k) * (X t)⁻¹ k j) fun k _ => ?_
      refine h_mul_zero S t _ _ _ (hM_deriv i k) ?_ (hY_cont k j)
      simp
    intro i j
    have h_sub : HasDerivWithinAt
        (fun s => ((X t)⁻¹ - (X t)⁻¹ * (X s - X t) * (X s)⁻¹) i j)
        ((- (X t)⁻¹ * DX * (X t)⁻¹) i j) S t := by
      simp only [Matrix.sub_apply, Matrix.neg_mul, Matrix.neg_apply]
      exact (hMY_deriv i j).const_sub _
    exact h_sub.congr (fun s hs => congr_fun (congr_fun (hinv_sub s hs) i) j)
      (congr_fun (congr_fun (hinv_sub t ht) i) j)
  let Aff := ∀ t, 0 < t → ∀ a ∈ G, ∀ b ∈ G,
    f (u t) (a*b) = f (u t) a * b + a * f (u t) b - a * f (u t) 1 * b
  have forward (hf : Aff) :
      ∀ χ χbar, IsTrajectory G f u (Set.Ioi 0) χ → IsTrajectory G f u (Set.Ioi 0) χbar →
      ∀ t, 0 < t →
      HasMatDerivAt (fun s => invError true (χ s) (χbar s))
        (errField true f (u t) (invError true (χ t) (χbar t))) t ∧
      HasMatDerivAt (fun s => invError false (χ s) (χbar s))
        (errField false f (u t) (invError false (χ t) (χbar t))) t := by
    intro Y X hY hX t ht
    apply And.symm
    constructor
    · let χ := X
      let χbar := Y
      have hχ := hX
      have hχbar := hY
      have ht_mem : t ∈ Set.Ioi (0 : ℝ) := ht
      have hχbar_unit : ∀ s ∈ Set.Ioi (0 : ℝ), IsUnit (χbar s).det :=
        fun s hs => (hG.2.1 (χbar s) (hχbar.1 s hs)).1
      have hχ_t : χ t ∈ G := hχ.1 t ht_mem
      have hχbar_t : χbar t ∈ G := hχbar.1 t ht_mem
      have hχbar_inv_t : (χbar t)⁻¹ ∈ G := (hG.2.1 (χbar t) hχbar_t).2
      have hη_t : invError false (χbar t) (χ t) ∈ G := by
        simpa [invError] using hG.2.2.1 (χ t) hχ_t (χbar t)⁻¹ hχbar_inv_t
      have h_reconstruct : χ t = invError false (χbar t) (χ t) * χbar t := by
        simp only [invError, Bool.false_eq_true, ↓reduceIte, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul (χbar t) (hχbar_unit t ht_mem), Matrix.mul_one]
      
      have h_inv_d := mat_inv_deriv (Set.Ioi 0) t ht_mem χbar (f (u t) (χbar t))
        hχbar_unit (hχbar.2 t ht_mem)
      have h_prod_d := mat_mul_deriv (Set.Ioi 0) t χ (fun s => (χbar s)⁻¹)
        (f (u t) (χ t)) (- (χbar t)⁻¹ * f (u t) (χbar t) * (χbar t)⁻¹)
        (hχ.2 t ht_mem) h_inv_d
      have h_alg : f (u t) (χ t) * (χbar t)⁻¹ +
          χ t * (- (χbar t)⁻¹ * f (u t) (χbar t) * (χbar t)⁻¹) =
          errField false f (u t) (invError false (χbar t) (χ t)) := by
        set η := invError false (χbar t) (χ t)
        set b := χbar t
        have hbb : b * b⁻¹ = 1 := Matrix.mul_nonsing_inv b (hχbar_unit t ht_mem)
        have hf_eq : f (u t) (χ t) = f (u t) η * b + η * f (u t) b - η * f (u t) 1 * b := by
          conv_lhs => rw [h_reconstruct]
          exact hf t ht η hη_t b hχbar_t
        simp only [errField, Bool.false_eq_true, ↓reduceIte]
        calc f (u t) (χ t) * b⁻¹ + χ t * (- b⁻¹ * f (u t) b * b⁻¹)
            = (f (u t) η * b + η * f (u t) b - η * f (u t) 1 * b) * b⁻¹ +
                (η * b) * (- b⁻¹ * f (u t) b * b⁻¹) := by
              rw [hf_eq, ← h_reconstruct]
          _ = f (u t) η * (b * b⁻¹) - η * f (u t) 1 * (b * b⁻¹) +
                η * (1 - b * b⁻¹) * f (u t) b * b⁻¹ := by noncomm_ring
          _ = f (u t) η * 1 - η * f (u t) 1 * 1 + η * (1 - 1) * f (u t) b * b⁻¹ := by rw [hbb]
          _ = f (u t) η - η * f (u t) 1 := by noncomm_ring
      rw [h_alg] at h_prod_d
      exact fun i j => (h_prod_d i j).hasDerivAt (Ioi_mem_nhds ht)
    · let χ := X
      let χbar := Y
      have hχ := hX
      have hχbar := hY
      have ht_mem : t ∈ Set.Ioi (0 : ℝ) := ht
      have hχbar_unit : ∀ s ∈ Set.Ioi (0 : ℝ), IsUnit (χbar s).det :=
        fun s hs => (hG.2.1 (χbar s) (hχbar.1 s hs)).1
      have hχ_t : χ t ∈ G := hχ.1 t ht_mem
      have hχbar_t : χbar t ∈ G := hχbar.1 t ht_mem
      have hχbar_inv_t : (χbar t)⁻¹ ∈ G := (hG.2.1 (χbar t) hχbar_t).2
      have hη_t : invError true (χbar t) (χ t) ∈ G := by
        simpa [invError] using hG.2.2.1 (χbar t)⁻¹ hχbar_inv_t (χ t) hχ_t
      have h_reconstruct : χ t = χbar t * invError true (χbar t) (χ t) := by
        simp only [invError, ↓reduceIte, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv (χbar t) (hχbar_unit t ht_mem), Matrix.one_mul]
      
      have h_inv_d := mat_inv_deriv (Set.Ioi 0) t ht_mem χbar (f (u t) (χbar t))
        hχbar_unit (hχbar.2 t ht_mem)
      have h_prod_d := mat_mul_deriv (Set.Ioi 0) t (fun s => (χbar s)⁻¹) χ
        (- (χbar t)⁻¹ * f (u t) (χbar t) * (χbar t)⁻¹) (f (u t) (χ t))
        h_inv_d (hχ.2 t ht_mem)
      have h_alg : (- (χbar t)⁻¹ * f (u t) (χbar t) * (χbar t)⁻¹) * χ t +
          (χbar t)⁻¹ * f (u t) (χ t) =
          errField true f (u t) (invError true (χbar t) (χ t)) := by
        set η := invError true (χbar t) (χ t)
        set a := χbar t
        have ha_inv : a⁻¹ * a = 1 := Matrix.nonsing_inv_mul a (hχbar_unit t ht_mem)
        have hf_eq : f (u t) (χ t) = f (u t) a * η + a * f (u t) η - a * f (u t) 1 * η := by
          conv_lhs => rw [h_reconstruct]
          exact hf t ht a hχbar_t η hη_t
        simp only [errField, ↓reduceIte]
        calc (- a⁻¹ * f (u t) a * a⁻¹) * χ t + a⁻¹ * f (u t) (χ t)
            = (- a⁻¹ * f (u t) a * a⁻¹) * (a * η) +
                a⁻¹ * (f (u t) a * η + a * f (u t) η - a * f (u t) 1 * η) := by
              rw [hf_eq, ← h_reconstruct]
          _ = (a⁻¹ * a) * f (u t) η - (a⁻¹ * a) * f (u t) 1 * η +
                a⁻¹ * f (u t) a * (1 - a⁻¹ * a) * η := by noncomm_ring
          _ = 1 * f (u t) η - 1 * f (u t) 1 * η + a⁻¹ * f (u t) a * (1 - 1) * η := by rw [ha_inv]
          _ = f (u t) η - f (u t) 1 * η := by noncomm_ring
      rw [h_alg] at h_prod_d
      exact fun i j => (h_prod_d i j).hasDerivAt (Ioi_mem_nhds ht)
  have rev (l : Bool) (hauto : ErrorAutonomous l G f u) : Aff := by
    obtain ⟨g, hg⟩ := hauto
    intro t ht a ha b hb
    have unit (z) (hz : z ∈ G) := (hG.2.1 z hz).1
    have eval (x y : Matrix (Fin N) (Fin N) ℝ) (hx : x ∈ G) (hy : y ∈ G) :
        (if l then (-x⁻¹ * f (u t) x * x⁻¹) * y + x⁻¹ * f (u t) y
         else f (u t) y * x⁻¹ + y * (-x⁻¹ * f (u t) x * x⁻¹)) =
        g (u t) (invError l x y) := by
      obtain ⟨X, hX, rfl⟩ := hexist t ht x hx
      obtain ⟨Y, hY, rfl⟩ := hexist t ht y hy
      have hi := mat_inv_deriv (Set.Ioi 0) t ht X _ (fun s hs => unit _ (hX.1 s hs)) (hX.2 t ht)
      have he := hg X Y hX hY t ht
      cases l
      · have h := mat_mul_deriv (Set.Ioi 0) t Y (fun s => (X s)⁻¹) _ _ (hY.2 t ht) hi
        ext i j
        exact ((h i j).hasDerivAt (Ioi_mem_nhds ht)).unique (he i j)
      · have h := mat_mul_deriv (Set.Ioi 0) t (fun s => (X s)⁻¹) Y _ _ hi (hY.2 t ht)
        ext i j
        exact ((h i j).hasDerivAt (Ioi_mem_nhds ht)).unique (he i j)
    cases l
    · have e := eval b (a*b) hb (hG.2.2.1 a ha b hb)
      have e' := eval 1 a hG.1 ha
      simp [invError, mul_assoc, Matrix.mul_nonsing_inv b (unit b hb), mul_sub, sub_mul] at e e'
      have E := congrArg (fun z => z*b) (e.trans e'.symm)
      simp [add_mul, sub_mul, mul_assoc, Matrix.nonsing_inv_mul b (unit b hb)] at E
      simp only [← mul_assoc b b⁻¹, Matrix.mul_nonsing_inv b (unit b hb), one_mul] at E
      linear_combination (norm := noncomm_ring) E
    · have e := eval a (a*b) ha (hG.2.2.1 a ha b hb)
      have e' := eval 1 b hG.1 hb
      simp [invError, ← mul_assoc, Matrix.nonsing_inv_mul a (unit a ha)] at e e'
      have E := congrArg (fun z => a*z) (e.trans e'.symm)
      simp [mul_add, mul_sub, ← mul_assoc, Matrix.mul_nonsing_inv a (unit a ha)] at E
      simp only [mul_assoc _ a⁻¹ a, Matrix.nonsing_inv_mul a (unit a ha), mul_one] at E
      linear_combination (norm := noncomm_ring) E
  have left (h : Aff) : ErrorAutonomous true G f u :=
    ⟨_, fun X Y hX hY t ht => (forward h X Y hX hY t ht).1⟩
  have right (h : Aff) : ErrorAutonomous false G f u :=
    ⟨_, fun X Y hX hY t ht => (forward h X Y hX hY t ht).2⟩
  exact ⟨⟨fun h => right (rev _ h), fun h => left (rev _ h)⟩, ⟨rev _, right⟩, forward⟩

end InvariantEKF
