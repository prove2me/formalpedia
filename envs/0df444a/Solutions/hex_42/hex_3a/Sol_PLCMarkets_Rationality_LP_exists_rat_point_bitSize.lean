-- Prove2me | solution 1 for PLCMarkets.Rationality.LP.exists_rat_point_bitSize
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:58:15.991372+00:00
-- url     : https://prove2.me/submissions/2b70495c-e664-4c3c-8221-83faa7f36dc3

import Mathlib
import Definitions.hex_06.hex_c9.Def_PLCMarkets_Rationality_EncodingSize

namespace PLCMarkets.Rationality.LPAux
open PLCMarkets.Rationality Matrix

lemma bitSize_div_le (a b : ℤ) (hb : b ≠ 0) :
    bitSize ((a : ℚ) / b) ≤ Nat.size a.natAbs + Nat.size b.natAbs := by
  have h : ((a : ℚ) / b) = Rat.divInt a b := by rw [Rat.divInt_eq_div]
  unfold bitSize
  rw [h]
  apply add_le_add
  · apply Nat.size_le_size
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd a hb))
  · apply Nat.size_le_size
    have h2 := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd a b)
    simp only [Int.natAbs_natCast] at h2
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hb) h2

lemma size_det_le {V : Type} [Fintype V] [DecidableEq V] (Q : Matrix V V ℤ) (H : ℕ)
    (h : ∀ i j, |Q i j| ≤ (H : ℤ)) :
    Nat.size Q.det.natAbs ≤ (Fintype.card V) ^ 2 + Fintype.card V * Nat.size H + 1 := by
  set N := Fintype.card V
  have hd := Matrix.det_le (abv := AbsoluteValue.abs) (A := Q) (x := (H : ℤ)) (fun i j => h i j)
  simp only [AbsoluteValue.abs_apply, nsmul_eq_mul] at hd
  have h1 : Q.det.natAbs ≤ N.factorial * H ^ N := by
    have : ((Q.det.natAbs : ℕ) : ℤ) ≤ ((N.factorial * H ^ N : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast; exact hd
    exact_mod_cast this
  have h2 : N.factorial ≤ 2 ^ (N ^ 2) := by
    calc N.factorial ≤ N ^ N := Nat.factorial_le_pow N
      _ ≤ (2 ^ N) ^ N := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le N
      _ = 2 ^ (N ^ 2) := by rw [← pow_mul, sq]
  have h3 : H ^ N ≤ 2 ^ (N * Nat.size H) := by
    calc H ^ N ≤ (2 ^ Nat.size H) ^ N := Nat.pow_le_pow_left (Nat.lt_size_self H).le N
      _ = 2 ^ (N * Nat.size H) := by rw [← pow_mul, mul_comm]
  rw [Nat.size_le]
  calc Q.det.natAbs ≤ N.factorial * H ^ N := h1
    _ ≤ 2 ^ (N ^ 2) * 2 ^ (N * Nat.size H) := Nat.mul_le_mul h2 h3
    _ < 2 ^ (N ^ 2 + N * Nat.size H + 1) := by
      rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)


section Vert
set_option linter.unusedSectionVars false
variable {V R : Type} [Fintype V] [Fintype R] (row : R → V → ℝ) (β : R → ℝ)

/-- directions keeping all constraints active at `z` active -/
def Kern (z : V → ℝ) : Submodule ℝ (V → ℝ) where
  carrier := {d | ∀ r, row r ⬝ᵥ z = β r → row r ⬝ᵥ d = 0}
  add_mem' := by
    intro a b ha hb r hr
    rw [dotProduct_add, ha r hr, hb r hr, add_zero]
  zero_mem' := by intro r _; simp
  smul_mem' := by
    intro c a ha r hr
    rw [dotProduct_smul, ha r hr, smul_zero]

lemma mem_Kern {z d : V → ℝ} : d ∈ Kern row β z ↔ ∀ r, row r ⬝ᵥ z = β r → row r ⬝ᵥ d = 0 :=
  Iff.rfl

/-- one step: move along `d'` to the first blocking constraint -/
lemma step_move (z d : V → ℝ) (c : V → ℝ) (hF : ∀ r, row r ⬝ᵥ z ≤ β r)
    (hdK : d ∈ Kern row β z) (hc : 0 ≤ c ⬝ᵥ d) (hpos : ∃ r, 0 < row r ⬝ᵥ d) :
    ∃ z', (∀ r, row r ⬝ᵥ z' ≤ β r) ∧ c ⬝ᵥ z ≤ c ⬝ᵥ z' ∧ Kern row β z' < Kern row β z := by
  classical
  set P := Finset.univ.filter (fun r => 0 < row r ⬝ᵥ d) with hP
  have hPne : P.Nonempty := by
    obtain ⟨r, hr⟩ := hpos; exact ⟨r, by simp [hP, hr]⟩
  obtain ⟨r0, hr0P, hr0min⟩ := Finset.exists_min_image P
    (fun r => (β r - row r ⬝ᵥ z) / (row r ⬝ᵥ d)) hPne
  have hr0d : 0 < row r0 ⬝ᵥ d := by simpa [hP] using hr0P
  set s := (β r0 - row r0 ⬝ᵥ z) / (row r0 ⬝ᵥ d) with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith [hF r0]) hr0d.le
  refine ⟨z + s • d, ?_, ?_, ?_⟩
  · intro r
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    by_cases hr : 0 < row r ⬝ᵥ d
    · have h1 := hr0min r (by simp [hP, hr])
      have h2 : s * (row r ⬝ᵥ d) ≤ β r - row r ⬝ᵥ z := by
        calc s * (row r ⬝ᵥ d) ≤ (β r - row r ⬝ᵥ z) / (row r ⬝ᵥ d) * (row r ⬝ᵥ d) :=
              mul_le_mul_of_nonneg_right h1 hr.le
          _ = β r - row r ⬝ᵥ z := div_mul_cancel₀ _ hr.ne'
      linarith
    · push Not at hr
      have := mul_nonpos_of_nonneg_of_nonpos hs0 hr
      linarith [hF r]
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    nlinarith
  · have hact0 : row r0 ⬝ᵥ (z + s • d) = β r0 := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hs, div_mul_cancel₀ _ hr0d.ne']
      ring
    have hle : Kern row β (z + s • d) ≤ Kern row β z := by
      intro e he r hr
      apply he r
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hdK r hr, mul_zero, add_zero, hr]
    refine lt_of_le_of_ne hle ?_
    intro heq
    have : d ∈ Kern row β (z + s • d) := heq ▸ hdK
    have := this r0 hact0
    linarith

lemma exists_vertex (hspan : ∀ d : V → ℝ, (∀ r, row r ⬝ᵥ d = 0) → d = 0)
    (c : V → ℝ) (U : ℝ) (hbdd : ∀ z, (∀ r, row r ⬝ᵥ z ≤ β r) → c ⬝ᵥ z ≤ U)
    (z0 : V → ℝ) (hz0 : ∀ r, row r ⬝ᵥ z0 ≤ β r) :
    ∃ v, (∀ r, row r ⬝ᵥ v ≤ β r) ∧ c ⬝ᵥ z0 ≤ c ⬝ᵥ v ∧ Kern row β v = ⊥ := by
  suffices H : ∀ n, ∀ z, (∀ r, row r ⬝ᵥ z ≤ β r) → c ⬝ᵥ z0 ≤ c ⬝ᵥ z →
      Module.finrank ℝ (Kern row β z) = n →
      ∃ v, (∀ r, row r ⬝ᵥ v ≤ β r) ∧ c ⬝ᵥ z0 ≤ c ⬝ᵥ v ∧ Kern row β v = ⊥ from
    H _ z0 hz0 le_rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro z hz hcz hn
  by_cases hK : Kern row β z = ⊥
  · exact ⟨z, hz, hcz, hK⟩
  obtain ⟨d, hdK, hd0⟩ := (Submodule.ne_bot_iff _).mp hK
  -- choose direction
  have hdir : ∃ d', d' ∈ Kern row β z ∧ 0 ≤ c ⬝ᵥ d' ∧ ∃ r, 0 < row r ⬝ᵥ d' := by
    have hnz : ∃ r, row r ⬝ᵥ d ≠ 0 := by
      by_contra h; push Not at h; exact hd0 (hspan d h)
    -- unbounded ray argument
    have key : ∀ e ∈ Kern row β z, 0 < c ⬝ᵥ e → ∃ r, 0 < row r ⬝ᵥ e := by
      intro e _ hce
      by_contra h
      push Not at h
      set t := (U - c ⬝ᵥ z) / (c ⬝ᵥ e) + 1
      have ht : 0 ≤ t := by
        have : 0 ≤ U - c ⬝ᵥ z := by linarith [hbdd z hz]
        positivity
      have hfe : ∀ r, row r ⬝ᵥ (z + t • e) ≤ β r := by
        intro r
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        nlinarith [hz r, h r]
      have := hbdd _ hfe
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at this
      have h2 : t * (c ⬝ᵥ e) = U - c ⬝ᵥ z + c ⬝ᵥ e := by
        simp only [t]; field_simp
      linarith
    rcases lt_trichotomy (c ⬝ᵥ d) 0 with h | h | h
    · refine ⟨-d, Submodule.neg_mem _ hdK, ?_, ?_⟩
      · rw [dotProduct_neg]; linarith
      · exact key (-d) (Submodule.neg_mem _ hdK) (by rw [dotProduct_neg]; linarith)
    · obtain ⟨r, hr⟩ := hnz
      rcases lt_or_gt_of_ne hr with hr | hr
      · refine ⟨-d, Submodule.neg_mem _ hdK, by rw [dotProduct_neg, h, neg_zero], r, ?_⟩
        rw [dotProduct_neg]; linarith
      · exact ⟨d, hdK, h.ge, r, hr⟩
    · exact ⟨d, hdK, h.le, key d hdK h⟩
  obtain ⟨d', hd'K, hcd', hpos⟩ := hdir
  obtain ⟨z', hz', hcz', hlt⟩ := step_move row β z d' c hz hd'K hcd' hpos
  have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
  exact ih _ (hn ▸ hlt') z' hz' (hcz.trans hcz') rfl

end Vert


lemma span_active_top {V R : Type} [Fintype V] [DecidableEq V] [Fintype R]
    (row : R → V → ℝ) (β : R → ℝ) (v : V → ℝ) (hK : Kern row β v = ⊥) :
    ⊤ ≤ Submodule.span ℝ (row '' {r | row r ⬝ᵥ v = β r}) := by
  by_contra hcon
  have hlt : Submodule.span ℝ (row '' {r | row r ⬝ᵥ v = β r}) < ⊤ :=
    lt_of_le_of_ne le_top (fun h => hcon (h ▸ le_rfl))
  obtain ⟨f, hf0, hfk⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  set d : V → ℝ := fun m => f (fun j => if m = j then 1 else 0)
  have hfd : ∀ w : V → ℝ, f w = w ⬝ᵥ d := by
    intro w
    rw [LinearMap.pi_apply_eq_sum_univ f w]
    simp [dotProduct, d]
  have hdK : d ∈ Kern row β v := by
    intro r hr
    have : row r ∈ LinearMap.ker f := hfk (Submodule.subset_span ⟨r, hr, rfl⟩)
    rw [LinearMap.mem_ker, hfd] at this
    exact this
  rw [hK, Submodule.mem_bot] at hdK
  apply hf0
  refine LinearMap.ext fun w => ?_
  rw [hfd, hdK]; simp

lemma mulVec_inj {V : Type} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (h : A.det ≠ 0)
    {x y : V → ℝ} (hxy : A *ᵥ x = A *ᵥ y) : x = y := by
  have := congrArg (fun w => A⁻¹ *ᵥ w) hxy
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mulVec] at this
  exact this

lemma vertex_rat {V R : Type} [Fintype V] [DecidableEq V] [Fintype R]
    (row : R → V → ℝ) (β : R → ℝ) (D H : ℕ) (hD : 0 < D)
    (hrow : ∀ r m, ∃ k : ℤ, (D : ℝ) * row r m = k ∧ |k| ≤ H)
    (hβ : ∀ r, ∃ k : ℤ, (D : ℝ) * β r = k ∧ |k| ≤ H)
    (v : V → ℝ) (hK : Kern row β v = ⊥) :
    ∃ q : V → ℚ, (∀ m, v m = q m) ∧ ∀ m,
      Nat.size ((q m).num.natAbs) + Nat.size (q m).den ≤
        2 * ((Fintype.card V) ^ 2 + Fintype.card V * Nat.size H + 1) := by
  classical
  have hsp := span_active_top row β v hK
  obtain ⟨b, hbS, hspan_b, hli⟩ := exists_linearIndependent ℝ (row '' {r | row r ⬝ᵥ v = β r})
  have hsp' : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : b → V → ℝ)) := by
    rw [Subtype.range_coe, hspan_b]; exact hsp
  let B := Module.Basis.mk hli hsp'
  let e : V ≃ b := (Pi.basisFun ℝ V).indexEquiv B
  let Q : Matrix V V ℝ := fun m => (e m).val
  have hQli : LinearIndependent ℝ Q.row := hli.comp e e.injective
  have hQdet : Q.det ≠ 0 := by
    have := (Matrix.linearIndependent_rows_iff_isUnit.mp hQli)
    rw [Matrix.isUnit_iff_isUnit_det] at this
    exact this.ne_zero
  have hmem : ∀ m, ∃ r, row r ⬝ᵥ v = β r ∧ row r = (e m).val := by
    intro m
    obtain ⟨r, hr, hre⟩ := hbS (e m).prop
    exact ⟨r, hr, hre⟩
  choose rs hrs_act hrs_eq using hmem
  choose K hK1 hK2 using hrow
  choose Bk hB1 hB2 using hβ
  let Qi : Matrix V V ℤ := Matrix.of fun m m' => K (rs m) m'
  let bi : V → ℤ := fun m => Bk (rs m)
  let Qr : Matrix V V ℝ := (Int.castRingHom ℝ).mapMatrix Qi
  let br : V → ℝ := fun m => (bi m : ℝ)
  have hQr : Qr = (D : ℝ) • Q := by
    ext m m'
    simp only [Qr, Qi, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eq_intCast,
      Q]
    rw [← hK1, hrs_eq]
    rfl
  have hQrv : Qr *ᵥ v = br := by
    ext m
    simp only [hQr, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, br, bi]
    rw [← hB1, ← hrs_act m]
    simp [Matrix.mulVec, Q, hrs_eq]
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hQrdet : Qr.det ≠ 0 := by
    rw [hQr, Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hDpos.ne') hQdet
  have hdetcast : Qr.det = ((Qi.det : ℤ) : ℝ) := by
    simp only [Qr]; rw [← RingHom.map_det]; simp
  have hupd : ∀ m, Qr.updateCol m br = (Int.castRingHom ℝ).mapMatrix (Qi.updateCol m bi) := by
    intro m; ext i j
    simp only [Matrix.updateCol_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Qr, br]
    split_ifs <;> simp
  have hcram : (Qr.det) • v = Qr.cramer br := by
    apply mulVec_inj hQrdet
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, hQrv]
  have hQidet : Qi.det ≠ 0 := by
    intro h; apply hQrdet; rw [hdetcast, h]; simp
  refine ⟨fun m => (((Qi.updateCol m bi).det : ℤ) : ℚ) / ((Qi.det : ℤ) : ℚ), ?_, ?_⟩
  · intro m
    have h1 := congrFun hcram m
    rw [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, hupd, hdetcast, ← RingHom.map_det] at h1
    simp only [eq_intCast] at h1
    have hne : ((Qi.det : ℤ) : ℝ) ≠ 0 := by rw [← hdetcast]; exact hQrdet
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, eq_div_iff hne, mul_comm]
    exact h1
  · intro m
    have hb := bitSize_div_le ((Qi.updateCol m bi).det) Qi.det hQidet
    unfold PLCMarkets.Rationality.bitSize at hb
    have hent : ∀ i j, |Qi i j| ≤ (H : ℤ) := fun i j => hK2 _ _
    have h1 := size_det_le Qi H hent
    have h2 := size_det_le (Qi.updateCol m bi) H (by
      intro i j
      simp only [Matrix.updateCol_apply]
      split_ifs
      · exact hB2 _
      · exact hent i j)
    dsimp only
    omega

section Aug
variable {ι : Type} [Fintype ι]

lemma dot_zero_elim (a : ι → ℝ) (z : Option ι → ℝ) :
    (fun v : Option ι => v.elim (0 : ℝ) a) ⬝ᵥ z = ∑ m, a m * z (some m) := by
  simp [dotProduct, Fintype.sum_option]

lemma dot_one_elim (a : ι → ℝ) (z : Option ι → ℝ) :
    (fun v : Option ι => v.elim (1 : ℝ) a) ⬝ᵥ z = z none + ∑ m, a m * z (some m) := by
  simp [dotProduct, Fintype.sum_option]

lemma dot_t (z : Option ι → ℝ) :
    (fun v : Option ι => v.elim (1 : ℝ) (fun _ => 0)) ⬝ᵥ z = z none := by
  simp [dotProduct, Fintype.sum_option]

lemma dot_neg [DecidableEq ι] (w : Option ι) (z : Option ι → ℝ) :
    (fun v : Option ι => if v = w then (-1 : ℝ) else 0) ⬝ᵥ z = - z w := by
  simp [dotProduct]

end Aug

end PLCMarkets.Rationality.LPAux

open PLCMarkets.Rationality.LPAux in
theorem solution
    {ι κ σ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype σ]
    (A : κ → ι → ℚ) (b : κ → ℚ) (A' : σ → ι → ℚ) (b' : σ → ℚ) (D H : ℕ)
    (hD : 0 < D) (hDH : D ≤ H)
    (hA : ∀ r m, ∃ k : ℤ, (D : ℚ) * A r m = k ∧ |k| ≤ H)
    (hb : ∀ r, ∃ k : ℤ, (D : ℚ) * b r = k ∧ |k| ≤ H)
    (hA' : ∀ s m, ∃ k : ℤ, (D : ℚ) * A' s m = k ∧ |k| ≤ H)
    (hb' : ∀ s, ∃ k : ℤ, (D : ℚ) * b' s = k ∧ |k| ≤ H)
    (z₀ : ι → ℝ) (h₀ : ∀ m, 0 ≤ z₀ m)
    (h₁ : ∀ r, ∑ m, (A r m : ℝ) * z₀ m ≤ b r)
    (h₂ : ∀ s, ∑ m, (A' s m : ℝ) * z₀ m < b' s) :
    ∃ z : ι → ℚ, (∀ m, 0 ≤ z m) ∧ (∀ r, ∑ m, A r m * z m ≤ b r) ∧
      (∀ s, ∑ m, A' s m * z m < b' s) ∧
      ∀ m, PLCMarkets.Rationality.bitSize (z m) ≤
        2 * ((Fintype.card ι + 1) ^ 2 + (Fintype.card ι + 1) * Nat.size H + 1) := by
  classical
  set slack : σ → ℝ := fun s => (b' s : ℝ) - ∑ m, (A' s m : ℝ) * z₀ m with hslack_def
  have hslack : ∀ s, 0 < slack s := fun s => by simp only [slack]; linarith [h₂ s]
  set T : Finset ℝ := (Finset.univ.image slack) ∪ {1} with hT
  have hTne : T.Nonempty := ⟨1, by simp [T]⟩
  set t0 := T.min' hTne with ht0
  have ht0pos : 0 < t0 := by
    have hmem := Finset.min'_mem T hTne
    rw [← ht0] at hmem
    simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hmem
    rcases hmem with ⟨s, hs⟩ | h
    · rw [← hs]; exact hslack s
    · rw [h]; norm_num
  have ht01 : t0 ≤ 1 := Finset.min'_le _ _ (by simp [T])
  have ht0s : ∀ s, t0 ≤ slack s := fun s => Finset.min'_le _ _ (by simp [T])
  let row : (κ ⊕ σ ⊕ Unit ⊕ Option ι) → Option ι → ℝ :=
    Sum.elim (fun r v => v.elim 0 (fun m => (A r m : ℝ)))
      (Sum.elim (fun s v => v.elim 1 (fun m => (A' s m : ℝ)))
        (Sum.elim (fun _ v => v.elim 1 (fun _ => 0))
          (fun w v => if v = w then -1 else 0)))
  let β : (κ ⊕ σ ⊕ Unit ⊕ Option ι) → ℝ :=
    Sum.elim (fun r => (b r : ℝ)) (Sum.elim (fun s => (b' s : ℝ)) (Sum.elim (fun _ => 1) (fun _ => 0)))
  have hspan : ∀ d : Option ι → ℝ, (∀ r, row r ⬝ᵥ d = 0) → d = 0 := by
    intro d h
    funext w
    have := h (Sum.inr (Sum.inr (Sum.inr w)))
    simp only [row, Sum.elim_inr, dot_neg] at this
    simp only [Pi.zero_apply]; linarith
  let c : Option ι → ℝ := fun v => v.elim 1 (fun _ => 0)
  have hbdd : ∀ z, (∀ r, row r ⬝ᵥ z ≤ β r) → c ⬝ᵥ z ≤ 1 := by
    intro z hz
    have := hz (Sum.inr (Sum.inr (Sum.inl ())))
    simp only [row, β, Sum.elim_inr, Sum.elim_inl, dot_t] at this
    simp only [c, dot_t]; exact this
  let z0 : Option ι → ℝ := fun v => v.elim t0 z₀
  have hz0 : ∀ r, row r ⬝ᵥ z0 ≤ β r := by
    intro r
    rcases r with r | s | u | w
    · simp only [row, β, Sum.elim_inl, dot_zero_elim]; simp only [z0, Option.elim]; exact h₁ r
    · simp only [row, β, Sum.elim_inr, Sum.elim_inl, dot_one_elim]; simp only [z0, Option.elim]
      have := ht0s s; simp only [slack] at this; linarith
    · simp only [row, β, Sum.elim_inr, Sum.elim_inl, dot_t]; simp only [z0, Option.elim]; exact ht01
    · simp only [row, β, Sum.elim_inr, dot_neg, z0]
      rcases w with _ | m
      · simp only [Option.elim]; linarith
      · simp only [Option.elim]; linarith [h₀ m]
  obtain ⟨v, hv, hcv, hK⟩ := exists_vertex row β hspan c 1 hbdd z0 hz0
  have hcv' : t0 ≤ v none := by
    simp only [c, dot_t] at hcv; simp only [z0, Option.elim] at hcv; exact hcv
  have hrow : ∀ r m, ∃ k : ℤ, (D : ℝ) * row r m = k ∧ |k| ≤ H := by
    have hDH' : |(D : ℤ)| ≤ (H : ℤ) := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hDH
    intro r m
    rcases r with r | s | u | w
    · rcases m with _ | m
      · exact ⟨0, by simp [row], by simp⟩
      · obtain ⟨k, hk, hkH⟩ := hA r m
        refine ⟨k, ?_, hkH⟩
        simp only [row, Sum.elim_inl, Option.elim]
        exact_mod_cast hk
    · rcases m with _ | m
      · exact ⟨D, by simp [row], hDH'⟩
      · obtain ⟨k, hk, hkH⟩ := hA' s m
        refine ⟨k, ?_, hkH⟩
        simp only [row, Sum.elim_inl, Sum.elim_inr, Option.elim]
        exact_mod_cast hk
    · rcases m with _ | m
      · exact ⟨D, by simp [row], hDH'⟩
      · exact ⟨0, by simp [row], by simp⟩
    · by_cases hmw : m = w
      · refine ⟨-(D : ℤ), by simp [row, hmw], by rw [abs_neg]; exact hDH'⟩
      · exact ⟨0, by simp [row, hmw], by simp⟩
  have hβ : ∀ r, ∃ k : ℤ, (D : ℝ) * β r = k ∧ |k| ≤ H := by
    have hDH' : |(D : ℤ)| ≤ (H : ℤ) := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hDH
    intro r
    rcases r with r | s | u | w
    · obtain ⟨k, hk, hkH⟩ := hb r
      exact ⟨k, by simp only [β, Sum.elim_inl]; exact_mod_cast hk, hkH⟩
    · obtain ⟨k, hk, hkH⟩ := hb' s
      exact ⟨k, by simp only [β, Sum.elim_inl, Sum.elim_inr]; exact_mod_cast hk, hkH⟩
    · exact ⟨D, by simp [β], hDH'⟩
    · exact ⟨0, by simp [β], by simp⟩
  obtain ⟨q, hvq, hbits⟩ := vertex_rat row β D H hD hrow hβ v hK
  refine ⟨fun m => q (some m), ?_, ?_, ?_, ?_⟩
  · intro m
    have := hv (Sum.inr (Sum.inr (Sum.inr (some m))))
    simp only [row, β, Sum.elim_inr, dot_neg] at this
    rw [hvq] at this
    have h' : (0 : ℝ) ≤ (q (some m) : ℝ) := by linarith
    exact_mod_cast h'
  · intro r
    have := hv (Sum.inl r)
    simp only [row, β, Sum.elim_inl, dot_zero_elim] at this
    simp only [hvq] at this
    have h' : ((∑ m, A r m * q (some m) : ℚ) : ℝ) ≤ ((b r : ℚ) : ℝ) := by
      push_cast; exact this
    exact_mod_cast h'
  · intro s
    have := hv (Sum.inr (Sum.inl s))
    simp only [row, β, Sum.elim_inl, Sum.elim_inr, dot_one_elim] at this
    simp only [hvq] at this hcv'
    have h' : ((∑ m, A' s m * q (some m) : ℚ) : ℝ) < ((b' s : ℚ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h'
  · intro m
    have := hbits (some m)
    rw [Fintype.card_option] at this
    exact this

