-- Prove2me | solution 1 for AutobidSPPE.lemma_2_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:13:05.985156+00:00
-- url     : https://prove2.me/submissions/d2773ff7-84d9-4144-9b0b-7cb2b43cb9c8

import Mathlib
import Definitions.hex_9c.hex_60.Def_AutobidSPPE_endpointSpend
import Definitions.hex_e1.hex_67.Def_AutobidSPPE_endpointBox
import Definitions.hex_3d.hex_6d.Def_AutobidSPPE_spendJac
import Definitions.hex_09.hex_cf.Def_PriceRobust_Stability_ZPMatrix
import Definitions.hex_f7.hex_7f.Def_AutobidSPPE_Lib_DiffB
import Definitions.hex_dc.hex_9e.Def_AutobidSPPE_Lib_LA
import Definitions.hex_62.hex_46.Def_AutobidSPPE_Lib_RespModel
import Definitions.hex_bb.hex_07.Def_AutobidSPPE_Lib_Ind

open MeasureTheory

namespace AutobidSPPE.B3
open AutobidSPPE.FDA

theorem good_C1 {n : ℕ} (y : Fin n → ℝ) (hy : ∀ j, 0 < y j) (i : Fin n) (c : ℝ) (hc : 0 < c)
    (hci : c < y i) (u : Fin n → ℝ)
    (hd : ∀ j l, j ≠ l → y j * u j ≠ y l * u l) (hh : ∀ j l, j ≠ l → y j * u j ≠ y l) :
    ∃ g : (Fin n → ℝ) → ℝ, ContDiffAt ℝ 1 g y ∧ (fun z => Ft i c z u) =ᶠ[nhds y] g := by
  by_cases h : (Finset.univ.erase i).Nonempty
  · obtain ⟨js, hjsi, -, hev⟩ := ho_local y u i h hd
    have hcz : ∀ᶠ z in nhds y, c < z i :=
      continuousAt_const.eventually_lt (continuous_apply i).continuousAt hci
    rcases lt_or_gt_of_ne (hh js i hjsi) with hlt | hgt
    · have hlt' : ∀ᶠ z in nhds y, z js * u js < z i :=
        ((continuous_apply js).mul continuous_const).continuousAt.eventually_lt
          (continuous_apply i).continuousAt hlt
      refine ⟨fun z : Fin n → ℝ => (z js * u js) * (1 - (z js * u js) * (z i)⁻¹), ?_, ?_⟩
      · have hi : ContDiffAt ℝ 1 (fun z : Fin n → ℝ => z i) y := (contDiff_apply ℝ ℝ i).contDiffAt
        have hj : ContDiffAt ℝ 1 (fun z : Fin n → ℝ => z js * u js) y :=
          ((contDiff_apply ℝ ℝ js).contDiffAt).mul contDiffAt_const
        exact hj.mul (contDiffAt_const.sub (hj.mul (hi.inv (hy i).ne')))
      filter_upwards [hev, hcz, hlt'] with z h1 h2 h3
      have hz0 : 0 < z i := lt_trans hc h2
      simp only [Ft, phi, h1, max_eq_left h2.le, div_eq_mul_inv]
      rw [max_eq_left]
      rw [← div_eq_mul_inv, sub_nonneg, div_le_one hz0]; exact h3.le
    · have hgt' : ∀ᶠ z in nhds y, z i < z js * u js :=
        (continuous_apply i).continuousAt.eventually_lt
          ((continuous_apply js).mul continuous_const).continuousAt hgt
      refine ⟨fun _ => 0, contDiffAt_const, ?_⟩
      filter_upwards [hev, hcz, hgt'] with z h1 h2 h3
      have hz0 : 0 < z i := lt_trans hc h2
      simp only [Ft, phi, h1, max_eq_left h2.le]
      rw [max_eq_right, mul_zero]
      rw [sub_nonpos, le_div_iff₀ hz0]; linarith
  · refine ⟨fun _ => 0, contDiffAt_const, Filter.Eventually.of_forall fun z => ?_⟩
    simp [Ft, phi, highestOther, h]

/-- the box measure -/
noncomputable def μr (n : ℕ) : Measure (Fin n → ℝ) :=
  (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1)

instance (n : ℕ) : IsFiniteMeasure (μr n) := by
  unfold μr
  exact isFiniteMeasure_restrict.2 (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne

theorem memI (n : ℕ) : ∀ᵐ u ∂(μr n), ∀ j, 0 ≤ u j ∧ u j ≤ 1 := by
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Icc)] with u hu
  exact fun j => hu j (Set.mem_univ _)

/-- the open set -/
def Sset {n : ℕ} (i : Fin n) (c : ℝ) : Set (Fin n → ℝ) := {z | (∀ j, 0 < z j) ∧ c < z i}

theorem Sset_nhds {n : ℕ} (i : Fin n) (c : ℝ) (z : Fin n → ℝ) (hz : z ∈ Sset i c) :
    Sset i c ∈ nhds z := by
  have h1 : ∀ᶠ x in nhds z, ∀ j, 0 < x j := by
    rw [Filter.eventually_all]
    intro j
    exact continuousAt_const.eventually_lt (continuous_apply j).continuousAt (hz.1 j)
  have h2 : ∀ᶠ x in nhds z, c < x i :=
    continuousAt_const.eventually_lt (continuous_apply i).continuousAt hz.2
  exact h1.and h2

theorem Ft_lip {n : ℕ} (i : Fin n) (c : ℝ) (hc0 : 0 < c) (u : Fin n → ℝ)
    (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1) (x y : Fin n → ℝ) (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j) :
    ‖Ft i c x u - Ft i c y u‖ ≤ 2 * ‖x - y‖ := by
  have hu' : ∀ j, |u j| ≤ 1 := fun j => abs_le.2 ⟨by linarith [(hu j).1], (hu j).2⟩
  have ht : 0 ≤ highestOther x u i := ho_nonneg x u i (fun j => (hx j).le) (fun j => (hu j).1)
  have ht' : 0 ≤ highestOther y u i := ho_nonneg y u i (fun j => (hy j).le) (fun j => (hu j).1)
  have h1 := phi_lip (max (x i) c) (max (y i) c) _ _ (lt_of_lt_of_le hc0 (le_max_right _ _))
    (lt_of_lt_of_le hc0 (le_max_right _ _)) ht ht'
  have h2 := ho_lip x y u i hu'
  have h3 : |max (x i) c - max (y i) c| ≤ ‖x - y‖ :=
    (abs_max_sub_max_le_abs _ _ _).trans (by
      have := norm_le_pi_norm (x - y) i
      simpa [Real.norm_eq_abs] using this)
  rw [Real.norm_eq_abs]
  simp only [Ft]
  linarith

theorem Ft_bound {n : ℕ} (i : Fin n) (c : ℝ) (hc0 : 0 < c) (u : Fin n → ℝ)
    (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1) (y : Fin n → ℝ) (hy : ∀ j, 0 < y j) :
    ‖Ft i c y u‖ ≤ ‖y‖ := by
  have hu' : ∀ j, |u j| ≤ 1 := fun j => abs_le.2 ⟨by linarith [(hu j).1], (hu j).2⟩
  have ht' : 0 ≤ highestOther y u i := ho_nonneg y u i (fun j => (hy j).le) (fun j => (hu j).1)
  have h0 : highestOther (0 : Fin n → ℝ) u i = 0 := by
    unfold highestOther; split_ifs <;> simp
  have h2 := ho_lip y 0 u i hu'
  rw [h0, sub_zero, sub_zero, abs_of_nonneg ht'] at h2
  have h1 := phi_lip (max (y i) c) (max (y i) c) _ 0 (lt_of_lt_of_le hc0 (le_max_right _ _))
    (lt_of_lt_of_le hc0 (le_max_right _ _)) ht' le_rfl
  simp only [phi, zero_mul, sub_zero, sub_self, abs_zero, add_zero, abs_of_nonneg ht'] at h1
  rw [Real.norm_eq_abs]
  simp only [Ft, phi]
  linarith

theorem Ft_meas {n : ℕ} (i : Fin n) (c : ℝ) (hc0 : 0 < c) (x : Fin n → ℝ) :
    AEStronglyMeasurable (fun u => Ft i c x u) (μr n) :=
  ((Ft_cont i c hc0).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable

theorem Fd_meas {n : ℕ} (i : Fin n) (c : ℝ) (hc0 : 0 < c) (x : Fin n → ℝ) :
    AEStronglyMeasurable (fun u => fderiv ℝ (fun z => Ft i c z u) x) (μr n) := by
  have hm := measurable_fderiv_with_param ℝ (f := fun u z => Ft i c z u) (Ft_cont i c hc0)
  exact (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable

theorem good_ae {n : ℕ} (y : Fin n → ℝ) (hy : ∀ j, 0 < y j) :
    ∀ᵐ u ∂(μr n), (∀ j, 0 ≤ u j ∧ u j ≤ 1) ∧ (∀ j l, j ≠ l → y j * u j ≠ y l * u l) ∧
      (∀ j l, j ≠ l → y j * u j ≠ y l) := by
  have h := ae_good y hy
  rw [valueLaw_one_eq] at h
  exact h

theorem ES_hasFDeriv {n : ℕ} (i : Fin n) (c : ℝ) (hc0 : 0 < c) (y : Fin n → ℝ)
    (hyS : y ∈ Sset i c) :
    HasFDerivAt (fun z => endpointSpend z i)
      (∫ u, fderiv ℝ (fun z => Ft i c z u) y ∂(μr n)) y := by
  have hy := hyS.1
  have hci := hyS.2
  have hsn := Sset_nhds i c y hyS
  have heq : (fun z => endpointSpend z i) =ᶠ[nhds y] fun z => ∫ u, Ft i c z u ∂(μr n) := by
    filter_upwards [hsn] with z hz
    have hz0 : 0 < z i := lt_trans hc0 hz.2
    simp only [endpointSpend, if_pos hz0, valueLaw_one_eq, μr]
    simp only [Ft, phi, max_eq_left hz.2.le]
  have hlip : ∀ᵐ u ∂(μr n), ∀ x ∈ Sset i c, ‖Ft i c x u - Ft i c y u‖ ≤ 2 * ‖x - y‖ := by
    filter_upwards [memI n] with u hu x hx
    exact Ft_lip i c hc0 u hu x y hx.1 hy
  have hint : Integrable (fun u => Ft i c y u) (μr n) := by
    refine Integrable.mono' (integrable_const ‖y‖) (Ft_meas i c hc0 y) ?_
    filter_upwards [memI n] with u hu
    exact Ft_bound i c hc0 u hu y hy
  have hdiff : ∀ᵐ u ∂(μr n), HasFDerivAt (fun z => Ft i c z u)
      (fderiv ℝ (fun z => Ft i c z u) y) y := by
    filter_upwards [good_ae y hy] with u hu
    exact (good_diff y hy i c hc0 hci u hu.2.1 hu.2.2).hasFDerivAt
  have key := hasFDerivAt_integral_of_dominated_loc_of_lip' (μ := μr n)
    (F := fun z u => Ft i c z u) (F' := fun u => fderiv ℝ (fun z => Ft i c z u) y)
    (bound := fun _ => 2) hsn (fun x _ => Ft_meas i c hc0 x) hint (Fd_meas i c hc0 y) hlip
    (integrable_const 2) hdiff
  exact key.2.congr_of_eventuallyEq heq

theorem Fd_cont {n : ℕ} (i : Fin n) (c : ℝ) (hc0 : 0 < c) (y : Fin n → ℝ)
    (hyS : y ∈ Sset i c) :
    ContinuousAt (fun x => ∫ u, fderiv ℝ (fun z => Ft i c z u) x ∂(μr n)) y := by
  have hsn := Sset_nhds i c y hyS
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => 2)
    (Filter.Eventually.of_forall fun x => Fd_meas i c hc0 x) ?_ (integrable_const 2) ?_
  · filter_upwards [hsn] with x hx
    filter_upwards [memI n] with u hu
    refine norm_fderiv_le_of_lip' ℝ (by norm_num) ?_
    filter_upwards [Sset_nhds i c x hx] with x' hx'
    exact Ft_lip i c hc0 u hu x' x hx'.1 hx.1
  · filter_upwards [good_ae y hyS.1] with u hu
    obtain ⟨g, hg, hev⟩ := good_C1 y hyS.1 i c hc0 hyS.2 u hu.2.1 hu.2.2
    have h1 : fderiv ℝ (fun z => Ft i c z u) =ᶠ[nhds y] fderiv ℝ g := hev.fderiv
    exact (hg.continuousAt_fderiv one_ne_zero).congr h1.symm

theorem ES_C1 {n : ℕ} :
    ContDiffOn ℝ 1 (fun y : Fin n → ℝ => fun i => endpointSpend y i) {y | ∀ i, 0 < y i} := by
  rw [contDiffOn_pi]
  intro i y hy
  refine ContDiffAt.contDiffWithinAt ?_
  have hy' : ∀ j, 0 < y j := hy
  set c := y i / 2 with hc
  have hc0 : 0 < c := by have := hy' i; positivity
  have hyS : y ∈ Sset i c := ⟨hy', by have := hy' i; linarith⟩
  rw [contDiffAt_one_iff]
  refine ⟨fun x => ∫ u, fderiv ℝ (fun z => Ft i c z u) x ∂(μr n), Sset i c,
    Sset_nhds i c y hyS, fun x hx => (Fd_cont i c hc0 x hx).continuousWithinAt,
    fun x hx => ES_hasFDeriv i c hc0 x hx⟩

theorem pmat {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℝ) (hy : ∀ i, 0 < y i) :
    PriceRobust.Stability.IsPMatrix (spendJac y) ∧
      PriceRobust.Stability.IsPMatrix (spendJac y * Matrix.diagonal y) := by
  obtain ⟨J, hJ, hE, hU, hP, -, -⟩ := ES_jac hn y hy
  have hJeq : spendJac y = J := by
    unfold spendJac
    rw [hJ.fderiv]
    simp
  rw [hJeq]
  have hdet : ∀ S : Finset (Fin n), S.Nonempty →
      0 < (J.submatrix (fun x : S => (x : Fin n)) (fun x : S => (x : Fin n))).det := by
    intro S _
    have h := det_jac_ge y (fun i => endpointSpend y i) J hy hE hU hP S
      (fun i _ => ES_pos hn y hy i)
    refine lt_of_lt_of_le (Finset.prod_pos fun i _ => ?_) h
    have := ES_pos hn y hy i
    have := hy i
    positivity
  refine ⟨hdet, fun S hS => ?_⟩
  have : (J * Matrix.diagonal y).submatrix (fun x : S => (x : Fin n)) (fun x : S => (x : Fin n)) =
      J.submatrix (fun x : S => (x : Fin n)) (fun x : S => (x : Fin n)) *
        Matrix.diagonal (fun x : S => y x) := by
    ext a b
    simp [Matrix.mul_diagonal]
  rw [this, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_pos (hdet S hS) (Finset.prod_pos fun i _ => hy i)


/-! ## Linear algebra: P-matrices plus nonnegative diagonals, sign non-reversal -/
open scoped Matrix

/-- P-property along all embeddings (principal minors of every size, the empty one being `1`). -/
def PP {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  ∀ (T : Type) [Fintype T] [DecidableEq T] (f : T ↪ ι), 0 < (A.submatrix f f).det

theorem det_updateRow_single {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (k : ι) :
    (M.updateRow k (Pi.single k 1)).det =
      (M.submatrix (fun x : {x // x ≠ k} => x.1) (fun x => x.1)).det := by
  set N := M.updateRow k (Pi.single k 1)
  let e : {a // a = k} ⊕ {a // ¬ a = k} ≃ ι := Equiv.sumCompl (fun a => a = k)
  rw [← Matrix.det_submatrix_equiv_self e N, ← Matrix.fromBlocks_toBlocks (N.submatrix e e)]
  have h12 : (N.submatrix e e).toBlocks₁₂ = 0 := by
    ext a b
    have ha := a.2
    have hb := b.2
    simp only [Matrix.toBlocks₁₂, Matrix.submatrix_apply, Matrix.of_apply, Matrix.zero_apply, N, e,
      Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
    rw [ha, Matrix.updateRow_self, Pi.single_apply, if_neg hb]
  rw [h12, Matrix.det_fromBlocks_zero₁₂]
  have h11 : (N.submatrix e e).toBlocks₁₁.det = 1 := by
    rw [Matrix.det_eq_elem_of_subsingleton _ ⟨k, rfl⟩]
    simp [Matrix.toBlocks₁₁, N, e]
  have h22 : (N.submatrix e e).toBlocks₂₂ =
      M.submatrix (fun x : {x // x ≠ k} => x.1) (fun x => x.1) := by
    ext a b
    have ha := a.2
    simp only [Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, N, e,
      Equiv.sumCompl_apply_inr]
    rw [Matrix.updateRow_ne ha]
  rw [h11, h22, one_mul]

theorem det_add_single {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (k : ι) (d : ℝ) :
    (M + Matrix.diagonal (Pi.single k d)).det =
      M.det + d * (M.submatrix (fun x : {x // x ≠ k} => x.1) (fun x => x.1)).det := by
  have h : M + Matrix.diagonal (Pi.single k d) = M.updateRow k (M k + d • Pi.single k 1) := by
    ext a b
    by_cases ha : a = k
    · subst ha
      rw [Matrix.updateRow_self]
      by_cases hb : b = a
      · subst hb; simp
      · simp [Matrix.diagonal_apply, Pi.single_apply, hb, Ne.symm hb]
    · rw [Matrix.updateRow_ne ha]
      simp [Matrix.diagonal_apply, Pi.single_apply, ha]
  rw [h, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
    det_updateRow_single]

theorem PP_add_single {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (hM : PP M)
    (k : ι) (d : ℝ) (hd : 0 ≤ d) : PP (M + Matrix.diagonal (Pi.single k d)) := by
  intro T _ _ f
  by_cases hk : ∃ t, f t = k
  · obtain ⟨t, rfl⟩ := hk
    have hsub : (M + Matrix.diagonal (Pi.single (f t) d)).submatrix f f =
        M.submatrix f f + Matrix.diagonal (Pi.single t d) := by
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.diagonal_apply,
        f.injective.eq_iff]
      split_ifs with hab
      · subst hab
        by_cases ht : a = t
        · subst ht; simp
        · simp [Pi.single_apply, ht, f.injective.ne ht]
      · rfl
    rw [hsub, det_add_single]
    have h1 := hM T f
    have h2 := hM {x : T // x ≠ t} ((Function.Embedding.subtype (fun x : T => x ≠ t)).trans f)
    have h3 : ((M.submatrix f f).submatrix (fun x : {x : T // x ≠ t} => x.1)
        (fun x : {x : T // x ≠ t} => x.1)) =
        M.submatrix ((Function.Embedding.subtype (fun x : T => x ≠ t)).trans f)
          ((Function.Embedding.subtype (fun x : T => x ≠ t)).trans f) := rfl
    rw [h3]
    have := mul_nonneg hd h2.le
    linarith
  · push_neg at hk
    have hsub : (M + Matrix.diagonal (Pi.single k d)).submatrix f f = M.submatrix f f := by
      ext a b
      simp [Matrix.diagonal_apply, Pi.single_apply, hk]
    rw [hsub]; exact hM T f

theorem PP_add_diag {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (hM : PP M)
    (D : ι → ℝ) (hD : ∀ i, 0 ≤ D i) : PP (M + Matrix.diagonal D) := by
  have key : ∀ s : Finset ι, PP (M + Matrix.diagonal (fun i => if i ∈ s then D i else 0)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : (fun i : ι => if i ∈ (∅ : Finset ι) then D i else 0) = 0 := by
        funext i; simp
      have h0 : Matrix.diagonal (0 : ι → ℝ) = 0 := Matrix.diagonal_zero
      rw [this, h0, add_zero]; exact hM
    | insert k s hks ih =>
      have : M + Matrix.diagonal (fun i => if i ∈ insert k s then D i else 0) =
          (M + Matrix.diagonal (fun i => if i ∈ s then D i else 0)) +
            Matrix.diagonal (Pi.single k (D k)) := by
        rw [add_assoc, Matrix.diagonal_add]
        congr 2
        funext i
        by_cases hi : i = k
        · subst hi; simp [hks]
        · simp [Finset.mem_insert, hi, Pi.single_apply]
      rw [this]; exact PP_add_single _ ih k _ (hD k)
  have := key Finset.univ
  simpa using this

theorem PP_of_IsP {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (hM : PriceRobust.Stability.IsPMatrix M) : PP M := by
  intro T _ _ f
  by_cases hT : IsEmpty T
  · rw [Matrix.det_isEmpty]; exact one_pos
  · rw [not_isEmpty_iff] at hT
    obtain ⟨t0⟩ := hT
    set S : Finset ι := Finset.univ.map f
    have hS : S.Nonempty := ⟨f t0, Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩
    let e : T ≃ S := Equiv.ofBijective
      (fun t => ⟨f t, Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩)
      ⟨fun a b h => f.injective (congrArg Subtype.val h), fun x => by
        obtain ⟨t, -, ht⟩ := Finset.mem_map.1 x.2
        exact ⟨t, Subtype.ext ht⟩⟩
    have := hM S hS
    rw [← Matrix.det_submatrix_equiv_self e] at this
    exact this

theorem sign_nonrev {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (hA : PP A)
    (u : ι → ℝ) (hu : u ≠ 0) : ∃ i, 0 < u i * (A *ᵥ u) i := by
  by_contra hcon
  push_neg at hcon
  set D : ι → ℝ := fun i => if u i = 0 then 0 else -((A *ᵥ u) i / u i) with hDdef
  have hD : ∀ i, 0 ≤ D i := by
    intro i; simp only [D]; split_ifs with h
    · exact le_rfl
    · have h1 := hcon i
      have : (A *ᵥ u) i / u i = u i * (A *ᵥ u) i / (u i) ^ 2 := by field_simp
      rw [this, neg_nonneg]; exact div_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)
  have hP := PP_add_diag A hA D hD
  set M := A + Matrix.diagonal D
  have hMu : ∀ i, u i ≠ 0 → (M *ᵥ u) i = 0 := by
    intro i hi
    simp only [M, Matrix.add_mulVec, Matrix.mulVec_diagonal, Pi.add_apply, D, if_neg hi]
    field_simp
    ring
  let f : {i // u i ≠ 0} ↪ ι := Function.Embedding.subtype _
  obtain ⟨i0, hi0⟩ : ∃ i, u i ≠ 0 := by
    by_contra h; push_neg at h; exact hu (funext h)
  have hzero : (M.submatrix f f) *ᵥ (fun t => u t.1) = 0 := by
    funext t
    have h1 : ((M.submatrix f f) *ᵥ (fun t => u t.1)) t = (M *ᵥ u) t.1 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      have hs := Fintype.sum_subtype_add_sum_subtype (fun j => u j ≠ 0)
        (fun j => M (f t) j * u j)
      have hz : ∑ i : {x // ¬ u x ≠ 0}, M (f t) i * u i = 0 :=
        Finset.sum_eq_zero (fun i _ => by rw [not_not.1 i.2, mul_zero])
      rw [hz, add_zero] at hs
      exact hs
    rw [h1, Pi.zero_apply]
    exact hMu t.1 t.2
  have hdet : (M.submatrix f f).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun t => u t.1, fun h => hi0 ?_, hzero⟩
    have := congrFun h ⟨i0, hi0⟩
    simpa using this
  have := hP _ f
  linarith

/-! ## Uniform linear modulus of a P-matrix -/

theorem jac_modulus {n : ℕ} (hn : 1 ≤ n) (J : Matrix (Fin n) (Fin n) ℝ)
    (hJ : PriceRobust.Stability.IsPMatrix J) :
    ∃ m > 0, ∀ d : Fin n → ℝ, ∃ i, m * ‖d‖ ^ 2 ≤ d i * (J *ᵥ d) i := by
  have hPP := PP_of_IsP J hJ
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set G : (Fin n → ℝ) → ℝ := fun u => Finset.univ.sup' hne (fun i => u i * (J *ᵥ u) i) with hG
  have hGc : ContinuousOn G (Metric.sphere 0 1) := by
    refine ContinuousOn.finset_sup'_apply hne fun i _ => ?_
    refine Continuous.continuousOn ?_
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  set c : Fin n → ℝ := fun _ => 1
  have hc : c ≠ 0 := fun h => by
    have := congrFun h ⟨0, hn⟩; simp [c] at this
  have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
  have hSne : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty :=
    ⟨‖c‖⁻¹ • c, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hcn]⟩
  obtain ⟨u0, hu0, hmin⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hSne hGc
  have hu0n : u0 ≠ 0 := by
    intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hu0; exact zero_ne_one hu0
  obtain ⟨i0, hi0⟩ := sign_nonrev J hPP u0 hu0n
  have hm : 0 < G u0 := lt_of_lt_of_le hi0
    (Finset.le_sup' (fun i => u0 i * (J *ᵥ u0) i) (Finset.mem_univ i0))
  refine ⟨G u0, hm, fun d => ?_⟩
  by_cases hd : d = 0
  · refine ⟨⟨0, hn⟩, ?_⟩
    simp [hd]
  have hdn : 0 < ‖d‖ := norm_pos_iff.2 hd
  set u := ‖d‖⁻¹ • d
  have hu : u ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdn.ne']
  have h1 : G u0 ≤ G u := hmin hu
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' hne (fun i => u i * (J *ᵥ u) i)
  refine ⟨i, ?_⟩
  have h2 : G u = u i * (J *ᵥ u) i := hi
  have h3 : u i * (J *ᵥ u) i = (‖d‖ ^ 2)⁻¹ * (d i * (J *ᵥ d) i) := by
    simp only [u, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [h2, h3] at h1
  rw [le_inv_mul_iff₀ (by positivity)] at h1
  linarith

/-! ## Local modulus from strict differentiability -/

theorem orth_nhds {n : ℕ} (y0 : Fin n → ℝ) (hy0 : ∀ i, 0 < y0 i) :
    {y : Fin n → ℝ | ∀ i, 0 < y i} ∈ nhds y0 := by
  have h1 : ∀ᶠ x in nhds y0, ∀ j, 0 < x j := by
    rw [Filter.eventually_all]
    intro j
    exact continuousAt_const.eventually_lt (continuous_apply j).continuousAt (hy0 j)
  exact h1

theorem local_mod {n : ℕ} (hn : 2 ≤ n) (y0 : Fin n → ℝ) (hy0 : ∀ i, 0 < y0 i) :
    ∃ δ > 0, ∃ μ > 0, ∀ y w : Fin n → ℝ, dist y y0 < δ → dist w y0 < δ →
      ∃ i, μ * ‖y - w‖ ^ 2 ≤ (y i - w i) * (endpointSpend y i - endpointSpend w i) := by
  set f : (Fin n → ℝ) → (Fin n → ℝ) := fun y i => endpointSpend y i with hf
  have hC : ContDiffAt ℝ 1 f y0 := ES_C1.contDiffAt (orth_nhds y0 hy0)
  have hS := hC.hasStrictFDerivAt one_ne_zero
  set L := fderiv ℝ f y0
  set J := spendJac y0
  have hJP : PriceRobust.Stability.IsPMatrix J := (pmat hn y0 hy0).1
  have hJv : ∀ v, J *ᵥ v = L v := by
    intro v
    show (LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) *ᵥ v = L v
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
  obtain ⟨m, hm, hmJ⟩ := jac_modulus (by omega) J hJP
  have hlo := hasStrictFDerivAt_iff_isLittleO.1 hS
  have hev := hlo.def (half_pos hm)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, m / 2, half_pos hm, fun y w hy hw => ?_⟩
  have hp : dist (y, w) (y0, y0) < δ := by
    rw [Prod.dist_eq]; exact max_lt hy hw
  have hr := hball hp
  simp only at hr
  set d := y - w
  set r := f y - f w - L d with hrdef
  obtain ⟨i, hi⟩ := hmJ d
  refine ⟨i, ?_⟩
  have hsi : endpointSpend y i - endpointSpend w i = (J *ᵥ d) i + r i := by
    rw [hJv]
    simp only [r, Pi.sub_apply, f]
    ring
  have hdi : |d i| ≤ ‖d‖ := by
    have := norm_le_pi_norm d i; rwa [Real.norm_eq_abs] at this
  have hri : |r i| ≤ ‖r‖ := by
    have := norm_le_pi_norm r i; rwa [Real.norm_eq_abs] at this
  have hdr : |d i * r i| ≤ ‖d‖ * (m / 2 * ‖d‖) := by
    rw [abs_mul]
    exact mul_le_mul hdi (hri.trans hr) (abs_nonneg _) (norm_nonneg _)
  have hyw : y i - w i = d i := rfl
  rw [hyw, hsi, mul_add]
  have := neg_abs_le (d i * r i)
  nlinarith

/-! ## Nonlinear P-function property via uniqueness of a modified equilibrium -/

noncomputable def rho' {n : ℕ} (y w : Fin n → ℝ) (i : Fin n) : ℝ :=
  if y i < w i then endpointSpend y i
  else if w i < y i then endpointSpend w i
  else max (endpointSpend y i) (endpointSpend w i)

theorem rho'_symm {n : ℕ} (y w : Fin n → ℝ) : rho' y w = rho' w y := by
  funext i
  simp only [rho']
  by_cases h1 : y i < w i
  · rw [if_pos h1, if_neg (not_lt.2 h1.le), if_pos h1]
  · by_cases h2 : w i < y i
    · rw [if_neg h1, if_pos h2, if_pos h2]
    · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1, max_comm]

theorem side_eq {n : ℕ} (hn : 2 ≤ n) (y w : Fin n → ℝ) (hy : ∀ i, 0 < y i)
    (hw : ∀ i, 0 < w i)
    (hcon : ∀ i, (y i - w i) * (endpointSpend y i - endpointSpend w i) ≤ 0) :
    IsCondEq (fun i => max (y i) (w i)) (rho' y w) n y := by
  have hvb : ∀ i, 0 < max (y i) (w i) := fun i => lt_of_lt_of_le (hy i) (le_max_left _ _)
  have hρ : ∀ i, 0 < rho' y w i := by
    intro i; simp only [rho']; split_ifs
    · exact ES_pos hn y hy i
    · exact ES_pos hn w hw i
    · exact lt_of_lt_of_le (ES_pos hn y hy i) (le_max_left _ _)
  have hyq : ∀ i, endpointSpend y i ≤ y i / 4 := fun i => (ES_nonneg_le y (fun j => (hy j).le) i).2
  have hwq : ∀ i, endpointSpend w i ≤ w i / 4 := fun i => (ES_nonneg_le w (fun j => (hw j).le) i).2
  have hρle : ∀ i, rho' y w i ≤ y i / 4 := by
    intro i; simp only [rho']
    split_ifs with h1 h2
    · exact hyq i
    · have := hwq i; linarith
    · have hwy : w i = y i := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
      exact max_le (hyq i) (by have := hwq i; rw [hwy] at this; exact this)
  have hs : ∀ i, endpointSpend y i ≤ rho' y w i := by
    intro i; simp only [rho']
    split_ifs with h1 h2
    · exact le_rfl
    · by_contra hlt
      push_neg at hlt
      have := mul_pos (sub_pos.2 h2) (sub_pos.2 hlt)
      linarith [hcon i]
    · exact le_max_left _ _
  have hc : ∀ i, y i < max (y i) (w i) → endpointSpend y i = rho' y w i := by
    intro i h
    have h1 : y i < w i := by
      rcases lt_max_iff.1 h with h | h
      · exact absurd h (lt_irrefl _)
      · exact h
    simp only [rho', if_pos h1]
  refine ⟨fun i => ⟨?_, le_max_left _ _⟩, fun i _ => ?_⟩
  · have h1 : endpointFloor (fun i => max (y i) (w i)) (rho' y w) i ≤ 2 * rho' y w i :=
      min_le_right _ _
    have := hρle i
    have := hy i
    linarith
  · exact ((EB_fixed_iff (fun i => max (y i) (w i)) (rho' y w) hvb hρ y (fun j => (hy j).le) i
      (le_max_left _ _)).2 ⟨hy i, hs i, hc i⟩).symm

theorem pfun {n : ℕ} (hn : 2 ≤ n) (y w : Fin n → ℝ) (hy : ∀ i, 0 < y i) (hw : ∀ i, 0 < w i)
    (hyw : y ≠ w) : ∃ i, 0 < (y i - w i) * (endpointSpend y i - endpointSpend w i) := by
  by_contra hcon
  push_neg at hcon
  have hY := side_eq hn y w hy hw hcon
  have hW := side_eq hn w y hw hy (fun i => by have := hcon i; nlinarith)
  have hvb : (fun i => max (w i) (y i)) = fun i => max (y i) (w i) := by
    funext i; exact max_comm _ _
  rw [hvb, ← rho'_symm] at hW
  have hvpos : ∀ i, 0 < max (y i) (w i) ∧ max (y i) (w i) ≤ max (y i) (w i) :=
    fun i => ⟨lt_of_lt_of_le (hy i) (le_max_left _ _), le_rfl⟩
  have hρ : ∀ i, 0 < rho' y w i := by
    intro i; simp only [rho']; split_ifs
    · exact ES_pos hn y hy i
    · exact ES_pos hn w hw i
    · exact lt_of_lt_of_le (ES_pos hn y hy i) (le_max_left _ _)
  have hEU := condEq_EU hn (fun i => max (y i) (w i)) (fun i => max (y i) (w i)) (rho' y w)
    hvpos hρ n le_rfl y (fun j hj => absurd hj (not_le.2 j.isLt))
  exact hyw (hEU.unique ⟨hY, fun j hj => absurd hj (not_le.2 j.isLt)⟩
    ⟨hW, fun j hj => absurd hj (not_le.2 j.isLt)⟩)

/-! ## Compactness: uniform modulus on a compact positive set -/

theorem finset_min_pos {α : Type} (t : Finset α) (g : α → ℝ) (hg : ∀ x ∈ t, 0 < g x) :
    ∃ c > 0, ∀ x ∈ t, c ≤ g x := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s has ih =>
    obtain ⟨c, hc, hcs⟩ := ih (fun x hx => hg x (Finset.mem_insert_of_mem hx))
    refine ⟨min c (g a), lt_min hc (hg a (Finset.mem_insert_self a s)), fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hcs x hx)

theorem ES_contOn {n : ℕ} (i : Fin n) :
    ContinuousOn (fun y : Fin n → ℝ => endpointSpend y i) {y | ∀ i, 0 < y i} :=
  (continuous_apply i).comp_continuousOn ES_C1.continuousOn

theorem global_mod {n : ℕ} (hn : 2 ≤ n) (K : Set (Fin n → ℝ)) (hK : IsCompact K)
    (hKpos : ∀ y ∈ K, ∀ i, 0 < y i) (R : ℝ) (hR : ∀ y ∈ K, ∀ w ∈ K, ‖y - w‖ ≤ R) :
    ∃ μ > 0, ∀ y ∈ K, ∀ w ∈ K, ∃ i,
      μ * ‖y - w‖ ^ 2 ≤ (y i - w i) * (endpointSpend y i - endpointSpend w i) := by
  have hloc : ∀ y0 ∈ K, ∃ δ > 0, ∃ μ > 0, ∀ y w : Fin n → ℝ, dist y y0 < δ → dist w y0 < δ →
      ∃ i, μ * ‖y - w‖ ^ 2 ≤ (y i - w i) * (endpointSpend y i - endpointSpend w i) :=
    fun y0 hy0 => local_mod hn y0 (hKpos y0 hy0)
  choose! δ hδ μ hμ hL using hloc
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun y0 => Metric.ball y0 (δ y0 / 2))
    (fun y0 hy0 => Metric.ball_mem_nhds _ (half_pos (hδ y0 hy0)))
  obtain ⟨η, hη, hηt⟩ := finset_min_pos t (fun y0 => δ y0 / 2)
    (fun y0 hy0 => half_pos (hδ y0 (htK y0 hy0)))
  obtain ⟨μ1, hμ1, hμ1t⟩ := finset_min_pos t μ (fun y0 hy0 => hμ y0 (htK y0 hy0))
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set g : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun i p => (p.1 i - p.2 i) * (endpointSpend p.1 i - endpointSpend p.2 i) with hg
  set F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p => Finset.univ.sup' hne (fun i => g i p)
  set P : Set ((Fin n → ℝ) × (Fin n → ℝ)) := (K ×ˢ K) ∩ {p | η ≤ ‖p.1 - p.2‖}
  have hPc : IsCompact P :=
    (hK.prod hK).inter_right (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)
  have hFc : ContinuousOn F P := by
    refine ContinuousOn.finset_sup'_apply hne fun i _ => ?_
    have h1 : ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) => endpointSpend p.1 i) P :=
      (ES_contOn i).comp continuousOn_fst (fun p hp => hKpos p.1 hp.1.1)
    have h2 : ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) => endpointSpend p.2 i) P :=
      (ES_contOn i).comp continuousOn_snd (fun p hp => hKpos p.2 hp.1.2)
    have h3 : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 i - p.2 i) := by fun_prop
    exact h3.continuousOn.mul (h1.sub h2)
  have hfar : ∃ μ2 > 0, ∀ p ∈ P, ∃ i, μ2 * ‖p.1 - p.2‖ ^ 2 ≤ g i p := by
    by_cases hPne : P.Nonempty
    · obtain ⟨p0, hp0, hmin⟩ := hPc.exists_isMinOn hPne hFc
      have hne0 : p0.1 ≠ p0.2 := by
        intro h
        have := hp0.2
        simp only [Set.mem_ofPred_eq, h, sub_self, norm_zero] at this
        linarith
      obtain ⟨i0, hi0⟩ := pfun hn p0.1 p0.2 (hKpos _ hp0.1.1) (hKpos _ hp0.1.2) hne0
      have hF0 : 0 < F p0 := lt_of_lt_of_le hi0 (Finset.le_sup' (fun i => g i p0) (Finset.mem_univ i0))
      refine ⟨F p0 / (R ^ 2 + 1), by positivity, fun p hp => ?_⟩
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' hne (fun i => g i p)
      refine ⟨i, ?_⟩
      have hFp : F p0 ≤ F p := hmin hp
      have hFi : F p = g i p := hi
      have hn1 : ‖p.1 - p.2‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hR _ hp.1.1 _ hp.1.2) 2
      have : F p0 / (R ^ 2 + 1) * ‖p.1 - p.2‖ ^ 2 ≤ F p0 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    · refine ⟨1, one_pos, fun p hp => absurd ⟨p, hp⟩ hPne⟩
  obtain ⟨μ2, hμ2, hμ2P⟩ := hfar
  refine ⟨min μ1 μ2, lt_min hμ1 hμ2, fun y hy w hw => ?_⟩
  by_cases hnear : ‖y - w‖ < η
  · have hy' := hcov hy
    simp only [Set.mem_iUnion] at hy'
    obtain ⟨y0, hy0t, hyb⟩ := hy'
    rw [Metric.mem_ball] at hyb
    have hη0 := hηt y0 hy0t
    have hwb : dist w y0 < δ y0 := by
      have hwy : dist w y = ‖y - w‖ := by rw [dist_comm, dist_eq_norm]
      have := dist_triangle w y y0
      linarith
    have hyb' : dist y y0 < δ y0 := by
      have := hδ y0 (htK y0 hy0t); linarith
    obtain ⟨i, hi⟩ := hL y0 (htK y0 hy0t) y w hyb' hwb
    refine ⟨i, le_trans ?_ hi⟩
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hμ1t y0 hy0t)) (sq_nonneg _)
  · push_neg at hnear
    obtain ⟨i, hi⟩ := hμ2P (y, w) ⟨⟨hy, hw⟩, hnear⟩
    exact ⟨i, le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) hi⟩

theorem box_eq {n : ℕ} (vbar ρ : Fin n → ℝ) :
    endpointBox vbar ρ = Set.univ.pi fun i => Set.Icc (endpointFloor vbar ρ i) (vbar i) := by
  ext y
  simp only [endpointBox, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]

end AutobidSPPE.B3

open AutobidSPPE in
theorem solution {n : ℕ} (hn : 2 ≤ n) (vbar ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i) (hρ : ∀ i, 0 < ρ i) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ y ∈ endpointBox vbar ρ, ∀ w ∈ endpointBox vbar ρ,
      μ * ‖y - w‖ ^ 2 ≤ ⨆ i, (y i - w i) * (endpointSpend y i - endpointSpend w i) := by
  have hK : IsCompact (endpointBox vbar ρ) := by
    rw [AutobidSPPE.B3.box_eq]; exact isCompact_univ_pi fun _ => isCompact_Icc
  have hpos : ∀ y ∈ endpointBox vbar ρ, ∀ i, 0 < y i :=
    fun y hy i => (box_pos vbar ρ hvbar hρ y hy i).2.1
  have hR : ∀ y ∈ endpointBox vbar ρ, ∀ w ∈ endpointBox vbar ρ, ‖y - w‖ ≤ ‖vbar‖ := by
    intro y hy w hw
    refine FIN.norm_le_of_abs _ (norm_nonneg _) fun j => ?_
    have h1 := (box_pos vbar ρ hvbar hρ y hy j)
    have h2 := (box_pos vbar ρ hvbar hρ w hw j)
    have h3 := FIN.abs_le_norm' vbar j
    have h4 : vbar j ≤ |vbar j| := le_abs_self _
    simp only [Pi.sub_apply]
    rw [abs_le]
    constructor <;> linarith [h1.2.1, h1.2.2.1, h2.2.1, h2.2.2.1]
  obtain ⟨μ, hμ, h⟩ := AutobidSPPE.B3.global_mod hn _ hK hpos ‖vbar‖ hR
  refine ⟨μ, hμ, fun y hy w hw => ?_⟩
  obtain ⟨i, hi⟩ := h y hy w hw
  exact le_ciSup_of_le (Set.finite_range _).bddAbove i hi
