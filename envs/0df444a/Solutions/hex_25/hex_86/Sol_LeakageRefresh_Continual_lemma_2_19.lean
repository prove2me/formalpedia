-- Prove2me | solution 1 for LeakageRefresh.Continual.lemma_2_19
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T00:28:00.129486+00:00
-- url     : https://prove2.me/submissions/574d5a6c-ad7f-498f-a766-2a3125553066

import Mathlib
import Definitions.hex_84.hex_9d.Def_LeakageRefresh_Continual_Encoding

open LeakageRefresh.Continual Matrix

namespace LR219

abbrev V (n : ℕ) := Fin n → ZMod 2

/-- The functional `v ↦ ℓ ⬝ᵥ v`. -/
def fn {n : ℕ} (ℓ : V n) : V n →ₗ[ZMod 2] ZMod 2 where
  toFun v := ℓ ⬝ᵥ v
  map_add' a b := dotProduct_add ℓ a b
  map_smul' c a := by simp [dotProduct_smul]

lemma fn_apply {n : ℕ} (ℓ v : V n) : fn ℓ v = ℓ ⬝ᵥ v := rfl

lemma exists_w {n : ℕ} (ℓ : V n) (hℓ : ℓ ≠ 0) : ∃ w : V n, ℓ ⬝ᵥ w = 1 := by
  by_contra h
  push Not at h
  apply hℓ
  funext i
  have h1 := h (Pi.single i 1)
  rw [dotProduct_single, mul_one] at h1
  have : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
  exact this _ h1

lemma fn_surj {n : ℕ} (ℓ : V n) (hℓ : ℓ ≠ 0) : Function.Surjective (fn ℓ) := by
  obtain ⟨w, hw⟩ := exists_w ℓ hℓ
  intro c
  exact ⟨c • w, by rw [map_smul, fn_apply, hw, smul_eq_mul, mul_one]⟩

lemma finrank_ker {n : ℕ} (ℓ : V n) (hℓ : ℓ ≠ 0) :
    Module.finrank (ZMod 2) (LinearMap.ker (fn ℓ)) = n - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (fn ℓ)
  rw [LinearMap.range_eq_top.mpr (fn_surj ℓ hℓ), finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at h
  omega

/-- A linear equivalence between the kernels sending a given nonzero `a` to a given nonzero `b`. -/
lemma exists_kerEquiv {n : ℕ} (ℓ ℓ' : V n) (hℓ : ℓ ≠ 0) (hℓ' : ℓ' ≠ 0)
    (a : LinearMap.ker (fn ℓ)) (b : LinearMap.ker (fn ℓ')) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ φ : LinearMap.ker (fn ℓ) ≃ₗ[ZMod 2] LinearMap.ker (fn ℓ'), φ a = b := by
  let ψ : LinearMap.ker (fn ℓ) ≃ₗ[ZMod 2] LinearMap.ker (fn ℓ') :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_ker ℓ hℓ, finrank_ker ℓ' hℓ'])
  have hψa : ψ a ≠ 0 := by simpa using ha
  let f : (ZMod 2 ∙ ψ a) ≃ₗ[ZMod 2] (ZMod 2 ∙ b) :=
    (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) _ (ψ a) hψa).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) _ b hb)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨ψ.trans g, ?_⟩
  have := hg ⟨ψ a, Submodule.mem_span_singleton_self _⟩
  simp only [LinearEquiv.trans_apply]
  rw [← this]
  have h1 : (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) _ (ψ a) hψa).symm
      ⟨ψ a, Submodule.mem_span_singleton_self _⟩ = 1 := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.toSpanNonzeroSingleton_one]
  simp only [f, LinearEquiv.trans_apply, h1, LinearEquiv.toSpanNonzeroSingleton_one]


/-- The kernel projection `v ↦ v - ℓ(v) w`. -/
def P {n : ℕ} (ℓ w : V n) (hw : ℓ ⬝ᵥ w = 1) : V n →ₗ[ZMod 2] LinearMap.ker (fn ℓ) :=
  (LinearMap.id - (fn ℓ).smulRight w).codRestrict (LinearMap.ker (fn ℓ)) (by
    intro v
    simp [LinearMap.mem_ker, fn_apply, dotProduct_sub, dotProduct_smul, hw])

lemma P_apply {n : ℕ} (ℓ w : V n) (hw : ℓ ⬝ᵥ w = 1) (v : V n) :
    (P ℓ w hw v : V n) = v - (ℓ ⬝ᵥ v) • w := rfl

def G {n : ℕ} (ℓ w ℓ' w' : V n) (hw : ℓ ⬝ᵥ w = 1)
    (φ : LinearMap.ker (fn ℓ) ≃ₗ[ZMod 2] LinearMap.ker (fn ℓ')) : V n →ₗ[ZMod 2] V n :=
  (fn ℓ).smulRight w' + (LinearMap.ker (fn ℓ')).subtype ∘ₗ (φ : _ →ₗ[ZMod 2] _) ∘ₗ P ℓ w hw

lemma G_apply {n : ℕ} (ℓ w ℓ' w' : V n) (hw : ℓ ⬝ᵥ w = 1)
    (φ : LinearMap.ker (fn ℓ) ≃ₗ[ZMod 2] LinearMap.ker (fn ℓ')) (v : V n) :
    G ℓ w ℓ' w' hw φ v = (ℓ ⬝ᵥ v) • w' + (φ (P ℓ w hw v) : V n) := rfl

lemma G_fn {n : ℕ} (ℓ w ℓ' w' : V n) (hw : ℓ ⬝ᵥ w = 1) (hw' : ℓ' ⬝ᵥ w' = 1)
    (φ : LinearMap.ker (fn ℓ) ≃ₗ[ZMod 2] LinearMap.ker (fn ℓ')) (v : V n) :
    ℓ' ⬝ᵥ G ℓ w ℓ' w' hw φ v = ℓ ⬝ᵥ v := by
  have hk : ℓ' ⬝ᵥ (φ (P ℓ w hw v) : V n) = 0 := (φ (P ℓ w hw v)).2
  rw [G_apply, dotProduct_add, dotProduct_smul, hw', hk, smul_eq_mul, mul_one, add_zero]

lemma G_inj {n : ℕ} (ℓ w ℓ' w' : V n) (hw : ℓ ⬝ᵥ w = 1) (hw' : ℓ' ⬝ᵥ w' = 1)
    (φ : LinearMap.ker (fn ℓ) ≃ₗ[ZMod 2] LinearMap.ker (fn ℓ')) :
    Function.Injective (G ℓ w ℓ' w' hw φ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h1 : ℓ ⬝ᵥ v = 0 := by
    rw [← G_fn ℓ w ℓ' w' hw hw' φ v, hv, dotProduct_zero]
  rw [G_apply, h1, zero_smul, zero_add] at hv
  have h2 : φ (P ℓ w hw v) = 0 := Subtype.ext hv
  have h3 : P ℓ w hw v = 0 := by simpa using h2
  have h4 := congrArg Subtype.val h3
  rw [P_apply, h1, zero_smul, sub_zero] at h4
  exact h4

lemma zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- Transitivity: a linear automorphism moving `r` to `r'` and pulling `ℓ'` back to `ℓ`. -/
lemma exists_g {n : ℕ} (ℓ r ℓ' r' : V n) (hℓ : ℓ ≠ 0) (hr : r ≠ 0) (hℓ' : ℓ' ≠ 0) (hr' : r' ≠ 0)
    (h : ℓ ⬝ᵥ r = ℓ' ⬝ᵥ r') :
    ∃ g : V n →ₗ[ZMod 2] V n, Function.Injective g ∧ g r = r' ∧ ∀ v, ℓ' ⬝ᵥ g v = ℓ ⬝ᵥ v := by
  rcases zmod2_cases (ℓ ⬝ᵥ r) with h0 | h1
  · obtain ⟨w, hw⟩ := exists_w ℓ hℓ
    obtain ⟨w', hw'⟩ := exists_w ℓ' hℓ'
    have h0' : ℓ' ⬝ᵥ r' = 0 := h ▸ h0
    have hrk : r ∈ LinearMap.ker (fn ℓ) := h0
    have hrk' : r' ∈ LinearMap.ker (fn ℓ') := h0'
    obtain ⟨φ, hφ⟩ := exists_kerEquiv ℓ ℓ' hℓ hℓ' ⟨r, hrk⟩ ⟨r', hrk'⟩
      (fun e => hr (congrArg Subtype.val e)) (fun e => hr' (congrArg Subtype.val e))
    refine ⟨G ℓ w ℓ' w' hw φ, G_inj ℓ w ℓ' w' hw hw' φ, ?_, G_fn ℓ w ℓ' w' hw hw' φ⟩
    have hP : P ℓ w hw r = ⟨r, hrk⟩ := by
      apply Subtype.ext; rw [P_apply, h0, zero_smul, sub_zero]
    rw [G_apply, h0, zero_smul, zero_add, hP, hφ]
  · have h1' : ℓ' ⬝ᵥ r' = 1 := h ▸ h1
    let φ : LinearMap.ker (fn ℓ) ≃ₗ[ZMod 2] LinearMap.ker (fn ℓ') :=
      LinearEquiv.ofFinrankEq _ _ (by rw [finrank_ker ℓ hℓ, finrank_ker ℓ' hℓ'])
    refine ⟨G ℓ r ℓ' r' h1 φ, G_inj ℓ r ℓ' r' h1 h1' φ, ?_, G_fn ℓ r ℓ' r' h1 h1' φ⟩
    have hP : P ℓ r h1 r = 0 := by
      apply Subtype.ext; rw [P_apply, h1, one_smul, sub_self]; rfl
    rw [G_apply, h1, one_smul, hP, map_zero]; simp

/-- Convert an injective endomorphism into an element of `InvMatr n`. -/
lemma exists_M {n : ℕ} (g : V n →ₗ[ZMod 2] V n) (hg : Function.Injective g) :
    ∃ M : InvMatr n, ∀ v, (M : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ v = g v := by
  let e := LinearEquiv.ofInjectiveEndo g hg
  refine ⟨⟨LinearMap.toMatrix' (e : V n →ₗ[ZMod 2] V n),
    LinearMap.toMatrix' (e.symm : V n →ₗ[ZMod 2] V n), ?_, ?_⟩, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [← LinearMap.toMatrix'_comp]; simp
  · intro v
    simp [LinearMap.toMatrix'_mulVec, e]

lemma vecMul_eq_of {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (ℓ ℓ' : V n)
    (h : ∀ v, ℓ' ⬝ᵥ (A *ᵥ v) = ℓ ⬝ᵥ v) : ℓ' ᵥ* A = ℓ := by
  funext i
  have := h (Pi.single i 1)
  rw [dotProduct_mulVec, dotProduct_single, dotProduct_single, mul_one, mul_one] at this
  exact this

lemma refreshR_eq {n : ℕ} (M : InvMatr n) (r r' : UR n)
    (h : (M : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ r'.1 = r.1) : refreshR M r = r' := by
  apply Subtype.ext
  show ((M⁻¹ : InvMatr n) : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ r.1 = r'.1
  rw [← h, mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.GeneralLinearGroup.coe_one, one_mulVec]

/-- Transitivity of the refresh action on `Ωₛ`. -/
lemma trans {n : ℕ} (x y : State n) (h : secret x = secret y) :
    ∃ M : InvMatr n, refreshState M x = y := by
  obtain ⟨g, hg, hgr, hgl⟩ := exists_g y.1.1 y.2.1 x.1.1 x.2.1 y.1.2 y.2.2 x.1.2 x.2.2 h.symm
  obtain ⟨M, hM⟩ := exists_M g hg
  refine ⟨M, ?_⟩
  have hL : refreshL M x.1 = y.1 := by
    apply Subtype.ext
    show x.1.1 ᵥ* (M : Matrix (Fin n) (Fin n) (ZMod 2)) = y.1.1
    apply vecMul_eq_of
    intro v; rw [hM]; exact hgl v
  have hR : refreshR M x.2 = y.2 := refreshR_eq M x.2 y.2 (by rw [hM]; exact hgr)
  show (refreshL M x.1, refreshR M x.2) = y
  rw [hL, hR]


lemma refresh_mul {n : ℕ} (M P : InvMatr n) (z : State n) :
    refreshState (M * P) z = refreshState P (refreshState M z) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show z.1.1 ᵥ* ((M * P : InvMatr n) : Matrix (Fin n) (Fin n) (ZMod 2)) =
      (z.1.1 ᵥ* (M : Matrix (Fin n) (Fin n) (ZMod 2))) ᵥ* (P : Matrix (Fin n) (Fin n) (ZMod 2))
    rw [Matrix.GeneralLinearGroup.coe_mul, vecMul_vecMul]
  · show (((M * P)⁻¹ : InvMatr n) : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ z.2.1 =
      ((P⁻¹ : InvMatr n) : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ
        (((M⁻¹ : InvMatr n) : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ z.2.1)
    rw [_root_.mul_inv_rev, Matrix.GeneralLinearGroup.coe_mul, mulVec_mulVec]

lemma secret_refresh {n : ℕ} (M : InvMatr n) (z : State n) :
    secret (refreshState M z) = secret z := by
  show (z.1.1 ᵥ* (M : Matrix (Fin n) (Fin n) (ZMod 2))) ⬝ᵥ
      (((M⁻¹ : InvMatr n) : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ z.2.1) = z.1.1 ⬝ᵥ z.2.1
  rw [← dotProduct_mulVec, mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.GeneralLinearGroup.coe_one, one_mulVec]

/-- The fibre count. -/
noncomputable def cnt {n : ℕ} (x y : State n) : ℕ :=
  (Finset.univ.filter (fun M : InvMatr n => refreshState M x = y)).card

lemma cnt_move {n : ℕ} (x y : State n) (P : InvMatr n) :
    cnt x (refreshState P y) = cnt x y := by
  unfold cnt
  symm
  apply Finset.card_bij (fun M _ => M * P)
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
    rw [refresh_mul, hM]
  · intro a _ b _ h; exact mul_right_cancel h
  · intro M hM
    refine ⟨M * P⁻¹, ?_, by group⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
    have := congrArg (refreshState P⁻¹) hM
    rw [← refresh_mul, ← refresh_mul, mul_inv_cancel] at this
    rw [this]
    ext <;> simp [refreshState, refreshL, refreshR]

lemma cnt_const {n : ℕ} (x y : State n) (h : secret y = secret x) : cnt x y = cnt x x := by
  obtain ⟨P, hP⟩ := trans x y h.symm
  rw [← hP, cnt_move]

lemma cnt_zero {n : ℕ} (x y : State n) (h : secret y ≠ secret x) : cnt x y = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro M _ hM
  apply h
  rw [← hM, secret_refresh]

lemma sum_cnt {n : ℕ} (x : State n) : ∑ y, cnt x y = Fintype.card (InvMatr n) := by
  unfold cnt
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun M => refreshState M x)
    (t := Finset.univ) (by simp)]

end LR219

theorem solution (n : ℕ) (hn : 2 ≤ n) (s : ZMod 2) (x : State n) (hx : x ∈ Omega n s)
    (y : State n) :
    ((Finset.univ.filter (fun M : InvMatr n => refreshState M x = y)).card : ℝ) /
        (Fintype.card (InvMatr n) : ℝ) = mu n s y := by
  have hxs : secret x = s := by simpa [Omega] using hx
  have hsum := LR219.sum_cnt x
  have hsplit : ∑ y, LR219.cnt x y = (Omega n s).card * LR219.cnt x x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => secret y = s)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun y => ¬ secret y = s))]
    · rw [add_zero, Finset.sum_congr rfl (g := fun _ => LR219.cnt x x)]
      · simp [Omega]
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact LR219.cnt_const x z (hz.trans hxs.symm)
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact LR219.cnt_zero x z (fun h => hz (h.trans hxs))
  have hG : (0 : ℝ) < Fintype.card (InvMatr n) := by exact_mod_cast Fintype.card_pos
  have hO : (0 : ℝ) < (Omega n s).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
  have key : ((Fintype.card (InvMatr n) : ℕ) : ℝ) = (Omega n s).card * LR219.cnt x x := by
    rw [← hsum, hsplit]; push_cast; ring
  change (LR219.cnt x y : ℝ) / _ = _
  unfold mu
  split_ifs with hy
  · rw [LR219.cnt_const x y (hy.trans hxs.symm), key]
    have : (LR219.cnt x x : ℝ) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at key; linarith
    field_simp
  · rw [LR219.cnt_zero x y (fun h => hy (h.trans hxs))]; simp
