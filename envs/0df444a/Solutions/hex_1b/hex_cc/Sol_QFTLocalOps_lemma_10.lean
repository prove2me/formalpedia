-- Prove2me | solution 1 for QFTLocalOps.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:54:16.301314+00:00
-- url     : https://prove2.me/submissions/a7adfdc7-2c06-41c9-99bd-7890b323d7b4

import Mathlib
import Definitions.hex_c5.hex_e8.Def_QFTLocalOps_Weyl

open QFTLocalOps
open scoped Matrix ComplexOrder

namespace L10Aux

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

section Sigma

variable {σ : X → X → ℝ}

theorem s_add_l (hσ : IsSymplectic σ) (x y z : X) : σ (x + y) z = σ x z + σ y z :=
  (hσ.2.1 z).map_add x y
theorem s_add_r (hσ : IsSymplectic σ) (x y z : X) : σ x (y + z) = σ x y + σ x z :=
  (hσ.1 x).map_add y z
theorem s_neg_l (hσ : IsSymplectic σ) (x z : X) : σ (-x) z = - σ x z := (hσ.2.1 z).map_neg x
theorem s_neg_r (hσ : IsSymplectic σ) (x z : X) : σ x (-z) = - σ x z := (hσ.1 x).map_neg z
theorem s_self (hσ : IsSymplectic σ) (x : X) : σ x x = 0 := hσ.2.2.1 x
theorem s_sub_l (hσ : IsSymplectic σ) (x y z : X) : σ (x - y) z = σ x z - σ y z := by
  rw [sub_eq_add_neg, s_add_l hσ, s_neg_l hσ, ← sub_eq_add_neg]
theorem s_sub_r (hσ : IsSymplectic σ) (x y z : X) : σ x (y - z) = σ x y - σ x z := by
  rw [sub_eq_add_neg, s_add_r hσ, s_neg_r hσ, ← sub_eq_add_neg]
theorem s_anti (hσ : IsSymplectic σ) (x y : X) : σ y x = - σ x y := by
  have h := s_self hσ (x + y)
  rw [s_add_l hσ, s_add_r hσ, s_add_r hσ, s_self hσ, s_self hσ] at h
  linarith

end Sigma

/-- The twisted convolution on `X →₀ ℂ`. -/
noncomputable def wm (σ : X → X → ℝ) (a b : X →₀ ℂ) : X →₀ ℂ :=
  a.sum fun x c => b.sum fun y d => Finsupp.single (x + y) (c * d * weylPhase σ x y)

theorem wmul_eq (σ : X → X → ℝ) (a b : WeylAlg X) : wmul σ a b = wm σ a b := rfl

theorem wm_zero_left (σ : X → X → ℝ) (b : X →₀ ℂ) : wm σ 0 b = 0 := by
  simp [wm]

theorem wm_zero_right (σ : X → X → ℝ) (a : X →₀ ℂ) : wm σ a 0 = 0 := by
  simp [wm]

theorem wm_add_left (σ : X → X → ℝ) (a₁ a₂ b : X →₀ ℂ) :
    wm σ (a₁ + a₂) b = wm σ a₁ b + wm σ a₂ b := by
  unfold wm
  rw [Finsupp.sum_add_index']
  · intro x; simp
  · intro x c₁ c₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun y _ => ?_
    rw [← Finsupp.single_add]
    congr 1
    ring

theorem wm_add_right (σ : X → X → ℝ) (a b₁ b₂ : X →₀ ℂ) :
    wm σ a (b₁ + b₂) = wm σ a b₁ + wm σ a b₂ := by
  unfold wm
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [Finsupp.sum_add_index']
  · intro y; simp
  · intro y d₁ d₂
    rw [← Finsupp.single_add]
    congr 1
    ring

theorem wm_smul_left (σ : X → X → ℝ) (r : ℂ) (a b : X →₀ ℂ) :
    wm σ (r • a) b = r • wm σ a b := by
  unfold wm
  rw [Finsupp.sum_smul_index']
  · rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun x _ => ?_
    rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun y _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul]
    congr 1
    ring
  · intro x; simp

theorem wm_smul_right (σ : X → X → ℝ) (r : ℂ) (a b : X →₀ ℂ) :
    wm σ a (r • b) = r • wm σ a b := by
  unfold wm
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [Finsupp.sum_smul_index']
  · rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun y _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul]
    congr 1
    ring
  · intro y; simp

theorem wm_single_single (σ : X → X → ℝ) (x y : X) (r t : ℂ) :
    wm σ (Finsupp.single x r) (Finsupp.single y t) =
      Finsupp.single (x + y) (r * t * weylPhase σ x y) := by
  unfold wm
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp

theorem phase_cocycle (σ : X → X → ℝ) (hσ : IsSymplectic σ) (x y z : X) :
    weylPhase σ x y * weylPhase σ (x + y) z = weylPhase σ y z * weylPhase σ x (y + z) := by
  unfold weylPhase
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [s_add_l hσ, s_add_r hσ]
  push_cast
  ring

theorem wm_assoc (σ : X → X → ℝ) (hσ : IsSymplectic σ) (a b c : X →₀ ℂ) :
    wm σ (wm σ a b) c = wm σ a (wm σ b c) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [wm_zero_left]
  | add a₁ a₂ h₁ h₂ => rw [wm_add_left, wm_add_left, h₁, h₂, wm_add_left]
  | single x r =>
    induction b using Finsupp.induction_linear with
    | zero => simp [wm_zero_left, wm_zero_right]
    | add b₁ b₂ h₁ h₂ => rw [wm_add_right, wm_add_left, h₁, h₂, wm_add_left, wm_add_right]
    | single y t =>
      induction c using Finsupp.induction_linear with
      | zero => simp [wm_zero_right]
      | add c₁ c₂ h₁ h₂ => rw [wm_add_right, h₁, h₂, wm_add_right, wm_add_right]
      | single z u =>
        rw [wm_single_single, wm_single_single, wm_single_single, wm_single_single, add_assoc]
        congr 1
        have := phase_cocycle σ hσ x y z
        linear_combination (r * t * u) * this

theorem wmul_assoc (σ : X → X → ℝ) (hσ : IsSymplectic σ) (a b c : WeylAlg X) :
    wmul σ (wmul σ a b) c = wmul σ a (wmul σ b c) :=
  wm_assoc σ hσ a b c

theorem wmul_add_left (σ : X → X → ℝ) (a₁ a₂ b : WeylAlg X) :
    wmul σ (a₁ + a₂) b = wmul σ a₁ b + wmul σ a₂ b := wm_add_left σ a₁ a₂ b

theorem wmul_add_right (σ : X → X → ℝ) (a b₁ b₂ : WeylAlg X) :
    wmul σ a (b₁ + b₂) = wmul σ a b₁ + wmul σ a b₂ := wm_add_right σ a b₁ b₂

theorem wmul_smul_left (σ : X → X → ℝ) (r : ℂ) (a b : WeylAlg X) :
    wmul σ (r • a) b = r • wmul σ a b := wm_smul_left σ r a b

theorem wmul_smul_right (σ : X → X → ℝ) (r : ℂ) (a b : WeylAlg X) :
    wmul σ a (r • b) = r • wmul σ a b := wm_smul_right σ r a b

theorem wmul_zero_left (σ : X → X → ℝ) (b : WeylAlg X) : wmul σ 0 b = 0 := wm_zero_left σ b

theorem wmul_zero_right (σ : X → X → ℝ) (a : WeylAlg X) : wmul σ a 0 = 0 := wm_zero_right σ a

theorem wmul_sum_left (σ : X → X → ℝ) {ι : Type*} (s : Finset ι) (f : ι → WeylAlg X)
    (b : WeylAlg X) : wmul σ (∑ i ∈ s, f i) b = ∑ i ∈ s, wmul σ (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, wmul_zero_left]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, wmul_add_left, ih]

theorem wmul_sum_right (σ : X → X → ℝ) {ι : Type*} (s : Finset ι) (a : WeylAlg X)
    (f : ι → WeylAlg X) : wmul σ a (∑ i ∈ s, f i) = ∑ i ∈ s, wmul σ a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, wmul_zero_right]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, wmul_add_right, ih]

theorem wmul_W_W (σ : X → X → ℝ) (x y : X) :
    wmul σ (W x) (W y) = weylPhase σ x y • W (x + y) := by
  show wm σ (Finsupp.single x 1) (Finsupp.single y 1) =
    weylPhase σ x y • (Finsupp.single (x + y) 1 : X →₀ ℂ)
  rw [wm_single_single, Finsupp.smul_single, smul_eq_mul]
  simp

/-- `e^{ia} (e^{ib} Y e^{-ib}) e^{-ia'} = φ(a,b) φ(-b,-a') e^{i(a+b)} Y e^{-i(a'+b)}`. -/
theorem conj_twice (σ : X → X → ℝ) (hσ : IsSymplectic σ) (a a' b : X) (Y : WeylAlg X) :
    wmul σ (wmul σ (W a) (wmul σ (wmul σ (W b) Y) (W (-b)))) (W (-a')) =
      (weylPhase σ a b * weylPhase σ (-b) (-a')) •
        wmul σ (wmul σ (W (a + b)) Y) (W (-(a' + b))) := by
  rw [← wmul_assoc σ hσ (W a), ← wmul_assoc σ hσ (W a), wmul_assoc σ hσ _ (W (-b)),
    wmul_W_W σ a b, wmul_W_W σ (-b) (-a'), wmul_smul_left, wmul_smul_left, wmul_smul_right,
    smul_smul, neg_add_rev]


theorem sum4_comm {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm

theorem sum_subtype_ite [DecidableEq X] {M : Type*} [AddCommMonoid M] (T : Finset X) (x : X) (hx : x ∈ T)
    (g : T → M) : ∑ u : T, (if (u : X) = x then g u else 0) = g ⟨x, hx⟩ := by
  rw [Fintype.sum_eq_single ⟨x, hx⟩]
  · simp
  · intro u hu
    rw [if_neg]
    intro h
    exact hu (Subtype.ext h)

section Generic

variable (σ : X → X → ℝ)

/-- `Y ↦ Σ_{i,i'} Z(i,i') e^{i q_i} Y e^{-i q_{i'}}` for a finite family of quadratures. -/
noncomputable def mapG {ι : Type*} [Fintype ι] (q : ι → X) (Z : Matrix ι ι ℂ) (Y : WeylAlg X) :
    WeylAlg X :=
  ∑ i, ∑ i', Z i i' • wmul σ (wmul σ (W (q i)) Y) (W (-q i'))

theorem mapG_add {ι : Type*} [Fintype ι] (q : ι → X) (Z₁ Z₂ : Matrix ι ι ℂ) (Y : WeylAlg X) :
    mapG σ q (Z₁ + Z₂) Y = mapG σ q Z₁ Y + mapG σ q Z₂ Y := by
  simp only [mapG, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem mapG_sub {ι : Type*} [Fintype ι] (q : ι → X) (Z₁ Z₂ : Matrix ι ι ℂ) (Y : WeylAlg X) :
    mapG σ q (Z₁ - Z₂) Y = mapG σ q Z₁ Y - mapG σ q Z₂ Y := by
  simp only [mapG, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem mapG_smul {ι : Type*} [Fintype ι] (q : ι → X) (c : ℂ) (Z : Matrix ι ι ℂ)
    (Y : WeylAlg X) : mapG σ q (c • Z) Y = c • mapG σ q Z Y := by
  simp only [mapG, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem mapG_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → X) (d : ι → ℂ)
    (Y : WeylAlg X) :
    mapG σ q (Matrix.diagonal d) Y = ∑ i, d i • wmul σ (wmul σ (W (q i)) Y) (W (-q i)) := by
  unfold mapG
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diagonal_apply, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq]
  simp

/-- Merging equal quadratures: the matrix on the finite set `T ⊇ range q`. -/
noncomputable def mergeM [DecidableEq X] {ι : Type*} [Fintype ι] (q : ι → X) (T : Finset X)
    (Z : Matrix ι ι ℂ) : Matrix T T ℂ := fun u v =>
  ∑ i, ∑ i', (if (u : X) = q i then (1 : ℂ) else 0) * Z i i' * (if (v : X) = q i' then 1 else 0)

theorem mapG_merge [DecidableEq X] {ι : Type*} [Fintype ι] (q : ι → X) (T : Finset X)
    (hq : ∀ i, q i ∈ T) (Z : Matrix ι ι ℂ) (Y : WeylAlg X) :
    mapG σ q Z Y = mapG σ (fun u : T => (u : X)) (mergeM q T Z) Y := by
  unfold mapG mergeM
  simp only [Finset.sum_smul]
  rw [sum4_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  have e : ∀ (u v : T), ((if (u : X) = q i then (1 : ℂ) else 0) * Z i i' *
      (if (v : X) = q i' then 1 else 0)) • wmul σ (wmul σ (W (u : X)) Y) (W (-(v : X))) =
      if (v : X) = q i' then (if (u : X) = q i then
        Z i i' • wmul σ (wmul σ (W (q i)) Y) (W (-q i')) else 0) else 0 := by
    intro u v
    by_cases hu : (u : X) = q i <;> by_cases hv : (v : X) = q i' <;> simp [hu, hv]
  simp only [e]
  simp only [sum_subtype_ite T (q i') (hq i')]
  rw [sum_subtype_ite T (q i) (hq i)]

theorem mergeM_eq [DecidableEq X] {ι : Type*} [Fintype ι] (q : ι → X) (T : Finset X)
    (Z : Matrix ι ι ℂ) :
    mergeM q T Z = (Matrix.of fun (u : T) i => if (u : X) = q i then (1 : ℂ) else 0) * Z *
      (Matrix.of fun (u : T) i => if (u : X) = q i then (1 : ℂ) else 0)ᴴ := by
  ext u v
  simp only [mergeM, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  split_ifs <;> simp

theorem mergeM_psd [DecidableEq X] {ι : Type*} [Fintype ι] (q : ι → X) (T : Finset X)
    (Z : Matrix ι ι ℂ) (hZ : Z.PosSemidef) : (mergeM q T Z).PosSemidef := by
  rw [mergeM_eq]
  exact hZ.mul_mul_conjTranspose_same _

theorem mergeM_herm [DecidableEq X] {ι : Type*} [Fintype ι] (q : ι → X) (T : Finset X)
    (Z : Matrix ι ι ℂ) (hZ : Z.IsHermitian) : (mergeM q T Z).IsHermitian := by
  rw [mergeM_eq]
  exact Matrix.isHermitian_mul_mul_conjTranspose _ hZ

theorem channel_of_finset (Q : Submodule ℝ X) (T : Finset X) (hT : ∀ u ∈ T, u ∈ Q)
    (Z : Matrix T T ℂ) (hZ : Z.PosSemidef)
    (hnorm : mapG σ (fun u : T => (u : X)) Z wone = wone) :
    IsWeylChannel σ Q (mapG σ (fun u : T => (u : X)) Z) := by
  classical
  let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let R : WeylMatrixRep X 1 :=
    { s := Fintype.card T, Q := fun j => ((e.symm j : T) : X),
      Q_inj := Subtype.val_injective.comp e.symm.injective,
      Z := fun _ => Z.submatrix e.symm e.symm,
      Z_psd := fun _ => hZ.submatrix _ }
  have hmap : ∀ Y, R.map σ 0 Y = mapG σ (fun u : T => (u : X)) Z Y := by
    intro Y
    show ∑ j, ∑ k, Z (e.symm j) (e.symm k) • wmul σ (wmul σ (W ((e.symm j : T) : X)) Y)
      (W (-((e.symm k : T) : X))) = _
    unfold mapG
    refine Fintype.sum_equiv e.symm _ _ (fun j => ?_)
    refine Fintype.sum_equiv e.symm _ _ (fun k => ?_)
    rfl
  refine ⟨R, ⟨fun j => hT _ (e.symm j).2, ?_⟩, fun a => ?_⟩
  · show ∑ a : Fin 1, R.map σ a wone = wone
    rw [Fin.sum_univ_one, hmap, hnorm]
  · funext Y
    rw [Fin.fin_one_eq_zero a, hmap]

theorem diagonal_of_finset (Q : Submodule ℝ X) (T : Finset X) (hT : ∀ u ∈ T, u ∈ Q)
    (d : T → ℝ) (hd0 : ∀ u, 0 ≤ d u) (hd1 : ∑ u, d u = 1) (Ω : WeylAlg X → WeylAlg X)
    (hΩ : ∀ Y, Ω Y = ∑ u : T, ((d u : ℝ) : ℂ) • wmul σ (wmul σ (W (u : X)) Y) (W (-(u : X))))  :
    IsDiagonal σ Q (A := 1) (fun _ => Ω) := by
  classical
  let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  refine ⟨Fintype.card T, fun j => d (e.symm j), fun j => ((e.symm j : T) : X),
    fun j => hd0 _, ?_, fun j => hT _ (e.symm j).2, fun Y => ?_⟩
  · rw [← hd1]
    exact Fintype.sum_equiv e.symm _ _ (fun j => rfl)
  · rw [Fin.sum_univ_one]
    show Ω Y = _
    rw [hΩ]
    symm
    exact Fintype.sum_equiv e.symm _ _ (fun j => rfl)

end Generic


theorem weylPhase_zero_of (σ : X → X → ℝ) (x y : X) (h : σ x y = 0) : weylPhase σ x y = 1 := by
  unfold weylPhase; rw [h]; simp

theorem wmul_W_wone (σ : X → X → ℝ) (hσ : IsSymplectic σ) (x : X) : wmul σ (W x) wone = W x := by
  unfold wone
  rw [wmul_W_W, weylPhase_zero_of σ x 0 ((hσ.1 x).map_zero), one_smul, add_zero]

theorem conj_wone (σ : X → X → ℝ) (hσ : IsSymplectic σ) (x : X) :
    wmul σ (wmul σ (W x) wone) (W (-x)) = wone := by
  have h1 : σ x (-x) = 0 := by rw [s_neg_r hσ, s_self hσ, neg_zero]
  rw [wmul_W_wone σ hσ, wmul_W_W, weylPhase_zero_of σ x (-x) h1, one_smul, add_neg_cancel]
  rfl

theorem mapG_one (σ : X → X → ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → X)
    (Y : WeylAlg X) :
    mapG σ q (1 : Matrix ι ι ℂ) Y = ∑ i, wmul σ (wmul σ (W (q i)) Y) (W (-q i)) := by
  rw [← Matrix.diagonal_one, mapG_diagonal]
  simp

theorem norm_phase (σ : X → X → ℝ) (x y : X) : ‖weylPhase σ x y‖ = 1 := by
  unfold weylPhase
  have : -(Complex.I * (σ x y : ℂ)) / 2 = ((-(σ x y) / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem star_phase (σ : X → X → ℝ) (hσ : IsSymplectic σ) (x y : X) :
    star (weylPhase σ x y) = weylPhase σ (-y) (-x) := by
  unfold weylPhase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [s_neg_l hσ, s_neg_r hσ, s_anti hσ y x]
  simp only [map_div₀, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  push_cast
  ring

section Twirl

open Classical

variable (σ : X → X → ℝ) {s : ℕ} (Qq : Fin s → X) (L : ℕ)

/-- The lattice point `Σ_i c_i Q_i`. -/
noncomputable def xv (c : Fin s → Fin L) : X := ∑ i, (((c i : ℕ) : ℝ)) • Qq i

/-- The number of lattice points in the box. -/
noncomputable def Kc : ℝ := (Fintype.card (Fin s → Fin L) : ℝ)

/-- The twirl over the box: `Y ↦ K⁻¹ Σ_c e^{i x_c} Y e^{-i x_c}`. -/
noncomputable def twirl (Y : WeylAlg X) : WeylAlg X :=
  mapG σ (xv Qq L) (((1 / Kc (s := s) L : ℝ) : ℂ) • (1 : Matrix (Fin s → Fin L) (Fin s → Fin L) ℂ)) Y

theorem twirl_eq (Y : WeylAlg X) :
    twirl σ Qq L Y = ∑ c, ((1 / Kc (s := s) L : ℝ) : ℂ) •
      wmul σ (wmul σ (W (xv Qq L c)) Y) (W (-xv Qq L c)) := by
  unfold twirl
  rw [mapG_smul, mapG_one, Finset.smul_sum]

theorem Kc_pos (hL : 1 ≤ L) : 0 < Kc (s := s) L := by
  unfold Kc
  have : Nonempty (Fin s → Fin L) := ⟨fun _ => ⟨0, hL⟩⟩
  exact_mod_cast Fintype.card_pos

theorem twirl_wone (hσ : IsSymplectic σ) (hL : 1 ≤ L) : twirl σ Qq L wone = wone := by
  rw [twirl_eq]
  simp only [conj_wone σ hσ, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have h := Kc_pos (s := s) L hL
  have : ((Fintype.card (Fin s → Fin L) : ℕ) : ℂ) * ((1 / Kc (s := s) L : ℝ) : ℂ) = 1 := by
    unfold Kc at h ⊢
    push_cast
    field_simp
  rw [this, one_smul]

/-- The coefficients of `Ω ∘ twirl` before merging equal quadratures. -/
noncomputable def Zc (Z : Matrix (Fin s) (Fin s) ℂ) :
    Matrix (Fin s × (Fin s → Fin L)) (Fin s × (Fin s → Fin L)) ℂ := fun p p' =>
  if p.2 = p'.2 then ((1 / Kc (s := s) L : ℝ) : ℂ) * Z p.1 p'.1 *
    weylPhase σ (Qq p.1) (xv Qq L p.2) * weylPhase σ (-(xv Qq L p.2)) (-(Qq p'.1)) else 0

theorem composite (hσ : IsSymplectic σ) (Z : Matrix (Fin s) (Fin s) ℂ) (Y : WeylAlg X) :
    mapG σ Qq Z (twirl σ Qq L Y) =
      mapG σ (fun p : Fin s × (Fin s → Fin L) => Qq p.1 + xv Qq L p.2) (Zc σ Qq L Z) Y := by
  rw [twirl_eq]
  unfold mapG
  simp only [wmul_sum_right, wmul_smul_right, wmul_sum_left, wmul_smul_left,
    conj_twice σ hσ, Finset.smul_sum, smul_smul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_prod_type, Zc, ite_smul, zero_smul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
  rw [add_comm (Qq k) (xv Qq L c)]
  congr 1
  ring

theorem Zc_herm (hσ : IsSymplectic σ) (Z : Matrix (Fin s) (Fin s) ℂ) (hZ : Z.IsHermitian) :
    (Zc σ Qq L Z).IsHermitian := by
  ext p p'
  simp only [Matrix.conjTranspose_apply, Zc]
  by_cases h : p.2 = p'.2
  · rw [if_pos h.symm, if_pos h, star_mul', star_mul', star_mul', star_phase σ hσ,
      star_phase σ hσ, neg_neg, neg_neg, ← h]
    have hz : star (Z p'.1 p.1) = Z p.1 p'.1 := by
      have := congrFun (congrFun hZ.eq p.1) p'.1
      simpa [Matrix.conjTranspose_apply] using this
    rw [hz]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  · rw [if_neg (fun h' => h h'.symm), if_neg h, star_zero]


/-- The normalised number of lattice points at `u`. -/
noncomputable def wt (u : X) : ℝ :=
  ((Finset.univ.filter (fun c : Fin s → Fin L => xv Qq L c = u)).card : ℝ) / Kc (s := s) L

/-- The phase of the merged coefficients. -/
noncomputable def Ψ (u : X) (j k : Fin s) : ℂ :=
  weylPhase σ (Qq j) (u - Qq j) * weylPhase σ (-(u - Qq j)) (-(Qq k))

theorem norm_Ψ (u : X) (j k : Fin s) : ‖Ψ σ Qq u j k‖ = 1 := by
  rw [Ψ, norm_mul, norm_phase, norm_phase, mul_one]

theorem psi_eq (hσ : IsSymplectic σ) (u : X) (j k : Fin s) :
    Ψ σ Qq u j k = Complex.exp (-(Complex.I * (σ (Qq j - Qq k) u : ℂ)) / 2) *
      weylPhase σ (Qq j) (-(Qq k)) := by
  unfold Ψ weylPhase
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [s_sub_r hσ, s_sub_l hσ, s_neg_l hσ, s_neg_r hσ, s_self hσ]
  rw [s_anti hσ (Qq k) u]
  push_cast
  ring

theorem merge_entry (T : Finset X) (Z : Matrix (Fin s) (Fin s) ℂ) (u v : T) :
    mergeM (fun p : Fin s × (Fin s → Fin L) => Qq p.1 + xv Qq L p.2) T (Zc σ Qq L Z) u v =
      ∑ j, ∑ k, (if (v : X) = (u : X) - Qq j + Qq k then
        Z j k * Ψ σ Qq (u : X) j k * ((wt Qq L ((u : X) - Qq j) : ℝ) : ℂ) else 0) := by
  unfold mergeM
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : ∀ (c : Fin s → Fin L) (k : Fin s), ∑ c' : Fin s → Fin L,
      (if (u : X) = Qq j + xv Qq L c then (1 : ℂ) else 0) * Zc σ Qq L Z (j, c) (k, c') *
        (if (v : X) = Qq k + xv Qq L c' then 1 else 0) =
      (if (u : X) = Qq j + xv Qq L c then (1 : ℂ) else 0) *
        (((1 / Kc (s := s) L : ℝ) : ℂ) * Z j k * weylPhase σ (Qq j) (xv Qq L c) *
          weylPhase σ (-(xv Qq L c)) (-(Qq k))) *
        (if (v : X) = Qq k + xv Qq L c then 1 else 0) := by
    intro c k
    rw [Fintype.sum_eq_single c]
    · simp [Zc]
    · intro c' hc'
      simp [Zc, Ne.symm hc']
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e2 : ∀ c : Fin s → Fin L,
      (if (u : X) = Qq j + xv Qq L c then (1 : ℂ) else 0) *
        (((1 / Kc (s := s) L : ℝ) : ℂ) * Z j k * weylPhase σ (Qq j) (xv Qq L c) *
          weylPhase σ (-(xv Qq L c)) (-(Qq k))) *
        (if (v : X) = Qq k + xv Qq L c then 1 else 0) =
      if xv Qq L c = (u : X) - Qq j then
        (if (v : X) = (u : X) - Qq j + Qq k then
          ((1 / Kc (s := s) L : ℝ) : ℂ) * (Z j k * Ψ σ Qq (u : X) j k) else 0) else 0 := by
    intro c
    by_cases h : xv Qq L c = (u : X) - Qq j
    · have hu : (u : X) = Qq j + xv Qq L c := by rw [h]; abel
      have hv : ((v : X) = Qq k + xv Qq L c) ↔ ((v : X) = (u : X) - Qq j + Qq k) := by
        rw [h, add_comm (Qq k)]
      rw [if_pos hu, if_pos h]
      by_cases hv' : (v : X) = (u : X) - Qq j + Qq k
      · rw [if_pos (hv.mpr hv'), if_pos hv', Ψ, h]
        ring
      · rw [if_neg (fun h' => hv' (hv.mp h')), if_neg hv', mul_zero]
    · have hu : ¬ (u : X) = Qq j + xv Qq L c := by
        intro hu; apply h; rw [hu]; abel
      rw [if_neg hu, if_neg h, zero_mul, zero_mul]
  simp only [e2]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  unfold wt
  split_ifs
  · push_cast
    ring
  · simp

/-- Evaluation of an element of the twisted group algebra at a point. -/
noncomputable def ev (d : X) : WeylAlg X →ₗ[ℂ] ℂ := Finsupp.lapply d

theorem ev_W (d x : X) : ev d (W x) = if x = d then 1 else 0 := by
  show (Finsupp.single x (1:ℂ) : X →₀ ℂ) d = _
  by_cases h : x = d
  · subst h; simp
  · rw [if_neg h]
    simp [Finsupp.single_apply, h]

theorem norm_coeff (hσ : IsSymplectic σ) (Z : Matrix (Fin s) (Fin s) ℂ)
    (hn : mapG σ Qq Z wone = wone) (d : X) :
    ∑ j, ∑ k, (if Qq j - Qq k = d then Z j k * weylPhase σ (Qq j) (-(Qq k)) else 0) =
      if d = 0 then 1 else 0 := by
  have h := congrArg (ev d) hn
  unfold mapG at h
  simp only [map_sum, map_smul, wmul_W_wone σ hσ, wmul_W_W, smul_eq_mul, ev_W] at h
  unfold wone at h
  rw [ev_W] at h
  rw [show (if d = 0 then (1 : ℂ) else 0) = if (0 : X) = d then 1 else 0 by
    simp only [eq_comm]]
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← sub_eq_add_neg]
  split_ifs <;> ring

theorem psi_cancel (hσ : IsSymplectic σ) (Z : Matrix (Fin s) (Fin s) ℂ)
    (hn : mapG σ Qq Z wone = wone) (u v : X) :
    ∑ j, ∑ k, (if v = u - Qq j + Qq k then Z j k * Ψ σ Qq u j k else 0) =
      if u = v then 1 else 0 := by
  have hc : ∀ j k, (if v = u - Qq j + Qq k then Z j k * Ψ σ Qq u j k else 0) =
      Complex.exp (-(Complex.I * (σ (u - v) u : ℂ)) / 2) *
        (if Qq j - Qq k = u - v then Z j k * weylPhase σ (Qq j) (-(Qq k)) else 0) := by
    intro j k
    by_cases h : Qq j - Qq k = u - v
    · have h' : v = u - Qq j + Qq k := by
        calc v = u - (u - v) := by abel
          _ = u - (Qq j - Qq k) := by rw [h]
          _ = u - Qq j + Qq k := by abel
      rw [if_pos h', if_pos h, psi_eq σ Qq hσ, h]
      ring
    · have h' : ¬ v = u - Qq j + Qq k := fun h'' => h (by rw [h'']; abel)
      rw [if_neg h', if_neg h, mul_zero]
  simp only [hc, ← Finset.mul_sum, norm_coeff σ Qq hσ Z hn (u - v)]
  by_cases huv : u = v
  · subst huv
    simp [(hσ.2.1 u).map_zero]
  · rw [if_neg (sub_ne_zero.mpr huv), if_neg huv, mul_zero]


theorem E_bound (hσ : IsSymplectic σ) (T : Finset X) (Z : Matrix (Fin s) (Fin s) ℂ)
    (hn : mapG σ Qq Z wone = wone) (u v : T) :
    ‖mergeM (fun p : Fin s × (Fin s → Fin L) => Qq p.1 + xv Qq L p.2) T (Zc σ Qq L Z) u v -
        (if u = v then ((wt Qq L (u : X) : ℝ) : ℂ) else 0)‖ ≤
      ∑ j, ∑ k, (if (v : X) = (u : X) - Qq j + Qq k then
        ‖Z j k‖ * |wt Qq L ((u : X) - Qq j) - wt Qq L (u : X)| else 0) := by
  have hd : (if u = v then ((wt Qq L (u : X) : ℝ) : ℂ) else 0) =
      ∑ j, ∑ k, (if (v : X) = (u : X) - Qq j + Qq k then
        Z j k * Ψ σ Qq (u : X) j k * ((wt Qq L (u : X) : ℝ) : ℂ) else 0) := by
    have h := psi_cancel σ Qq hσ Z hn (u : X) (v : X)
    have e : (if u = v then ((wt Qq L (u : X) : ℝ) : ℂ) else 0) =
        (if (u : X) = (v : X) then 1 else 0) * ((wt Qq L (u : X) : ℝ) : ℂ) := by
      by_cases huv : u = v
      · subst huv; simp
      · rw [if_neg huv, if_neg (fun h' => huv (Subtype.ext h')), zero_mul]
    rw [e, ← h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [merge_entry, hd, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  split_ifs
  · rw [← mul_sub, norm_mul, norm_mul, norm_Ψ, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  · simp

theorem sum_subtype_ite_le (T : Finset X) (y : X) (a : ℝ) (ha : 0 ≤ a) :
    ∑ v : T, (if (v : X) = y then a else 0) ≤ a := by
  by_cases hy : y ∈ T
  · rw [sum_subtype_ite T y hy]
  · have : ∀ v : T, (if (v : X) = y then a else 0) = 0 := by
      intro v
      rw [if_neg]
      intro h
      exact hy (h ▸ v.2)
    simp only [this, Finset.sum_const_zero]
    exact ha

theorem E_sum_bound (hσ : IsSymplectic σ) (T : Finset X) (Z : Matrix (Fin s) (Fin s) ℂ)
    (hn : mapG σ Qq Z wone = wone) :
    ∑ u : T, ∑ v : T,
      ‖mergeM (fun p : Fin s × (Fin s → Fin L) => Qq p.1 + xv Qq L p.2) T (Zc σ Qq L Z) u v -
        (if u = v then ((wt Qq L (u : X) : ℝ) : ℂ) else 0)‖ ≤
      ∑ j, ∑ k, ‖Z j k‖ * ∑ u : T, |wt Qq L ((u : X) - Qq j) - wt Qq L (u : X)| := by
  calc _ ≤ ∑ u : T, ∑ v : T, ∑ j, ∑ k, (if (v : X) = (u : X) - Qq j + Qq k then
        ‖Z j k‖ * |wt Qq L ((u : X) - Qq j) - wt Qq L (u : X)| else 0) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => E_bound σ Qq L hσ T Z hn u v
    _ = ∑ u : T, ∑ j, ∑ k, ∑ v : T, (if (v : X) = (u : X) - Qq j + Qq k then
        ‖Z j k‖ * |wt Qq L ((u : X) - Qq j) - wt Qq L (u : X)| else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ u : T, ∑ j, ∑ k, ‖Z j k‖ * |wt Qq L ((u : X) - Qq j) - wt Qq L (u : X)| := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => ?_
        exact sum_subtype_ite_le T _ _ (by positivity)
    _ = ∑ j, ∑ k, ‖Z j k‖ * ∑ u : T, |wt Qq L ((u : X) - Qq j) - wt Qq L (u : X)| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]

theorem card_filter_real (y : X) :
    ((Finset.univ.filter (fun c : Fin s → Fin L => xv Qq L c = y)).card : ℝ) =
      ∑ c : Fin s → Fin L, (if xv Qq L c = y then (1 : ℝ) else 0) := by
  rw [Finset.card_filter]
  push_cast
  rfl

theorem wt_sum (T : Finset X) (hT : ∀ c, xv Qq L c ∈ T) (hL : 1 ≤ L) :
    ∑ u : T, wt Qq L (u : X) = 1 := by
  unfold wt
  rw [← Finset.sum_div]
  have hK := Kc_pos (s := s) L hL
  rw [div_eq_one_iff_eq hK.ne']
  simp only [card_filter_real]
  rw [Finset.sum_comm]
  have : ∀ c : Fin s → Fin L, ∑ u : T, (if xv Qq L c = (u : X) then (1 : ℝ) else 0) = 1 := by
    intro c
    have e : ∀ u : T, (if xv Qq L c = (u : X) then (1 : ℝ) else 0) =
        (if (u : X) = xv Qq L c then 1 else 0) := fun u => by simp only [eq_comm]
    simp only [e]
    exact sum_subtype_ite T _ (hT c) (fun _ => (1 : ℝ))
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rfl


theorem folner (T : Finset X) (hL : 1 ≤ L) (j : Fin s) :
    ∑ u : T, |wt Qq L ((u : X) - Qq j) - wt Qq L (u : X)| ≤ 2 / L := by
  let e := Equiv.funSplitAt j (Fin L)
  let z : ({i // i ≠ j} → Fin L) → X := fun r => ∑ i : {i // i ≠ j}, (((r i : ℕ) : ℝ)) • Qq i
  have hx : ∀ (t : Fin L) r, xv Qq L (e.symm (t, r)) = ((t : ℕ) : ℝ) • Qq j + z r := by
    intro t r
    unfold xv
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
    congr 1
    · simp [e]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [e, i.2]
  have hcount : ∀ y : X, ∑ c : Fin s → Fin L, (if xv Qq L c = y then (1 : ℝ) else 0) =
      ∑ r : ({i // i ≠ j} → Fin L), ∑ t ∈ Finset.range L,
        (if ((t : ℕ) : ℝ) • Qq j + z r = y then (1 : ℝ) else 0) := by
    intro y
    rw [← Fintype.sum_equiv e.symm (fun p => if xv Qq L (e.symm p) = y then (1:ℝ) else 0) _
      (fun p => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Fin.sum_univ_eq_sum_range
      (fun t => if ((t : ℕ) : ℝ) • Qq j + z r = y then (1:ℝ) else 0) L]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hx]
  have hK : Kc (s := s) L = (L : ℝ) * (Fintype.card ({i // i ≠ j} → Fin L) : ℝ) := by
    unfold Kc
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hR : 0 < (Fintype.card ({i // i ≠ j} → Fin L) : ℝ) := by
    have : Nonempty ({i // i ≠ j} → Fin L) := ⟨fun _ => ⟨0, hL⟩⟩
    exact_mod_cast Fintype.card_pos
  have hKp := Kc_pos (s := s) L hL
  let f : X → ({i // i ≠ j} → Fin L) → ℕ → ℝ := fun u r t =>
    if ((t : ℕ) : ℝ) • Qq j + z r = u then 1 else 0
  have hdiff : ∀ u : X, wt Qq L (u - Qq j) - wt Qq L u =
      (∑ r, (f u r L - f u r 0)) / Kc (s := s) L := by
    intro u
    unfold wt
    rw [card_filter_real, card_filter_real, hcount, hcount, ← sub_div]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_range_sub (f u r) L, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hiff : (((t + 1 : ℕ) : ℝ) • Qq j + z r = u) ↔ (((t : ℕ) : ℝ) • Qq j + z r = u - Qq j) := by
      rw [Nat.cast_succ, add_smul, one_smul, eq_sub_iff_add_eq]
      constructor <;> intro h <;> rw [← h] <;> abel
    simp only [f]
    rw [if_congr hiff.symm rfl rfl]
  have hf0 : ∀ u r t, 0 ≤ f u r t := by
    intro u r t; simp only [f]; split_ifs <;> norm_num
  have habs : ∀ u : X, |wt Qq L (u - Qq j) - wt Qq L u| ≤
      (∑ r, (f u r L + f u r 0)) / Kc (s := s) L := by
    intro u
    rw [hdiff, abs_div, abs_of_pos hKp]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    have h1 := hf0 u r L
    have h2 := hf0 u r 0
    rw [abs_le]; constructor <;> linarith
  have hsumf : ∀ r t, ∑ u : T, f (u : X) r t ≤ 1 := by
    intro r t
    have e2 : ∀ u : T, f (u : X) r t =
        if (u : X) = ((t : ℕ) : ℝ) • Qq j + z r then 1 else 0 := by
      intro u; simp only [f, eq_comm]
    simp only [e2]
    exact sum_subtype_ite_le T _ 1 (by norm_num)
  calc ∑ u : T, |wt Qq L ((u : X) - Qq j) - wt Qq L (u : X)|
      ≤ ∑ u : T, (∑ r, (f (u : X) r L + f (u : X) r 0)) / Kc (s := s) L :=
        Finset.sum_le_sum fun u _ => habs u
    _ = (∑ r, (∑ u : T, f (u : X) r L + ∑ u : T, f (u : X) r 0)) / Kc (s := s) L := by
        rw [← Finset.sum_div, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_add_distrib]
    _ ≤ (∑ r : ({i // i ≠ j} → Fin L), (2 : ℝ)) / Kc (s := s) L := by
        gcongr with r
        have := hsumf r L
        have := hsumf r 0
        linarith
    _ = 2 / L := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hK]
        have hL' : (0 : ℝ) < L := by exact_mod_cast hL
        field_simp

end Twirl

theorem gersh {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℂ) (hE : E.IsHermitian) :
    (Matrix.diagonal (fun u => ((∑ v, ‖E u v‖ : ℝ) : ℂ)) - E).PosSemidef := by
  have hsym : ∀ u v, ‖E u v‖ = ‖E v u‖ := by
    intro u v
    have := congrFun (congrFun hE.eq v) u
    rw [Matrix.conjTranspose_apply] at this
    rw [← this, norm_star]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · refine Matrix.IsHermitian.sub ?_ hE
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    ext u
    simp [Complex.conj_ofReal]
  · intro x
    set ρ : ι → ℝ := fun u => ∑ v, ‖E u v‖ with hρ
    set q := star x ⬝ᵥ (E *ᵥ x) with hqdef
    have hq : star x ⬝ᵥ ((Matrix.diagonal (fun u => ((ρ u : ℝ) : ℂ)) - E) *ᵥ x) =
        ((∑ u, ρ u * ‖x u‖ ^ 2 : ℝ) : ℂ) - q := by
      rw [Matrix.sub_mulVec, dotProduct_sub, hqdef]
      congr 1
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
      push_cast
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Complex.conj_mul', Complex.star_def]
      ring
    have hstar : star q = q := by
      have h0 : star x ⬝ᵥ (E *ᵥ x) = star (star x ⬝ᵥ (E *ᵥ x)) := by
        conv_lhs => rw [Matrix.star_dotProduct, Matrix.star_mulVec, hE.eq,
          ← Matrix.dotProduct_mulVec]
      rw [hqdef]
      exact h0.symm
    have hqr : q = (q.re : ℂ) := by
      have h1 := Complex.conj_eq_iff_re.mp hstar
      exact h1.symm
    have hbound : q.re ≤ ∑ u, ρ u * ‖x u‖ ^ 2 := by
      have h1 : ‖q‖ ≤ ∑ u, ∑ v, ‖E u v‖ * (‖x u‖ * ‖x v‖) := by
        rw [hqdef]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
        rw [norm_mul, norm_mul, norm_star]
        ring_nf
        exact le_refl _
      have h2 : ∑ u, ∑ v, ‖E u v‖ * (‖x u‖ * ‖x v‖) ≤
          ∑ u, ∑ v, ‖E u v‖ * ((‖x u‖ ^ 2 + ‖x v‖ ^ 2) / 2) := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        have := two_mul_le_add_sq (‖x u‖) (‖x v‖)
        have h0 := norm_nonneg (E u v)
        nlinarith
      have h3 : ∑ u, ∑ v, ‖E u v‖ * ((‖x u‖ ^ 2 + ‖x v‖ ^ 2) / 2) =
          ∑ u, ρ u * ‖x u‖ ^ 2 := by
        have ha : ∑ u, ∑ v, ‖E u v‖ * ‖x v‖ ^ 2 = ∑ u, ρ u * ‖x u‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [hρ]
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hsym]
        have hb : ∑ u, ∑ v, ‖E u v‖ * ‖x u‖ ^ 2 = ∑ u, ρ u * ‖x u‖ ^ 2 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hρ]
          simp only [Finset.sum_mul]
        have : ∀ u v, ‖E u v‖ * ((‖x u‖ ^ 2 + ‖x v‖ ^ 2) / 2) =
            (‖E u v‖ * ‖x u‖ ^ 2 + ‖E u v‖ * ‖x v‖ ^ 2) / 2 := fun u v => by ring
        simp only [this, ← Finset.sum_div, Finset.sum_add_distrib, ha, hb]
        ring
      have := Complex.re_le_norm q
      linarith
    rw [hq, hqr, ← Complex.ofReal_sub, Complex.zero_le_real]
    linarith

end L10Aux

open L10Aux in
theorem solution {X : Type*} [AddCommGroup X] [Module ℝ X] (σ : X → X → ℝ) (hσ : IsSymplectic σ)
    (Q : Submodule ℝ X) (Ω : WeylAlg X → WeylAlg X) (hΩ : IsWeylChannel σ Q Ω)
    (ϵ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) :
    ∃ Ω' Ω'' : WeylAlg X → WeylAlg X, IsWeylChannel σ Q Ω' ∧ IsWeylChannel σ Q Ω'' ∧
      IsDiagonal σ Q (A := 1)
        (fun _ Y => ((1 - ϵ : ℝ) : ℂ) • Ω (Ω' Y) + (ϵ : ℂ) • Ω'' Y) := by
  classical
  obtain ⟨R, ⟨hover, hnorm⟩, hΩR⟩ := hΩ
  have hΩeq : ∀ Y, Ω Y = mapG σ R.Q (R.Z 0) Y := by
    intro Y
    have h := congrFun (hΩR 0) Y
    exact h
  have hn : mapG σ R.Q (R.Z 0) wone = wone := by
    have h : ∑ a, R.map σ a wone = wone := hnorm
    rw [Fin.sum_univ_one] at h
    exact h
  have hs : 0 < R.s := by
    rcases Nat.eq_zero_or_pos R.s with h | h
    · exfalso
      have h0 : mapG σ R.Q (R.Z 0) wone = 0 := by
        unfold mapG
        have : IsEmpty (Fin R.s) := by rw [h]; infer_instance
        simp
      rw [hn] at h0
      have hw : (wone : WeylAlg X) ≠ 0 := by
        unfold wone W
        exact Finsupp.single_ne_zero.mpr one_ne_zero
      exact hw h0
    · exact h
  set Z := R.Z 0 with hZdef
  set Qq := R.Q with hQqdef
  set S : ℝ := ∑ j, ∑ k, ‖Z j k‖ with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => norm_nonneg _
  obtain ⟨L, hL1, hLS⟩ : ∃ L : ℕ, 1 ≤ L ∧ S * (2 / (L : ℝ)) ≤ ϵ := by
    refine ⟨⌈2 * S / ϵ⌉₊ + 1, by omega, ?_⟩
    have h1 : 2 * S / ϵ ≤ ⌈2 * S / ϵ⌉₊ := Nat.le_ceil _
    have hLpos : (0:ℝ) < ((⌈2 * S / ϵ⌉₊ + 1 : ℕ) : ℝ) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hLpos]
    push_cast
    have h2 : 2 * S ≤ ϵ * ⌈2 * S / ϵ⌉₊ := by
      rw [div_le_iff₀ hϵ0] at h1; linarith
    nlinarith
  let x := xv Qq L
  let q' : Fin R.s × (Fin R.s → Fin L) → X := fun p => Qq p.1 + x p.2
  let T : Finset X := (Finset.univ.image q') ∪ (Finset.univ.image x)
  have hxT : ∀ c, x c ∈ T := fun c =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))
  have hpT : ∀ p, q' p ∈ T := fun p =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  have hxQ : ∀ c, x c ∈ Q := fun c => Q.sum_mem fun i _ => Q.smul_mem _ (hover i)
  have hTQ : ∀ u ∈ T, u ∈ Q := by
    intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h
      exact Q.add_mem (hover p.1) (hxQ p.2)
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h
      exact hxQ c
  have hKp := Kc_pos (s := R.s) L hL1
  -- the twirl `Ω'`
  let Ω' := twirl σ Qq L
  have hΩ'eq : Ω' = mapG σ (fun u : T => (u : X))
      (mergeM x T (((1 / Kc (s := R.s) L : ℝ) : ℂ) • 1)) :=
    funext fun Y => mapG_merge σ x T hxT _ Y
  have hΩ'wone : Ω' wone = wone := twirl_wone σ Qq L hσ hL1
  have hΩ' : IsWeylChannel σ Q Ω' := by
    rw [hΩ'eq]
    refine channel_of_finset σ Q T hTQ _ (mergeM_psd x T _ ?_) ?_
    · exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by positivity))
    · rw [← hΩ'eq]; exact hΩ'wone
  -- the composite `Ω ∘ Ω'`
  set Zt := mergeM q' T (Zc σ Qq L Z) with hZtdef
  have hcomp : ∀ Y, Ω (Ω' Y) = mapG σ (fun u : T => (u : X)) Zt Y := by
    intro Y
    rw [hΩeq, composite σ Qq L hσ Z Y, mapG_merge σ q' T hpT]
  have hZh : Z.IsHermitian := (R.Z_psd 0).1
  have hZt : Zt.IsHermitian := mergeM_herm q' T _ (Zc_herm σ Qq L hσ Z hZh)
  let wT : T → ℝ := fun u => wt Qq L (u : X)
  let E : Matrix T T ℂ := Zt - Matrix.diagonal (fun u => ((wT u : ℝ) : ℂ))
  have hdiagH : (Matrix.diagonal (fun u => ((wT u : ℝ) : ℂ))).IsHermitian := by
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    ext u
    simp [Complex.conj_ofReal]
  have hE : E.IsHermitian := hZt.sub hdiagH
  let ρ : T → ℝ := fun u => ∑ v, ‖E u v‖
  have hEentry : ∀ u v, ‖E u v‖ = ‖Zt u v - (if u = v then ((wt Qq L (u : X) : ℝ) : ℂ) else 0)‖ := by
    intro u v
    by_cases h : u = v
    · subst h; simp [E, wT]
    · simp [E, wT, h]
  have hρsum : ∑ u, ρ u ≤ ϵ := by
    have h1 := E_sum_bound σ Qq L hσ T Z hn
    calc ∑ u, ρ u = ∑ u : T, ∑ v : T,
          ‖Zt u v - (if u = v then ((wt Qq L (u : X) : ℝ) : ℂ) else 0)‖ := by
          simp only [ρ, hEentry]
      _ ≤ ∑ j, ∑ k, ‖Z j k‖ * ∑ u : T, |wt Qq L ((u : X) - Qq j) - wt Qq L (u : X)| := h1
      _ ≤ ∑ j, ∑ k, ‖Z j k‖ * (2 / L) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_left (folner Qq L T hL1 j) (norm_nonneg _)
      _ = S * (2 / L) := by
          rw [hSdef, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
      _ ≤ ϵ := hLS
  have hρ0 : ∀ u, 0 ≤ ρ u := fun u => Finset.sum_nonneg fun v _ => norm_nonneg _
  have hρs0 : 0 ≤ ∑ u, ρ u := Finset.sum_nonneg fun u _ => hρ0 u
  let extra : ℝ := ϵ - (1 - ϵ) * ∑ u, ρ u
  have hextra : 0 ≤ extra := by
    have : (1 - ϵ) * ∑ u, ρ u ≤ ∑ u, ρ u := by nlinarith
    show 0 ≤ ϵ - (1 - ϵ) * ∑ u, ρ u
    linarith
  let u0 : T := ⟨x (fun _ => ⟨0, hL1⟩), hxT _⟩
  let d : T → ℝ := fun u => (1 - ϵ) * (wT u + ρ u) + (if u = u0 then extra else 0)
  have hw0 : ∀ u, 0 ≤ wT u := fun u => by
    simp only [wT, wt]
    positivity
  have hd0 : ∀ u, 0 ≤ d u := by
    intro u
    have h1 := hw0 u
    have h2 := hρ0 u
    have h3 : 0 ≤ (if u = u0 then extra else 0) := by split_ifs <;> linarith
    have h4 : 0 ≤ (1 - ϵ) * (wT u + ρ u) := mul_nonneg (by linarith) (by linarith)
    show 0 ≤ (1 - ϵ) * (wT u + ρ u) + (if u = u0 then extra else 0)
    linarith
  have hwsum : ∑ u, wT u = 1 := wt_sum Qq L T hxT hL1
  have hd1 : ∑ u, d u = 1 := by
    simp only [d, Finset.sum_add_distrib, ← Finset.mul_sum, hwsum, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    simp only [extra]
    ring
  let Z'' : Matrix T T ℂ := ((1 / ϵ : ℝ) : ℂ) •
    (Matrix.diagonal (fun u => ((d u : ℝ) : ℂ)) - ((1 - ϵ : ℝ) : ℂ) • Zt)
  have hdecomp : Matrix.diagonal (fun u => ((d u : ℝ) : ℂ)) - ((1 - ϵ : ℝ) : ℂ) • Zt =
      ((1 - ϵ : ℝ) : ℂ) • (Matrix.diagonal (fun u => ((ρ u : ℝ) : ℂ)) - E) +
        Matrix.diagonal (fun u => (((if u = u0 then extra else 0 : ℝ)) : ℂ)) := by
    ext u v
    by_cases h : u = v
    · subst h
      simp only [E, d, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.diagonal_apply_eq, smul_eq_mul]
      push_cast
      ring
    · simp only [E, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.diagonal_apply_ne _ h, smul_eq_mul]
      ring
  have hZ''psd : Z''.PosSemidef := by
    refine Matrix.PosSemidef.smul ?_ (Complex.zero_le_real.mpr (by positivity))
    rw [hdecomp]
    refine Matrix.PosSemidef.add ?_ ?_
    · exact (gersh E hE).smul (Complex.zero_le_real.mpr (by linarith))
    · refine Matrix.posSemidef_diagonal_iff.mpr fun u => ?_
      refine Complex.zero_le_real.mpr ?_
      split_ifs <;> linarith
  let Ω'' := mapG σ (fun u : T => (u : X)) Z''
  have hZtwone : mapG σ (fun u : T => (u : X)) Zt wone = wone := by
    rw [← hcomp, hΩ'wone, hΩeq, hn]
  have hdiagw : mapG σ (fun u : T => (u : X)) (Matrix.diagonal (fun u => ((d u : ℝ) : ℂ))) wone =
      wone := by
    rw [mapG_diagonal]
    simp only [conj_wone σ hσ]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hd1, Complex.ofReal_one, one_smul]
  have hϵc : (ϵ : ℂ) ≠ 0 := by exact_mod_cast hϵ0.ne'
  have hΩ''n : Ω'' wone = wone := by
    show mapG σ (fun u : T => (u : X)) Z'' wone = wone
    simp only [Z'', mapG_smul, mapG_sub, hdiagw, hZtwone]
    calc ((1 / ϵ : ℝ) : ℂ) • ((wone : WeylAlg X) - ((1 - ϵ : ℝ) : ℂ) • wone)
        = ((1 / ϵ : ℝ) : ℂ) • ((1 : ℂ) • (wone : WeylAlg X) - ((1 - ϵ : ℝ) : ℂ) • wone) := by
          rw [one_smul]
      _ = (((1 / ϵ : ℝ) : ℂ) * (1 - ((1 - ϵ : ℝ) : ℂ))) • (wone : WeylAlg X) := by
          rw [← sub_smul, smul_smul]
      _ = wone := by
          rw [show ((1 / ϵ : ℝ) : ℂ) * (1 - ((1 - ϵ : ℝ) : ℂ)) = 1 by
            push_cast; field_simp; ring, one_smul]
  refine ⟨Ω', Ω'', hΩ', channel_of_finset σ Q T hTQ Z'' hZ''psd hΩ''n, ?_⟩
  refine diagonal_of_finset σ Q T hTQ d hd0 hd1 _ (fun Y => ?_)
  show ((1 - ϵ : ℝ) : ℂ) • Ω (Ω' Y) + (ϵ : ℂ) • mapG σ (fun u : T => (u : X)) Z'' Y = _
  rw [hcomp]
  simp only [Z'', mapG_smul, mapG_sub, mapG_diagonal]
  rw [smul_smul, show (ϵ : ℂ) * ((1 / ϵ : ℝ) : ℂ) = 1 by push_cast; field_simp, one_smul]
  abel
