-- Prove2me | solution 1 for CliffordCert.Optimal.clifford_realization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:51:31.13306+00:00
-- url     : https://prove2.me/submissions/a2c04055-edbd-435a-a2cb-d6736b87cd46

import Theorems.hex_b5.hex_57.Thm_CliffordCert_Optimal_UB_pauli_frame_clifford
import Theorems.hex_a0.hex_33.Thm_CliffordCert_Optimal_UB_label_symplectic_basis_extension
import Theorems.hex_41.hex_96.Thm_CliffordCert_Optimal_UB_pauli_mul
import Theorems.hex_1e.hex_ee.Thm_CliffordCert_Optimal_pauli_coordinates
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace CRAux2
open CliffordCert.Optimal
variable {n q : ℕ}
lemma comm_add_left (v v' w : Label n) :
    commutation (v + v') w = commutation v w + commutation v' w := by
  unfold commutation
  rw [← Finset.sum_add_distrib]; congr 1; ext j
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
lemma comm_smul_left (c : F₂) (v w : Label n) :
    commutation (c • v) w = c * commutation v w := by
  unfold commutation
  rw [Finset.mul_sum]; congr 1; ext j
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring
lemma comm_symm (v w : Label n) : commutation v w = commutation w v := by
  unfold commutation; congr 1; ext j; ring
lemma two_eq_zero_F2 : (2 : F₂) = 0 := rfl
lemma comm_self (v : Label n) : commutation v v = 0 := by
  unfold commutation
  apply Finset.sum_eq_zero; intro j _
  have : v.1 j * v.2 j + v.2 j * v.1 j = 2 * (v.1 j * v.2 j) := by ring
  rw [this, two_eq_zero_F2, zero_mul]
lemma comm_zero_left (w : Label n) : commutation 0 w = 0 := by
  unfold commutation; simp
def commL (w : Label n) : Label n →ₗ[F₂] F₂ where
  toFun v := commutation v w
  map_add' v v' := comm_add_left v v' w
  map_smul' c v := by simp [comm_smul_left]
lemma commL_apply (w v : Label n) : commL w v = commutation v w := rfl
lemma comm_sum_left {ι : Type} (s : Finset ι) (g : ι → Label n) (w : Label n) :
    commutation (∑ i ∈ s, g i) w = ∑ i ∈ s, commutation (g i) w := by
  exact map_sum (commL w) g s
lemma comm_add_right (v w w' : Label n) :
    commutation v (w + w') = commutation v w + commutation v w' := by
  rw [comm_symm, comm_add_left, comm_symm w, comm_symm w']
lemma comm_smul_right (c : F₂) (v w : Label n) :
    commutation v (c • w) = c * commutation v w := by
  rw [comm_symm, comm_smul_left, comm_symm]
lemma F2_ne_zero_eq_one : ∀ x : F₂, x ≠ 0 → x = 1 := by decide
def restr (hqn : q ≤ n) (u : Label n) : Label q :=
  (fun i => u.1 (Fin.castLE hqn i), fun i => u.2 (Fin.castLE hqn i))
lemma map_castLE_eq (hqn : q ≤ n) :
    Finset.univ.map (Fin.castLEEmb hqn) = Finset.univ.filter (fun j : Fin n => j.val < q) := by
  ext j
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨i, rfl⟩; simp
  · intro h; exact ⟨⟨j.val, h⟩, Fin.ext rfl⟩
lemma pauli_retained (hqn : q ≤ n) (u : Label n)
    (hu : ∀ j : Fin n, q ≤ j.val → u.1 j = 0 ∧ u.2 j = 0) :
    pauli u = retainedLift hqn (pauli (restr hqn u)) := by
  ext x y
  simp only [pauli, ShallowShadows.ShadowNorm.pauli, retainedLift, Matrix.of_apply]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => j.val < q)]
  congr 1
  · rw [← map_castLE_eq hqn, Finset.prod_map]
    rfl
  · have htail : ∀ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val < q),
        (Complex.I ^ (((labelBits u).1 j).val * ((labelBits u).2 j).val) *
          if x j = y j + (labelBits u).1 j then
            (-1 : ℂ) ^ (((labelBits u).2 j).val * (y j).val) else 0) =
        if x j = y j then 1 else 0 := by
      intro j hj
      have hj' : q ≤ j.val := by simpa using hj
      obtain ⟨h1, h2⟩ := hu j hj'
      have e1 : (labelBits u).1 j = 0 := by simp [labelBits, h1]
      have e2 : (labelBits u).2 j = 0 := by simp [labelBits, h2]
      rw [e1, e2]; simp
    rw [Finset.prod_congr rfl htail, Finset.prod_boole]
    congr 1
    apply propext
    constructor
    · intro h; funext k
      exact h ⟨q + k.val, by omega⟩ (by simp)
    · intro h j hj
      have hj' : q ≤ j.val := by simpa using hj
      have := congrFun h ⟨j.val - q, by omega⟩
      simp only at this
      have e : (⟨q + (j.val - q), by omega⟩ : Fin n) = j := Fin.ext (by simp; omega)
      rw [e] at this; exact this
section frame
variable (e f : Fin n → Label n)
  (hef : ∀ i j, commutation (e i) (f j) = if i = j then 1 else 0)
  (hee : ∀ i j, commutation (e i) (e j) = 0)
  (hff : ∀ i j, commutation (f i) (f j) = 0)
include hef hee hff
lemma coeff_f (a b : Fin n → F₂) (j : Fin n) :
    commutation (∑ i, (a i • e i + b i • f i)) (f j) = a j := by
  rw [comm_sum_left]; simp only [comm_add_left, comm_smul_left]
  rw [Finset.sum_eq_single j]
  · rw [hef j j, if_pos rfl, hff]; ring
  · intro i _ hij; rw [hef i j, if_neg hij, hff]; ring
  · simp
lemma coeff_e (a b : Fin n → F₂) (j : Fin n) :
    commutation (∑ i, (a i • e i + b i • f i)) (e j) = b j := by
  rw [comm_sum_left]; simp only [comm_add_left, comm_smul_left]
  rw [Finset.sum_eq_single j]
  · rw [hee, comm_symm, hef j j, if_pos rfl]; ring
  · intro i _ hij; rw [hee, comm_symm, hef j i, if_neg (Ne.symm hij)]; ring
  · simp
omit hef hee hff in
def frameMapN : (Fin n → F₂) × (Fin n → F₂) →ₗ[F₂] Label n where
  toFun p := ∑ i, (p.1 i • e i + p.2 i • f i)
  map_add' p p' := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by abel)
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
      Finset.smul_sum, smul_add, RingHom.id_apply]
lemma frame_span (v : Label n) :
    v = ∑ i, (commutation v (f i) • e i + commutation v (e i) • f i) := by
  have hinj : Function.Injective (frameMapN e f) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have h1 := coeff_f e f hef hee hff p.1 p.2
    have h2 := coeff_e e f hef hee hff p.1 p.2
    change (∑ i, (p.1 i • e i + p.2 i • f i)) = 0 at hp
    rw [hp] at h1 h2
    ext j
    · rw [← h1 j, comm_zero_left]; rfl
    · rw [← h2 j, comm_zero_left]; rfl
  have hrange : LinearMap.range (frameMapN e f) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [LinearMap.finrank_range_of_inj hinj, finrank_top]
  have hv : v ∈ LinearMap.range (frameMapN e f) := by rw [hrange]; trivial
  obtain ⟨p, hp⟩ := hv
  change (∑ i, (p.1 i • e i + p.2 i • f i)) = v at hp
  have h1 : ∀ i, commutation v (f i) = p.1 i := fun i => by
    rw [← hp]; exact coeff_f e f hef hee hff _ _ i
  have h2 : ∀ i, commutation v (e i) = p.2 i := fun i => by
    rw [← hp]; exact coeff_e e f hef hee hff _ _ i
  simp_rw [h1, h2]; exact hp.symm
end frame
def gmap (e f : Fin n → Label n) (v : Label n) : Label n :=
  (fun i => commutation v (f i), fun i => commutation v (e i))
lemma gmap_add (e f : Fin n → Label n) (v w : Label n) :
    gmap e f (v + w) = gmap e f v + gmap e f w := by
  ext i <;> simp [gmap, comm_add_left]
lemma gmap_zero (e f : Fin n → Label n) : gmap e f 0 = 0 := by
  ext i <;> simp [gmap, comm_zero_left]
lemma F2_cases : ∀ a : F₂, a = 0 ∨ a = 1 := by decide
lemma key_scalar (e f : Fin n → Label n)
    (hef : ∀ i j, commutation (e i) (f j) = if i = j then 1 else 0)
    (hee : ∀ i j, commutation (e i) (e j) = 0)
    (hff : ∀ i j, commutation (f i) (f j) = 0)
    (U : Mat (Bits n)) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (hfr : ∀ i, (∃ s : ℂ, (s = 1 ∨ s = -1) ∧
              U * pauli (e i) * Uᴴ = s • pauli ((Pi.single i 1, 0) : Label n)) ∧
           (∃ s : ℂ, (s = 1 ∨ s = -1) ∧
              U * pauli (f i) * Uᴴ = s • pauli ((0, Pi.single i 1) : Label n)))
    (v : Label n) : ∃ c : ℂ, U * pauli v * Uᴴ = c • pauli (gmap e f v) := by
  let P : Label n → Prop := fun x => ∃ c : ℂ, U * pauli x * Uᴴ = c • pauli (gmap e f x)
  have hunit : P 0 := ⟨1, by rw [gmap_zero, (UB.pauli_mul (0 : Label n) 0).1, Matrix.mul_one,
    hU1, one_smul]⟩
  have hhom : ∀ x y, P x → P y → P (x + y) := by
    rintro x y ⟨cx, hx⟩ ⟨cy, hy⟩
    obtain ⟨c, hc4, hc⟩ := (UB.pauli_mul x y).2
    obtain ⟨c', -, hc'⟩ := (UB.pauli_mul (gmap e f x) (gmap e f y)).2
    have hc0 : c ≠ 0 := by
      rcases hc4 with h | h | h | h <;> rw [h] <;> simp [Complex.I_ne_zero]
    refine ⟨c⁻¹ * cx * cy * c', ?_⟩
    have hP : pauli (x + y) = c⁻¹ • (pauli x * pauli y) := by
      rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have hsplit : U * (pauli x * pauli y) * Uᴴ = (U * pauli x * Uᴴ) * (U * pauli y * Uᴴ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul]
    rw [hP, Matrix.mul_smul, Matrix.smul_mul, hsplit, hx, hy, Matrix.smul_mul, Matrix.mul_smul,
      hc', gmap_add, smul_smul, smul_smul, smul_smul]
  have hbase : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      P (commutation v (f i) • e i + commutation v (e i) • f i) := by
    intro i _
    have he : P (e i) := by
      obtain ⟨s, -, hs⟩ := (hfr i).1
      refine ⟨s, ?_⟩
      have : gmap e f (e i) = ((Pi.single i 1, 0) : Label n) := by
        ext j
        · simp only [gmap, hef, Pi.single_apply]; exact if_congr eq_comm rfl rfl
        · simp [gmap, hee]
      rw [this, hs]
    have hf : P (f i) := by
      obtain ⟨s, -, hs⟩ := (hfr i).2
      refine ⟨s, ?_⟩
      have : gmap e f (f i) = ((0, Pi.single i 1) : Label n) := by
        ext j
        · simp [gmap, hff]
        · simp only [gmap, comm_symm (f i), hef, Pi.single_apply]
      rw [this, hs]
    have hsm : ∀ (a : F₂) (x : Label n), P x → P (a • x) := by
      intro a x hx
      rcases F2_cases a with rfl | rfl
      · rw [zero_smul]; exact hunit
      · rw [one_smul]; exact hx
    exact hhom _ _ (hsm _ _ he) (hsm _ _ hf)
  have := Finset.sum_induction _ P hhom hunit hbase
  rw [← frame_span e f hef hee hff v] at this
  exact this
lemma key_sign (hn : 1 ≤ n) (U : Mat (Bits n)) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (v w : Label n) (c : ℂ) (h : U * pauli v * Uᴴ = c • pauli w) : c = 1 ∨ c = -1 := by
  have hsq := (pauli_coordinates n hn).1
  have h1 : (U * pauli v * Uᴴ) * (U * pauli v * Uᴴ) = 1 := by
    have : (U * pauli v * Uᴴ) * (U * pauli v * Uᴴ) = U * (pauli v * pauli v) * Uᴴ := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul]
    rw [this, (hsq v).2, Matrix.mul_one, hU1]
  rw [h, Matrix.smul_mul, Matrix.mul_smul, (hsq w).2, smul_smul] at h1
  have h2 := congrFun (congrFun h1 (fun _ => 0)) (fun _ => 0)
  simp at h2
  exact mul_self_eq_one_iff.mp h2
def retL (hqn : q ≤ n) : Mat (Bits q) →ₗ[ℂ] Mat (Bits n) where
  toFun := retainedLift hqn
  map_add' A B := by ext x y; simp only [retainedLift, Matrix.add_apply]; split_ifs <;> simp
  map_smul' c A := by
    ext x y; simp only [retainedLift, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
def extL (hqn : q ≤ n) (w : Label q) : Label n :=
  (fun i => if h : i.val < q then w.1 ⟨i.val, h⟩ else 0,
   fun i => if h : i.val < q then w.2 ⟨i.val, h⟩ else 0)
lemma extL_retained (hqn : q ≤ n) (w : Label q) :
    ∀ j : Fin n, q ≤ j.val → (extL hqn w).1 j = 0 ∧ (extL hqn w).2 j = 0 := by
  intro j hj; simp [extL, show ¬ j.val < q by omega]
lemma restr_extL (hqn : q ≤ n) (w : Label q) : restr hqn (extL hqn w) = w := by
  ext i <;> simp [restr, extL, i.2]
lemma ret_pauli (hqn : q ≤ n) (w : Label q) :
    retainedLift hqn (pauli w) = pauli (extL hqn w) := by
  rw [pauli_retained hqn _ (extL_retained hqn w), restr_extL]
lemma trace_ret_nonret (hq : 1 ≤ q) (hqn : q ≤ n) (R : Mat (Bits q)) (u : Label n)
    (hu : ∃ j : Fin n, q ≤ j.val ∧ ¬ (u.1 j = 0 ∧ u.2 j = 0)) :
    Matrix.trace (retainedLift hqn R * pauli u) = 0 := by
  have hn : 1 ≤ n := le_trans hq hqn
  have hP : ∀ w : Label q, Matrix.trace (retL hqn (pauli w) * pauli u) = 0 := by
    intro w
    change Matrix.trace (retainedLift hqn (pauli w) * pauli u) = 0
    rw [ret_pauli, (pauli_coordinates n hn).2.2.1, if_neg]
    intro heq
    obtain ⟨j, hj, hne⟩ := hu
    apply hne
    rw [← heq]; exact extL_retained hqn w j hj
  have hH : ∀ H : Mat (Bits q), H.IsHermitian →
      Matrix.trace (retL hqn H * pauli u) = 0 := by
    intro H hH
    obtain ⟨t, ht, -⟩ := (pauli_coordinates q hq).2.2.2.2.1 H hH
    rw [ht, map_sum, Finset.sum_mul, Matrix.trace_sum]
    apply Finset.sum_eq_zero; intro w _
    rw [map_smul, Matrix.smul_mul, Matrix.trace_smul, hP, smul_zero]
  set H1 : Mat (Bits q) := (1 / 2 : ℂ) • (R + Rᴴ)
  set H2 : Mat (Bits q) := (-Complex.I / 2) • (R - Rᴴ)
  have hH1 : H1.IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    simp [H1, Matrix.conjTranspose_apply]
    ring
  have hH2 : H2.IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    simp [H2, Matrix.conjTranspose_apply]
    ring
  have hR : R = H1 + Complex.I • H2 := by
    ext i j
    simp [H1, H2]
    ring_nf
    simp [Complex.I_sq]
    ring
  change Matrix.trace (retL hqn R * pauli u) = 0
  clear_value H1 H2
  rw [hR, map_add, map_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, hH _ hH1, hH _ hH2, smul_zero, add_zero]
end CRAux2
open CliffordCert.Optimal CRAux2 in
theorem solution {n q : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n)
    (S : Submodule F₂ (Label n)) (hS : LabelNondegenerate S)
    (hdim : Module.finrank F₂ S = 2*q) :
    ∃ C : Mat (Bits n), IsClifford C ∧
      (∀ v : Label n, ActsOnlyOnRetained hqn (C * pauli v * Cᴴ) ↔ v ∈ S) ∧
      (∀ v ∈ S, ∃ w : Label q, ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧
        C * pauli v * Cᴴ = (sign : ℂ) • retainedLift hqn (pauli w)) ∧
      (∀ w : Label q, ∃ v ∈ S, ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧
        C * pauli v * Cᴴ = (sign : ℂ) • retainedLift hqn (pauli w)) := by
  have hn : 1 ≤ n := le_trans hq hqn
  obtain ⟨e, f, hef, hee, hff, hSmem⟩ := UB.label_symplectic_basis_extension hqn S hS hdim
  obtain ⟨U, hU1, hU2, hfr⟩ := UB.pauli_frame_clifford e f hef hee hff
  have hkey : ∀ v : Label n, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      U * pauli v * Uᴴ = (s : ℂ) • pauli (gmap e f v) := by
    intro v
    obtain ⟨c, hc⟩ := key_scalar e f hef hee hff U hU1 hU2 hfr v
    rcases key_sign hn U hU1 hU2 v _ c hc with h | h
    · exact ⟨1, Or.inl rfl, by rw [hc, h]; simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [hc, h]; simp⟩
  have hmemg : ∀ v : Label n, v ∈ S ↔
      ∀ j : Fin n, q ≤ j.val → (gmap e f v).1 j = 0 ∧ (gmap e f v).2 j = 0 := by
    intro v
    rw [hSmem v]
    constructor
    · rintro ⟨a, b, hab, rfl⟩ j hj
      simp only [gmap]
      rw [coeff_f e f hef hee hff, coeff_e e f hef hee hff]
      exact hab j hj
    · intro h
      exact ⟨(gmap e f v).1, (gmap e f v).2, h, frame_span e f hef hee hff v⟩
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · 
    refine ⟨⟨U, Matrix.mem_unitaryGroup_iff.mpr (by rw [Matrix.star_eq_conjTranspose]; exact hU1)⟩,
      rfl, ?_⟩
    intro lam
    let v : Label n := (lam.1, lam.2)
    have hv : labelBits v = lam := Prod.ext (funext fun j => Fin.ext rfl) (funext fun j => Fin.ext rfl)
    obtain ⟨s, hs, hsv⟩ := hkey v
    refine ⟨labelBits (gmap e f v), ?_⟩
    have hE : (U : Mat (Bits n)) * ShallowShadows.ShadowNorm.pauli lam * star U =
        (s : ℂ) • pauli (gmap e f v) := by
      rw [Matrix.star_eq_conjTranspose, ← hsv, ← hv]; rfl
    rcases hs with rfl | rfl
    · left; change U * ShallowShadows.ShadowNorm.pauli lam * star U = _
      rw [hE]; simp [pauli]
    · right; change U * ShallowShadows.ShadowNorm.pauli lam * star U = _
      rw [hE]; simp [pauli]
  · intro v
    obtain ⟨s, hs, hsv⟩ := hkey v
    rw [hsv]
    constructor
    · rintro ⟨R, hR⟩
      by_contra hvS
      rw [hmemg] at hvS
      push Not at hvS
      obtain ⟨j, hj, hne⟩ := hvS
      have htr := trace_ret_nonret hq hqn R (gmap e f v) ⟨j, hj, fun h => hne h.1 h.2⟩
      rw [← hR, Matrix.smul_mul, Matrix.trace_smul, (pauli_coordinates n hn).2.2.1,
        if_pos rfl] at htr
      rcases hs with rfl | rfl <;> simp at htr
    · intro hvS
      rw [hmemg] at hvS
      refine ⟨(s : ℂ) • pauli (restr hqn (gmap e f v)), ?_⟩
      rw [pauli_retained hqn _ hvS]
      exact (map_smul (retL hqn) (s : ℂ) _).symm
  · intro v hv
    obtain ⟨s, hs, hsv⟩ := hkey v
    rw [hmemg] at hv
    exact ⟨restr hqn (gmap e f v), s, hs, by rw [hsv, ← pauli_retained hqn _ hv]⟩
  · intro w
    let u := extL hqn w
    let v : Label n := ∑ i, (u.1 i • e i + u.2 i • f i)
    have hgv : gmap e f v = u := by
      ext j
      · exact coeff_f e f hef hee hff _ _ j
      · exact coeff_e e f hef hee hff _ _ j
    have hvS : v ∈ S := (hSmem v).mpr ⟨u.1, u.2, extL_retained hqn w, rfl⟩
    obtain ⟨s, hs, hsv⟩ := hkey v
    refine ⟨v, hvS, s, hs, ?_⟩
    rw [hsv, hgv, ret_pauli]
