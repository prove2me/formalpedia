-- Prove2me | solution 1 for IDPDilation.claim_25_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:38:15.083544+00:00
-- url     : https://prove2.me/submissions/af2d693d-f5ab-488a-8ed2-18d1077b2fcc

import Mathlib
import Theorems.hex_e1.hex_2f.Thm_IDPDilation_vertex_domination
import Theorems.hex_50.hex_54.Thm_IDPDilation_lemma_26_generators
import Theorems.hex_ad.hex_9a.Thm_IDPDilation_lemma_26_multiplier
import Theorems.hex_51.hex_06.Thm_IDPDilation_lcm_Icc_le_sixteen_pow

namespace IDPDilation.C251Aux

open Finset

theorem delta_zero (m : ℕ) : ∃ N' : ℕ, 0 < N' ∧ N' ≤ 16 ^ (2 * ((m + 1) * 0) ^ ((m + 1) ^ 2)) ∧
    ∀ (e0 : ℕ) (e : Fin m → ℤ), (m + 1) * ((2 * 0 + 1) ^ m + 1) * N' ≤ e0 →
      ∃ eh : Fin m → ℤ, ∀ x : (Fin m → Fin (2 * 0 + 1)) → ℕ,
        ∑ κ, x κ = e0 → (∀ i, ∑ κ, (x κ : ℤ) * ((κ i : ℤ) - (0:ℕ)) = e i) →
        ∃ xh : (Fin m → Fin (2 * 0 + 1)) → ℕ, (∀ κ, xh κ ≤ x κ) ∧ ∑ κ, xh κ = N' ∧
          ∀ i, ∑ κ, (xh κ : ℤ) * ((κ i : ℤ) - (0:ℕ)) = eh i := by
  refine ⟨1, one_pos, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  intro e0 e he0
  refine ⟨0, fun x hx _ => ⟨fun _ => 1, ?_, ?_, ?_⟩⟩
  · intro κ
    have huniq : ∀ κ' : Fin m → Fin (2 * 0 + 1), κ' = κ := fun κ' => funext fun i =>
      Fin.ext (by have := (κ' i).isLt; have := (κ i).isLt; omega)
    have : ∑ κ', x κ' = x κ := by
      rw [Finset.sum_eq_single_of_mem κ (Finset.mem_univ _)]
      intro b _ hb; exact absurd (huniq b) hb
    have h2 : 1 ≤ e0 := le_trans (by
      have : 1 ≤ (2 * 0 + 1) ^ m + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have : 1 ≤ m + 1 := by omega
      simpa using Nat.mul_le_mul ‹1 ≤ m + 1› ‹1 ≤ (2 * 0 + 1) ^ m + 1›) he0
    show 1 ≤ x κ
    omega
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun]; simp
  · intro i
    simp only [Pi.zero_apply]
    refine Finset.sum_eq_zero fun κ _ => ?_
    have : ((κ i : ℕ) : ℤ) = 0 := by
      have := (κ i).isLt; simp only [Nat.mul_zero, Nat.zero_add] at this; omega
    simp

/-- conic Carathéodory cardinality bound: an affinely independent family in a hyperplane
avoiding the origin has at most `m+1` members. -/
theorem card_le_of_affInd {m : ℕ} {ι : Type*} [Fintype ι] (z : ι → Fin (m + 1) → ℝ) (c : ℝ)
    (hc : c ≠ 0) (hz : ∀ i, z i 0 = c) (hai : AffineIndependent ℝ z) :
    Fintype.card ι ≤ m + 1 := by
  have hli : LinearIndependent ℝ z := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hsum : ∑ i ∈ s, g i = 0 := by
      have := congrFun hg 0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hz, Pi.zero_apply] at this
      rw [← Finset.sum_mul] at this
      exact (mul_eq_zero.mp this).resolve_right hc
    refine hai s g hsum ?_ i hi
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero s g z hsum 0,
      Finset.weightedVSubOfPoint_apply]
    simpa using hg
  have := hli.fintype_card_le_finrank
  simpa using this

/-- basis extension inside a spanning family -/
theorem basis_ext {d : ℕ} {ι : Type*} [Fintype ι] (col : ι → Fin d → ℝ)
    (hspan : Submodule.span ℝ (Set.range col) = ⊤) (S : Set ι)
    (hS : LinearIndepOn ℝ col S) :
    ∃ σ : Fin d → ι, Function.Injective σ ∧ S ⊆ Set.range σ ∧ LinearIndependent ℝ (col ∘ σ) := by
  classical
  obtain ⟨b, -, hSb, hsp, hb⟩ := exists_linearIndepOn_extension hS (Set.subset_univ S)
  have hsp' : Submodule.span ℝ (Set.range fun x : b => col x) = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have : col i ∈ Submodule.span ℝ (col '' b) := hsp ⟨i, Set.mem_univ _, rfl⟩
    rwa [← Set.image_eq_range] 
  have hli : LinearIndependent ℝ (fun x : b => col x) := hb
  let B := Module.Basis.mk hli (le_of_eq hsp'.symm)
  have hcard : Fintype.card b = d := by
    have := Module.finrank_eq_card_basis B
    simpa using this.symm
  let e : Fin d ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun j => (e j).1, ?_, ?_, ?_⟩
  · intro a a' h; exact e.injective (Subtype.ext h)
  · intro i hi
    exact ⟨e.symm ⟨i, hSb hi⟩, by simp⟩
  · exact hli.comp e e.injective

end IDPDilation.C251Aux

namespace IDPDilation.C251Aux

open Finset

/-- column `(1, κ - Δ)` of `B` -/
def colZ {m : ℕ} (Δ : ℕ) (κ : Fin m → Fin (2 * Δ + 1)) : Fin (m + 1) → ℤ :=
  Fin.cons 1 (fun i => ((κ i : ℕ) : ℤ) - (Δ : ℤ))

def colR {m : ℕ} (Δ : ℕ) (κ : Fin m → Fin (2 * Δ + 1)) : Fin (m + 1) → ℝ :=
  fun i => (colZ Δ κ i : ℝ)

@[simp] theorem colZ_zero {m Δ : ℕ} (κ : Fin m → Fin (2 * Δ + 1)) : colZ Δ κ 0 = 1 := rfl
@[simp] theorem colZ_succ {m Δ : ℕ} (κ : Fin m → Fin (2 * Δ + 1)) (i : Fin m) :
    colZ Δ κ i.succ = ((κ i : ℕ) : ℤ) - (Δ : ℤ) := rfl
@[simp] theorem colR_zero {m Δ : ℕ} (κ : Fin m → Fin (2 * Δ + 1)) : colR Δ κ 0 = 1 := by
  simp [colR]

theorem abs_colZ_le {m Δ : ℕ} (hΔ : 1 ≤ Δ) (κ : Fin m → Fin (2 * Δ + 1)) (i : Fin (m + 1)) :
    |colZ Δ κ i| ≤ (Δ : ℤ) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp; exact_mod_cast hΔ
  · simp only [colZ_succ]
    have := (κ i).isLt
    rw [abs_le]; constructor <;> omega

theorem span_colR {m Δ : ℕ} (hΔ : 1 ≤ Δ) :
    Submodule.span ℝ (Set.range (colR (m := m) Δ)) = ⊤ := by
  classical
  let κ0 : Fin m → Fin (2 * Δ + 1) := fun _ => ⟨Δ, by omega⟩
  let κi : Fin m → Fin m → Fin (2 * Δ + 1) := fun i j => if j = i then ⟨Δ + 1, by omega⟩ else ⟨Δ, by omega⟩
  have h0 : colR Δ κ0 = Pi.single 0 1 := by
    funext r
    refine Fin.cases ?_ (fun r => ?_) r
    · simp
    · simp [colR, κ0]
  have hi : ∀ i, colR Δ (κi i) - colR Δ κ0 = Pi.single i.succ 1 := by
    intro i; funext r
    refine Fin.cases ?_ (fun r => ?_) r
    · simp
    · by_cases h : r = i
      · subst h; simp [colR, κ0, κi]
      · simp [colR, κ0, κi, h, Fin.succ_inj]
  have hs : ∀ j : Fin (m + 1), (Pi.single j (1 : ℝ) : Fin (m + 1) → ℝ) ∈
      Submodule.span ℝ (Set.range (colR (m := m) Δ)) := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [← h0]; exact Submodule.subset_span ⟨κ0, rfl⟩
    · rw [← hi i]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨κi i, rfl⟩)
        (Submodule.subset_span ⟨κ0, rfl⟩)
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ j, v j • (Pi.single j (1 : ℝ) : Fin (m + 1) → ℝ) := by
    funext r; simp [Pi.single_apply]
  rw [hv]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hs j)

theorem exists_basis {m Δ : ℕ} (hΔ : 1 ≤ Δ) (x : (Fin m → Fin (2 * Δ + 1)) → ℝ)
    (hx0 : ∀ κ, 0 ≤ x κ) (ER : Fin (m + 1) → ℝ)
    (hx : ∀ i, ∑ κ, x κ * colR Δ κ i = ER i) :
    ∃ σ : Fin (m + 1) → (Fin m → Fin (2 * Δ + 1)), Function.Injective σ ∧
      LinearIndependent ℝ (fun j => colR Δ (σ j)) ∧
      ∃ lam : Fin (m + 1) → ℝ, (∀ j, 0 ≤ lam j) ∧
        (∀ j, lam j ≤ (((2 * Δ + 1) ^ m : ℕ) + 1 : ℝ) * x (σ j)) ∧
        ∀ i, ∑ j, colR Δ (σ j) i * lam j = ER i := by
  classical
  let eK := Fintype.equivFin (Fin m → Fin (2 * Δ + 1))
  let B : Matrix (Fin (m + 1)) (Fin (Fintype.card (Fin m → Fin (2 * Δ + 1)))) ℝ := fun i j => colR Δ (eK.symm j) i
  have hbdd : ∃ R : ℝ, ∀ x' : Fin (Fintype.card (Fin m → Fin (2 * Δ + 1))) → ℝ, (∀ j, 0 ≤ x' j) → (∀ i, ∑ j, B i j * x' j = ER i) →
      ∀ j, x' j ≤ R := by
    refine ⟨ER 0, fun x' h0 h j => ?_⟩
    have := h 0
    simp only [B, colR_zero, one_mul] at this
    rw [← this]
    exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ j)
  have hxB : ∀ i, ∑ j, B i j * (x ∘ eK.symm) j = ER i := by
    intro i
    rw [← hx i, ← eK.symm.sum_comp]
    simp only [B, Function.comp]
    exact Finset.sum_congr rfl fun κ _ => mul_comm _ _
  obtain ⟨u, hu0, huB, huli, hux⟩ :=
    vertex_domination B ER hbdd (x ∘ eK.symm) (fun j => hx0 _) hxB
  let S : Set (Fin m → Fin (2 * Δ + 1)) := {κ | u (eK κ) ≠ 0}
  have hS : LinearIndepOn ℝ (colR Δ) S := by
    let f : S → {j : Fin (Fintype.card (Fin m → Fin (2 * Δ + 1))) // u j ≠ 0} := fun κ => ⟨eK κ.1, κ.2⟩
    have hf : Function.Injective f := by
      intro a b h
      exact Subtype.ext (eK.injective (congrArg Subtype.val h))
    have := huli.comp f hf
    show LinearIndependent ℝ (fun κ : S => colR Δ κ.1)
    convert this using 1
    funext κ i
    simp [f, B]
  obtain ⟨σ, hσi, hSσ, hσli⟩ := basis_ext (colR Δ) (span_colR hΔ) S hS
  refine ⟨σ, hσi, hσli, fun j => u (eK (σ j)), fun j => hu0 _, fun j => ?_, fun i => ?_⟩
  · have := hux (eK (σ j))
    have hN : Fintype.card (Fin m → Fin (2 * Δ + 1)) = (2 * Δ + 1) ^ m := by simp
    simpa [hN] using this
  · have h1 : ∑ j, colR Δ (σ j) i * u (eK (σ j)) =
        ∑ κ ∈ Finset.univ.image σ, colR Δ κ i * u (eK κ) := by
      rw [Finset.sum_image (fun a _ b _ h => hσi h)]
    have h2 : ∑ κ ∈ Finset.univ.image σ, colR Δ κ i * u (eK κ) =
        ∑ κ, colR Δ κ i * u (eK κ) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro κ _ hκ
      have : u (eK κ) = 0 := by
        by_contra hne
        obtain ⟨j, rfl⟩ := hSσ (show κ ∈ S from hne)
        exact hκ (Finset.mem_image_of_mem σ (Finset.mem_univ j))
      simp [this]
    rw [h1, h2, ← huB i, ← eK.sum_comp]
    simp only [B, Equiv.symm_apply_apply]

/-- elements of the cone of a submatrix of `B` have nonnegative first coordinate, and vanish if
that coordinate vanishes -/
theorem cone_first {m Δ : ℕ} (σ : Fin (m + 1) → (Fin m → Fin (2 * Δ + 1))) (P : Fin (m + 1) → ℤ)
    (lam : Fin (m + 1) → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hP : ∀ i, ∑ j, ((colZ Δ (σ j) i : ℤ) : ℝ) * lam j = (P i : ℝ)) :
    0 ≤ P 0 ∧ (P 0 = 0 → ∀ i, P i = 0) := by
  have h0 := hP 0
  simp only [colZ_zero, Int.cast_one, one_mul] at h0
  have hnn : (0 : ℝ) ≤ P 0 := h0 ▸ Finset.sum_nonneg fun j _ => hlam j
  refine ⟨by exact_mod_cast hnn, fun hz i => ?_⟩
  have hl : ∀ j, lam j = 0 := by
    intro j
    have : ∑ j, lam j = 0 := by rw [h0, hz]; simp
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hlam j)).mp this j (Finset.mem_univ j)
  have := hP i
  simp only [hl, mul_zero, Finset.sum_const_zero] at this
  exact_mod_cast this.symm

theorem det_ne_zero {m Δ : ℕ} (σ : Fin (m + 1) → (Fin m → Fin (2 * Δ + 1)))
    (hli : LinearIndependent ℝ (fun j => colR Δ (σ j))) :
    (Matrix.of fun i j => colZ Δ (σ j) i).det ≠ 0 := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j => colR Δ (σ j) i
  have hM : M = (Matrix.of fun i j => colZ Δ (σ j) i).map (Int.castRingHom ℝ) := by
    ext i j; simp [M, colR]
  have hu : IsUnit M := by
    have hc : M.col = fun j => colR Δ (σ j) := by funext j i; rfl
    rw [← Matrix.linearIndependent_cols_iff_isUnit, hc]
    exact hli
  have hd : M.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det M).mp hu |>.ne_zero
  intro h
  apply hd
  rw [hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]

theorem li_unique {m Δ : ℕ} (σ : Fin (m + 1) → (Fin m → Fin (2 * Δ + 1)))
    (hli : LinearIndependent ℝ (fun j => colR Δ (σ j))) (a b : Fin (m + 1) → ℝ)
    (h : ∀ i, ∑ j, colR Δ (σ j) i * a j = ∑ j, colR Δ (σ j) i * b j) : a = b := by
  rw [Fintype.linearIndependent_iff] at hli
  have := hli (a - b) (by
    funext i
    have := h i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply, sub_mul]
    rw [Finset.sum_sub_distrib]
    simp only [mul_comm (a _), mul_comm (b _)]
    linarith)
  funext j; have := this j; simp only [Pi.sub_apply] at this; linarith

end IDPDilation.C251Aux

namespace IDPDilation.C251Aux

open Finset

theorem xh_le {K : Type*} [Fintype K] [DecidableEq K] {d : ℕ} (σ : Fin d → K)
    (hσ : Function.Injective σ) (μ : Fin d → ℕ) (x : K → ℕ) (hμ : ∀ j, μ j ≤ x (σ j)) (κ : K) :
    (∑ j, if σ j = κ then μ j else 0) ≤ x κ := by
  by_cases h : ∃ j, σ j = κ
  · obtain ⟨j0, rfl⟩ := h
    have : (∑ j, if σ j = σ j0 then μ j else 0) = μ j0 := by
      simp only [hσ.eq_iff]; simp
    rw [this]; exact hμ j0
  · push Not at h
    simp [h]

theorem xh_sum {K : Type*} [Fintype K] [DecidableEq K] {d : ℕ} (σ : Fin d → K) (μ : Fin d → ℕ) :
    (∑ κ, ∑ j, if σ j = κ then μ j else 0) = ∑ j, μ j := by
  rw [Finset.sum_comm]
  simp

theorem xh_lin {K : Type*} [Fintype K] [DecidableEq K] {d : ℕ} (σ : Fin d → K) (μ : Fin d → ℕ)
    (f : K → ℤ) :
    (∑ κ, (((∑ j, if σ j = κ then μ j else 0 : ℕ)) : ℤ) * f κ) = ∑ j, (μ j : ℤ) * f (σ j) := by
  push_cast [Nat.cast_sum, Nat.cast_ite]
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem lcm_dvd_of {Φ : ℕ} (p : ℤ) (hp : 0 < p) (hpΦ : |p| ≤ (Φ : ℤ)) :
    p ∣ (((Finset.Icc 1 Φ).lcm id : ℕ) : ℤ) := by
  have hp' : p = ((p.toNat : ℕ) : ℤ) := by omega
  rw [hp', Int.natCast_dvd_natCast]
  have hmem : p.toNat ∈ Finset.Icc 1 Φ := by
    rw [Finset.mem_Icc]; rw [abs_of_pos hp] at hpΦ; omega
  exact Finset.dvd_lcm (f := id) hmem

theorem cara_step {m k : ℕ} (wR : Fin k → Fin (m + 1) → ℝ) (t : Finset (Fin k)) (a : Fin k → ℝ)
    (ha : ∀ l ∈ t, 0 ≤ a l) (c : ℝ) (hc : 0 < c) (hw : ∀ l ∈ t, wR l 0 = c)
    (ER : Fin (m + 1) → ℝ) (hE : ER = ∑ l ∈ t, a l • wR l) (N : ℕ)
    (hE0 : ((m + 1 : ℕ) : ℝ) * ((N : ℝ) + 1) * c ≤ ER 0) :
    ∃ (ι : Type) (_ : Fintype ι) (lz : ι → Fin k) (b : ι → ℝ) (is : ι),
      (∀ i, lz i ∈ t) ∧ (∀ i, 0 ≤ b i) ∧ ER = ∑ i, b i • wR (lz i) ∧ (N : ℝ) + 1 ≤ b is := by
  classical
  set T := ∑ l ∈ t, a l with hT
  have hE0' : ER 0 = T * c := by
    rw [hE, Finset.sum_apply, hT, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l hl => by simp [hw l hl]
  have hTge : ((m + 1 : ℕ) : ℝ) * ((N : ℝ) + 1) ≤ T := by
    rw [hE0'] at hE0
    exact le_of_mul_le_mul_right hE0 hc
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hTge
  have hcm : t.centerMass a wR ∈ convexHull ℝ (wR '' (t : Set (Fin k))) :=
    Finset.centerMass_mem_convexHull t ha hTpos fun l hl => ⟨l, hl, rfl⟩
  obtain ⟨ι, hι, z, μ, hzs, hai, hμ, hμ1, hμs⟩ := eq_pos_convex_span_of_mem_convexHull hcm
  have hz : ∀ i, ∃ l, l ∈ t ∧ wR l = z i := fun i => by
    obtain ⟨l, hl, h⟩ := hzs ⟨i, rfl⟩; exact ⟨l, hl, h⟩
  choose lz hlzt hlz using hz
  have hcard : Fintype.card ι ≤ m + 1 :=
    card_le_of_affInd z c hc.ne' (fun i => by rw [← hlz i]; exact hw _ (hlzt i)) hai
  have hERe : ER = ∑ i, (T * μ i) • wR (lz i) := by
    have h1 : t.centerMass a wR = T⁻¹ • ER := by
      rw [Finset.centerMass, hE]
    rw [h1] at hμs
    have : ER = T • (T⁻¹ • ER) := by rw [smul_smul, mul_inv_cancel₀ hTpos.ne', one_smul]
    rw [this, ← hμs, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, hlz i]
  have hex : ∃ is, (N : ℝ) + 1 ≤ T * μ is := by
    by_contra hcon
    push Not at hcon
    have hne : (Finset.univ : Finset ι).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty] at hμ1; exact zero_ne_one hμ1
    have hlt : ∑ i, T * μ i < ∑ _i : ι, ((N : ℝ) + 1) :=
      Finset.sum_lt_sum_of_nonempty hne fun i _ => hcon i
    rw [← Finset.mul_sum, hμ1, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
    have : (Fintype.card ι : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    have hN : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    nlinarith
  obtain ⟨is, his⟩ := hex
  exact ⟨ι, hι, lz, fun i => T * μ i, is, hlzt, fun i => (mul_pos hTpos (hμ i)).le, hERe, his⟩

end IDPDilation.C251Aux

namespace IDPDilation.C251Aux

open Finset

theorem x_real {m Δ : ℕ} (x : (Fin m → Fin (2 * Δ + 1)) → ℕ) (e0 : ℕ) (e : Fin m → ℤ)
    (hx1 : ∑ κ, x κ = e0) (hx2 : ∀ i, ∑ κ, (x κ : ℤ) * ((κ i : ℤ) - Δ) = e i) :
    ∀ i, ∑ κ, (x κ : ℝ) * colR Δ κ i = (((Fin.cons (e0 : ℤ) e : Fin (m + 1) → ℤ) i : ℤ) : ℝ) := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [colR_zero, mul_one, Fin.cons_zero]
    rw [← hx1]; push_cast; rfl
  · simp only [colR, colZ_succ, Fin.cons_succ]
    rw [← hx2 i]; push_cast; rfl

theorem bound_aux (m Δ Φ Ψ Ξ : ℕ) (hΔ : 1 ≤ Δ) (hΦ : Φ ≤ ((m + 1) * Δ) ^ ((m + 1) ^ 2))
    (hΨ : Ψ ≤ 16 ^ (((m + 1) * Δ) ^ (m + 1))) (hΞ : Ξ ≤ 16 ^ Φ) :
    Ψ * Ξ ≤ 16 ^ (2 * ((m + 1) * Δ) ^ ((m + 1) ^ 2)) := by
  have h1 : 1 ≤ (m + 1) * Δ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : ((m + 1) * Δ) ^ (m + 1) ≤ ((m + 1) * Δ) ^ ((m + 1) ^ 2) :=
    Nat.pow_le_pow_right h1 (Nat.le_self_pow (by norm_num) _)
  calc Ψ * Ξ ≤ 16 ^ (((m + 1) * Δ) ^ (m + 1)) * 16 ^ (((m + 1) * Δ) ^ ((m + 1) ^ 2)) :=
        Nat.mul_le_mul hΨ (hΞ.trans (Nat.pow_le_pow_right (by norm_num) hΦ))
    _ = 16 ^ (((m + 1) * Δ) ^ (m + 1) + ((m + 1) * Δ) ^ ((m + 1) ^ 2)) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem main_pos (m Δ : ℕ) (hΔ : 1 ≤ Δ) : ∃ N' : ℕ, 0 < N' ∧
    N' ≤ 16 ^ (2 * ((m + 1) * Δ) ^ ((m + 1) ^ 2)) ∧
    ∀ (e0 : ℕ) (e : Fin m → ℤ), (m + 1) * ((2 * Δ + 1) ^ m + 1) * N' ≤ e0 →
      ∃ eh : Fin m → ℤ, ∀ x : (Fin m → Fin (2 * Δ + 1)) → ℕ,
        ∑ κ, x κ = e0 → (∀ i, ∑ κ, (x κ : ℤ) * ((κ i : ℤ) - Δ) = e i) →
        ∃ xh : (Fin m → Fin (2 * Δ + 1)) → ℕ, (∀ κ, xh κ ≤ x κ) ∧ ∑ κ, xh κ = N' ∧
          ∀ i, ∑ κ, (xh κ : ℤ) * ((κ i : ℤ) - Δ) = eh i := by
  classical
  obtain ⟨Φ, hΦ, hgen⟩ := IDPDilation.lemma_26_generators (m + 1) Δ
  obtain ⟨Ψ, hΨ0, hΨ, hmul⟩ := IDPDilation.lemma_26_multiplier (m + 1) Δ
  have hΞ := IDPDilation.lcm_Icc_le_sixteen_pow Φ
  set Ξ := (Finset.Icc 1 Φ).lcm id with hΞdef
  have hΞ0 : 0 < Ξ := by
    apply Nat.pos_of_ne_zero
    rw [hΞdef, Ne, Finset.lcm_eq_zero_iff]; simp
  refine ⟨Ψ * Ξ, Nat.mul_pos hΨ0 hΞ0, bound_aux m Δ Φ Ψ Ξ hΔ hΦ hΨ hΞ, ?_⟩
  intro e0 e he0
  by_cases hex : ∃ x : (Fin m → Fin (2 * Δ + 1)) → ℕ, ∑ κ, x κ = e0 ∧
      ∀ i, ∑ κ, (x κ : ℤ) * ((κ i : ℤ) - Δ) = e i
  swap
  · exact ⟨0, fun x h1 h2 => (hex ⟨x, h1, h2⟩).elim⟩
  obtain ⟨x0, h01, h02⟩ := hex
  set EZ : Fin (m + 1) → ℤ := Fin.cons (e0 : ℤ) e with hEZ
  let Um : (Fin (m + 1) → (Fin m → Fin (2 * Δ + 1))) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    fun σ => Matrix.of fun i j => colZ Δ (σ j) i
  let 𝒰 : Finset (Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) :=
    ((Finset.univ : Finset (Fin (m + 1) → (Fin m → Fin (2 * Δ + 1)))).filter (fun σ =>
      (Um σ).det ≠ 0 ∧ ∃ lam : Fin (m + 1) → ℝ, (∀ j, 0 ≤ lam j) ∧
        ∀ i, ∑ j, ((Um σ i j : ℤ) : ℝ) * lam j = (EZ i : ℝ))).image Um
  have hmem : ∀ (σ : Fin (m + 1) → (Fin m → Fin (2 * Δ + 1))) (lam : Fin (m + 1) → ℝ), LinearIndependent ℝ (fun j => colR Δ (σ j)) → (∀ j, 0 ≤ lam j) →
      (∀ i, ∑ j, colR Δ (σ j) i * lam j = (EZ i : ℝ)) → Um σ ∈ 𝒰 := by
    intro σ lam hli hl0 hl
    refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      det_ne_zero σ hli, lam, hl0, fun i => ?_⟩)
    rw [← hl i]; rfl
  have hofmem : ∀ U ∈ 𝒰, ∃ σ, U = Um σ ∧ (Um σ).det ≠ 0 ∧ ∃ lam : Fin (m + 1) → ℝ,
      (∀ j, 0 ≤ lam j) ∧ ∀ i, ∑ j, ((Um σ i j : ℤ) : ℝ) * lam j = (EZ i : ℝ) := by
    intro U hU
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hU
    exact ⟨σ, rfl, (Finset.mem_filter.mp hσ).2⟩
  -- a basis from x0
  obtain ⟨σ0, -, hli0, lam0, hlam00, -, hlam0E⟩ :=
    exists_basis hΔ (fun κ => (x0 κ : ℝ)) (fun κ => by positivity) (fun i => (EZ i : ℝ))
      (x_real x0 e0 e h01 h02)
  have hU0 : Um σ0 ∈ 𝒰 := hmem σ0 lam0 hli0 hlam00 hlam0E
  have hbd : ∀ U ∈ 𝒰, (∀ i j, |U i j| ≤ (Δ : ℤ)) ∧ U.det ≠ 0 := by
    intro U hU
    obtain ⟨σ, rfl, hdet, -⟩ := hofmem U hU
    exact ⟨fun i j => abs_colZ_le hΔ _ _, hdet⟩
  obtain ⟨k, c, P, hc, hPΦ, hPcone, hPsum⟩ := hgen 𝒰 ⟨_, hU0⟩ hbd (fun i => (EZ i : ℝ))
    (fun U hU => by
      obtain ⟨σ, rfl, -, h⟩ := hofmem U hU
      exact h)
  have hP0 : ∀ l, 0 ≤ P l 0 ∧ (P l 0 = 0 → ∀ i, P l i = 0) := by
    intro l
    obtain ⟨lam, hl0, hl⟩ := hPcone l _ hU0
    exact cone_first σ0 (P l) lam hl0 hl
  set q : Fin k → ℤ := fun l => (Ξ : ℤ) / P l 0 with hq
  let t := (Finset.univ : Finset (Fin k)).filter (fun l => 0 < P l 0)
  have hqP : ∀ l ∈ t, q l * P l 0 = Ξ := by
    intro l hl
    have hl' : 0 < P l 0 := (Finset.mem_filter.mp hl).2
    exact Int.ediv_mul_cancel (lcm_dvd_of (P l 0) hl' (hPΦ l 0))
  have hq0 : ∀ l, 0 ≤ q l := fun l => Int.ediv_nonneg (by positivity) (hP0 l).1
  let wZ : Fin k → Fin (m + 1) → ℤ := fun l i => (Ψ : ℤ) * (q l * P l i)
  let wR : Fin k → Fin (m + 1) → ℝ := fun l i => (wZ l i : ℝ)
  let a : Fin k → ℝ := fun l => c l * (P l 0 : ℝ) / ((Ψ : ℝ) * Ξ)
  have hΨΞ : (0 : ℝ) < (Ψ : ℝ) * Ξ := by positivity
  have hE : (fun i => (EZ i : ℝ)) = ∑ l ∈ t, a l • wR l := by
    funext i
    rw [hPsum i, Finset.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hl
    · have h := hqP l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
      have h' : (q l : ℝ) * (P l 0 : ℝ) = (Ξ : ℝ) := by exact_mod_cast h
      simp only [Pi.smul_apply, smul_eq_mul, a, wR, wZ]
      push_cast
      field_simp
      rw [← h']; ring
    · have hz : P l 0 = 0 := le_antisymm (not_lt.mp hl) (hP0 l).1
      rw [(hP0 l).2 hz i]; simp
  have hw0 : ∀ l ∈ t, wR l 0 = (Ψ : ℝ) * Ξ := by
    intro l hl
    simp only [wR, wZ]
    rw [hqP l hl]; push_cast; ring
  have hE0 : (((m + 1 : ℕ) : ℝ)) * (((2 * Δ + 1) ^ m : ℕ) + 1) * ((Ψ : ℝ) * Ξ) ≤
      (fun i => (EZ i : ℝ)) 0 := by
    simp only [hEZ, Fin.cons_zero, Int.cast_natCast]
    have : ((m + 1) * ((2 * Δ + 1) ^ m + 1) * (Ψ * Ξ) : ℕ) ≤ (e0 : ℝ) := by exact_mod_cast he0
    push_cast at this ⊢
    linarith
  obtain ⟨ι, hι, lz, b, is, hlzt, hb0, hEb, his⟩ :=
    cara_step wR t a (fun l hl => by
      have hl' : 0 < P l 0 := (Finset.mem_filter.mp hl).2
      have := hc l
      positivity) _ hΨΞ hw0 _ hE _ hE0
  refine ⟨fun i => wZ (lz is) i.succ, ?_⟩
  intro x hx1 hx2
  obtain ⟨σ, hσi, hli, lam, hlam0, hlamx, hlamE⟩ :=
    exists_basis hΔ (fun κ => (x κ : ℝ)) (fun κ => by positivity) (fun i => (EZ i : ℝ))
      (x_real x e0 e hx1 hx2)
  have hUσ : Um σ ∈ 𝒰 := hmem σ lam hli hlam0 hlamE
  have hPc : ∀ i : ι, ∃ lp : Fin (m + 1) → ℝ, (∀ j, 0 ≤ lp j) ∧
      ∀ r, ∑ j, colR Δ (σ j) r * lp j = (P (lz i) r : ℝ) := by
    intro i
    obtain ⟨lp, h0, h⟩ := hPcone (lz i) _ hUσ
    exact ⟨lp, h0, fun r => by rw [← h r]; rfl⟩
  choose lp hlp0 hlp using hPc
  -- decomposition of lam
  have hlamdec : lam = fun j => ∑ i, b i * ((Ψ : ℝ) * ((q (lz i) : ℝ) * lp i j)) := by
    apply li_unique σ hli
    intro r
    rw [hlamE r, show (EZ r : ℝ) = (fun i => (EZ i : ℝ)) r from rfl, hEb]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wR, wZ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rw [← hlp i r]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  -- integer decomposition of w_{is}
  obtain ⟨μ, hμ⟩ := hmul (Um σ) (fun i j => abs_colZ_le hΔ _ _) (det_ne_zero σ hli)
    (fun r => q (lz is) * P (lz is) r)
    ⟨fun j => (q (lz is) : ℝ) * lp is j, fun j => mul_nonneg (by exact_mod_cast hq0 _) (hlp0 is j),
      fun r => by
        push_cast
        rw [← hlp is r, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Um, Matrix.of_apply, colR]; ring⟩
  have hμR : (fun j => (μ j : ℝ)) = fun j => (Ψ : ℝ) * ((q (lz is) : ℝ) * lp is j) := by
    apply li_unique σ hli
    intro r
    have h1 := congrArg (fun z : ℤ => (z : ℝ)) (hμ r)
    simp only [Um, Matrix.of_apply] at h1
    push_cast at h1
    simp only [colR]
    rw [show ∑ j, (colZ Δ (σ j) r : ℝ) * (μ j : ℝ) = (Ψ : ℝ) * ((q (lz is) : ℝ) * (P (lz is) r : ℝ))
      from h1, ← hlp is r, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [colR]; ring
  have hμx : ∀ j, μ j ≤ x (σ j) := by
    intro j
    have hμj : (μ j : ℝ) = (Ψ : ℝ) * ((q (lz is) : ℝ) * lp is j) := congrFun hμR j
    have hle : b is * (μ j : ℝ) ≤ lam j := by
      rw [hlamdec, hμj]
      exact Finset.single_le_sum (f := fun i => b i * ((Ψ : ℝ) * ((q (lz i) : ℝ) * lp i j)))
        (fun i _ => mul_nonneg (hb0 i) (mul_nonneg (by positivity)
          (mul_nonneg (by exact_mod_cast hq0 _) (hlp0 i j)))) (Finset.mem_univ is)
    have h2 := hlamx j
    have hμ0 : (0 : ℝ) ≤ μ j := by positivity
    have h3 : (((2 * Δ + 1) ^ m : ℕ) + 1 : ℝ) * (μ j : ℝ) ≤
        (((2 * Δ + 1) ^ m : ℕ) + 1 : ℝ) * (x (σ j) : ℝ) := by nlinarith
    have h4 : (μ j : ℝ) ≤ x (σ j) := le_of_mul_le_mul_left h3 (by positivity)
    exact_mod_cast h4
  have hrow : ∀ r, ∑ j, (μ j : ℤ) * colZ Δ (σ j) r = wZ (lz is) r := by
    intro r
    rw [show wZ (lz is) r = (Ψ : ℤ) * (q (lz is) * P (lz is) r) from rfl, ← hμ r]
    simp only [Um, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨fun κ => ∑ j, if σ j = κ then μ j else 0, fun κ => xh_le σ hσi μ x hμx κ, ?_, ?_⟩
  · rw [xh_sum]
    have h := hrow 0
    simp only [colZ_zero, mul_one] at h
    have h' : wZ (lz is) 0 = (Ψ : ℤ) * Ξ := by
      simp only [wZ]; rw [hqP _ (hlzt is)]
    rw [h'] at h
    exact_mod_cast h
  · intro i
    rw [xh_lin σ μ (fun κ => ((κ i : ℕ) : ℤ) - Δ)]
    have h := hrow i.succ
    simp only [colZ_succ] at h
    exact h

end IDPDilation.C251Aux

theorem solution (m Δ : ℕ) : ∃ N' : ℕ, 0 < N' ∧ N' ≤ 16 ^ (2 * ((m + 1) * Δ) ^ ((m + 1) ^ 2)) ∧
    ∀ (e0 : ℕ) (e : Fin m → ℤ), (m + 1) * ((2 * Δ + 1) ^ m + 1) * N' ≤ e0 →
      ∃ eh : Fin m → ℤ, ∀ x : (Fin m → Fin (2 * Δ + 1)) → ℕ,
        ∑ κ, x κ = e0 → (∀ i, ∑ κ, (x κ : ℤ) * ((κ i : ℤ) - Δ) = e i) →
        ∃ xh : (Fin m → Fin (2 * Δ + 1)) → ℕ, (∀ κ, xh κ ≤ x κ) ∧ ∑ κ, xh κ = N' ∧
          ∀ i, ∑ κ, (xh κ : ℤ) * ((κ i : ℤ) - Δ) = eh i := by
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · exact IDPDilation.C251Aux.delta_zero m
  · exact IDPDilation.C251Aux.main_pos m Δ hΔ
