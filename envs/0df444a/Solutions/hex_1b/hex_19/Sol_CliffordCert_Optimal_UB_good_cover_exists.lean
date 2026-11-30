-- Prove2me | solution 1 for CliffordCert.Optimal.UB.good_cover_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:47:04.20567+00:00
-- url     : https://prove2.me/submissions/74307e0e-23cd-4c02-b88e-74e52c64305e

import Theorems.hex_9a.hex_3f.Thm_CliffordCert_Optimal_ordinary_subspace_cover
import Theorems.hex_03.hex_3b.Thm_CliffordCert_Optimal_expected_radical_size
import Theorems.hex_23.hex_3f.Thm_CliffordCert_Optimal_radical_repair
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace CliffordCert.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq
lemma gc_transitive {N : ℕ} (U U' : Submodule F₂ (Binary N))
    (h : Module.finrank F₂ U = Module.finrank F₂ U') :
    ∃ g : Coordinates N, U.map g.toLinearMap = U' := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl U'
  have h1 := Submodule.finrank_add_eq_of_isCompl hC
  have h2 := Submodule.finrank_add_eq_of_isCompl hC'
  have hCC : Module.finrank F₂ C = Module.finrank F₂ C' := by omega
  let e1 : U ≃ₗ[F₂] U' := LinearEquiv.ofFinrankEq _ _ h
  let e2 : C ≃ₗ[F₂] C' := LinearEquiv.ofFinrankEq _ _ hCC
  let g : Coordinates N :=
    ((Submodule.prodEquivOfIsCompl U C hC).symm.trans (e1.prodCongr e2)).trans
      (Submodule.prodEquivOfIsCompl U' C' hC')
  refine ⟨g, ?_⟩
  have key : ∀ u : U, g u = (e1 u : Binary N) := by
    intro u
    simp [g, Submodule.prodEquivOfIsCompl_symm_apply_left]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have := key ⟨x, hx⟩
    simp only [LinearEquiv.coe_coe] at this ⊢
    rw [this]; exact (e1 ⟨x, hx⟩).2
  · intro y hy
    refine ⟨(e1.symm ⟨y, hy⟩ : Binary N), (e1.symm ⟨y, hy⟩).2, ?_⟩
    have := key (e1.symm ⟨y, hy⟩)
    simp only [LinearEquiv.coe_coe] at this ⊢
    rw [this]; simp
lemma gc_map_trans {N : ℕ} (U : Submodule F₂ (Binary N)) (g h : Coordinates N) :
    (U.map g.toLinearMap).map h.toLinearMap = U.map (g.trans h).toLinearMap := by
  rw [← Submodule.map_comp]; rfl
lemma gc_mem_grass {N k : ℕ} (W : Submodule F₂ (Binary N)) :
    W ∈ grassmannian N k ↔ Module.finrank F₂ W = k := by
  simp [grassmannian]
lemma gc_sum_const {N : ℕ} (φ : Submodule F₂ (Binary N) → ℝ) (U U' : Submodule F₂ (Binary N))
    (h : Module.finrank F₂ U = Module.finrank F₂ U') :
    ∑ g : Coordinates N, φ (U'.map g.toLinearMap) = ∑ g : Coordinates N, φ (U.map g.toLinearMap) := by
  obtain ⟨h0, rfl⟩ := gc_transitive U U' h
  simp_rw [gc_map_trans]
  exact Fintype.sum_equiv (Equiv.mk (fun g => h0.trans g) (fun g => h0.symm.trans g)
    (fun g => by ext; simp) (fun g => by ext; simp)) _ _ (fun _ => rfl)
lemma gc_average {N k : ℕ} (φ : Submodule F₂ (Binary N) → ℝ) (U : Submodule F₂ (Binary N))
    (hU : Module.finrank F₂ U = k) :
    (∑ g : Coordinates N, φ (U.map g.toLinearMap)) * ((grassmannian N k).card : ℝ) =
      (Fintype.card (Coordinates N) : ℝ) * ∑ W ∈ grassmannian N k, φ W := by
  have hconst : ∀ W ∈ grassmannian N k,
      ∑ g : Coordinates N, φ (W.map g.toLinearMap) = ∑ g : Coordinates N, φ (U.map g.toLinearMap) := by
    intro W hW
    rw [gc_mem_grass] at hW
    exact gc_sum_const φ U W (by rw [hU, hW])
  have hA : ∑ W ∈ grassmannian N k, ∑ g : Coordinates N, φ (W.map g.toLinearMap) =
      ((grassmannian N k).card : ℝ) * ∑ g : Coordinates N, φ (U.map g.toLinearMap) := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hB : ∑ W ∈ grassmannian N k, ∑ g : Coordinates N, φ (W.map g.toLinearMap) =
      (Fintype.card (Coordinates N) : ℝ) * ∑ W ∈ grassmannian N k, φ W := by
    rw [Finset.sum_comm]
    have : ∀ g : Coordinates N, ∑ W ∈ grassmannian N k, φ (W.map g.toLinearMap) =
        ∑ W ∈ grassmannian N k, φ W := by
      intro g
      apply Finset.sum_nbij' (fun W => W.map g.toLinearMap) (fun W => W.map g.symm.toLinearMap)
      · intro W hW
        simp only [Finset.mem_coe, gc_mem_grass] at hW ⊢
        rw [LinearEquiv.finrank_map_eq]; exact hW
      · intro W hW
        simp only [Finset.mem_coe, gc_mem_grass] at hW ⊢
        rw [LinearEquiv.finrank_map_eq]; exact hW
      · intro W _
        simp only [gc_map_trans]
        have : g.trans g.symm = LinearEquiv.refl F₂ (Binary N) := by ext; simp
        rw [this]; simp
      · intro W _
        simp only [gc_map_trans]
        have : g.symm.trans g = LinearEquiv.refl F₂ (Binary N) := by ext; simp
        rw [this]; simp
      · intro W _; rfl
    rw [Finset.sum_congr rfl (fun g _ => this g), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm, ← hA, hB]
lemma gc_card_rad {N : ℕ} (B : Form N) (W : Submodule F₂ (Binary N)) :
    (Nat.card (radical B W) : ℝ) = 2 ^ Module.finrank F₂ (radical B W) := by
  letI := Fintype.ofFinite (radical B W)
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F₂)]
  simp [ZMod.card]
lemma gc_repair_list {N : ℕ} (B : Form N) (hB : IsSymplectic B) (k : ℕ) (hk : Even k) :
    ∀ W' : List (Submodule F₂ (Binary N)), (∀ U ∈ W', Module.finrank F₂ U = k) →
      ∃ S : List (Submodule F₂ (Binary N)),
        (∀ U ∈ W', ∀ v ∈ U, ∃ T ∈ S, v ∈ T) ∧
        (∀ T ∈ S, Module.finrank F₂ T = k ∧ Nondegenerate B T) ∧
        S.length ≤ (W'.map (fun U => repairCost (Module.finrank F₂ (radical B U)))).sum := by
  intro W'
  induction W' with
  | nil => intro _; exact ⟨[], by simp, by simp, by simp⟩
  | cons U rest ih =>
    intro hW
    obtain ⟨S1, h1, h2, h3⟩ := ih (fun V hV => hW V (List.mem_cons_of_mem _ hV))
    have hU : Module.finrank F₂ U = k := hW U List.mem_cons_self
    obtain ⟨-, ⟨S0, ⟨hc0, hn0⟩, hl0, -⟩, -, -⟩ := radical_repair B hB U (hU ▸ hk)
    refine ⟨S0 ++ S1, ?_, ?_, ?_⟩
    · intro V hV v hv
      rcases List.mem_cons.mp hV with rfl | hV
      · obtain ⟨T, hT, hvT⟩ := hc0 v hv
        exact ⟨T, List.mem_append_left _ hT, hvT⟩
      · obtain ⟨T, hT, hvT⟩ := h1 V hV v hv
        exact ⟨T, List.mem_append_right _ hT, hvT⟩
    · intro T hT
      rcases List.mem_append.mp hT with hT | hT
      · obtain ⟨a, b⟩ := hn0 T hT
        exact ⟨a.trans hU, b⟩
      · exact h2 T hT
    · simp only [List.length_append, List.map_cons, List.sum_cons]
      omega
theorem UB.good_cover_exists' {N : ℕ} (B : Form N) (hB : IsSymplectic B)
    (k : ℕ) (hk : Even k) (hk2 : 2 ≤ k) (hkN : k ≤ N) :
    ∃ S : List (Submodule F₂ (Binary N)), IsGoodCover B k S ∧ S.length ≤ 6 * 2 ^ (N - k) := by
  obtain ⟨W, ⟨hWc, hWk⟩, hWl⟩ := ordinary_subspace_cover N k (by omega) hkN
  obtain ⟨hne, -, hE⟩ := expected_radical_size B hB (by omega) k (by omega) hkN
  set G := Fintype.card (Coordinates N) with hG
  have hGpos : 0 < G := Fintype.card_pos_iff.mpr ⟨LinearEquiv.refl _ _⟩
  let φ : Submodule F₂ (Binary N) → ℝ := fun V => (repairCost (Module.finrank F₂ (radical B V)) : ℝ)
  let ψ : Submodule F₂ (Binary N) → ℝ := fun V => (Nat.card (radical B V) : ℝ)
  have hper : ∀ U ∈ W, ∑ g : Coordinates N, φ (U.map g.toLinearMap) ≤ 3 * G := by
    intro U hU
    have hUk := hWk U hU
    have hcardpos : (0 : ℝ) < (grassmannian N k).card := by exact_mod_cast hne.card_pos
    have havg := gc_average ψ U hUk
    have hsumψ : ∑ g : Coordinates N, ψ (U.map g.toLinearMap) = G * expectedRadical B k := by
      unfold expectedRadical
      field_simp
      linarith [havg]
    have hb : ∀ g : Coordinates N, φ (U.map g.toLinearMap) ≤ (2 * ψ (U.map g.toLinearMap) + 1) / 3 := by
      intro g
      have hfr : Module.finrank F₂ (U.map g.toLinearMap) = k := by
        rw [LinearEquiv.finrank_map_eq]; exact hUk
      obtain ⟨-, -, -, h4⟩ := radical_repair B hB (U.map g.toLinearMap) (hfr ▸ hk)
      simp only [φ, ψ]; rw [gc_card_rad]; exact h4
    calc ∑ g : Coordinates N, φ (U.map g.toLinearMap)
        ≤ ∑ g : Coordinates N, (2 * ψ (U.map g.toLinearMap) + 1) / 3 := Finset.sum_le_sum (fun g _ => hb g)
      _ = (2 * (G * expectedRadical B k) + G) / 3 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hsumψ]; simp [hG]
      _ ≤ 3 * G := by
          have : (0 : ℝ) < G := by exact_mod_cast hGpos
          nlinarith
  have htot0 : ∀ L : List (Submodule F₂ (Binary N)),
      ∑ g : Coordinates N, (((L.map fun U => repairCost (Module.finrank F₂ (radical B (U.map g.toLinearMap)))).sum : ℕ) : ℝ) =
      (L.map fun U => ∑ g : Coordinates N, φ (U.map g.toLinearMap)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons U rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, Finset.sum_add_distrib]
      rw [ih]
  have htot : ∑ g : Coordinates N, (totalRepairCost B W g : ℝ) =
      (W.map fun U => ∑ g : Coordinates N, φ (U.map g.toLinearMap)).sum := htot0 W
  have hsumle : ∑ g : Coordinates N, (totalRepairCost B W g : ℝ) ≤
      ∑ _g : Coordinates N, (3 * W.length : ℝ) := by
    rw [htot, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hG]
    have : ∀ L : List (Submodule F₂ (Binary N)), (∀ U ∈ L, ∑ g : Coordinates N, φ (U.map g.toLinearMap) ≤ 3 * G) →
        (L.map fun U => ∑ g : Coordinates N, φ (U.map g.toLinearMap)).sum ≤ G * (3 * L.length) := by
      intro L hL
      induction L with
      | nil => simp
      | cons U rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have := hL U List.mem_cons_self
        have := ih (fun V hV => hL V (List.mem_cons_of_mem _ hV))
        nlinarith
    exact this W hper
  obtain ⟨g, -, hg⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsumle
  have hg' : totalRepairCost B W g ≤ 3 * W.length := by exact_mod_cast hg
  obtain ⟨S, hS1, hS2, hS3⟩ := gc_repair_list B hB k hk (W.map fun U => U.map g.toLinearMap)
    (by
      intro V hV
      obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hV
      rw [LinearEquiv.finrank_map_eq]; exact hWk U hU)
  refine ⟨S, ⟨⟨?_, fun T hT => (hS2 T hT).1⟩, fun T hT => (hS2 T hT).2⟩, ?_⟩
  · intro v _
    obtain ⟨U, hU, hvU⟩ := hWc (g.symm v) Submodule.mem_top
    exact hS1 (U.map g.toLinearMap) (List.mem_map.mpr ⟨U, hU, rfl⟩) v ⟨g.symm v, hvU, by simp⟩
  · have : (List.map (fun U => repairCost (Module.finrank F₂ (radical B U)))
        (W.map fun U => U.map g.toLinearMap)).sum = totalRepairCost B W g := by
      unfold totalRepairCost; rw [List.map_map]; rfl
    rw [this] at hS3
    calc S.length ≤ 3 * W.length := hS3.trans hg'
      _ ≤ 3 * (2 * 2 ^ (N - k)) := by omega
      _ = 6 * 2 ^ (N - k) := by ring
end CliffordCert.Optimal
open CliffordCert.Optimal in
theorem solution {N : ℕ} (B : Form N) (hB : IsSymplectic B)
    (k : ℕ) (hk : Even k) (hk2 : 2 ≤ k) (hkN : k ≤ N) :
    ∃ S : List (Submodule F₂ (Binary N)), IsGoodCover B k S ∧ S.length ≤ 6 * 2 ^ (N - k) :=
  UB.good_cover_exists' B hB k hk hk2 hkN
