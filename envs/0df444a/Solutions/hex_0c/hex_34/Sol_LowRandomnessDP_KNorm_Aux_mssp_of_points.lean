-- Prove2me | solution 1 for LowRandomnessDP.KNorm.Aux.mssp_of_points
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:09:27.728778+00:00
-- url     : https://prove2.me/submissions/88843322-d1f1-4939-a9a0-9fbb5c27e6f6

import Theorems.hex_71.hex_6d.Thm_LowRandomnessDP_KNorm_Aux_kNorm_basic

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

open LowRandomnessDP.KNorm

theorem solution {d : ℕ} (hd : 0 < d) (K : Set (Vec d))
    (hK : IsBody K) (S : Set (Vec d)) (hS : S.Countable)
    (hcover : ∀ v, ∃ s ∈ S, kNorm K (v - s) ≤ 1) (k : ℕ → ℕ)
    (hk : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ d → 0 < k ℓ ∧
      ∀ v, CountLe {s ∈ S | kNorm K (s - v) ≤ 1 + 1 / (ℓ : ℝ)} (k ℓ))
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ P : CellPartition d, IsMSSP K P k ρ ∧ P.cells.Countable := by
  classical
  obtain ⟨h0, htri, hneg, hsmul, -, -, -⟩ := LowRandomnessDP.KNorm.Aux.kNorm_basic K hK
  set S' : Set (Vec d) := (fun s => ρ • s) '' S with hS'
  have hρne : ρ ≠ 0 := hρ.ne'
  have hex : ∀ x, ∃ w ∈ S', kNorm K (x - w) ≤ ρ := by
    intro x
    obtain ⟨s, hs, hle⟩ := hcover (ρ⁻¹ • x)
    refine ⟨ρ • s, ⟨s, hs, rfl⟩, ?_⟩
    have : x - ρ • s = ρ • (ρ⁻¹ • x - s) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hρne, one_smul]
    rw [this, hsmul, abs_of_pos hρ]
    nlinarith
  have hzero : kNorm K 0 = 0 := by
    have := hsmul 0 0
    simpa using this
  let owner : Vec d → Vec d := fun x => if x ∈ S' then x else Classical.choose (hex x)
  have howS : ∀ x, owner x ∈ S' := by
    intro x
    by_cases hx : x ∈ S'
    · simp [owner, hx]
    · simp only [owner, hx, if_false]
      exact (Classical.choose_spec (hex x)).1
  have howd : ∀ x, kNorm K (x - owner x) ≤ ρ := by
    intro x
    by_cases hx : x ∈ S'
    · simp only [owner, hx, if_true, sub_self, hzero]; exact hρ.le
    · simp only [owner, hx, if_false]
      exact (Classical.choose_spec (hex x)).2
  have howow : ∀ x, owner (owner x) = owner x := by
    intro x
    have := howS x
    simp only [owner, this, if_true]
  let F : Vec d → Set (Vec d) := fun x => owner ⁻¹' {owner x}
  have hFmem : ∀ x, x ∈ F x := fun x => rfl
  let cells : Set (Set (Vec d)) := Set.range F
  have hrep_spec : ∀ c : cells, F (Classical.choose c.2) = c.1 := fun c => Classical.choose_spec c.2
  let P : CellPartition d :=
    { cells := cells
      nonempty := by
        rintro c ⟨x, rfl⟩
        exact ⟨x, hFmem x⟩
      covers_uniquely := by
        intro x
        refine ⟨F x, ⟨⟨x, rfl⟩, hFmem x⟩, ?_⟩
        rintro c ⟨⟨y, rfl⟩, hxy⟩
        simp only [F, Set.mem_preimage, Set.mem_singleton_iff] at hxy
        ext z
        simp only [F, Set.mem_preimage, Set.mem_singleton_iff, hxy]
      representative := fun c => owner (Classical.choose c.2)
      representative_mem := by
        intro c
        have h := hrep_spec c
        have hm : owner (Classical.choose c.2) ∈ F (Classical.choose c.2) := howow _
        exact (Set.ext_iff.mp h _).mp hm }
  have hrepx : ∀ (c : P.Cell) (x : Vec d), x ∈ c.val → P.representative c = owner x := by
    intro c x hx
    have h := hrep_spec c
    have hx' : x ∈ F (Classical.choose c.2) := (Set.ext_iff.mp h x).mpr hx
    exact hx'.symm
  refine ⟨P, ⟨hd, hρ, ?_⟩, ?_⟩
  · intro ℓ h1 h2
    obtain ⟨hkpos, hcount⟩ := hk ℓ h1 h2
    refine ⟨hkpos, hρ, ?_, ?_⟩
    · intro c x hx
      rw [hrepx c x hx]
      have : owner x - x = -(x - owner x) := by abel
      rw [this, hneg]
      exact howd x
    · intro v t ht
      have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast h1
      let g : P.Cell → Vec d := fun c => ρ⁻¹ • P.representative c
      have hinj : Function.Injective g := by
        intro c c' hcc
        have h' : P.representative c = P.representative c' := by
          have := congrArg (fun z => ρ • z) hcc
          simpa [g, smul_smul, mul_inv_cancel₀ hρne] using this
        have hm := P.representative_mem c
        have hm' := P.representative_mem c'
        rw [h'] at hm
        obtain ⟨c0, -, huniq⟩ := P.covers_uniquely (P.representative c')
        have e1 := huniq c.1 ⟨c.2, hm⟩
        have e2 := huniq c'.1 ⟨c'.2, hm'⟩
        exact Subtype.ext (e1.trans e2.symm)
      have hcard : (t.image g).card = t.card := Finset.card_image_of_injective t hinj
      rw [← hcard]
      apply hcount (ρ⁻¹ • v)
      intro s hs
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨x, hx, hxv⟩ := ht c hc
      have hr := hrepx c x hx
      obtain ⟨s0, hs0, hs0eq⟩ := howS x
      have hg : g c = s0 := by
        simp only [g, hr, ← hs0eq, smul_smul, inv_mul_cancel₀ hρne, one_smul]
      rw [hg]
      refine ⟨hs0, ?_⟩
      have hd1 : kNorm K (P.representative c - v) ≤ ρ + 1 / (ℓ : ℝ) * ρ := by
        have e : P.representative c - v = (P.representative c - x) + (x - v) := by abel
        rw [e]
        refine le_trans (htri _ _) (add_le_add ?_ hxv)
        rw [hr]
        have : owner x - x = -(x - owner x) := by abel
        rw [this, hneg]
        exact howd x
      have e2 : s0 - ρ⁻¹ • v = ρ⁻¹ • (P.representative c - v) := by
        rw [hr, ← hs0eq, smul_sub, smul_smul, inv_mul_cancel₀ hρne, one_smul]
      rw [e2, hsmul, abs_of_pos (inv_pos.2 hρ)]
      calc ρ⁻¹ * kNorm K (P.representative c - v) ≤ ρ⁻¹ * (ρ + 1 / (ℓ : ℝ) * ρ) :=
            mul_le_mul_of_nonneg_left hd1 (inv_nonneg.2 hρ.le)
        _ = 1 + 1 / (ℓ : ℝ) := by field_simp
  · have hS'c : S'.Countable := hS.image _
    refine (hS'c.image (fun w => owner ⁻¹' {w})).mono ?_
    rintro c ⟨x, rfl⟩
    exact ⟨owner x, howS x, rfl⟩
