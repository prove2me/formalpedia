-- Prove2me | solution 1 for CombOpt.TotalUnimodularity.isIntegralPolyhedron_of_isTotallyUnimodular
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:43:43.884929+00:00
-- url     : https://prove2.me/submissions/512f073a-29c2-494e-9431-199973f44459

import Mathlib
import Definitions.hex_75.hex_ba.Def_CombOpt_TotalUnimodularity_IsIntegralPolyhedron
import Theorems.hex_d9.hex_e8.Thm_CombOpt_TotalUnimodularity_hoffman_kruskal
open Set Matrix CombOpt.TotalUnimodularity
open scoped Matrix

private lemma face_normal {n : ℕ} (P F : Set (Fin n → ℝ)) (h : IsFace P F) (hn : F.Nonempty) :
    ∃ w t, (∀ x ∈ P, w ⬝ᵥ x ≤ t) ∧ F = P ∩ {x | w ⬝ᵥ x = t} := by
  rcases h with he | he | ⟨w,t,_,v,_,e⟩
  · exact (hn.ne_empty he).elim
  · exact ⟨0,0,by simp,by simp [he]⟩
  · exact ⟨w,t,v,e⟩


theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.IsTotallyUnimodular) (b : Fin m → ℤ) :
    IsIntegralPolyhedron {x : Fin n → ℝ | A *ᵥ x ≤ (fun i => (b i : ℝ))} := by
  classical
  choose s hs using hA.apply
  let B : Matrix (Fin m) (Fin n) ℤ := fun i j => (s i j).cast
  have eq : B.map (Int.cast : ℤ → ℝ) = A := by
    ext i j
    change (((s i j).cast : ℤ) : ℝ) = A i j
    rw [← hs i j]; cases s i j <;> norm_num
  have tu : B.IsTotallyUnimodular := by
    intro k f g hf hg; obtain ⟨a,ha⟩ := hA k f g hf hg
    refine ⟨a,?_⟩; apply (Int.cast_injective (α := ℝ))
    have det := (Int.castRingHom ℝ).map_det (B.submatrix f g)
    change ((B.submatrix f g).det : ℝ) = ((B.map (Int.cast : ℤ → ℝ)).submatrix f g).det at det
    rw [det,eq,← ha]; cases a <;> norm_num
  intro F hF hn; obtain ⟨x,hx⟩ := hn;
  let P := {z : Fin n → ℝ | A *ᵥ z ≤ (fun i => (b i : ℝ))}
  obtain ⟨w,t,valid,face⟩ := face_normal P F hF ⟨x,hx⟩
  let k (j : Fin n) : ℤ := ⌊x j⌋
  let y (j : Fin n) : ℝ := k j
  let d (i : Fin m) := b i - (B *ᵥ k) i
  let Q := {z : Fin n → ℝ | B.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ (fun i => (d i : ℝ)) ∧ 0 ≤ z}
  have castd (i) : (d i : ℝ) = b i - (A *ᵥ y) i := by
    rw [← eq]; simp [d,y,Matrix.mulVec,dotProduct]
  have shift (z : Fin n → ℝ) : z ∈ Q ↔ z+y ∈ P ∧ 0 ≤ z := by
    change (B.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ (fun i => (d i : ℝ)) ∧ 0 ≤ z) ↔ (A *ᵥ (z+y) ≤ (fun i => (b i : ℝ)) ∧ 0 ≤ z); rw [eq,Matrix.mulVec_add]; apply and_congr_left; intro _; apply forall_congr'; intro i
    change (A *ᵥ z) i ≤ (d i : ℝ) ↔ (A *ᵥ z) i + (A *ᵥ y) i ≤ (b i : ℝ); rw [castd,le_sub_iff_add_le]
  let G := Q ∩ {z | w ⬝ᵥ z = t - w ⬝ᵥ y}
  have lift (z) : z ∈ G ↔ z+y ∈ F ∧ 0 ≤ z := by
    rw [face]; change (z ∈ Q ∧ _ = _) ↔ (_ ∧ _ = _) ∧ _; rw [shift,dotProduct_add,eq_sub_iff_add_eq]; tauto
  have gn : G.Nonempty := ⟨x-y,(lift _).mpr ⟨by simpa using hx,fun i => sub_nonneg.mpr (Int.floor_le (x i))⟩⟩
  have gf : IsFace Q G := by
    by_cases hw : w = 0
    · right; left; obtain ⟨z,hz⟩ := gn; apply Set.inter_eq_left.mpr; intro a _; change w ⬝ᵥ a = _; simpa [hw] using (show w ⬝ᵥ z = t - w ⬝ᵥ y from hz.2)
    · refine Or.inr (Or.inr ⟨w,t-w ⬝ᵥ y,hw,fun z hz => ?_,gn,rfl⟩); rw [le_sub_iff_add_le,← dotProduct_add]; exact valid _ ((shift z).mp hz).1
  obtain ⟨z,hz⟩ := (CombOpt.TotalUnimodularity.hoffman_kruskal B).mpr tu d G gf gn
  refine ⟨z+k,?_⟩; convert ((lift _).mp hz).1 using 1; ext i; simp [y]
