-- Prove2me | solution 1 for CombOpt.TotalUnimodularity.minimal_face_eq_affine
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:40:25.350691+00:00
-- url     : https://prove2.me/submissions/acab88cb-2ed8-45c0-90c9-53553a4c40c9

import Mathlib
import Definitions.hex_7d.hex_df.Def_CombOpt_TotalUnimodularity_IsMinimalNonemptyFace
open Set Matrix CombOpt.TotalUnimodularity
open scoped Matrix

private lemma run_to_row {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x v : Fin n → ℝ) (hx : A *ᵥ x ≤ b) (h : ∀ i, (A *ᵥ x) i = b i → (A *ᵥ v) i = 0) :
    ∃ s : ℝ, 0 < s ∧ A *ᵥ (x+s • v) ≤ b ∧ ((∃ i, 0 < (A *ᵥ v) i) → ∃ i, (A *ᵥ x) i < b i ∧ (A *ᵥ (x+s • v)) i = b i) := by
  classical
  let slope := A *ᵥ v
  let gap (i : Fin m) := b i - (A *ᵥ x) i
  let T := Finset.univ.filter (fun i => 0 < slope i)
  have form (i) (s : ℝ) : (A *ᵥ (x+s • v)) i = (A *ᵥ x) i + s*slope i := by simp [slope,Matrix.mulVec_add,Matrix.mulVec_smul]
  have pos (i) (hi : i ∈ T) : 0 < gap i := by
    apply sub_pos.mpr; apply lt_of_le_of_ne (hx i); intro eq; exact (Finset.mem_filter.mp hi).2.ne' (h i eq)
  by_cases hn : T.Nonempty
  · obtain ⟨j,hj,hm⟩ := T.exists_min_image (fun i => gap i/slope i) hn
    have hjp := (Finset.mem_filter.mp hj).2
    let s := gap j/slope j
    have hs : 0 < s := div_pos (pos j hj) hjp
    refine ⟨s,hs,fun i => ?_,fun _ => ⟨j,sub_pos.mp (pos j hj),?_⟩⟩
    · rw [form]; by_cases hp : 0 < slope i
      · have hh := (le_div_iff₀ hp).mp (hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hp⟩)); change s * slope i ≤ b i - (A *ᵥ x) i at hh; linarith
      · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt hp))).trans (hx i)
    · rw [form]; dsimp [s]; rw [div_mul_cancel₀ _ hjp.ne']; dsimp [gap]; ring
  · have hle (i) : slope i ≤ 0 := le_of_not_gt fun hi => hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
    refine ⟨1,zero_lt_one,fun i => ?_,fun ⟨i,hi⟩ => (hi.not_ge (hle i)).elim⟩
    rw [form,one_mul]; exact (add_le_of_nonpos_right (hle i)).trans (hx i)

private lemma face_normal {n : ℕ} (P F : Set (Fin n → ℝ)) (h : IsFace P F) (hn : F.Nonempty) :
    ∃ w t, (∀ x ∈ P, w ⬝ᵥ x ≤ t) ∧ F = P ∩ {x | w ⬝ᵥ x = t} := by
  rcases h with he | he | ⟨w,t,_,v,_,e⟩
  · exact (hn.ne_empty he).elim
  · exact ⟨0,0,by simp,by simp [he]⟩
  · exact ⟨w,t,v,e⟩

theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (F : Set (Fin n → ℝ))
    (hF : IsMinimalNonemptyFace {x : Fin n → ℝ | A *ᵥ x ≤ b} F) :
    ∃ S : Finset (Fin m), F = {x : Fin n → ℝ | ∀ i ∈ S, (A *ᵥ x) i = b i} ∧
    (A.submatrix (fun i : S => (i : Fin m)) id).rank = A.rank := by
  classical
  let P := {x : Fin n → ℝ | A *ᵥ x ≤ b}
  obtain ⟨w,t,valid,he⟩ := face_normal P F hF.1 hF.2.1
  obtain ⟨x,hx⟩ := hF.2.1
  have same (y z : Fin n → ℝ) (hy : y ∈ F) (hz : z ∈ F) (i) (eq : (A *ᵥ y) i = b i) : (A *ᵥ z) i = b i := by
    let u := w + A i
    let G := P ∩ {a | u ⬝ᵥ a = t + b i}
    have mem (a) : a ∈ G ↔ a ∈ F ∧ (A *ᵥ a) i = b i := by
      rw [he]; constructor
      · rintro ⟨hp,hh⟩; change (w + A i) ⬝ᵥ a = _ at hh; rw [add_dotProduct] at hh
        have h₁ := valid a hp; have h₂ : A i ⬝ᵥ a ≤ b i := hp i
        exact ⟨⟨hp,show w ⬝ᵥ a = t by linarith⟩,show A i ⬝ᵥ a = b i by linarith⟩
      · rintro ⟨⟨hp,hh⟩,hi⟩; exact ⟨hp,by change (w + A i) ⬝ᵥ a = _; rw [add_dotProduct,show w ⬝ᵥ a = t from hh,show A i ⬝ᵥ a = b i from hi]⟩
    have gn : G.Nonempty := ⟨y,(mem y).mpr ⟨hy,eq⟩⟩
    have gf : IsFace P G := by
      by_cases hu : u = 0
      · right; left; have ht : (0:ℝ) = t+b i := by simpa [hu] using (show u ⬝ᵥ y = _ from ((mem y).mpr ⟨hy,eq⟩).2)
        exact Set.inter_eq_left.mpr fun a _ => by change u ⬝ᵥ a = _; simpa [hu] using ht
      · exact Or.inr (Or.inr ⟨u,t+b i,hu,fun a ha => by change (w+A i) ⬝ᵥ a ≤ _; rw [add_dotProduct]; exact add_le_add (valid a ha) (ha i),gn,rfl⟩)
    have ef := hF.2.2 G gf gn (fun a ha => ((mem a).mp ha).1)
    exact ((mem z).mp (ef.symm ▸ hz)).2
  let S := Finset.univ.filter (fun i => (A *ᵥ x) i = b i)
  have hpx := (he ▸ hx : x ∈ P ∩ {x | w ⬝ᵥ x = t}).1
  have htx : w ⬝ᵥ x = t := (he ▸ hx : x ∈ P ∩ {x | w ⬝ᵥ x = t}).2
  have zero (v : Fin n → ℝ) (h : ∀ i ∈ S, (A *ᵥ v) i = 0) : A *ᵥ v = 0 ∧ w ⬝ᵥ v = 0 := by
    have hz (i) (hi : (A *ᵥ x) i = b i) := h i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩)
    obtain ⟨s,hs,hps,hit⟩ := run_to_row A b x v hpx hz
    obtain ⟨r,hr,hpr,hit'⟩ := run_to_row A b x (-v) hpx (fun i hi => by simp [Matrix.mulVec_neg,hz i hi])
    have hws := valid _ hps; have hwr := valid _ hpr
    simp only [dotProduct_add,dotProduct_smul,dotProduct_neg,smul_eq_mul,htx,add_le_iff_nonpos_right] at hws hwr
    have hw : w ⬝ᵥ v = 0 := le_antisymm (nonpos_of_mul_nonpos_right hws hs) (by have := nonpos_of_mul_nonpos_right hwr hr; linarith)
    have nohit (v' : Fin n → ℝ) (s' : ℝ) (hp : x+s' • v' ∈ P) (hv : w ⬝ᵥ v' = 0) : ¬ ∃ i, (A *ᵥ x) i < b i ∧ (A *ᵥ (x+s' • v')) i = b i := by
      rintro ⟨i,hi,hi'⟩; have hf : x+s' • v' ∈ F := he.symm ▸ ⟨hp,by change w ⬝ᵥ _ = _; simp [dotProduct_add,dotProduct_smul,hv,htx]⟩
      exact hi.ne (same _ _ hf hx i hi')
    refine ⟨funext fun i => le_antisymm (le_of_not_gt fun hp => nohit _ _ hps hw (hit ⟨i,hp⟩)) (le_of_not_gt fun hn => ?_),hw⟩
    apply nohit _ _ hpr (by simp [dotProduct_neg,hw]) (hit' ⟨i,?_⟩); simpa [Matrix.mulVec_neg] using hn
  refine ⟨S,?_,?_⟩
  · ext y; constructor
    · intro hy i hi; exact same _ _ hx hy i (Finset.mem_filter.mp hi).2
    · intro hy; obtain ⟨hA,hw⟩ := zero (y-x) (fun i hi => by simp [Matrix.mulVec_sub,hy i hi,(Finset.mem_filter.mp hi).2])
      rw [Matrix.mulVec_sub,sub_eq_zero] at hA; rw [dotProduct_sub,sub_eq_zero] at hw; rw [he]; exact ⟨show A *ᵥ y ≤ b by rw [hA]; exact hpx,hw.trans htx⟩
  · let B := A.submatrix (fun i : S => (i : Fin m)) id
    have eq : LinearMap.ker B.mulVecLin = LinearMap.ker A.mulVecLin := by
      ext v; constructor
      · intro hv; apply (zero v _).1; intro i hi; exact congrFun (show B *ᵥ v = 0 from hv) ⟨i,hi⟩
      · intro hv; apply funext; intro i; exact congrFun (show A *ᵥ v = 0 from hv) i.val
    have h₁ := B.mulVecLin.finrank_range_add_finrank_ker; have h₂ := A.mulVecLin.finrank_range_add_finrank_ker
    change Module.finrank ℝ (LinearMap.range B.mulVecLin) = Module.finrank ℝ (LinearMap.range A.mulVecLin); rw [eq] at h₁; omega
