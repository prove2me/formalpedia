-- Prove2me | solution 1 for IdentifiableVAE.sim_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:13:25.640428+00:00
-- url     : https://prove2.me/submissions/06709bcd-2eaa-4ce7-a87a-0225ea5d4a64

import Mathlib
import Definitions.hex_72.hex_9b.Def_IdentifiableVAE_Basic

open MeasureTheory

namespace IdentifiableVAE

theorem _root_.solution {n d m k : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
    Equivalence (fun θ θ' : {θ : Param n d m k // Function.Injective θ.f ∧ Set.range θ.f = X} =>
      SimA θ.1 θ'.1) ∧
    Equivalence (fun θ θ' : {θ : Param n d m k // Function.Injective θ.f ∧ Set.range θ.f = X} =>
      SimP θ.1 θ'.1) := by
  classical
  let D (a : Fin n) : (Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ) := Matrix.diagonal (fun i : (Fin n × Fin k) => if i.1 = a then 1 else 0)
  have bridge (A : (Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ)) (σ : Equiv.Perm (Fin n)) :
      (∀ i l a b, a ≠ σ i → A (i,l) (a,b) = 0) ↔ ∀ i, D i * A = A * D (σ i) := by
    constructor
    · intro h i
      ext ⟨r,l⟩ ⟨a,b⟩
      simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hr : r = i
      · subst r
        by_cases ha : a = σ i
        · simp [ha]
        · simp [ha,h i l a b ha]
      · by_cases ha : a = σ i
        · have hv : a ≠ σ r := by intro q; exact hr (σ.injective (q.symm.trans ha))
          rw [h r l a b hv]
          simp
        · simp [hr,ha]
    · intro h i l a b ha
      have eq := congrArg (fun M : (Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ) => M (i,l) (a,b)) (h i)
      simpa [D,Matrix.diagonal_mul,Matrix.mul_diagonal,ha] using eq
  have ident : IsBlockPerm (1 : (Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ)) := by
    exact ⟨1,(bridge 1 1).mpr (fun _ => by simp)⟩
  have comp {A B : (Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ)} (a : IsBlockPerm A) (b : IsBlockPerm B) : IsBlockPerm (A*B) := by
    obtain ⟨σ,hs⟩ := a
    obtain ⟨τ,ht⟩ := b
    refine ⟨σ.trans τ,(bridge _ _).mpr (fun i => ?_)⟩
    change D i * (A*B) = A*B*D (τ (σ i))
    rw [← mul_assoc,(bridge _ _).mp hs i,mul_assoc,(bridge _ _).mp ht (σ i),mul_assoc]
  have inv (u : (Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ)ˣ) (a : IsBlockPerm (u : (Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ))) : IsBlockPerm (↑u⁻¹ : (Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ)) := by
    obtain ⟨σ,h⟩ := a
    refine ⟨σ.symm,(bridge _ _).mpr (fun j => ?_)⟩
    obtain ⟨i,rfl⟩ := σ.surjective j
    rw [σ.symm_apply_apply]
    calc
      D (σ i) * (↑u⁻¹ : (Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ)) = (↑u⁻¹ : (Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ)) * ((u:(Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ)) * D (σ i)) * ↑u⁻¹ := by simp [← mul_assoc]
      _ = (↑u⁻¹ : (Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ)) * (D i * (u:(Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ))) * ↑u⁻¹ := by rw [(bridge _ _).mp h i]
      _ = (↑u⁻¹ : (Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ)) * D i := by simp [mul_assoc]
  let T := {θ : Param n d m k // Function.Injective θ.f ∧ Set.range θ.f = X}
  have reflR (θ : T) : LinRel θ.1 θ.1 1 0 := by intro z; exact ⟨z,rfl,by simp⟩
  have transR (a b d' : T) {A B : (Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ)} {u v : (Fin n × Fin k) → ℝ}
      (h : LinRel a.1 b.1 A u) (j : LinRel b.1 d'.1 B v) :
      LinRel a.1 d'.1 (A*B) (A.mulVec v+u) := by
    intro z
    obtain ⟨y,he,hs⟩ := h z
    obtain ⟨w,hf,ht⟩ := j y
    exact ⟨w,hf.trans he,by rw [hs,ht,Matrix.mulVec_add,Matrix.mulVec_mulVec,add_assoc]⟩
  have symmR (a b : T) (u : (Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ)ˣ) (v : (Fin n × Fin k) → ℝ) (h : LinRel a.1 b.1 (u:(Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ)) v) :
      LinRel b.1 a.1 (↑u⁻¹ : (Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ)) (-((↑u⁻¹ : (Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ)).mulVec v)) := by
    intro y
    have member : b.1.f y ∈ Set.range a.1.f := (b.2.2.trans a.2.2.symm).le ⟨y,rfl⟩
    obtain ⟨z,he⟩ := member
    obtain ⟨w,hf,hs⟩ := h z
    have we : w = y := b.2.1 (hf.trans he)
    subst w
    exact ⟨z,he,by rw [hs,Matrix.mulVec_add,Matrix.mulVec_mulVec]; simp⟩
  constructor
  · constructor
    · intro a; exact ⟨1,0,isUnit_one,reflR a⟩
    · rintro a b ⟨_,v,⟨u,rfl⟩,h⟩
      exact ⟨↑u⁻¹,_,u⁻¹.isUnit,symmR a b u v h⟩
    · rintro a b d' ⟨A,v,ha,h⟩ ⟨B,w,hb,j⟩
      exact ⟨A*B,_,ha.mul hb,transR a b d' h j⟩
  · constructor
    · intro a; exact ⟨1,0,isUnit_one,ident,reflR a⟩
    · rintro a b ⟨_,v,⟨u,rfl⟩,ha,h⟩
      exact ⟨↑u⁻¹,_,u⁻¹.isUnit,inv u ha,symmR a b u v h⟩
    · rintro a b d' ⟨A,v,ha,ha',h⟩ ⟨B,w,hb,hb',j⟩
      exact ⟨A*B,_,ha.mul hb,comp ha' hb',transR a b d' h j⟩

end IdentifiableVAE
