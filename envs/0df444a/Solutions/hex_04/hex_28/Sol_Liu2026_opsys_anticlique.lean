-- Prove2me | solution 1 for Liu2026.opsys_anticlique
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T14:42:31.794703+00:00
-- url     : https://prove2.me/submissions/e0c89184-117b-4663-acdf-b11a56c9543e

import Theorems.hex_22.hex_96.Thm_Liu2026_main_frame
import Theorems.hex_04.hex_06.Thm_Liu2026_frame_proj
import Theorems.hex_ba.hex_7d.Thm_Liu2026_scalarOn_pscalar
import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib
open Liu2026

open Matrix

private lemma skewHerm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    (Complex.I • (X - Xᴴ)).IsHermitian := by
  simp [Matrix.IsHermitian,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,neg_smul]; module
private lemma generate {n : ℕ} (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (hV : IsOpSys V) (m : ℕ) (W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (hw : W ≤ V) (hd : Module.finrank ℂ V ≤ Module.finrank ℂ W + m) :
    ∃ A : Fin m → Matrix (Fin n) (Fin n) ℂ, (∀ j, (A j).IsHermitian) ∧
      ∀ C : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ), W ≤ C → (∀ j, A j ∈ C) → V ≤ C := by
  induction m generalizing W with
  | zero =>
    have e : V ≤ W := by
      by_contra h
      have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hw h)
      omega
    exact ⟨Fin.elim0,fun j => Fin.elim0 j,fun _ hc _ => e.trans hc⟩
  | succ m ih =>
    by_cases h : V ≤ W
    · exact ⟨fun _ => 0,fun _ => by simp [Matrix.IsHermitian],fun _ hc _ => h.trans hc⟩
    have pick : ∃ Y ∈ V, Matrix.IsHermitian Y ∧ Y ∉ W := by
      by_contra! hn
      apply h
      intro X hx
      have ha := hn (X+Xᴴ) (V.add_mem hx (hV.2 X hx)) (by simp [Matrix.IsHermitian,add_comm])
      have hb := hn (Complex.I • (X-Xᴴ)) (V.smul_mem _ (V.sub_mem hx (hV.2 X hx))) (skewHerm X)
      have hc := W.smul_mem (-Complex.I) hb
      rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] at hc
      have he : X = (2:ℂ)⁻¹ • ((X+Xᴴ)+(X-Xᴴ)) := by module
      exact he.symm ▸ W.smul_mem _ (W.add_mem ha hc)
    obtain ⟨Y,hy,herm,out⟩ := pick
    let U := W ⊔ Submodule.span ℂ {Y}
    have hu : U ≤ V := sup_le hw ((Submodule.span_singleton_le_iff_mem ..).mpr hy)
    have lt : W < U := lt_of_le_not_ge le_sup_left (fun u =>
      out (u (show Y ∈ U from (le_sup_right : Submodule.span ℂ {Y} ≤ U)
        (Submodule.subset_span (Set.mem_singleton Y)))))
    have := Submodule.finrank_lt_finrank_of_lt lt
    obtain ⟨B,hb,f⟩ := ih U hu (by omega)
    refine ⟨Fin.cons Y B,?_,?_⟩
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using herm
      · simpa using hb i
    · intro C hc g
      apply f C (sup_le hc ((Submodule.span_singleton_le_iff_mem ..).mpr (by simpa using g 0)))
      intro j
      simpa using g j.succ

theorem solution (n : ℕ) (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (hV : IsOpSys V) (hd : Module.finrank ℂ V + 1 ≤ n) :
    ∃ P, IsAnticlique 2 V P := by
  have hn : 0 < n := by omega
  letI : NeZero n := ⟨hn.ne'⟩
  let W := Submodule.span ℂ {(1 : Matrix (Fin n) (Fin n) ℂ)}
  have hw : Module.finrank ℂ W = 1 := finrank_span_singleton (by exact one_ne_zero)
  obtain ⟨A,hA,f⟩ := generate V hV (n-2) W ((Submodule.span_singleton_le_iff_mem ..).mpr hV.1) (by omega)
  have hd' := Submodule.finrank_mono (show W ≤ V from (Submodule.span_singleton_le_iff_mem ..).mpr hV.1)
  obtain ⟨Q,hQ,h⟩ := main_frame (n-2) n A hA (by omega)
  let P := Q * Qᴴ
  have hp : IsRankProj 2 P := frame_proj n Q hQ
  let C : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
    { carrier := {X | ∃ c : ℂ, P * X * P = c • P}
      zero_mem' := ⟨0,by simp⟩
      add_mem' := by
        rintro X Y ⟨c,hc⟩ ⟨d,hd⟩
        exact ⟨c+d,by rw [Matrix.mul_add,Matrix.add_mul,hc,hd,add_smul]⟩
      smul_mem' := by
        rintro c X ⟨d,h⟩
        exact ⟨c*d,by rw [Matrix.mul_smul,Matrix.smul_mul,h,mul_smul]⟩ }
  have hi : W ≤ C := (Submodule.span_singleton_le_iff_mem ..).mpr ⟨1,by simp [hp.2.1]⟩
  refine ⟨P,hp,fun X hx => f C hi ?_ hx⟩
  intro j
  obtain ⟨c,hc⟩ := scalarOn_pscalar n Q (A j) (h j)
  exact ⟨_,hc⟩

