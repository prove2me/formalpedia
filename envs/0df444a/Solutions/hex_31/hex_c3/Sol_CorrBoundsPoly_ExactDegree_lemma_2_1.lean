-- Prove2me | solution 1 for CorrBoundsPoly.ExactDegree.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:23:06.76524+00:00
-- url     : https://prove2.me/submissions/d75f47b0-0065-4f04-b13b-f44e94f10d8d

import Mathlib
import Definitions.hex_88.hex_cf.Def_CorrBoundsPoly_ExactDegree_Filtration

open CorrBoundsPoly.ExactDegree

namespace P2M_31c3c8b7

open CorrBoundsPoly.ExactDegree RatFiltration

universe u v

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

lemma F_le_Fminus_of_lt (Φ : RatFiltration K V) {a t : ℚ} (h : a < t) : Φ.F a ≤ Φ.Fminus t :=
  le_iSup₂_of_le (f := fun u (_ : u < t) => Φ.F u) a h le_rfl

lemma Fminus_le_F (Φ : RatFiltration K V) (s : ℚ) : Φ.Fminus s ≤ Φ.F s :=
  iSup₂_le fun _ hu => Φ.mono hu.le

lemma F_le_Fminus_of_not_mem (Φ : RatFiltration K V) (s : ℚ) (hs : s ∉ Φ.thresholds) :
    Φ.F s ≤ Φ.Fminus s := by
  classical
  by_cases h : ∃ q ∈ Φ.thresholds, q < s
  · have hS : (Φ.thresholds.filter (· < s)).Nonempty := by
      obtain ⟨q, hq, hqs⟩ := h
      exact ⟨q, Finset.mem_filter.2 ⟨hq, hqs⟩⟩
    set u := (Φ.thresholds.filter (· < s)).max' hS with hu_def
    have hu : u ∈ Φ.thresholds.filter (· < s) := Finset.max'_mem _ hS
    rw [Finset.mem_filter] at hu
    have hFu : Φ.F u = Φ.F s := by
      refine Φ.const_between u s hu.2.le fun q hq hq' => ?_
      rcases hq'.2.lt_or_eq with h2 | h2
      · have hmem : q ∈ Φ.thresholds.filter (· < s) := Finset.mem_filter.2 ⟨hq, h2⟩
        have := Finset.le_max' _ q hmem
        rw [← hu_def] at this
        linarith [hq'.1]
      · exact hs (h2 ▸ hq)
    rw [← hFu]
    exact F_le_Fminus_of_lt Φ hu.2
  · simp only [not_exists, not_and, not_lt] at h
    rw [Φ.eq_bot_below s fun q hq => lt_of_le_of_ne (h q hq) fun h' => hs (h' ▸ hq)]
    exact bot_le

lemma grPiece_subsingleton (Φ : RatFiltration K V) (s : ℚ) (hs : s ∉ Φ.thresholds) :
    Subsingleton (Φ.grPiece s) := by
  unfold RatFiltration.grPiece
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
  exact F_le_Fminus_of_not_mem Φ s hs

lemma symbol_eq_sum (Φ : RatFiltration K V) {A : V →ₗ[K] V} {D : ℚ}
    (hA : Φ.HasShiftLE A D) :
    Φ.symbol A D hA = ∑ s ∈ Φ.thresholds,
      (DirectSum.lof K ℚ (fun s => Φ.grPiece s) (s + D)) ∘ₗ Φ.symbolPiece hA s ∘ₗ
        DirectSum.component K ℚ (fun s => Φ.grPiece s) s := by
  classical
  refine DirectSum.linearMap_ext K fun i => LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply, RatFiltration.symbol,
    DirectSum.toModule_lof, LinearMap.comp_apply]
  by_cases hi : i ∈ Φ.thresholds
  · rw [Finset.sum_eq_single i]
    · simp only [LinearMap.comp_apply, DirectSum.component.lof_self]
    · intro b _ hb
      simp only [LinearMap.comp_apply]
      rw [DirectSum.component.of, dif_neg (Ne.symm hb), map_zero, map_zero]
    · intro h; exact absurd hi h
  · have := grPiece_subsingleton Φ i hi
    rw [Subsingleton.elim x 0]
    simp only [map_zero]
    refine (Finset.sum_eq_zero fun b hb => ?_).symm
    rfl

lemma key_local [FiniteDimensional K V] (Φ : RatFiltration K V) {A : V →ₗ[K] V} {D : ℚ}
    (hA : Φ.HasShiftLE A D) (s : ℚ) :
    Module.finrank K (LinearMap.range (Φ.symbolPiece hA s)) +
      Module.finrank K ((Φ.Fminus s).map A) ≤ Module.finrank K ((Φ.F s).map A) := by
  set q := (Φ.Fminus (s + D)).comap (Φ.F (s + D)).subtype with hq
  let ι : (Φ.F s).map A →ₗ[K] Φ.F (s + D) := Submodule.inclusion (hA s)
  let ψ : (Φ.F s).map A →ₗ[K] Φ.grPiece (s + D) := q.mkQ ∘ₗ ι
  have hrange : LinearMap.range (Φ.symbolPiece hA s) ≤ LinearMap.range ψ := by
    rintro y ⟨x, rfl⟩
    induction x using Submodule.Quotient.induction_on with
    | H u =>
      exact ⟨⟨A u, Submodule.mem_map_of_mem u.2⟩, rfl⟩
  have hle : (Φ.Fminus s).map A ≤ (Φ.F s).map A := Submodule.map_mono (Fminus_le_F Φ s)
  have hker : ((Φ.Fminus s).map A).comap ((Φ.F s).map A).subtype ≤ LinearMap.ker ψ := by
    intro y hy
    rw [Submodule.mem_comap] at hy
    rw [LinearMap.mem_ker]
    show q.mkQ (ι y) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hq, Submodule.mem_comap]
    exact Φ.map_Fminus_le hA s hy
  have h1 := Submodule.finrank_mono hrange
  have h2 := LinearMap.finrank_range_add_finrank_ker ψ
  have h3 := LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)
  have h4 := Submodule.finrank_mono hker
  omega

lemma claim [FiniteDimensional K V] (Φ : RatFiltration K V) {A : V →ₗ[K] V} {D : ℚ}
    (hA : Φ.HasShiftLE A D) (S : Finset ℚ) :
    ∀ t : ℚ, (∀ x ∈ S, x < t) →
      ∑ s ∈ S, Module.finrank K (LinearMap.range (Φ.symbolPiece hA s)) ≤
        Module.finrank K ((Φ.Fminus t).map A) := by
  classical
  induction S using Finset.induction_on_max with
  | empty => intro t _; simp
  | insert a S ha ih =>
    intro t ht
    have hat : a < t := ht a (Finset.mem_insert_self a S)
    have haS : a ∉ S := fun h => lt_irrefl a (ha a h)
    rw [Finset.sum_insert haS]
    have h1 := ih a ha
    have h2 := key_local Φ hA a
    have h3 : Module.finrank K ((Φ.F a).map A) ≤ Module.finrank K ((Φ.Fminus t).map A) :=
      Submodule.finrank_mono (Submodule.map_mono (F_le_Fminus_of_lt Φ hat))
    omega

lemma rank_lof_comp_le (Φ : RatFiltration K V) (t : ℚ) (f : Φ.Gr →ₗ[K] Φ.grPiece t) :
    LinearMap.rank ((DirectSum.lof K ℚ (fun s => Φ.grPiece s) t) ∘ₗ f) ≤ LinearMap.rank f :=
  @LinearMap.rank_comp_le_right K Φ.Gr (Φ.grPiece t) Φ.Gr _ _ _ _ _ inferInstance inferInstance f _

lemma main [FiniteDimensional K V] (Φ : RatFiltration K V) (A : V →ₗ[K] V) (D : ℚ)
    (hA : Φ.HasShiftLE A D) :
    LinearMap.rank (Φ.symbol A D hA) ≤ LinearMap.rank A := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℚ, ∀ x ∈ Φ.thresholds, x < t :=
    ⟨Φ.thresholds.max' Φ.thresholds_nonempty + 1, fun x hx => by
      have := Φ.thresholds.le_max' x hx; linarith⟩
  have hc := claim Φ hA Φ.thresholds t ht
  have hle : Module.finrank K ((Φ.Fminus t).map A) ≤ Module.finrank K (LinearMap.range A) := by
    apply Submodule.finrank_mono
    rw [LinearMap.range_eq_map]
    exact Submodule.map_mono le_top
  let g : ℚ → (Φ.Gr →ₗ[K] Φ.Gr) := fun s =>
    (DirectSum.lof K ℚ (fun s => Φ.grPiece s) (s + D)) ∘ₗ Φ.symbolPiece hA s ∘ₗ
        DirectSum.component K ℚ (fun s => Φ.grPiece s) s
  have h1 : Φ.symbol A D hA = ∑ s ∈ Φ.thresholds, g s := symbol_eq_sum Φ hA
  have h2 := @LinearMap.rank_finsetSum_le K Φ.Gr Φ.Gr _ inferInstance inferInstance inferInstance
    inferInstance ℚ Φ.thresholds g
  have h3 : ∀ s, LinearMap.rank (g s) ≤
      ((Module.finrank K (LinearMap.range (Φ.symbolPiece hA s)) : ℕ) : Cardinal.{v}) := by
    intro s
    calc LinearMap.rank (g s)
        ≤ LinearMap.rank (Φ.symbolPiece hA s ∘ₗ
                DirectSum.component K ℚ (fun s => Φ.grPiece s) s) :=
              rank_lof_comp_le Φ (s + D) _
      _ ≤ LinearMap.rank (Φ.symbolPiece hA s) := LinearMap.rank_comp_le_left _ _
      _ = _ := (Module.finrank_eq_rank K (LinearMap.range (Φ.symbolPiece hA s))).symm
  have h4 : ∑ s ∈ Φ.thresholds, LinearMap.rank (g s) ≤ ∑ s ∈ Φ.thresholds,
      ((Module.finrank K (LinearMap.range (Φ.symbolPiece hA s)) : ℕ) : Cardinal.{v}) :=
    Finset.sum_le_sum fun s _ => h3 s
  have h5 : ∑ s ∈ Φ.thresholds,
      ((Module.finrank K (LinearMap.range (Φ.symbolPiece hA s)) : ℕ) : Cardinal.{v}) =
      ((∑ s ∈ Φ.thresholds, Module.finrank K (LinearMap.range (Φ.symbolPiece hA s)) : ℕ) :
          Cardinal.{v}) := by
    rw [Nat.cast_sum]
  have h6 : ((∑ s ∈ Φ.thresholds, Module.finrank K (LinearMap.range (Φ.symbolPiece hA s)) : ℕ) :
          Cardinal.{v}) ≤ ((Module.finrank K (LinearMap.range A) : ℕ) : Cardinal.{v}) := by
    exact_mod_cast hc.trans hle
  have h7 : ((Module.finrank K (LinearMap.range A) : ℕ) : Cardinal.{v}) = LinearMap.rank A :=
    Module.finrank_eq_rank K (LinearMap.range A)
  rw [h1]
  exact h2.trans (h4.trans (h5.le.trans (h6.trans h7.le)))

end P2M_31c3c8b7

theorem solution (m : ℕ) (Φ : RatFiltration (ZMod 2) (BFun m)) (A : BFun m →ₗ[ZMod 2] BFun m)
    (D : ℚ) (hA : Φ.HasShiftLE A D) :
    LinearMap.rank (Φ.symbol A D hA) ≤ LinearMap.rank A :=
  P2M_31c3c8b7.main Φ A D hA
