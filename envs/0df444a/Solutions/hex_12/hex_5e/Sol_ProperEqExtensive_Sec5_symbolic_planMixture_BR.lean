-- Prove2me | solution 1 for ProperEqExtensive.Sec5.symbolic_planMixture_BR
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:13:45.453013+00:00
-- url     : https://prove2.me/submissions/cfd32b25-ced6-4f31-a338-63d888c5a6e6

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_0d.hex_c7.Thm_ProperEqExtensive_Sec4_ustar_attained
import Theorems.hex_27.hex_e0.Thm_ProperEqExtensive_Sec5_symbolic_compare
import Theorems.hex_db.hex_20.Thm_ProperEqExtensive_Sec5_planMixture_seqProperBR

namespace ProperEqExtensive.SBR

open ProperEqExtensive TFDP Polynomial Filter Topology Classical

/-- eventual strict order on polynomials -/
def Lt (P Q : ℝ[X]) : Prop := ∀ᶠ ε in 𝓝[>] (0:ℝ), P.eval ε < Q.eval ε

lemma trich (P Q : ℝ[X]) : P = Q ∨ Lt P Q ∨ Lt Q P := by
  by_cases hPQ : P = Q
  · exact Or.inl hPQ
  right
  have hex : ∃ k, P.coeff k ≠ Q.coeff k := by
    by_contra hne; push_neg at hne; exact hPQ (Polynomial.ext hne)
  let k := Nat.find hex
  have hk : P.coeff k ≠ Q.coeff k := Nat.find_spec hex
  have hlt : ∀ j < k, P.coeff j = Q.coeff j := fun j hj => by
    by_contra h; exact Nat.find_min hex hj h
  rcases hk.lt_or_gt with h1 | h1
  · exact Or.inl ((Sec5.symbolic_compare P Q).1.2 ⟨k, hlt, h1⟩)
  · exact Or.inr ((Sec5.symbolic_compare Q P).1.2 ⟨k, fun j hj => (hlt j hj).symm, h1⟩)

lemma ev_le_of_not_lt (P Q : ℝ[X]) (h : ¬ Lt P Q) : ∀ᶠ ε in 𝓝[>] (0:ℝ), Q.eval ε ≤ P.eval ε := by
  rcases trich P Q with h1 | h1 | h1
  · subst h1; exact Eventually.of_forall fun _ => le_rfl
  · exact absurd h1 h
  · filter_upwards [h1] with ε h using h.le

lemma lt_irrefl' (P : ℝ[X]) : ¬ Lt P P := by
  intro h; obtain ⟨ε, hε⟩ := h.exists; exact lt_irrefl _ hε

lemma lt_trans' {P Q R : ℝ[X]} (h1 : Lt P Q) (h2 : Lt Q R) : Lt P R := by
  filter_upwards [h1, h2] with ε a b using a.trans b

/-- a `Lt`-maximal element of a nonempty finset -/
lemma exists_max {α : Type} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ[X]) :
    ∃ b ∈ s, ∀ c ∈ s, ¬ Lt (f b) (f c) := by
  let R : ↥s → ↥s → Prop := fun x y => Lt (f y) (f x)
  haveI : IsTrans _ R := ⟨fun x y z h1 h2 => lt_trans' h2 h1⟩
  haveI : Std.Irrefl R := ⟨fun x => lt_irrefl' _⟩
  have wf : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
  obtain ⟨x, hx⟩ := hs
  obtain ⟨b, -, hmin⟩ := wf.has_min Set.univ ⟨⟨x, hx⟩, trivial⟩
  exact ⟨b, b.2, fun c hc h => hmin ⟨c, hc⟩ trivial h⟩

lemma exists_consistent {α : Type} [Fintype α] (u : α → ℝ) :
    ∃ ρ : α ≃ Fin (Fintype.card α), ∀ a b, u b < u a → ρ a < ρ b := by
  let e := Fintype.equivFin α
  let f : Fin (Fintype.card α) → ℝ := fun k => - u (e.symm k)
  let σ := Tuple.sort f
  refine ⟨e.trans σ.symm, fun a b hab => ?_⟩
  have hm := Tuple.monotone_sort f
  by_contra hn
  push_neg at hn
  have h1 : f (σ (σ.symm (e b))) ≤ f (σ (σ.symm (e a))) := hm hn
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
  simp only [f, Equiv.symm_apply_apply] at h1
  linarith

theorem main (T : TFDP) (u : Fin T.m → ℝ[X]) :
    ∃ (π : Fin T.m ≃ Fin T.m) (b : Fin T.m → Fin T.m → ℝ) (η0 : ℝ), 0 < η0 ∧
      (∀ σ, b σ ∈ T.pureThrough σ) ∧
      ∀ η : ℝ, 0 < η → η < η0 →
        (∀ σ, ip (fun τ => (u τ).eval η) (b σ) = T.ustar (fun τ => (u τ).eval η) σ) ∧
        ∀ σ σ', T.ustar (fun τ => (u τ).eval η) σ < T.ustar (fun τ => (u τ).eval η) σ' →
          π σ' < π σ := by
  -- the symbolic value of a plan
  let P : (Fin T.m → ℝ) → ℝ[X] := fun s => ∑ τ, u τ * C (s τ)
  have hP : ∀ s η, (P s).eval η = ip (fun τ => (u τ).eval η) s := fun s η => by
    simp [P, ip, eval_finsetSum]
  have hne : ∀ σ, (T.pureThrough σ).Nonempty := fun σ => by
    obtain ⟨-, _, b, hb, -⟩ := Sec5.planMixture_seqProperBR T 0
    exact ⟨b σ, (hb σ).1⟩
  choose b hb hbmax using fun σ => exists_max (T.pureThrough σ) (hne σ) P
  -- eventually every chosen plan beats every plan through its sequence
  have hev1 : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ σ, ∀ s ∈ T.pureThrough σ, (P s).eval η ≤ (P (b σ)).eval η := by
    rw [eventually_all]; intro σ
    have : ∀ s : ↥(T.pureThrough σ), ∀ᶠ η in 𝓝[>] (0:ℝ), (P s).eval η ≤ (P (b σ)).eval η :=
      fun s => ev_le_of_not_lt _ _ (hbmax σ s s.2)
    have := eventually_all.2 this
    filter_upwards [this] with η h s hs using h ⟨s, hs⟩
  -- eventually all pairwise comparisons of the chosen values are frozen
  have hfreeze : ∀ σ σ', ∀ᶠ η in 𝓝[>] (0:ℝ),
      ((P (b σ)).eval η < (P (b σ')).eval η ↔ Lt (P (b σ)) (P (b σ'))) := by
    intro σ σ'
    rcases trich (P (b σ)) (P (b σ')) with h | h | h
    · rw [h]; exact Eventually.of_forall fun η => by simp [lt_irrefl' (P (b σ'))]
    · filter_upwards [h] with η hη using ⟨fun _ => h, fun _ => hη⟩
    · filter_upwards [h] with η hη
      exact ⟨fun h' => absurd hη (not_lt.2 h'.le), fun h' => absurd (lt_trans' h h') (lt_irrefl' _)⟩
  have hev2 : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ σ σ',
      ((P (b σ)).eval η < (P (b σ')).eval η ↔ Lt (P (b σ)) (P (b σ'))) := by
    rw [eventually_all]; intro σ; rw [eventually_all]; exact hfreeze σ
  obtain ⟨η0, hη0, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hev1.and hev2)
  have hη0' : (0:ℝ) < η0 := hη0
  -- ustar equals the chosen value on (0, η0)
  have hval : ∀ η : ℝ, 0 < η → η < η0 → ∀ σ,
      ip (fun τ => (u τ).eval η) (b σ) = T.ustar (fun τ => (u τ).eval η) σ := by
    intro η hη hηlt σ
    have hin := (hsub ⟨hη, hηlt⟩).1
    have hbσ := Finset.mem_filter.1 (hb σ)
    apply le_antisymm
    · obtain ⟨x, -, -, hx, hmax⟩ := Sec4.ustar_attained T (fun τ => (u τ).eval η) σ
      rw [← hx]
      have hs : b σ ∈ T.seqPoly := by
        have := hbσ.1
        unfold TFDP.pure at this
        obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 this
        rw [← hce]; exact (Finset.mem_filter.1 hc).2
      exact hmax _ hs hbσ.2
    · obtain ⟨-, π1, b1, hb1, -⟩ := Sec5.planMixture_seqProperBR T (fun τ => (u τ).eval η)
      rw [← (hb1 σ).2, ← hP, ← hP]
      exact hin σ (b1 σ) (hb1 σ).1
  -- rank by the values at a fixed interior point
  set ηs := η0 / 2 with hηs
  have hηs0 : 0 < ηs := by positivity
  have hηs1 : ηs < η0 := by linarith
  obtain ⟨ρ, hρ⟩ := exists_consistent (fun σ => (P (b σ)).eval ηs)
  refine ⟨ρ.trans (finCongr (Fintype.card_fin T.m)), b, η0, hη0', hb, fun η hη hηlt => ⟨hval η hη hηlt, ?_⟩⟩
  intro σ σ' hlt
  rw [← hval η hη hηlt, ← hval η hη hηlt, ← hP, ← hP] at hlt
  have hL : Lt (P (b σ)) (P (b σ')) := ((hsub ⟨hη, hηlt⟩).2 σ σ').1 hlt
  have hs : (P (b σ)).eval ηs < (P (b σ')).eval ηs := ((hsub ⟨hηs0, hηs1⟩).2 σ σ').2 hL
  have := hρ σ' σ hs
  rw [Fin.lt_def] at this ⊢
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  exact this

end ProperEqExtensive.SBR

open ProperEqExtensive in
theorem solution (T : TFDP) (u : Fin T.m → Polynomial ℝ) :
    ∃ (π : Fin T.m ≃ Fin T.m) (b : Fin T.m → Fin T.m → ℝ) (η0 : ℝ), 0 < η0 ∧
      (∀ σ, b σ ∈ T.pureThrough σ) ∧
      ∀ η : ℝ, 0 < η → η < η0 →
        (∀ σ, ip (fun τ => (u τ).eval η) (b σ) = T.ustar (fun τ => (u τ).eval η) σ) ∧
        ∀ σ σ', T.ustar (fun τ => (u τ).eval η) σ < T.ustar (fun τ => (u τ).eval η) σ' →
          π σ' < π σ :=
  ProperEqExtensive.SBR.main T u
