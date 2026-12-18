-- Prove2me | solution 1 for KIIDEdgeMatch.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:51:23.272222+00:00
-- url     : https://prove2.me/submissions/d333897d-df74-47c3-9e30-6c0e9f40a4ad

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation

universe u

namespace KIIDEdgeMatch
open Classical
namespace L21

set_option linter.unusedSectionVars false

theorem exp_le_one_sub (x : ℝ) (h1 : x < 1) :
    Real.exp (-(x / (1 - x))) ≤ 1 - x := by
  have hpos : 0 < 1 - x := by linarith
  have h := Real.add_one_le_exp (x / (1 - x))
  have heq : x / (1 - x) + 1 = 1 / (1 - x) := by field_simp; ring
  rw [heq] at h
  rw [Real.exp_neg]
  have hE := Real.exp_pos (x / (1 - x))
  rw [inv_le_iff_one_le_mul₀ hE]
  rw [div_le_iff₀ hpos] at h
  linarith

/-- `e^{-s} s² ≤ 4`. -/
theorem exp_neg_mul_sq_le (s : ℝ) (hs : 0 ≤ s) : Real.exp (-s) * s ^ 2 ≤ 4 := by
  have h1 : 1 + s / 2 ≤ Real.exp (s / 2) := by have := Real.add_one_le_exp (s / 2); linarith
  have h2 : Real.exp s = Real.exp (s / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have h3 : (1 + s / 2) ^ 2 ≤ Real.exp s := by
    rw [h2]; exact pow_le_pow_left₀ (by linarith) h1 2
  have h4 : s ^ 2 ≤ 4 * Real.exp s := by nlinarith
  rw [Real.exp_neg]
  have hE := Real.exp_pos s
  rw [inv_mul_le_iff₀ hE]
  linarith

/-- The finite-`m` correction of Lemma 2.1: `1 − (1 − s/m)^m ≤ (1 + 16/m)(1 − e^{−s})`. -/
theorem num_main (m s : ℕ) (hm : 1 ≤ m) (hs : s ≤ m) :
    1 - (((m - s : ℕ) : ℝ) / m) ^ m ≤ (1 + 16 / (m : ℝ)) * (1 - Real.exp (-(s : ℝ))) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hsR : (s : ℝ) ≤ m := by exact_mod_cast hs
  have hcast : ((m - s : ℕ) : ℝ) / m = 1 - (s : ℝ) / m := by
    rw [Nat.cast_sub hs]; field_simp
  rw [hcast]
  rcases Nat.eq_zero_or_pos s with h0 | hpos
  · subst h0; simp
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hpos
  have hx0 : 0 ≤ 1 - (s : ℝ) / m := by rw [sub_nonneg, div_le_one hm0]; exact hsR
  have hb0 : 0 ≤ (1 - (s : ℝ) / m) ^ m := pow_nonneg hx0 _
  have ha_half : Real.exp (-(s : ℝ)) ≤ 1 / 2 := by
    have h1 : Real.exp (-(s : ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have he : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
    have : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    linarith
  have hab : Real.exp (-(s : ℝ)) - (1 - (s : ℝ) / m) ^ m ≤ 8 / m := by
    by_cases hcase : 2 * (s : ℝ) ≤ m
    · have hx1 : (s : ℝ) / m < 1 := by rw [div_lt_one hm0]; linarith
      have hb1 := exp_le_one_sub ((s : ℝ) / m) hx1
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hb1 m
      rw [← Real.exp_nat_mul] at hpow
      have hms : (0 : ℝ) < m - s := by linarith
      have hkey : (m : ℝ) * ((s : ℝ) / m / (1 - (s : ℝ) / m)) ≤ (s : ℝ) + 2 * (s : ℝ) ^ 2 / m := by
        have : (m : ℝ) * ((s : ℝ) / m / (1 - (s : ℝ) / m)) = (s : ℝ) * m / (m - s) := by
          field_simp
        rw [this, div_le_iff₀ hms]
        have : ((s : ℝ) + 2 * (s : ℝ) ^ 2 / m) * (m - s) = s * m + s ^ 2 - 2 * s ^ 3 / m := by
          field_simp; ring
        rw [this]
        have : 2 * (s : ℝ) ^ 3 / m ≤ s ^ 2 := by
          rw [div_le_iff₀ hm0]; nlinarith
        nlinarith
      have hb2 : Real.exp (-((s : ℝ) + 2 * (s : ℝ) ^ 2 / m)) ≤ (1 - (s : ℝ) / m) ^ m := by
        refine le_trans ?_ hpow
        apply Real.exp_le_exp.mpr
        have : (m : ℝ) * -((s : ℝ) / m / (1 - (s : ℝ) / m)) =
            -((m : ℝ) * ((s : ℝ) / m / (1 - (s : ℝ) / m))) := by ring
        rw [this]; linarith
      have hb3 : Real.exp (-((s : ℝ) + 2 * (s : ℝ) ^ 2 / m)) =
          Real.exp (-(s : ℝ)) * Real.exp (-(2 * (s : ℝ) ^ 2 / m)) := by
        rw [← Real.exp_add]; ring_nf
      have hb4 : 1 - 2 * (s : ℝ) ^ 2 / m ≤ Real.exp (-(2 * (s : ℝ) ^ 2 / m)) := by
        have := Real.add_one_le_exp (-(2 * (s : ℝ) ^ 2 / m)); linarith
      have ha0 := Real.exp_pos (-(s : ℝ))
      have hsq := exp_neg_mul_sq_le (s : ℝ) (by linarith)
      have h5 : Real.exp (-(s : ℝ)) * (1 - 2 * (s : ℝ) ^ 2 / m) ≤ (1 - (s : ℝ) / m) ^ m :=
        calc Real.exp (-(s : ℝ)) * (1 - 2 * (s : ℝ) ^ 2 / m)
            ≤ Real.exp (-(s : ℝ)) * Real.exp (-(2 * (s : ℝ) ^ 2 / m)) :=
              mul_le_mul_of_nonneg_left hb4 ha0.le
          _ = _ := hb3.symm
          _ ≤ _ := hb2
      have h6 : Real.exp (-(s : ℝ)) * (2 * (s : ℝ) ^ 2 / m) ≤ 8 / m := by
        rw [show Real.exp (-(s : ℝ)) * (2 * (s : ℝ) ^ 2 / m) = 2 * (Real.exp (-(s : ℝ)) * (s : ℝ) ^ 2) / m
          by ring]
        apply div_le_div_of_nonneg_right _ hm0.le
        linarith
      nlinarith
    · push_neg at hcase
      have h1 : Real.exp (-(s : ℝ)) ≤ Real.exp (-((m : ℝ) / 2)) := Real.exp_le_exp.mpr (by linarith)
      have h2 : 1 + (m : ℝ) / 2 ≤ Real.exp ((m : ℝ) / 2) := by
        have := Real.add_one_le_exp ((m : ℝ) / 2); linarith
      have h3 : Real.exp (-((m : ℝ) / 2)) ≤ 2 / m := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
        rw [inv_div]; linarith
      have : 2 / (m : ℝ) ≤ 8 / m := div_le_div_of_nonneg_right (by norm_num) hm0.le
      linarith
  have h16 : 0 ≤ 16 / (m : ℝ) := by positivity
  have h7 : 16 / (m : ℝ) * (1 / 2) ≤ 16 / (m : ℝ) * (1 - Real.exp (-(s : ℝ))) :=
    mul_le_mul_of_nonneg_left (by linarith) h16
  have h8 : 16 / (m : ℝ) * (1 / 2) = 8 / m := by ring
  nlinarith

variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

/-- The matchings of the realized graph of `ω`. -/
noncomputable def cands {k : ℕ} (ω : Fin k → E) : Finset (Finset E) :=
  ((Finset.univ.image ω).powerset).filter (EdmondsMatching65.Polyhedron.IsMatching G.toGraph)

theorem empty_mem {k : ℕ} (ω : Fin k → E) : (∅ : Finset E) ∈ cands G ω := by
  simp [cands, EdmondsMatching65.Polyhedron.IsMatching]

theorem exists_sel {k : ℕ} (ω : Fin k → E) :
    ∃ i ∈ cands G ω, (cands G ω).sup Finset.card = i.card :=
  Finset.exists_mem_eq_sup _ ⟨∅, empty_mem G ω⟩ Finset.card

/-- A maximum matching of the realized graph, chosen for each realization. -/
noncomputable def sel {k : ℕ} (ω : Fin k → E) : Finset E := Classical.choose (exists_sel G ω)

theorem sel_mem {k : ℕ} (ω : Fin k → E) : sel G ω ∈ cands G ω :=
  (Classical.choose_spec (exists_sel G ω)).1

theorem sel_card {k : ℕ} (ω : Fin k → E) : ((sel G ω).card : ℝ) = G.opt ω := by
  have := (Classical.choose_spec (exists_sel G ω)).2
  unfold TypeGraph.opt
  exact_mod_cast this.symm

theorem sel_matching {k : ℕ} (ω : Fin k → E) :
    EdmondsMatching65.Polyhedron.IsMatching G.toGraph (sel G ω) :=
  (Finset.mem_filter.mp (sel_mem G ω)).2

theorem sel_sub {k : ℕ} (ω : Fin k → E) : sel G ω ⊆ Finset.univ.image ω :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp (sel_mem G ω)).1

/-- `y_e = P(e ∈ sel ω)`. -/
noncomputable def y (e : E) : ℝ := expect G.m fun ω => if e ∈ sel G ω then (1 : ℝ) else 0

theorem expect_sum {ι : Type*} (s : Finset ι) (k : ℕ) (X : ι → (Fin k → E) → ℝ) :
    expect k (fun ω => ∑ i ∈ s, X i ω) = ∑ i ∈ s, expect k (X i) := by
  unfold expect
  rw [Finset.sum_comm, Finset.sum_div]

theorem expect_mono (k : ℕ) (X Y : (Fin k → E) → ℝ) (h : ∀ ω, X ω ≤ Y ω) :
    expect k X ≤ expect k Y := by
  unfold expect
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (by positivity)

theorem expect_const (G : TypeGraph V E) (k : ℕ) (c : ℝ) : expect (E := E) k (fun _ => c) = c := by
  unfold expect
  have : (0 : ℝ) < Fintype.card E := by have := G.nonempty; exact_mod_cast Fintype.card_pos
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

theorem expect_sub (k : ℕ) (X Y : (Fin k → E) → ℝ) :
    expect k (fun ω => X ω - Y ω) = expect k X - expect k Y := by
  unfold expect; rw [Finset.sum_sub_distrib, sub_div]

theorem expect_avoid (k : ℕ) (T : Finset E) :
    expect k (fun ω : Fin k → E => if ∀ i, ω i ∉ T then (1 : ℝ) else 0) =
      (((Fintype.card E - T.card : ℕ) : ℝ) / Fintype.card E) ^ k := by
  unfold expect
  rw [Finset.sum_boole, div_pow]
  congr 1
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun _ (e : E) => e ∉ T))]
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  congr 1
  rw [Fintype.card_subtype, Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]

theorem sum_y : ∑ e, y G e = G.expOpt := by
  unfold y TypeGraph.expOpt
  rw [← expect_sum]
  congr 1
  funext ω
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, sel_card]

theorem y_nonneg (e : E) : 0 ≤ y G e := by
  have := expect_mono G.m (fun _ => (0 : ℝ)) (fun ω => if e ∈ sel G ω then (1 : ℝ) else 0)
    (fun ω => by split_ifs <;> norm_num)
  rwa [expect_const G] at this

theorem y_le_one (e : E) : y G e ≤ 1 := by
  have := expect_mono G.m (fun ω => if e ∈ sel G ω then (1 : ℝ) else 0) (fun _ => (1 : ℝ))
    (fun ω => by split_ifs <;> norm_num)
  rwa [expect_const G] at this

theorem pointwise (u : V) (S : Finset E) (hS : S ⊆ G.incident u) (ω : Fin G.m → E) :
    ∑ e ∈ S, (if e ∈ sel G ω then (1 : ℝ) else 0) ≤
      1 - (if ∀ i, ω i ∉ S then (1 : ℝ) else 0) := by
  rw [Finset.sum_boole]
  have hle : (S.filter fun e => e ∈ sel G ω).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    by_contra hne
    have hua : u ∈ G.ends a := by
      have := hS ha.1; simp [TypeGraph.incident] at this; exact this
    have hub : u ∈ G.ends b := by
      have := hS hb.1; simp [TypeGraph.incident] at this; exact this
    exact sel_matching G ω a ha.2 b hb.2 hne u hua hub
  split_ifs with h
  · have : (S.filter fun e => e ∈ sel G ω) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e heS hes
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (sel_sub G ω hes)
      exact h i heS
    rw [this]; simp
  · have : ((S.filter fun e => e ∈ sel G ω).card : ℝ) ≤ 1 := by exact_mod_cast hle
    linarith

theorem sum_y_le (u : V) (S : Finset E) (hS : S ⊆ G.incident u) :
    ∑ e ∈ S, y G e ≤ 1 - (((G.m - S.card : ℕ) : ℝ) / G.m) ^ G.m := by
  unfold y
  rw [← expect_sum]
  have h := expect_mono G.m _ _ (pointwise G u S hS)
  rw [expect_sub, expect_const G, expect_avoid] at h
  exact h

theorem feasible (δ : ℝ) (hδ : 0 < δ) (hm : 16 / (G.m : ℝ) ≤ δ) :
    G.IsLPFeasible (fun e => y G e / (1 + δ)) := by
  have hm1 : 1 ≤ G.m := by have := G.nonempty; exact Fintype.card_pos
  have h1δ : (0 : ℝ) < 1 + δ := by linarith
  refine ⟨fun u S hS => ?_, fun e => ⟨div_nonneg (y_nonneg G e) h1δ.le, ?_⟩⟩
  · rw [← Finset.sum_div, div_le_iff₀ h1δ]
    have hScard : S.card ≤ G.m := Finset.card_le_univ S
    have h1 := sum_y_le G u S hS
    have h2 := num_main G.m S.card hm1 hScard
    have h3 : 0 ≤ 1 - Real.exp (-(S.card : ℝ)) := by
      rw [sub_nonneg]; exact Real.exp_le_one_iff.mpr (by simp)
    have h4 : (1 + 16 / (G.m : ℝ)) * (1 - Real.exp (-(S.card : ℝ))) ≤
        (1 + δ) * (1 - Real.exp (-(S.card : ℝ))) := mul_le_mul_of_nonneg_right (by linarith) h3
    linarith
  · rw [div_le_one h1δ]; have := y_le_one G e; linarith

theorem LPstar_ge (δ : ℝ) (hδ : 0 < δ) (hm : 16 / (G.m : ℝ) ≤ δ) :
    G.expOpt / (1 + δ) ≤ G.LPstar := by
  unfold TypeGraph.LPstar
  apply le_csSup
  · refine ⟨Fintype.card E, ?_⟩
    rintro t ⟨x, hx, rfl⟩
    calc ∑ e, x e ≤ ∑ _e : E, (1 : ℝ) := Finset.sum_le_sum fun e _ => (hx.2 e).2
      _ = Fintype.card E := by simp
  · refine ⟨fun e => y G e / (1 + δ), feasible G δ hδ hm, ?_⟩
    rw [← Finset.sum_div, sum_y]

end L21
end KIIDEdgeMatch

open KIIDEdgeMatch Classical in
theorem solution :
    ∀ δ : ℝ, 0 < δ → ∃ M₀ : ℕ, ∀ (V E : Type u) [Fintype V] [Fintype E] (G : TypeGraph V E),
      M₀ ≤ G.m → G.expOpt ≤ (1 + δ) * G.LPstar := by
  intro δ hδ
  refine ⟨⌈16 / δ⌉₊ + 1, ?_⟩
  intro V E _ _ G hm
  have hmR : (⌈16 / δ⌉₊ : ℝ) + 1 ≤ G.m := by exact_mod_cast hm
  have hc := Nat.le_ceil (16 / δ)
  have hm0 : (0 : ℝ) < G.m := by
    have : (0 : ℝ) ≤ ⌈16 / δ⌉₊ := Nat.cast_nonneg _
    linarith
  have h16 : 16 / (G.m : ℝ) ≤ δ := by
    rw [div_le_iff₀ hm0]
    have : 16 / δ ≤ G.m := by linarith
    rw [div_le_iff₀ hδ] at this; linarith
  have h := L21.LPstar_ge G δ hδ h16
  rw [div_le_iff₀ (by linarith)] at h
  linarith
