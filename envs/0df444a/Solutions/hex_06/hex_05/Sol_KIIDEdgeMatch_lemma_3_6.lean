-- Prove2me | solution 1 for KIIDEdgeMatch.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:57:16.851782+00:00
-- url     : https://prove2.me/submissions/068935c4-d334-4161-bff4-54a670265341

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation
import Theorems.hex_18.hex_fb.Thm_KIIDEdgeMatch_lemma_3_7

namespace KIIDEdgeMatch
open Classical
/-! ### Expectations over arrival lists -/
namespace ExpL
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem cardE_pos (G : TypeGraph V E) : 0 < Fintype.card E := by
  have := G.nonempty; exact Fintype.card_pos

theorem expectList_zero (X : List E → ℝ) : G.expectList 0 X = X [] := by
  simp [TypeGraph.expectList, expect]

theorem expectList_succ (k : ℕ) (X : List E → ℝ) :
    G.expectList (k + 1) X =
      (1 / (Fintype.card E : ℝ)) * ∑ e : E, G.expectList k (fun K => X (e :: K)) := by
  unfold TypeGraph.expectList expect
  rw [← (Fin.consEquiv fun _ => E).sum_comp, Fintype.sum_prod_type]
  have : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast (cardE_pos G).ne'
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  rw [pow_succ]
  have key : ∀ a : ℝ, a / ((Fintype.card E : ℝ) ^ k * Fintype.card E) =
      1 / (Fintype.card E : ℝ) * (a / (Fintype.card E : ℝ) ^ k) := by
    intro a; field_simp
  rw [← Finset.sum_div]
  exact key _

theorem expectList_const (k : ℕ) (c : ℝ) : G.expectList k (fun _ => c) = c := by
  unfold TypeGraph.expectList expect
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  have : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast (cardE_pos G).ne'
  push_cast
  field_simp

theorem expectList_add (k : ℕ) (X Y : List E → ℝ) :
    G.expectList k (fun K => X K + Y K) = G.expectList k X + G.expectList k Y := by
  unfold TypeGraph.expectList expect; rw [Finset.sum_add_distrib, add_div]

theorem expectList_sub (k : ℕ) (X Y : List E → ℝ) :
    G.expectList k (fun K => X K - Y K) = G.expectList k X - G.expectList k Y := by
  unfold TypeGraph.expectList expect; rw [Finset.sum_sub_distrib, sub_div]

theorem expectList_mul_const (k : ℕ) (c : ℝ) (X : List E → ℝ) :
    G.expectList k (fun K => c * X K) = c * G.expectList k X := by
  unfold TypeGraph.expectList expect; rw [← Finset.mul_sum, mul_div_assoc]

theorem expectList_sum {ι : Type*} (s : Finset ι) (k : ℕ) (X : ι → List E → ℝ) :
    G.expectList k (fun K => ∑ i ∈ s, X i K) = ∑ i ∈ s, G.expectList k (X i) := by
  unfold TypeGraph.expectList expect
  rw [Finset.sum_comm, Finset.sum_div]

theorem expectList_mono (k : ℕ) (X Y : List E → ℝ) (h : ∀ K, K.length = k → X K ≤ Y K) :
    G.expectList k X ≤ G.expectList k Y := by
  unfold TypeGraph.expectList expect
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h _ (List.length_ofFn)) (by positivity)

theorem expectList_congr (k : ℕ) (X Y : List E → ℝ) (h : ∀ K, K.length = k → X K = Y K) :
    G.expectList k X = G.expectList k Y :=
  le_antisymm (expectList_mono G k X Y fun K hK => (h K hK).le)
    (expectList_mono G k Y X fun K hK => (h K hK).ge)

theorem expectList_nonneg (k : ℕ) (X : List E → ℝ) (h : ∀ K, K.length = k → 0 ≤ X K) :
    0 ≤ G.expectList k X := by
  have := expectList_mono G k (fun _ => 0) X h
  rwa [expectList_const] at this

theorem expectList_append (r : ℕ) : ∀ (s : ℕ) (F : List E → ℝ),
    G.expectList (r + s) F = G.expectList r (fun K1 => G.expectList s (fun K2 => F (K1 ++ K2))) := by
  induction r with
  | zero => intro s F; simp [expectList_zero]
  | succ r ih =>
    intro s F
    rw [show r + 1 + s = (r + s) + 1 by omega, expectList_succ, expectList_succ]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ih]
    rfl

theorem expectList_comm (r s : ℕ) (H : List E → List E → ℝ) :
    G.expectList r (fun K1 => G.expectList s (fun K2 => H K1 K2)) =
      G.expectList s (fun K2 => G.expectList r (fun K1 => H K1 K2)) := by
  unfold TypeGraph.expectList expect
  simp only [Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [div_div, div_div, mul_comm ((Fintype.card E : ℝ) ^ s)]

/-- probability that none of the arrivals lies in `T` -/
theorem expectList_avoid (k : ℕ) (T : Finset E) :
    G.expectList k (fun K => if ∀ f ∈ T, f ∉ K then (1 : ℝ) else 0) =
      (((Fintype.card E - T.card : ℕ) : ℝ) / Fintype.card E) ^ k := by
  unfold TypeGraph.expectList expect
  have hiff : ∀ ω : Fin k → E, (∀ f ∈ T, f ∉ List.ofFn ω) ↔ ∀ i, ω i ∉ T := by
    intro ω
    simp only [List.mem_ofFn]
    constructor
    · intro h i hi; exact h _ hi ⟨i, rfl⟩
    · rintro h f hf ⟨i, rfl⟩; exact h i hf
  simp_rw [hiff]
  rw [Finset.sum_boole, div_pow]
  congr 1
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun _ (e : E) => e ∉ T))]
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  congr 1
  rw [Fintype.card_subtype, Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
end ExpL
namespace LPc

set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem exists_mem_ends (e : E) : ∃ v, v ∈ G.ends e := by
  induction G.ends e using Sym2.ind with
  | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩

/-- `runFrom` keeps a matching a matching. -/
theorem runFrom_matching (allowed : ℕ → E → Prop) (X : Set V) :
    ∀ (K : List E) (k : ℕ) (S : Finset E), EdmondsMatching65.Polyhedron.IsMatching G.toGraph S →
      EdmondsMatching65.Polyhedron.IsMatching G.toGraph (G.runFrom allowed X k K S) := by
  intro K
  induction K with
  | nil => intro k S hS; simpa [TypeGraph.runFrom] using hS
  | cons e K ih =>
    intro k S hS
    simp only [TypeGraph.runFrom]
    apply ih
    split_ifs with h
    · have hfree := h.2
      intro a ha b hb hab v hva hvb
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact hab rfl
      · exact (hfree v hva).2 ⟨b, hb, hvb⟩
      · exact (hfree v hvb).2 ⟨a, ha, hva⟩
      · exact hS a ha b hb hab v hva hvb
    · exact hS

theorem greedy_matching (K : List E) :
    EdmondsMatching65.Polyhedron.IsMatching G.toGraph (G.greedySet ∅ K) :=
  runFrom_matching G _ _ K 1 ∅ (by simp [EdmondsMatching65.Polyhedron.IsMatching])

/-- The finset of vertices covered by `S`. -/
noncomputable def vset (S : Finset E) : Finset V := Finset.univ.filter fun v => v ∈ G.verts S

theorem vset_eq (S : Finset E) : vset G S = S.biUnion fun e => (G.ends e).toFinset := by
  ext v
  simp only [vset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Sym2.mem_toFinset]
  rfl

theorem card_ends (e : E) : (G.ends e).toFinset.card = 2 :=
  Sym2.card_toFinset_of_not_isDiag _ (G.loopless e)

theorem card_vset (S : Finset E) (hS : EdmondsMatching65.Polyhedron.IsMatching G.toGraph S) :
    (vset G S).card = 2 * S.card := by
  rw [vset_eq, Finset.card_biUnion]
  · simp [card_ends, mul_comm]
  · intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro v hva hvb
    rw [Sym2.mem_toFinset] at hva hvb
    exact hS a ha b hb hab v hva hvb

/-- Double counting: if all endpoints of the edges of `F` lie in `U`, then
`∑_{u ∈ U} ∑_{e ∈ F, u ∈ e} x_e = 2 ∑_{e ∈ F} x_e`. -/
theorem double_count (F : Finset E) (U : Finset V) (hFU : ∀ e ∈ F, ∀ v ∈ G.ends e, v ∈ U)
    (x : E → ℝ) :
    ∑ u ∈ U, ∑ e ∈ F.filter (fun e => u ∈ G.ends e), x e = 2 * ∑ e ∈ F, x e := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : U.filter (fun u => u ∈ G.ends e) = (G.ends e).toFinset := by
    ext v
    simp only [Finset.mem_filter, Sym2.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hFU e he v h, h⟩⟩
  rw [this, card_ends]; push_cast; ring

/-- Edges touching `W`: `∑_{e meets W} x_e ≤ ∑_{u ∈ W} ∑_{e ∋ u} x_e`. -/
theorem touch_le (W : Finset V) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) (T : Finset E)
    (hT : ∀ e ∈ T, ∃ v ∈ G.ends e, v ∈ W) :
    ∑ e ∈ T, x e ≤ ∑ u ∈ W, ∑ e ∈ G.incident u, x e := by
  simp only [TypeGraph.incident]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  calc ∑ e ∈ T, x e ≤ ∑ e : E, (if e ∈ T then x e else 0) := by
        rw [← Finset.sum_filter]; simp
    _ ≤ ∑ e : E, ∑ u ∈ W, if u ∈ G.ends e then x e else 0 := by
        refine Finset.sum_le_sum fun e _ => ?_
        split_ifs with h
        · obtain ⟨v, hv, hvW⟩ := hT e h
          rw [← Finset.sum_filter]
          have hsub : ({v} : Finset V) ⊆ W.filter (fun u => u ∈ G.ends e) := by
            intro u hu; rw [Finset.mem_singleton] at hu; subst hu
            exact Finset.mem_filter.mpr ⟨hvW, hv⟩
          calc x e = ∑ u ∈ ({v} : Finset V), x e := by simp
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hx e)
        · exact Finset.sum_nonneg fun u _ => by split_ifs <;> simp [hx e]

theorem xu_le_one (x : E → ℝ) (hx : G.IsLPFeasible x) (u : V) :
    ∑ e ∈ G.incident u, x e ≤ 1 := by
  have := hx.1 u (G.incident u) le_rfl
  have : 0 < Real.exp (-((G.incident u).card : ℝ)) := Real.exp_pos _
  linarith

noncomputable def aff (a b : ℝ) : ℝ →ᵃ[ℝ] ℝ where
  toFun x := a * x + b
  linear := a • LinearMap.id
  map_vadd' p v := by simp [vadd_eq_add]; ring

theorem aff_apply (a b x : ℝ) : aff a b x = a * x + b := rfl

theorem concave_one_sub_exp_neg : ConcaveOn ℝ Set.univ (fun x : ℝ => 1 - Real.exp (-x)) := by
  have h1 : ConvexOn ℝ Set.univ (fun x : ℝ => Real.exp (-x)) := by
    have := convexOn_exp.comp_affineMap (aff (-1) 0)
    simpa [Function.comp_def, aff_apply] using this
  have h2 := h1.neg
  have h3 := h2.add (concaveOn_const (c := (1 : ℝ)) convex_univ)
  refine h3.congr ?_
  intro x _; simp; ring

/-- Claim 3.4 over a finset: `∑_{u∈U} (1 − e^{−f_u}) ≤ |U|(1 − e^{−(∑ f)/|U|})`. -/
theorem claim34_finset {ι : Type*} (U : Finset ι) (hU : U.Nonempty) (f : ι → ℝ) :
    ∑ u ∈ U, (1 - Real.exp (-f u)) ≤ (U.card : ℝ) * (1 - Real.exp (-((∑ u ∈ U, f u) / U.card))) := by
  have hc : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have h := concave_one_sub_exp_neg.le_map_sum (t := U) (w := fun _ => 1 / (U.card : ℝ))
    (p := f) (fun _ _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  have h2 : 1 / (U.card : ℝ) * ∑ i ∈ U, f i = (∑ u ∈ U, f u) / U.card := by ring
  rw [h2] at h
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hc] at h
  linarith

/-- The LP value is approached by feasible solutions. -/
theorem exists_near (η : ℝ) (hη : 0 < η) :
    ∃ x : E → ℝ, G.IsLPFeasible x ∧ G.LPstar - η < ∑ e, x e := by
  have hne : {t : ℝ | ∃ x : E → ℝ, G.IsLPFeasible x ∧ t = ∑ e, x e}.Nonempty := by
    refine ⟨0, fun _ => 0, ⟨fun u S _ => ?_, fun e => ⟨le_rfl, zero_le_one⟩⟩, by simp⟩
    simp only [Finset.sum_const_zero, sub_nonneg]
    exact Real.exp_le_one_iff.mpr (by simp)
  obtain ⟨t, ⟨x, hx, rfl⟩, ht⟩ := exists_lt_of_lt_csSup hne (by linarith : G.LPstar - η < G.LPstar)
  exact ⟨x, hx, ht⟩

theorem nu_pos : 1 ≤ G.nu := by
  obtain ⟨e⟩ := G.nonempty
  have hm : EdmondsMatching65.Polyhedron.IsMatching G.toGraph {e} := by
    intro a ha b hb hab; simp at ha hb; subst ha; subst hb; exact absurd rfl hab
  have : ({e} : Finset E).card ≤ G.nu := by
    unfold TypeGraph.nu
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
  simpa using this

theorem card_le_nu (S : Finset E) (hS : EdmondsMatching65.Polyhedron.IsMatching G.toGraph S) :
    S.card ≤ G.nu := by
  unfold TypeGraph.nu
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)

/-- With a perfect matching, `|V| = 2ν`. -/
theorem card_V_pm (hPM : G.HasPerfectMatching) : Fintype.card V = 2 * G.nu := by
  obtain ⟨P, hP, hcov⟩ := hPM
  have h1 : vset G P = Finset.univ := by
    ext v; simp [vset, hcov v]
  have h2 := card_vset G P hP
  rw [h1, Finset.card_univ] at h2
  have hle : Fintype.card V ≤ 2 * G.nu := by rw [h2]; have := card_le_nu G P hP; omega
  have hge : 2 * G.nu ≤ Fintype.card V := by
    unfold TypeGraph.nu
    obtain ⟨Q, hQ, hQeq⟩ := Finset.exists_mem_eq_sup
      ((Finset.univ : Finset (Finset E)).filter (EdmondsMatching65.Polyhedron.IsMatching G.toGraph))
      ⟨∅, by simp [EdmondsMatching65.Polyhedron.IsMatching]⟩ Finset.card
    rw [hQeq, ← card_vset G Q (Finset.mem_filter.mp hQ).2]
    exact Finset.card_le_univ _
  omega

end LPc
namespace Cvx
open LPc

theorem convex_claim35 (c₁ c₂ : ℝ) (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    ConvexOn ℝ (Set.Icc 0 c₁) fun x => (c₁ - x) * Real.log ((c₁ - x) / (c₂ + x)) := by
  have hA : ConvexOn ℝ (Set.Icc 0 c₁) fun x => (c₁ - x) * Real.log (c₁ - x) := by
    have := Real.convexOn_mul_log.comp_affineMap (aff (-1) c₁)
    refine (this.subset ?_ (convex_Icc 0 c₁)).congr ?_
    · intro x hx; simp only [Set.mem_preimage, aff_apply, Set.mem_Ici]; linarith [hx.2]
    · intro x _; simp [aff_apply]; ring_nf
  have hB : ConvexOn ℝ (Set.Icc 0 c₁) fun x => (c₂ + x) * Real.log (c₂ + x) := by
    have := Real.convexOn_mul_log.comp_affineMap (aff 1 c₂)
    refine (this.subset ?_ (convex_Icc 0 c₁)).congr ?_
    · intro x hx; simp only [Set.mem_preimage, aff_apply, Set.mem_Ici]; linarith [hx.1]
    · intro x _; simp [aff_apply]; ring_nf
  have hC : ConvexOn ℝ (Set.Icc 0 c₁) fun x => -((c₁ + c₂) * Real.log (c₂ + x)) := by
    have := (strictConcaveOn_log_Ioi.concaveOn.comp_affineMap (aff 1 c₂))
    have h' := (this.subset (s := Set.Icc 0 c₁) ?_ (convex_Icc 0 c₁)).smul (c := c₁ + c₂) (by linarith)
    · refine h'.neg.congr ?_
      intro x _; simp [aff_apply, add_comm]
    · intro x hx; simp only [Set.mem_preimage, aff_apply, Set.mem_Ioi]; linarith [hx.1]
  refine ((hA.add hB).add hC).congr ?_
  intro x hx
  have hx2 : 0 < c₂ + x := by linarith [hx.1]
  rcases eq_or_lt_of_le hx.2 with h | h
  · subst h; simp; ring
  · have hx1 : 0 < c₁ - x := by linarith
    simp only [Pi.add_apply]
    rw [Real.log_div hx1.ne' hx2.ne']
    ring

end Cvx
end KIIDEdgeMatch

open KIIDEdgeMatch Classical in
theorem solution {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)
    (hPM : G.HasPerfectMatching) (ϵ : ℝ) (hϵ : 0 < ϵ) (hLP : (1 - ϵ) * G.nu ≤ G.LPstar) (k : ℕ) :
    ((G.nu : ℝ) - G.expectList k (fun K => (G.gCount K : ℝ))) *
        Real.log (((G.nu : ℝ) - G.expectList k (fun K => (G.gCount K : ℝ))) /
          (ϵ * G.nu + G.expectList k (fun K => (G.gCount K : ℝ)))) ≤
      G.expectList k (fun K => ((G.freeEdges K).card : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ (G.nu : ℝ) := by exact_mod_cast LPc.nu_pos G
  have hconv := Cvx.convex_claim35 (G.nu : ℝ) (ϵ * G.nu) (by linarith) (by positivity)
  have hc : (0 : ℝ) < (Fintype.card E : ℝ) ^ k := by
    have := ExpL.cardE_pos G; positivity
  have hJ := hconv.map_sum_le (t := Finset.univ) (w := fun _ => 1 / ((Fintype.card E : ℝ) ^ k))
    (p := fun ω : Fin k → E => (G.gCount (List.ofFn ω) : ℝ)) (fun _ _ => by positivity)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp)
    (fun ω _ => ⟨Nat.cast_nonneg _, by
      exact_mod_cast LPc.card_le_nu G _ (LPc.greedy_matching G (List.ofFn ω))⟩)
  simp only [smul_eq_mul] at hJ
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hJ
  unfold TypeGraph.expectList expect
  have h1 : (∑ ω : Fin k → E, (G.gCount (List.ofFn ω) : ℝ)) / (Fintype.card E : ℝ) ^ k =
      1 / (Fintype.card E : ℝ) ^ k * ∑ ω : Fin k → E, (G.gCount (List.ofFn ω) : ℝ) := by ring
  rw [h1]
  refine hJ.trans ?_
  have h2 : (∑ ω : Fin k → E, ((G.freeEdges (List.ofFn ω)).card : ℝ)) / (Fintype.card E : ℝ) ^ k =
      1 / (Fintype.card E : ℝ) ^ k * ∑ ω : Fin k → E, ((G.freeEdges (List.ofFn ω)).card : ℝ) := by ring
  rw [h2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun ω _ => lemma_3_7 G hPM ϵ hϵ hLP (List.ofFn ω)
