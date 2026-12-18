-- Prove2me | solution 1 for KIIDEdgeMatch.lemma_3_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:09:10.807407+00:00
-- url     : https://prove2.me/submissions/9a1c4e5b-42fe-4862-8a7d-70bbd4281076

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation
import Theorems.hex_7c.hex_95.Thm_KIIDEdgeMatch_lemma_3_14

namespace KIIDEdgeMatch
open Classical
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
namespace Comb

set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem nu_le_card (M : Finset E) (hM : G.IsMaxMatching M) : G.nu ≤ M.card := by
  unfold TypeGraph.nu
  refine Finset.sup_le fun M' hM' => ?_
  have := hM.2 M' (Finset.mem_filter.mp hM').2
  simpa using this

theorem card_M (M : Finset E) (hM : G.IsMaxMatching M) : M.card = G.nu :=
  le_antisymm (LPc.card_le_nu G M hM.1) (nu_le_card G M hM)

theorem FM_ge (M : Finset E) (hM : G.IsMaxMatching M) (K : List E) :
    (G.nu : ℝ) - 2 * (G.gCount K : ℝ) ≤ ((G.freeEdges K ∩ M).card : ℝ) := by
  set S := G.greedySet ∅ K with hSdef
  have hSm := LPc.greedy_matching G K
  set Mt := LPc.vset G S with hMtdef
  have hMt : Mt.card = 2 * S.card := LPc.card_vset G S hSm
  have h1 := LPc.touch_le G Mt (fun e => if e ∈ M then (1 : ℝ) else 0)
    (fun e => by split_ifs <;> norm_num) (M \ G.freeEdges K) (by
      intro e he
      rw [Finset.mem_sdiff] at he
      simp only [TypeGraph.freeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have := he.2
      push_neg at this
      obtain ⟨v, hv, hvS⟩ := this
      exact ⟨v, hv, by simp only [hMtdef, LPc.vset, Finset.mem_filter, Finset.mem_univ, true_and]; exact hvS⟩)
  have h2 : ∑ e ∈ M \ G.freeEdges K, (if e ∈ M then (1 : ℝ) else 0) =
      ((M \ G.freeEdges K).card : ℝ) := by
    rw [Finset.sum_congr rfl (fun e he => if_pos (Finset.mem_sdiff.mp he).1)]
    simp
  have h3 : ∀ u ∈ Mt, ∑ e ∈ G.incident u, (if e ∈ M then (1 : ℝ) else 0) ≤ 1 := by
    intro u _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : ((G.incident u).filter (fun e => e ∈ M)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [TypeGraph.incident, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      by_contra hab
      exact hM.1 a ha.2 b hb.2 hab u ha.1 hb.1
    exact_mod_cast this
  have h4 : ∑ u ∈ Mt, ∑ e ∈ G.incident u, (if e ∈ M then (1 : ℝ) else 0) ≤ Mt.card := by
    have := Finset.sum_le_sum h3
    simpa using this
  rw [h2] at h1
  have h5 := Finset.card_sdiff_add_card_inter M (G.freeEdges K)
  have h6 : ((M \ G.freeEdges K).card : ℝ) + ((M ∩ G.freeEdges K).card : ℝ) = M.card := by
    exact_mod_cast h5
  rw [Finset.inter_comm] at h6
  have hMc : (M.card : ℝ) = G.nu := by exact_mod_cast card_M G M hM
  have hMtR : (Mt.card : ℝ) = 2 * (S.card : ℝ) := by exact_mod_cast hMt
  have hg : (G.gCount K : ℝ) = S.card := rfl
  linarith

theorem part (M : Finset E) (e : E) : e ∈ G.Ehat M \ M ↔ e ∉ G.Ebar M ∪ M := by
  simp only [Finset.mem_sdiff, Finset.mem_union, TypeGraph.Ebar, Finset.mem_univ, true_and]
  tauto

theorem g_le_w (M : Finset E) (ρ : ℝ) (hρ : 0 ≤ ρ) (K : List E) :
    (G.gCount K : ℝ) ≤ G.w M ρ K := by
  unfold TypeGraph.w TypeGraph.gHat TypeGraph.gBar TypeGraph.gCount
  set S := G.greedySet ∅ K
  have h1 : S ∩ (G.Ebar M ∪ M) = S \ (G.Ehat M \ M) := by
    ext e
    constructor
    · intro h
      rw [Finset.mem_inter] at h
      rw [Finset.mem_sdiff]
      exact ⟨h.1, fun h' => (part G M e).mp h' h.2⟩
    · intro h
      rw [Finset.mem_sdiff] at h
      rw [Finset.mem_inter]
      refine ⟨h.1, ?_⟩
      by_contra hc
      exact h.2 ((part G M e).mpr hc)
  rw [h1]
  have h2 := Finset.card_sdiff_add_card_inter S (G.Ehat M \ M)
  have h3 : ((S \ (G.Ehat M \ M)).card : ℝ) + ((S ∩ (G.Ehat M \ M)).card : ℝ) = S.card := by
    exact_mod_cast h2
  have he : 1 ≤ Real.exp ρ := Real.one_le_exp hρ
  have h0 : (0 : ℝ) ≤ ((S \ (G.Ehat M \ M)).card : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem notF_le (x : E → ℝ) (hx : G.IsLPFeasible x) (K : List E) :
    ∑ e ∈ Finset.univ \ G.freeEdges K, x e ≤ 2 * (G.gCount K : ℝ) := by
  set S := G.greedySet ∅ K with hSdef
  have hSm := LPc.greedy_matching G K
  set Mt := LPc.vset G S with hMtdef
  have hMt : Mt.card = 2 * S.card := LPc.card_vset G S hSm
  have h1 := LPc.touch_le G Mt x (fun e => (hx.2 e).1) (Finset.univ \ G.freeEdges K) (by
    intro e he
    simp only [TypeGraph.freeEdges, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_filter] at he
    push_neg at he
    obtain ⟨v, hv, hvS⟩ := he
    exact ⟨v, hv, by simp only [hMtdef, LPc.vset, Finset.mem_filter, Finset.mem_univ, true_and]; exact hvS⟩)
  have h2 : ∑ u ∈ Mt, ∑ e ∈ G.incident u, x e ≤ ∑ _u ∈ Mt, (1 : ℝ) :=
    Finset.sum_le_sum fun u _ => LPc.xu_le_one G x hx u
  rw [Finset.sum_const, hMt, nsmul_eq_mul, mul_one] at h2
  push_cast at h2
  have hg : (G.gCount K : ℝ) = S.card := rfl
  linarith

end Comb
namespace L310

set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem M_sub_Ehat (M : Finset E) : M ⊆ G.Ehat M := by
  intro e he
  unfold TypeGraph.Ehat
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, fun v hv => ⟨e, he, hv⟩⟩

/-- `Δ = |F ∩ Ê| + e^ρ |F ∩ Ē| + (e^ρ − 1)|F ∩ M*|`. -/
theorem Delta_eq (M : Finset E) (ρ : ℝ) (K : List E) :
    G.Delta M ρ K = ((G.freeEdges K ∩ G.Ehat M).card : ℝ) +
      Real.exp ρ * ((G.freeEdges K ∩ G.Ebar M).card : ℝ) +
        (Real.exp ρ - 1) * ((G.freeEdges K ∩ M).card : ℝ) := by
  unfold TypeGraph.Delta TypeGraph.freeHat TypeGraph.freeBar
  set F := G.freeEdges K
  have hsub := M_sub_Ehat G M
  have h1 : F ∩ G.Ehat M = (F ∩ (G.Ehat M \ M)) ∪ (F ∩ M) := by
    ext e; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hF, hE⟩; by_cases hm : e ∈ M
      · exact Or.inr ⟨hF, hm⟩
      · exact Or.inl ⟨hF, hE, hm⟩
    · rintro (⟨hF, hE, _⟩ | ⟨hF, hm⟩)
      · exact ⟨hF, hE⟩
      · exact ⟨hF, hsub hm⟩
  have hd1 : Disjoint (F ∩ (G.Ehat M \ M)) (F ∩ M) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2
  have hc1 := Finset.card_union_of_disjoint hd1
  rw [← h1] at hc1
  have h2 : F ∩ (G.Ebar M ∪ M) = (F ∩ G.Ebar M) ∪ (F ∩ M) := Finset.inter_union_distrib_left _ _ _
  have hd2 : Disjoint (F ∩ G.Ebar M) (F ∩ M) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have he1 := (Finset.mem_inter.mp h1).2
    have he2 := hsub (Finset.mem_inter.mp h2).2
    simp only [TypeGraph.Ebar, Finset.mem_sdiff] at he1
    exact he1.2 he2
  have hc2 := Finset.card_union_of_disjoint hd2
  rw [← h2] at hc2
  rw [hc2]
  have : ((F ∩ (G.Ehat M \ M)).card : ℝ) = ((F ∩ G.Ehat M).card : ℝ) - ((F ∩ M).card : ℝ) := by
    rw [hc1]; push_cast; ring
  rw [this]; push_cast; ring

theorem le_one_add_log (a K : ℝ) (hK : 0 < K) : 1 + Real.log K ≤ a + K * Real.exp (-a) := by
  have h := Real.add_one_le_exp (Real.log K - a)
  rw [Real.exp_sub, Real.exp_log hK] at h
  have : K / Real.exp a = K * Real.exp (-a) := by rw [Real.exp_neg, div_eq_mul_inv]
  linarith

theorem main (ϵ : ℝ) (hLP : (1 - ϵ) * G.nu ≤ G.LPstar) (ρ : ℝ) (hρ₀ : 0 ≤ ρ)
    (ϵ' : ℝ) (M : Finset E) (hM : G.IsMaxMatching M) (K : List E)
    (hw : G.w M ρ K ≤ ϵ' * G.nu) :
    cConst ρ ϵ ϵ' * G.nu ≤ G.Delta M ρ K := by
  have hn : (0 : ℝ) < G.nu := by have := LPc.nu_pos G; exact_mod_cast this
  have hκ : 1 ≤ Real.exp ρ := Real.one_le_exp hρ₀
  have he2 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have hg := Comb.g_le_w G M ρ hρ₀ K
  have hFM := Comb.FM_ge G M hM K
  rw [Delta_eq G M ρ K]
  set A := ((G.freeEdges K ∩ G.Ehat M).card : ℝ)
  set B := ((G.freeEdges K ∩ G.Ebar M).card : ℝ)
  set C := ((G.freeEdges K ∩ M).card : ℝ)
  set n := (G.nu : ℝ)
  set κ := Real.exp ρ with hκdef
  set e1 := Real.exp 1 with he1def
  have hne : e1 - 1 ≠ 0 := by linarith
  set g := (G.gCount K : ℝ)
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  set Kc := e1 * (2 * κ - 1) / (e1 - 1) with hKcdef
  have hKc : 0 < Kc := by apply div_pos; nlinarith; linarith
  apply le_of_forall_pos_le_add
  intro η' hη'
  obtain ⟨x, hx, hxs⟩ := LPc.exists_near G (η' / Kc) (div_pos hη' hKc)
  have h314 := lemma_3_14 G M hM x hx K
  have hnot := Comb.notF_le G x hx K
  have hsplit : ∑ e ∈ Finset.univ \ G.freeEdges K, x e + ∑ e ∈ G.freeEdges K, x e = ∑ e, x e :=
    Finset.sum_sdiff (Finset.subset_univ _)
  set a := (2 * A + B) / (2 * n) with hadef
  -- inequality (10)/(11)
  have h10 : (1 - ϵ) * n - η' / Kc ≤ 2 * (ϵ' * n) + n * (1 - Real.exp (-a)) + (1 - 1 / e1) * B / 2 := by
    have : g ≤ ϵ' * n := le_trans hg hw
    linarith
  have hs : 0 < 1 - 1 / e1 := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  -- (κ - 1/2) B = Kc * ((1 - 1/e) B / 2)
  have hKB : (κ - 1 / 2) * B = Kc * ((1 - 1 / e1) * B / 2) := by
    rw [hKcdef]; field_simp
  have hlow : Kc * (n * Real.exp (-a) - ϵ * n - 2 * ϵ' * n - η' / Kc) ≤ (κ - 1 / 2) * B := by
    rw [hKB]
    apply mul_le_mul_of_nonneg_left _ hKc.le
    linarith
  have hA : A = a * n - B / 2 := by rw [hadef]; field_simp; ring
  have hmin := le_one_add_log a Kc hKc
  have hlog : Real.log Kc = 1 + Real.log ((2 * κ - 1) / (e1 - 1)) := by
    rw [hKcdef, mul_div_assoc, Real.log_mul (by linarith) (by apply ne_of_gt; apply div_pos <;> linarith),
      Real.log_exp]
  have hc : cConst ρ ϵ ϵ' = 1 + Real.log Kc - Kc * (ϵ + 2 * ϵ') + (κ - 1) * (1 - 2 * ϵ') := by
    unfold cConst
    rw [← hκdef, ← he1def, hlog, hKcdef]
    field_simp
    ring
  have hKη : Kc * (η' / Kc) = η' := by field_simp
  have hC : (κ - 1) * (n - 2 * (ϵ' * n)) ≤ (κ - 1) * C := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have : g ≤ ϵ' * n := le_trans hg hw
    linarith
  rw [hc, hA]
  have hmn : n * (1 + Real.log Kc) ≤ n * (a + Kc * Real.exp (-a)) := mul_le_mul_of_nonneg_left hmin hn.le
  nlinarith

end L310

end KIIDEdgeMatch

open KIIDEdgeMatch Classical in
theorem solution {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E) (ϵ : ℝ)
    (hϵ : 0 < ϵ) (hLP : (1 - ϵ) * G.nu ≤ G.LPstar) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (ϵ' : ℝ) (M : Finset E) (hM : G.IsMaxMatching M) (K : List E)
    (hw : G.w M ρ K ≤ ϵ' * G.nu) :
    cConst ρ ϵ ϵ' * G.nu ≤ G.Delta M ρ K :=
  L310.main G ϵ hLP ρ hρ₀ ϵ' M hM K hw
