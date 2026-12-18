-- Prove2me | solution 1 for KIIDEdgeMatch.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:56:13.920664+00:00
-- url     : https://prove2.me/submissions/342dc086-4bc6-4dde-aeb4-a2f512c814f4

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation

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
namespace L37

set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

/-- Lemma 3.7 in the form `(n - g) e^{-|F|/(n-g)} ≤ ϵ n + g` (for `g < n`). -/
theorem key (hPM : G.HasPerfectMatching) (ϵ : ℝ) (hLP : (1 - ϵ) * G.nu ≤ G.LPstar)
    (K : List E) (hlt : (G.greedySet ∅ K).card < G.nu) :
    ((G.nu : ℝ) - (G.greedySet ∅ K).card) *
        Real.exp (-(((G.freeEdges K).card : ℝ) / ((G.nu : ℝ) - (G.greedySet ∅ K).card))) ≤
      ϵ * G.nu + (G.greedySet ∅ K).card := by
  set S := G.greedySet ∅ K with hSdef
  have hSm := LPc.greedy_matching G K
  have hgn : S.card ≤ G.nu := LPc.card_le_nu G S hSm
  have hV := LPc.card_V_pm G hPM
  set Mt := LPc.vset G S with hMtdef
  have hMt : Mt.card = 2 * S.card := LPc.card_vset G S hSm
  set U := Finset.univ \ Mt with hUdef
  have hU : U.card = 2 * G.nu - 2 * S.card := by
    rw [hUdef, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV, hMt]
  set F := G.freeEdges K with hFdef
  have hFU : ∀ e ∈ F, ∀ v ∈ G.ends e, v ∈ U := by
    intro e he v hv
    simp only [hFdef, TypeGraph.freeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [hUdef, hMtdef, LPc.vset, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
      true_and]
    exact he v hv
  have hUR : (U.card : ℝ) = 2 * (G.nu : ℝ) - 2 * S.card := by
    rw [hU, Nat.cast_sub (by omega)]; push_cast; ring
  have hng : (0 : ℝ) < (G.nu : ℝ) - S.card := by
    have : (S.card : ℝ) < G.nu := by exact_mod_cast hlt
    linarith
  have hUne : U.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < U.card := by rw [hUR]; linarith
    exact_mod_cast this
  apply le_of_forall_pos_le_add
  intro η hη
  obtain ⟨x, hx, hxs⟩ := LPc.exists_near G η hη
  -- lower bound: edges that are not free touch a matched vertex
  have hnotF : ∑ e ∈ Finset.univ \ F, x e ≤ 2 * (S.card : ℝ) := by
    have h1 := LPc.touch_le G Mt x (fun e => (hx.2 e).1) (Finset.univ \ F) (by
      intro e he
      simp only [hFdef, TypeGraph.freeEdges, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_filter] at he
      push_neg at he
      obtain ⟨v, hv, hvS⟩ := he
      exact ⟨v, hv, by simp only [hMtdef, LPc.vset, Finset.mem_filter, Finset.mem_univ, true_and]; exact hvS⟩)
    have h2 : ∑ u ∈ Mt, ∑ e ∈ G.incident u, x e ≤ ∑ _u ∈ Mt, (1 : ℝ) :=
      Finset.sum_le_sum fun u _ => LPc.xu_le_one G x hx u
    rw [Finset.sum_const, hMt, nsmul_eq_mul, mul_one] at h2
    push_cast at h2
    linarith
  have hsplit : ∑ e ∈ Finset.univ \ F, x e + ∑ e ∈ F, x e = ∑ e, x e :=
    Finset.sum_sdiff (Finset.subset_univ F)
  -- upper bound on the free edges
  have hdc1 := LPc.double_count G F U hFU (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hdc1
  have hup : 2 * ∑ e ∈ F, x e ≤
      (U.card : ℝ) * (1 - Real.exp (-((∑ u ∈ U, ((F.filter fun e => u ∈ G.ends e).card : ℝ)) / U.card))) := by
    rw [← LPc.double_count G F U hFU x]
    calc ∑ u ∈ U, ∑ e ∈ F.filter (fun e => u ∈ G.ends e), x e
        ≤ ∑ u ∈ U, (1 - Real.exp (-((F.filter fun e => u ∈ G.ends e).card : ℝ))) := by
          refine Finset.sum_le_sum fun u _ => hx.1 u _ ?_
          intro e he
          simp only [Finset.mem_filter] at he
          simp only [TypeGraph.incident, Finset.mem_filter, Finset.mem_univ, true_and]
          exact he.2
      _ ≤ _ := LPc.claim34_finset U hUne _
  rw [hdc1, hUR] at hup
  have harg : 2 * ((F.card : ℕ) : ℝ) / (2 * (G.nu : ℝ) - 2 * S.card) =
      (F.card : ℝ) / ((G.nu : ℝ) - S.card) := by
    field_simp
  rw [harg] at hup
  nlinarith

end L37

end KIIDEdgeMatch

open KIIDEdgeMatch Classical in
theorem solution {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)
    (hPM : G.HasPerfectMatching) (ϵ : ℝ) (hϵ : 0 < ϵ) (hLP : (1 - ϵ) * G.nu ≤ G.LPstar)
    (K : List E) :
    ((G.nu : ℝ) - G.gCount K) * Real.log (((G.nu : ℝ) - G.gCount K) / (ϵ * G.nu + G.gCount K)) ≤
      ((G.freeEdges K).card : ℝ) := by
  have hg : G.gCount K = (G.greedySet ∅ K).card := rfl
  rw [hg]
  have hgn : (G.greedySet ∅ K).card ≤ G.nu := LPc.card_le_nu G _ (LPc.greedy_matching G K)
  have hn1 := LPc.nu_pos G
  rcases Nat.lt_or_ge (G.greedySet ∅ K).card G.nu with hlt | hge
  · have hk := L37.key G hPM ϵ hLP K hlt
    have hltR : ((G.greedySet ∅ K).card : ℝ) < (G.nu : ℝ) := by exact_mod_cast hlt
    have hn1R : (1 : ℝ) ≤ (G.nu : ℝ) := by exact_mod_cast hn1
    set n : ℝ := (G.nu : ℝ)
    set g : ℝ := ((G.greedySet ∅ K).card : ℝ)
    set f : ℝ := ((G.freeEdges K).card : ℝ)
    have hng : 0 < n - g := by linarith
    have hden : 0 < ϵ * n + g := by
      have : 0 ≤ g := Nat.cast_nonneg _
      nlinarith
    have hlog : Real.log ((n - g) / (ϵ * n + g)) ≤ f / (n - g) := by
      rw [Real.log_le_iff_le_exp (div_pos hng hden), div_le_iff₀ hden]
      have hE := Real.exp_pos (f / (n - g))
      have : (n - g) * Real.exp (-(f / (n - g))) * Real.exp (f / (n - g)) = n - g := by
        rw [mul_assoc, ← Real.exp_add]; simp
      nlinarith
    calc (n - g) * Real.log ((n - g) / (ϵ * n + g)) ≤ (n - g) * (f / (n - g)) :=
          mul_le_mul_of_nonneg_left hlog hng.le
      _ = f := by field_simp
  · have : (G.greedySet ∅ K).card = G.nu := le_antisymm hgn hge
    rw [this]; simp
