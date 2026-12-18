-- Prove2me | Definitions.hex_63.hex_5c.Def_OptCorrEqEFG_P3K_SEMR
-- name    : OptCorrEqEFG_P3K_SEMR
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T04:45:55.077838+00:00
-- url     : https://prove2.me/theorems/635c90cd-48e0-5eaa-a058-5d9d54f008c9
-- title:
--   Theorems 3–4 proof library: relabeling
-- statement:
--   Proof library for Theorems 3 and 4 of the mission (NP-completeness of the Threshold problems for NFCCE, EFCE, EFCCE, AFCE and AFCCE). This unit is one link of a chain of definition units that together hold the formal proof; it contains invariance of the extensive-form semantics (paths, histories, reach, utilities) under relabeling of the nodes.
-- source:
--   Cheval, Horn, Paul, Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Section 4 (Theorems 3 and 4, pp. 16-17, 49) and Appendix

import Definitions.hex_77.hex_97.Def_OptCorrEqEFG_QBFDualThreshold
import Definitions.hex_28.hex_45.Def_OptCorrEqEFG_CorrEq
section PK_Sol3_SEM_Rel
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
namespace OptCorrEqEFG.P3.SemRel
open OptCorrEqEFG OptCorrEqEFG.EFG Classical
section Relabel
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (G : EFG V) (e : V ≃ W)
theorem rel_path (v : V) : (G.relabel e).path (e v) = (G.path v).map (fun (u,l) => (e u,l)) := by
  have aux (k : ℕ) (v : V) : (G.relabel e).pathAux k (e v) = (G.pathAux k v).map (fun (u,l) => (e u,l)) := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      cases he : G.inEdge v with
      | none => simp [pathAux,relabel,he]
      | some pl => obtain ⟨u,l⟩ := pl;simp [pathAux,relabel,he];exact ih u
  unfold path;rw [← Fintype.card_congr e];exact aux _ _
theorem rel_hist (i : Fin G.n) (v : V) : (G.relabel e).hist i (e v) = G.hist i v := by
  unfold hist;rw [rel_path];simp [List.filterMap_map,relabel]
  congr 1;funext x;rcases x with ⟨u,l⟩;cases hk : G.kind u <;> cases l <;> rfl
theorem rel_cons (σ : G.Prof) (v : V) : (G.relabel e).ProfCons σ (e v) ↔ G.ProfCons σ v := by
  unfold ProfCons ProfConsH histTuple
  simp_rw [rel_hist];rfl
theorem rel_chance (v : V) : (G.relabel e).chanceProb (e v) = G.chanceProb v := by
  unfold chanceProb;rw [rel_path];simp [Function.comp_def,relabel]
  congr 2;funext x;rcases x with ⟨u,l⟩;cases hk : G.kind u <;> cases l <;> rfl
theorem rel_util (v : V) (i : Fin G.n) : (G.relabel e).util (e v) i = G.util v i := by
  cases hk : G.kind v <;> simp [util,relabel,hk]
theorem rel_leaves (f : W → ℝ) : ∑ v ∈ (G.relabel e).leaves, f v = ∑ v ∈ G.leaves, f (e v) := by
  unfold leaves;rw [Finset.sum_filter,Finset.sum_filter]
  rw [← e.sum_comp];simp [IsLeaf,relabel]
theorem rel_kind (v : V) : (G.relabel e).kind (e v) = G.kind v := by simp [relabel]
theorem rel_reaches (u v : V) : (G.relabel e).Reaches (e u) (e v) ↔ G.Reaches u v := by
  unfold Reaches;rw [rel_path]
  constructor
  · rintro (h|⟨l,hl⟩)
    · exact Or.inl (e.injective h)
    · obtain ⟨⟨u',l'⟩,hm,he⟩ := List.mem_map.mp hl
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1,rfl⟩ := he
      exact Or.inr ⟨l',e.injective h1 ▸ hm⟩
  · rintro (h|⟨l,hl⟩)
    · exact Or.inl (congrArg e h)
    · exact Or.inr ⟨l,List.mem_map.mpr ⟨(u,l),hl,rfl⟩⟩
theorem rel_below (i : Fin G.n) (I : ℕ) (v : V) :
    (G.relabel e).BelowInfo i I (e v) ↔ G.BelowInfo i I v := by
  unfold BelowInfo InInfo
  constructor
  · rintro ⟨u,hu,hr⟩
    obtain ⟨u,rfl⟩ := e.surjective u
    exact ⟨u,by rw [← rel_kind G e];exact hu,(rel_reaches G e u v).mp hr⟩
  · rintro ⟨u,hu,hr⟩
    exact ⟨e u,by rw [rel_kind G e];exact hu,(rel_reaches G e u v).mpr hr⟩
private theorem ind_cons (σ : G.Prof) (v : V) :
    ind ((G.relabel e).ProfCons σ (e v)) = ind (G.ProfCons σ v) :=
  congrArg ind (propext (rel_cons G e σ v))
private theorem ind_below (i : Fin G.n) (I : ℕ) (v : V) :
    ind ((G.relabel e).BelowInfo i I (e v)) = ind (G.BelowInfo i I v) :=
  congrArg ind (propext (rel_below G e i I v))
theorem rel_afce (μ : G.Prof → ℝ) : (G.relabel e).IsAFCE μ ↔ G.IsAFCE μ := by
  unfold IsAFCE
  simp_rw [rel_leaves G e,rel_chance,rel_util,ind_cons,ind_below]
  rfl
theorem rel_afcce (μ : G.Prof → ℝ) : (G.relabel e).IsAFCCE μ ↔ G.IsAFCCE μ := by
  unfold IsAFCCE
  simp_rw [rel_leaves G e,rel_chance,rel_util,ind_cons,ind_below]
  rfl
theorem rel_obj (μ : G.Prof → ℝ) (ω : Fin G.n → ℚ) : (G.relabel e).expObj μ ω = G.expObj μ ω := by
  unfold expObj expPay
  simp_rw [rel_leaves G e,rel_chance,rel_util,ind_cons]
  rfl
theorem rel_in (v u : V) (l) : (G.relabel e).inEdge (e v) = some (e u,l) ↔ G.inEdge v = some (u,l) := by
  cases he : G.inEdge v with
  | none => simp [relabel,he]
  | some p => obtain ⟨w,k⟩ := p;simp [relabel,he]
theorem rel_ep (v : V) : (G.relabel e).edgeProb (e v) = G.edgeProb v := by
  unfold edgeProb; cases he : G.inEdge v with
  | none => simp [relabel,he]
  | some p => rcases p with ⟨u,q|a⟩ <;> simp [relabel,he]
theorem rel_valid (hw : G.WellFormed) (hp : G.PerfectRecall) :
    (G.relabel e).WellFormed ∧ (G.relabel e).PerfectRecall := by
  classical
  constructor
  · constructor
    · obtain ⟨r,hr,hu⟩ := hw.root_unique
      refine ⟨e r,by simp [relabel,hr],?_⟩
      intro z;obtain ⟨u,rfl⟩ := e.surjective z
      intro hz;apply congrArg e;apply hu;simpa [relabel] using hz
    · obtain ⟨r,hr⟩ := hw.acyclic
      refine ⟨r ∘ e.symm,?_⟩;intro z w l
      obtain ⟨v,rfl⟩ := e.surjective z;obtain ⟨u,rfl⟩ := e.surjective w
      intro he;simpa using hr v u l ((rel_in G e v u l).mp he)
    · intro z w l
      obtain ⟨v,rfl⟩ := e.surjective z;obtain ⟨u,rfl⟩ := e.surjective w
      intro he hL;obtain ⟨uu,hu⟩ := hL;exact hw.leaf_noChild _ _ _ ((rel_in G e _ _ _).mp he) ⟨uu,(rel_kind G e u).symm.trans hu⟩
    · intro z w l
      obtain ⟨v,rfl⟩ := e.surjective z;obtain ⟨u,rfl⟩ := e.surjective w
      intro he hc;apply hw.chance_label _ _ _ ((rel_in G e _ _ _).mp he);simpa [IsChance,rel_kind] using hc
    · intro w;obtain ⟨u,rfl⟩ := e.surjective w
      intro hc;have h := hw.chance_sum u (by simpa [IsChance,rel_kind] using hc)
      rw [Finset.sum_filter] at h ⊢;rw [← e.sum_comp];simpa only [rel_in,rel_ep] using h
    · intro w i I;obtain ⟨u,rfl⟩ := e.surjective w
      intro hu;obtain ⟨h1,h2,h3,h4⟩ := hw.player_node u i I (by simpa [InInfo,rel_kind] using hu)
      refine ⟨h1,h2,?_,?_⟩
      · intro z l;obtain ⟨v,rfl⟩ := e.surjective z;intro he;exact h3 v l ((rel_in G e _ _ _).mp he)
      · intro a ha;obtain ⟨v,hv,uniq⟩ := h4 a ha
        refine ⟨e v,(rel_in G e _ _ _).mpr hv,?_⟩
        intro z;obtain ⟨t,rfl⟩ := e.surjective z;intro he;exact congrArg e (uniq _ ((rel_in G e _ _ _).mp he))
    · intro i I hi;obtain ⟨u,hu⟩ := hw.info_nonempty i I hi
      exact ⟨e u,by simpa [InInfo,rel_kind] using hu⟩
  · intro i I z w
    obtain ⟨v,rfl⟩ := e.surjective z;obtain ⟨u,rfl⟩ := e.surjective w
    simp only [InInfo,rel_kind,rel_hist];exact hp i I v u
end Relabel
section Trivial
variable {V : Type} [Fintype V] [DecidableEq V] (G : EFG V) (j : Fin G.n)
  (hj : G.numInfo j = 0) (hu : ∀ v i, i ≠ j → G.util v i = 0)
include hj hu
private theorem zero_sum {i : Fin G.n} (hi : i ≠ j) (F : G.Prof → V → ℝ) :
    ∑ σ, ∑ v ∈ G.leaves, F σ v * G.util v i = 0 := by
  simp [hu _ _ hi]
theorem triv_nfcce (μ : G.Prof → ℝ) : G.IsNFCCE μ := by
  intro i β
  by_cases hi : i = j
  · subst hi
    have hd (σ : G.Prof) : G.deviate σ i β = σ := by
      unfold deviate
      have : β = σ i := funext fun I => absurd I.isLt (by omega)
      rw [this, Function.update_eq_self]
    simp only [hd, expPay, le_refl]
  · have h1 : ∑ σ, ∑ v ∈ G.leaves, μ σ * G.chanceProb v * G.util v i *
        ind (G.ProfCons (G.deviate σ i β) v) = 0 := by simp [hu _ _ hi]
    have h2 : G.expPay μ i = 0 := by simp [expPay, hu _ _ hi]
    rw [h1, h2]
theorem triv_efce (μ : G.Prof → ℝ) : G.IsEFCE μ := by
  intro i I a β
  by_cases hi : i = j
  · subst hi; exact absurd I.isLt (by omega)
  · simp [hu _ _ hi]
theorem triv_efcce (μ : G.Prof → ℝ) : G.IsEFCCE μ := by
  intro i I β
  by_cases hi : i = j
  · subst hi; exact absurd I.isLt (by omega)
  · simp [hu _ _ hi]
theorem triv_afce (μ : G.Prof → ℝ) : G.IsAFCE μ := by
  intro i I a a'
  by_cases hi : i = j
  · subst hi; exact absurd I.isLt (by omega)
  · simp [hu _ _ hi]
theorem triv_afcce (μ : G.Prof → ℝ) : G.IsAFCCE μ := by
  intro i I a'
  by_cases hi : i = j
  · subst hi; exact absurd I.isLt (by omega)
  · simp [hu _ _ hi]
end Trivial
end OptCorrEqEFG.P3.SemRel

end PK_Sol3_SEM_Rel


