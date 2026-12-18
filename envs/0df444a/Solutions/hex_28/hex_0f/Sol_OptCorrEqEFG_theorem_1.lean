-- Prove2me | solution 1 for OptCorrEqEFG.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:57:50.573406+00:00
-- url     : https://prove2.me/submissions/4e872aff-1791-449c-837a-d4cd6fba2827

import Theorems.hex_04.hex_e6.Thm_OptCorrEqEFG_proposition_3
import Theorems.hex_b5.hex_51.Thm_OptCorrEqEFG_proposition_4
import Theorems.hex_99.hex_7e.Thm_OptCorrEqEFG_proposition_5
import Theorems.hex_20.hex_fa.Thm_ArcKayles192_PSPACE_qbf_pspaceHard
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_08.hex_b7.Thm_OptCorrEqEFG_encode_qbf_game
import Definitions.hex_b8.hex_b6.Def_OptCorrEqEFG_Problems

open Classical OptCorrEqEFG OptCorrEqEFG.EFG
open OptimalQueuingComplexity.Restless
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (Φ : DNFQBF)

private theorem obj_linear (μ : Φ.game.Prof → ℝ) :
    Φ.game.expObj μ Φ.objΦ = ∑ s, μ s * Φ.game.expObj (Φ.game.dirac s) Φ.objΦ := by
  unfold expObj
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  unfold expPay
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro s _
  rw [Finset.sum_eq_single s (s := Finset.univ) (f := fun t => ∑ v ∈ Φ.game.leaves,
       Φ.game.dirac s t * Φ.game.chanceProb v * Φ.game.util v i * ind (Φ.game.ProfCons t v))]
  · have hd : Φ.game.dirac s s = 1 := if_pos rfl
    simp only [hd,one_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro v _;ring
  · intro t _ ht;simp [dirac,ht]
  · simp

private theorem threshold_one (hn : 1 ≤ Φ.n) :
    Φ.IsTrue ↔ ∃ μ, Φ.game.IsPlan μ ∧ Φ.game.IsNFCE μ ∧ 1 ≤ Φ.game.expObj μ Φ.objΦ := by
  constructor
  · intro h
    obtain ⟨μ,hμ,hnf,hv⟩ := proposition_4 Φ hn h
    exact ⟨μ,hμ,hnf,hv.ge⟩
  · rintro ⟨μ,hμ,hnf,hv⟩
    apply proposition_5 Φ μ hμ hnf
    apply le_antisymm _ hv
    rw [obj_linear]
    calc
      _ ≤ ∑ s, μ s * 1 := by
        apply Finset.sum_le_sum;intro s _
        apply mul_le_mul_of_nonneg_left _ (hμ.1 _)
        by_cases h : ∃ p, Φ.ValidPair p ∧ Φ.IsGoodProfile p s
        · exact ((proposition_3 Φ hn s).1 h).le
        · exact ((proposition_3 Φ hn s).2 h).le
      _ = _ := by simpa using hμ.2

private theorem dual_truth (x : QBFBackdoor.CNFInst) : (dualGameFormula x).IsTrue ↔ ¬ x.φ.holds := by
  classical
  let F := dualGameFormula x
  have mat (t : Fin (x.n+1) → Bool) : (∃ j, F.Sat t j) ↔ ¬ x.φ.Sat (fun j => t j.castSucc) := by
    unfold MDPComplexity.PartiallyObserved.QBF.Sat
    constructor
    · rintro ⟨j,h⟩ hs
      induction j using Fin.lastCases with
      | last =>
        have h0 := h (Fin.last x.n,false) (by simp only [F,dualGameFormula,Fin.lastCases_last];exact Finset.mem_insert_self ..)
        have h1 := h (Fin.last x.n,true) (by simp only [F,dualGameFormula,Fin.lastCases_last];exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        simp_all
      | cast j =>
        obtain ⟨⟨v,b⟩,hm,he⟩ := hs j
        have hz := h (v.castSucc,!b) (by simp only [F,dualGameFormula,Fin.lastCases_castSucc];exact Finset.mem_image_of_mem (fun l : Fin x.n × Bool => (l.1.castSucc,!l.2)) hm)
        simp_all
    · intro h
      push_neg at h
      obtain ⟨j,h⟩ := h
      refine ⟨j.castSucc,?_⟩
      intro p hm
      change p ∈ (dualGameFormula x).term j.castSucc at hm
      simp only [dualGameFormula,Fin.lastCases_castSucc] at hm
      obtain ⟨⟨v,b⟩,hz,rfl⟩ := Finset.mem_image.mp hm
      have he := h (v,b) hz
      cases b <;> cases hh : t v.castSucc <;> simp_all
  have atDummy (t : Fin (x.n+1) → Bool) :
      F.evalFrom x.n t ↔ ¬ x.φ.Sat (fun j => t j.castSucc) := by
    rw [DNFQBF.evalFrom.eq_1]
    simp only [F,dualGameFormula,Nat.lt_succ_self,dif_pos]
    change (if (Fin.lastCases false x.φ.q (Fin.last x.n)) = true then _ else _) ↔ _
    rw [Fin.lastCases_last];simp only [Bool.false_eq_true,if_false]
    have htail (b : Bool) : F.evalFrom (x.n+1) (Function.update t (Fin.last x.n) b) ↔ ¬ x.φ.Sat (fun j => t j.castSucc) := by
      rw [DNFQBF.evalFrom.eq_1,dif_neg (by simp [F,dualGameFormula]),mat]
      simp only [Function.update_of_ne (Fin.castSucc_ne_last _)]
    constructor
    · rintro ⟨b,h⟩;exact (htail b).mp h
    · intro h;exact ⟨false,(htail false).mpr h⟩
  let rec auxDual (k : ℕ) (hk : k ≤ x.n) (t : Fin (x.n+1) → Bool) :
      F.evalFrom k t ↔ ¬ x.φ.holdsFrom k (fun j => t j.castSucc) := by
    by_cases he : k = x.n
    · subst k;rw [MDPComplexity.PartiallyObserved.QBF.holdsFrom.eq_1,dif_neg (lt_irrefl _)];exact atDummy _
    have hk' : k < x.n := by omega
    let j : Fin x.n := ⟨k,hk'⟩
    have hu (b : Bool) : (fun j' : Fin x.n => (Function.update t j.castSucc b) j'.castSucc) =
        Function.update (fun j' => t j'.castSucc) j b := by
      funext u;by_cases h : u = j
      · subst u;simp
      · simp [Function.update_of_ne h,Function.update_of_ne (show u.castSucc ≠ j.castSucc from fun he => h (Fin.castSucc_inj.mp he))]
    have ih (b : Bool) := auxDual (k+1) (by omega) (Function.update t j.castSucc b)
    simp only [hu] at ih
    rw [DNFQBF.evalFrom.eq_1,dif_pos (show k < F.n by change k < x.n+1;omega),
      MDPComplexity.PartiallyObserved.QBF.holdsFrom.eq_1,dif_pos hk']
    change (if F.univ j.castSucc = true then _ else _) ↔ ¬ (if x.φ.q j = true then _ else _)
    have hq : F.univ j.castSucc = x.φ.q j := by simp [F,dualGameFormula]
    rw [hq];cases h : x.φ.q j <;> simp only [h,Bool.false_eq_true,if_false,if_true,not_exists,Classical.not_forall]
    · exact exists_congr ih
    · exact forall_congr' ih
  termination_by x.n - k
  exact auxDual 0 (Nat.zero_le _) _

private theorem complement_space {L : Language Bool}
    (hL : InPSPACE id (fun w => w ∈ L)) : InPSPACE id (fun w => w ∈ Lᶜ) := by
  obtain ⟨g,m,p,hm,hs⟩ := hL
  let flip : Bool ≃ Bool := ⟨not,not,Bool.not_not,Bool.not_not⟩
  let m' : Turing.TM2Computable id (fun b : Bool => [b]) (fun w => !(g w)) :=
    {tm := m.tm, inputAlphabet := m.inputAlphabet, outputAlphabet := m.outputAlphabet.trans flip,
     outputsFun := fun w => by simpa [flip,Equiv.trans] using m.outputsFun w}
  refine ⟨_,m',p,?_,hs⟩
  intro w
  change ((!(g w)) = true) ↔ ¬ (w ∈ L)
  have h : g w = true ↔ w ∈ L := hm w
  rw [← h];cases g w <;> decide

section Relabel
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (G : EFG V) (e : V ≃ W)

private theorem rel_path (v : V) : (G.relabel e).path (e v) = (G.path v).map (fun (u,l) => (e u,l)) := by
  have aux (k : ℕ) (v : V) : (G.relabel e).pathAux k (e v) = (G.pathAux k v).map (fun (u,l) => (e u,l)) := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      cases he : G.inEdge v with
      | none => simp [pathAux,relabel,he]
      | some pl => obtain ⟨u,l⟩ := pl;simp [pathAux,relabel,he];exact ih u
  unfold path;rw [← Fintype.card_congr e];exact aux _ _

private theorem rel_cons (σ : G.Prof) (v : V) : (G.relabel e).ProfCons σ (e v) ↔ G.ProfCons σ v := by
  have hh (i : Fin G.n) : (G.relabel e).hist i (e v) = G.hist i v := by
    unfold hist;rw [rel_path];simp [List.filterMap_map,relabel,Function.comp_def]
    congr 1;funext x;rcases x with ⟨u,l⟩;cases hk : G.kind u <;> cases l <;> rfl
  unfold ProfCons ProfConsH histTuple; simp_rw [hh];rfl

private theorem rel_chance (v : V) : (G.relabel e).chanceProb (e v) = G.chanceProb v := by
  unfold chanceProb;rw [rel_path];simp [Function.comp_def,relabel]
  congr 2;funext x;rcases x with ⟨u,l⟩;cases hk : G.kind u <;> cases l <;> rfl

private theorem rel_util (v : V) (i : Fin G.n) : (G.relabel e).util (e v) i = G.util v i := by
  cases hk : G.kind v <;> simp [util,relabel,hk]

private theorem rel_leaves (f : W → ℝ) : ∑ v ∈ (G.relabel e).leaves, f v = ∑ v ∈ G.leaves, f (e v) := by
  classical
  unfold leaves;rw [Finset.sum_filter,Finset.sum_filter]
  rw [← e.sum_comp];simp [IsLeaf,relabel] <;> rfl

private theorem rel_nf (μ : G.Prof → ℝ) : (G.relabel e).IsNFCE μ ↔ G.IsNFCE μ := by
  unfold IsNFCE
  simp_rw [rel_leaves G e,rel_chance,rel_util,show ∀ σ v, ind ((G.relabel e).ProfCons σ (e v)) = ind (G.ProfCons σ v) from fun σ v => congrArg ind (propext (rel_cons G e σ v))]
  rfl

private theorem rel_obj (μ : G.Prof → ℝ) (ω : Fin G.n → ℚ) : (G.relabel e).expObj μ ω = G.expObj μ ω := by
  unfold expObj expPay
  simp_rw [rel_leaves G e,rel_chance,rel_util,show ∀ σ v, ind ((G.relabel e).ProfCons σ (e v)) = ind (G.ProfCons σ v) from fun σ v => congrArg ind (propext (rel_cons G e σ v))]
  rfl
end Relabel

private theorem rep_thr (x : ThrInst) (h : Φ.Represents x) (hn : 1 ≤ Φ.n) : Threshold nfce x ↔ Φ.IsTrue := by
  obtain ⟨ht,e,hgame⟩ := h
  let test (pair : Σ G : EFG (Fin x.val.game.nodes.length), Fin G.n → ℚ) :=
    ∃ μ, pair.1.IsPlan μ ∧ pair.1.IsNFCE μ ∧ (1 : ℝ) ≤ pair.1.expObj μ pair.2
  have hh := congrArg test hgame
  unfold Threshold
  rw [ht];simp only [Rat.cast_one]
  change test ⟨x.val.game.toEFG,x.val.omega⟩ ↔ _
  rw [hh]
  change (∃ μ, Φ.game.IsPlan μ ∧ (Φ.game.relabel e).IsNFCE μ ∧ 1 ≤ (Φ.game.relabel e).expObj μ Φ.objΦ) ↔ Φ.IsTrue
  simp_rw [rel_nf,rel_obj];exact (threshold_one Φ hn).symm

theorem solution :
    PSPACEHard (fun x : ThrInst => x.1.encBool) (Threshold nfce) := by
  classical
  intro L hL
  obtain ⟨f,⟨hf⟩,he⟩ := ArcKayles192.PSPACE.qbf_pspaceHard Lᶜ (complement_space hL)
  obtain ⟨g,⟨hg⟩,hgame⟩ := encode_qbf_game
  refine ⟨g ∘ f,Turing.TM2ComputableInPolyTime.comp_of_polytime hf hg,?_⟩
  intro w
  change w ∈ L ↔ Threshold nfce (g (f w))
  rw [rep_thr _ _ (hgame (f w)) (Nat.le_add_left 1 _),dual_truth]
  have hw : w ∉ L ↔ (f w).φ.holds := he w
  tauto
