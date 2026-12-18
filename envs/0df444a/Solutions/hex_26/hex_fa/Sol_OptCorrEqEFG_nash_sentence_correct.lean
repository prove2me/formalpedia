-- Prove2me | solution 1 for OptCorrEqEFG.nash_sentence_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:50:58.244485+00:00
-- url     : https://prove2.me/submissions/d201a31e-8a64-4bec-926f-41d1110f3eed

import Definitions.hex_52.hex_82.Def_OptCorrEqEFG_NashSystem
import Definitions.hex_51.hex_b9.Def_OptCorrEqEFG_NashSentence

set_option autoImplicit false
open OptCorrEqEFG OptCorrEqEFG.EFG OptCorrEqEFG.NashFormula ApproxPolySatCH.Main.Supplement
namespace NashSentenceProof

local instance : BEq Key := instBEqOfDecidableEq

private def ev (x : Name → ℝ) : Expr → ℝ
  | .atom (.inl q) => q
  | .atom (.inr k) => x k
  | .add a b => ev x a + ev x b
  | .mul a b => ev x a * ev x b

private def holds (x : Name → ℝ) (r : Row) :=
  if r.equality then ev x r.lhs = ev x r.rhs else ev x r.lhs ≤ ev x r.rhs

private theorem num_eval {n : ℕ} (x : Fin n → ℝ) (v : ℕ) :
    (numeral v).eval x = v := by
  induction v using Nat.binaryRec' with
  | zero => simp [numeral,Nat.zero_bits,RealTerm.eval]
  | bit b v h ih =>
    unfold numeral at *
    rw [Nat.bits_append_bit v b h,List.foldr_cons]
    cases b <;> simp [RealTerm.eval,ih,Nat.bit_true,Nat.bit_false] <;> ring <;> simp

private theorem pin_iff {ks : List Key} (q : ℚ) (x : Fin ks.length → ℝ) :
    (pin ks q).Holds x ↔ (slot ks (.inl q)).eval x = (q : ℝ) := by
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [Rat.cast_def,eq_div_iff hd]
  unfold pin
  split <;> rename_i h
  · simp only [RealFormula.Holds,RealTerm.eval,num_eval]
    have hn : (q.num.natAbs : ℝ) = -(q.num : ℝ) := by
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z : ℤ => (z : ℝ)) ((Int.natCast_natAbs q.num).trans (abs_of_nonpos h.le))
    rw [hn];constructor <;> intro h₁ <;> linarith
  · simp only [RealFormula.Holds,RealTerm.eval,num_eval]
    have hn : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) ((Int.natCast_natAbs q.num).trans (abs_of_nonneg (le_of_not_gt h)))
    rw [hn,mul_comm]

private theorem conj_iff {n : ℕ} (fs : List (RealFormula n)) (x : Fin n → ℝ) :
    (conjunction fs).Holds x ↔ ∀ f ∈ fs, f.Holds x := by
  induction fs with
  | nil => simp [conjunction,RealFormula.Holds]
  | cons f fs ih =>
    change (f.Holds x ∧ (conjunction fs).Holds x) ↔ _
    simp [ih]

private theorem eval_keys (e : Expr) (ks : List Key) (y : Fin ks.length → ℝ)
    (x : Name → ℝ) (ha : ∀ k ∈ e.keys, (slot ks k).eval y = Sum.elim (fun q : ℚ => (q : ℝ)) x k) :
    (e.compile ks).eval y = ev x e := by
  induction e with
  | atom k => cases k <;> apply ha <;> simp [Expr.keys]
  | add a b ia ib =>
    simp only [Expr.compile,RealTerm.eval,ev]
    rw [ia (fun k hk => ha k (by simp [Expr.keys,hk])),ib (fun k hk => ha k (by simp [Expr.keys,hk]))]
  | mul a b ia ib =>
    simp only [Expr.compile,RealTerm.eval,ev]
    rw [ia (fun k hk => ha k (by simp [Expr.keys,hk])),ib (fun k hk => ha k (by simp [Expr.keys,hk]))]

private theorem row_iff (r : Row) (ks : List Key) (y : Fin ks.length → ℝ)
    (x : Name → ℝ) (ha : ∀ k ∈ r.keys, (slot ks k).eval y = Sum.elim (fun q : ℚ => (q : ℝ)) x k) :
    (r.compile ks).Holds y ↔ holds x r := by
  have l := eval_keys r.lhs ks y x (fun k hk => ha k (by simp [Row.keys,hk]))
  have t := eval_keys r.rhs ks y x (fun k hk => ha k (by simp [Row.keys,hk]))
  cases h : r.equality <;> simp [Row.compile,holds,h,RealFormula.Holds,l,t]

private theorem feasible_iff (rs : List Row) :
    (sentence rs).True ↔ ∃ x : Name → ℝ, ∀ r ∈ rs, holds x r := by
  let ks := rs.flatMap Row.keys
  let qs := ks.filterMap (fun | Sum.inl q => some q | _ => none)
  change (∃ y : Fin ks.length → ℝ, (conjunction (qs.map (pin ks) ++ rs.map (Row.compile ks))).Holds y) ↔ _
  constructor
  · rintro ⟨y,hy⟩
    let x := fun k => (slot ks (.inr k)).eval y
    have hall := (conj_iff _ _).mp hy
    refine ⟨x,fun r hr => (row_iff r ks y x ?_).mp (hall _ (List.mem_append_right _ (List.mem_map_of_mem hr)))⟩
    intro k hk
    cases k with
    | inr => rfl
    | inl q =>
      apply (pin_iff q y).mp
      apply hall;apply List.mem_append_left;apply List.mem_map_of_mem
      apply List.mem_filterMap.mpr
      exact ⟨.inl q,List.mem_flatMap.mpr ⟨r,hr,hk⟩,rfl⟩
  · rintro ⟨x,hx⟩
    let f := Sum.elim (fun q : ℚ => (q : ℝ)) x
    let y := fun i : Fin ks.length => f (ks.get i)
    have look (k : Key) (hk : k ∈ ks) : (slot ks k).eval y = f k := by
      simp [slot,List.idxOf_lt_length_iff.mpr hk,RealTerm.eval,y,List.get_eq_getElem]
    refine ⟨y,(conj_iff _ _).mpr ?_⟩
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
      obtain ⟨k,hk,he⟩ := List.mem_filterMap.mp hq
      apply (pin_iff q y).mpr
      cases k with
      | inl v => change some v = some q at he;cases he;exact look _ hk
      | inr k => contradiction
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
      exact (row_iff r ks y x (fun k hk => look _ (List.mem_flatMap.mpr ⟨r,hr,hk⟩))).mpr (hx r hr)

private theorem ev_sum (x : Name → ℝ) (l : List Expr) :
    ev x (sum l) = (l.map (ev x)).sum := by
  induction l with
  | nil => simp [sum,prod,c,ev]
  | cons a l ih => change ev x a + ev x (sum l) = _;simp [ih]

private theorem ev_prod (x : Name → ℝ) (l : List Expr) :
    ev x (prod l) = (l.map (ev x)).prod := by
  induction l with
  | nil => simp [sum,prod,c,ev]
  | cons a l ih => change ev x a * ev x (prod l) = _;simp [ih]

variable {N : ℕ} (G : EFG (Fin N))
private def strat (x : Name → ℝ) : G.BProf := fun i J a => x (.probability i.val J.val a.val)

private theorem ev_edge (x : Name → ℝ) (o : Option (Fin G.n)) (e : Fin N × (ℚ ⊕ ℕ)) :
    ev x (edge G o e) =
      match G.kind e.1,e.2 with
      | .player j _,.inr _ => if o = some j then 1 else G.edgeWeight (strat G x) e
      | _,_ => G.edgeWeight (strat G x) e := by
  rcases e with ⟨v,l⟩
  cases hk : G.kind v with
  | player j I =>
    cases l with
    | inl q => simp [edge,hk,c,ev,edgeWeight]
    | inr a =>
      by_cases ho : o = some j <;> by_cases hI : I < G.numInfo j <;> by_cases ha : a < G.numAct j I <;>
        simp [edge,hk,ho,hI,ha,bval,edgeWeight,ev,c,var,strat]
  | leaf u => cases l <;> simp [edge,hk,edgeWeight,ev,c]
  | chance => cases l <;> simp [edge,hk,edgeWeight,ev,c]

private theorem ev_reach (x : Name → ℝ) (v : Fin N) :
    ev x (reachExpr G none v) = G.reach (strat G x) v := by
  simp only [reachExpr,ev_prod,List.map_map,reach]
  congr 1;apply List.map_congr_left;rintro ⟨u,l⟩ _
  simp only [Function.comp_apply,ev_edge]
  cases G.kind u <;> cases l <;> rfl

private theorem ev_opp (x : Name → ℝ) (i : Fin G.n) (v : Fin N) :
    ev x (reachExpr G (some i) v) = G.opponentsReach (strat G x) i v := by
  simp only [reachExpr,ev_prod,List.map_map,opponentsReach]
  congr 1;apply List.map_congr_left;rintro ⟨u,l⟩ _
  simp only [Function.comp_apply,ev_edge]
  cases hk : G.kind u <;> cases l <;> simp [eq_comm]

private theorem leaf_mem (v : Fin N) : v ∈ leafList G ↔ v ∈ G.leaves := by
  classical
  simp only [leafList,List.mem_filter,leaves,Finset.mem_filter,Finset.mem_univ,true_and,IsLeaf]
  cases h : G.kind v <;> simp

private theorem leaf_sum (f : Fin N → ℝ) : ((leafList G).map f).sum = ∑ v ∈ G.leaves, f v := by
  have he : (leafList G).toFinset = G.leaves := by ext v;simpa using leaf_mem G v
  rw [← he];apply Eq.symm;apply List.sum_toFinset;exact (List.nodup_finRange N).filter _

private theorem util_cast (i : Fin G.n) (v : Fin N) : (utility G i v : ℝ) = G.util v i := by
  cases h : G.kind v <;> simp [utility,util,h]

private theorem ev_pay (x : Name → ℝ) (i : Fin G.n) :
    ev x (payoffExpr G i) = G.bexpPay (strat G x) i := by
  simp only [payoffExpr,ev_sum,List.map_map,Function.comp_def,ev,c,ev_reach,util_cast,bexpPay]
  apply leaf_sum

private theorem hist_mem (i : Fin G.n) (h : List (ℕ × ℕ)) :
    h ∈ histories G i ↔ ∃ v ∈ G.leaves, h <+: G.hist i v := by
  simp [histories,List.mem_flatMap,leaf_mem,List.mem_inits]

private theorem ev_hist (x : Name → ℝ) (i : Fin G.n) (h : List (ℕ × ℕ)) :
    ev x (historyExpr G i h) =
    (∑ v ∈ G.leaves, ind (G.hist i v = h) * (G.util v i * G.opponentsReach (strat G x) i v)) +
    ∑ J : Fin (G.numInfo i), ind (G.infoHist i J.val = h) * x (.bound i.val J.val) := by
  classical
  simp only [historyExpr,ev,ev_sum,List.map_map,Function.comp_def]
  congr 1
  · rw [leaf_sum];apply Finset.sum_congr rfl;intro v _
    by_cases hh : G.hist i v = h <;> simp [hh,ind,ev,c,util_cast,ev_opp]
  · rw [← Fin.sum_univ_def];apply Finset.sum_congr rfl;intro J _
    by_cases hh : G.infoHist i J.val = h <;> simp [hh,ind,ev,c,var]

private def pay (x : Name → ℝ) (i : Fin G.n) := x (.payoff i.val)
private def histV (x : Name → ℝ) (i : Fin G.n) (h : List (ℕ × ℕ)) := x (.history i.val h)
private def bound (x : Name → ℝ) (i : Fin G.n) (J : Fin (G.numInfo i)) := x (.bound i.val J.val)

private theorem rows_iff (x : Name → ℝ) (ω : Fin G.n → ℚ) (lam : ℚ) :
    (∀ r ∈ rows G ω lam, holds x r) ↔
    G.IsBehavioral (strat G x) ∧ (∀ i, pay G x i = G.bexpPay (strat G x) i) ∧
    (∀ i h, (∃ v ∈ G.leaves, h <+: G.hist i v) →
      histV G x i h = (∑ v ∈ G.leaves, ind (G.hist i v = h) * (G.util v i * G.opponentsReach (strat G x) i v)) +
        ∑ J : Fin (G.numInfo i), ind (G.infoHist i J.val = h) * bound G x i J) ∧
    (∀ i (J : Fin (G.numInfo i)) (a : Fin (G.numAct i J.val)),
      histV G x i (G.infoHist i J.val ++ [(J.val,a.val)]) ≤ bound G x i J) ∧
    (∀ i, histV G x i [] ≤ pay G x i) ∧ (lam : ℝ) ≤ ∑ i, (ω i : ℝ) * pay G x i := by
  simp only [rows,playerRows,infoRows,List.forall_mem_cons,List.forall_mem_append,
    List.forall_mem_flatMap,List.forall_mem_map,List.mem_finRange,true_implies,hist_mem,
    holds,leRow,eqRow,Bool.false_eq_true,if_false,if_true,ev_sum,List.map_map,
    Function.comp_def,ev_pay,ev_hist,var,c,ev,← Fin.sum_univ_def,
    IsBehavioral,IsBStrat,strat,bound,pay,histV,List.not_mem_nil,false_implies,
    forall_const,and_true]
  simp only [Rat.cast_zero,Rat.cast_one]
  constructor
  · rintro ⟨hl,h⟩
    exact ⟨fun i J => ⟨((h i).2 J).1.2,((h i).2 J).1.1⟩,fun i => (h i).1.1,fun i => (h i).1.2.2,fun i J => ((h i).2 J).2,fun i => (h i).1.2.1,hl⟩
  · rintro ⟨ht,hu,hd,hb,hi,hl⟩
    exact ⟨hl,fun i => ⟨⟨hu i,hi i,hd i⟩,fun J => ⟨⟨(ht i J).2,(ht i J).1⟩,hb i J⟩⟩⟩

private noncomputable def pack (τ : G.BProf) (u : Fin G.n → ℝ) (d : Fin G.n → List (ℕ × ℕ) → ℝ)
    (b : (i : Fin G.n) → Fin (G.numInfo i) → ℝ) : Name → ℝ
  | .probability i I a => if hi : i < G.n then G.bval τ ⟨i,hi⟩ I a else 0
  | .payoff i => if hi : i < G.n then u ⟨i,hi⟩ else 0
  | .history i h => if hi : i < G.n then d ⟨i,hi⟩ h else 0
  | .bound i J => if hi : i < G.n then
      if hJ : J < G.numInfo ⟨i,hi⟩ then b ⟨i,hi⟩ ⟨J,hJ⟩ else 0 else 0

end NashSentenceProof
open NashSentenceProof

theorem solution {N : ℕ} (G : EFG (Fin N)) (ω : Fin G.n → ℚ) (lam : ℚ) :
    (nashSentence G ω lam).True ↔ G.NashSystem ω lam := by
  rw [nashSentence,feasible_iff]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨strat G x,pay G x,histV G x,bound G x,(rows_iff G x ω lam).mp hx⟩
  · rintro ⟨τ,u,d,b,hs⟩
    let x := pack G τ u d b
    refine ⟨x,(rows_iff G x ω lam).mpr ?_⟩
    have hτ : strat G x = τ := by funext i J a;simp [strat,x,pack,bval,i.isLt,J.isLt,a.isLt]
    simpa [hτ,pay,histV,bound,x,pack] using hs
