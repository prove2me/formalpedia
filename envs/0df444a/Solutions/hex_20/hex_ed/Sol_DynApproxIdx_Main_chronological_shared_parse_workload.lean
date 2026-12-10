-- Prove2me | solution 1 for DynApproxIdx.Main.chronological_shared_parse_workload
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T10:36:16.579969+00:00
-- url     : https://prove2.me/submissions/91f3db76-0fe7-4b68-b521-40536a4787de

import Definitions.hex_1b.hex_e9.Def_DynApproxIdx_Main_OnlineParseTranscript
import Theorems.hex_37.hex_be.Thm_DynApproxIdx_Main_physical_fixed_workload_parse_depth
import Theorems.hex_a3.hex_71.Thm_DynApproxIdx_Main_physical_recompression_transcript_law
open DynApproxIdx.Main DynApproxIdx.Main.OnlineParseTranscript DynApproxIdx.Main.DeferredParseSides DynApproxIdx.Main.ForestPartitionTape
open scoped ENNReal
private theorem bindEval {α β γ} (p : Reads α β) (f : β→Reads α γ) (env : World α) :
    (p.bind f).eval env=(f (p.eval env)).eval env := by
  induction p with
  | ret x=>rfl
  | ask k lo hi a b=>cases h:env k <;>simp [Reads.bind,Reads.eval,h,a,b]
private theorem finishInspect {α β} (p : Reads α β) (env : World α) :
    p.finish (inspect env p.plan)=p.eval env := by
  induction p with
  | ret x=>rfl
  | ask k lo hi a b=>cases h:env k <;>simp [Reads.plan,inspect,Reads.finish,Reads.eval,h,a,b]
private theorem bindDepth {α β γ} (p : Reads α β) (f : β→Reads α γ) (N : ℕ) (bound : ∀x,depth (f x).plan ≤ N) :
    depth (p.bind f).plan ≤ depth p.plan+N := by
  induction p with
  | ret x=>simpa [Reads.bind,Reads.plan,depth] using bound x
  | ask k lo hi a b=>simp only [Reads.bind,Reads.plan,depth] at *;omega
private theorem scanDepth {α} (U : Finset ParseSymbol) (label : ↥U→α) (xs : List ParseSymbol) :
    depth (scan U label xs).plan ≤ xs.length := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have noWork:=bindDepth (scan U label xs) (fun Z=>Reads.ret (insert x Z)) 0 (fun _=>Nat.le_refl _)
    by_cases h : x∈U <;>simp only [scan,h,↓reduceDIte,Reads.plan,depth,List.length_cons] <;>omega
private theorem runCount (xs : List ParseSymbol) : (runLevel xs).length ≤ xs.length := by
  simp only [runLevel,List.length_map]
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rw [parseRuns];split <;> rename_i eq
    · simp
    · rw [eq] at ih
      split <;>simp_all <;>omega
private theorem halfCount (side : Finset ParseSymbol) (xs : List ParseSymbol) : (halfLevel side xs).length ≤ xs.length := by
  induction xs using halfLevel.induct side with
  | case1 => rfl
  | case2 _ => rfl
  | case3 x y xs hit ih=>rw [halfLevel,if_pos hit];simp only [List.length_cons] at *;omega
  | case4 x y xs miss ih=>rw [halfLevel,if_neg miss];simp only [List.length_cons] at *;omega
private theorem parseDepth {α} (U : Finset ParseSymbol) (r : ℕ) (label : Fin r → ↥U → α) (xs : List ParseSymbol) :
    depth (parse U r label xs).plan ≤ r*xs.length := by
  induction r generalizing xs with
  | zero=>simp [parse,Reads.plan,depth]
  | succ r ih=>
    let runs:=runLevel xs
    let cont:=fun S=>parse U r (fun i=>label i.succ) (halfLevel S runs)
    have rk : runs.length ≤ xs.length := runCount _
    have gate (S) : depth (cont S).plan ≤ r*xs.length :=
      (ih _ _).trans (Nat.mul_le_mul_left _ ((halfCount S runs).trans rk))
    have bs:=bindDepth (scan U (label 0) runs) cont _ gate
    have sc:=scanDepth U (label 0) runs
    change depth ((scan U (label 0) runs).bind cont).plan ≤ _
    rw [Nat.succ_mul];omega
private theorem batchDepth (U : Finset ParseSymbol) (r : ℕ) (xs : ParseForest) :
    depth (batch U r xs).plan ≤ r*(xs.map List.length).sum := by
  induction xs with
  | nil=>simp [batch,Reads.plan,depth]
  | cons x xs ih=>
    let rest:=batch U r xs
    have consBound (y : List ParseSymbol) : depth (rest.bind (fun ys=>Reads.ret (y::ys))).plan ≤ r*(xs.map List.length).sum :=
      (bindDepth rest _ 0 (fun _=>Nat.le_refl _)).trans (by simpa [rest] using ih)
    have step:=bindDepth (keyed U r x) _ _ consBound
    have pay : depth (keyed U r x).plan ≤ r*x.length:=parseDepth U r _ x
    exact step.trans (by simp only [List.map_cons,List.sum_cons,Nat.mul_add];omega)
private theorem scanSide {α} (U : Finset ParseSymbol) (label : ↥U→α) (e : World α) (xs : List ParseSymbol) :
    (scan U label xs).eval e=select U xs.toFinset (fun i=>e (label i)) := by
  induction xs with
  | nil=>simp [scan,Reads.eval,select]
  | cons x xs ih=>
    by_cases hx : x∈U
    · cases hv:e (label ⟨x,hx⟩) <;>ext z <;>by_cases hz:z=x <;>
        simp_all [scan,Reads.eval,bindEval,select]
    · ext z;by_cases hz:z=x <;>simp_all [scan,Reads.eval,select]
private theorem halfAgree (a b : Finset ParseSymbol) (xs : List ParseSymbol)
    (agree : ∀z∈xs,z∈a ↔ z∈b) : halfLevel a xs=halfLevel b xs := by
  induction xs using halfLevel.induct a with
  | case1=>rfl
  | case2 _=>rfl
  | case3 x y xs hit ih=>
    have hx:=agree x (by simp);have hy:=agree y (by simp)
    rw [halfLevel,halfLevel,if_pos hit,if_pos (show x∈b ∧ y∉b by tauto),ih (fun z hz=>agree _ (by simp [hz]))]
  | case4 x y xs miss ih=>
    have hx:=agree x (by simp);have hy:=agree y (by simp)
    rw [halfLevel,halfLevel,if_neg miss,if_neg (show ¬(x∈b ∧ y∉b) by tauto),ih (fun z hz=>agree _ (by simp [hz]))]
private def word (U:Finset ParseSymbol) : (r:ℕ) → (Fin r→World U) → List ParseSymbol → List ParseSymbol
  | 0,_,xs=>xs
  | r+1,e,xs=>word U r (fun i=>e i.succ) (halfLevel (select U U (e 0)) (runLevel xs))
private theorem parseEval {α} (U : Finset ParseSymbol) (r : ℕ) (label : Fin r → ↥U → α) (env : World α) (xs : List ParseSymbol) :
    (parse U r label xs).eval env=word U r (fun i x=>env (label i x)) xs := by
  induction r generalizing xs with
  | zero=>rfl
  | succ r ih=>
    simp only [parse,bindEval,scanSide,word]
    rw [ih]
    congr 1
    apply halfAgree;intro z hz
    by_cases hu:z∈U <;>simp [select,hz,hu]
private theorem forestEq (U : Finset ParseSymbol) (r : ℕ) (env : Fin r→World U) (f : ParseForest) :
    simulate U r env f=f.map (word U r env) := by
  induction r generalizing f with
  | zero=>simp [simulate,word]
  | succ r ih=>
    simp only [simulate,ih,nextForest,List.map_map]
    apply List.map_congr_left;intro xs hx
    dsimp [word]
    congr 1
    apply halfAgree;intro z hz
    have mem : z∈forestAlphabet f := by
      simp only [forestAlphabet,List.mem_toFinset,List.mem_flatten,List.mem_map]
      exact ⟨_,⟨xs,hx,rfl⟩,hz⟩
    by_cases hu:z∈U <;>simp [select,mem,hu]
private theorem batchEval (U : Finset ParseSymbol) (r : ℕ) (e : World (Fin r × ↥U)) (f : ParseForest) :
    (batch U r f).eval e=simulate U r (fun i x=>e (i,x)) f := by
  rw [forestEq];induction f with
  | nil=>rfl
  | cons x xs ih=>simp [batch,bindEval,keyed,parseEval,Reads.eval,ih]

theorem solution :
    (∀ (U : Finset ParseSymbol) (r : ℕ) (f : ParseForest),depth (batch U r f).plan ≤ r*(f.map List.length).sum ∧
      ∀ e : World (Fin r × ↥U),(batch U r f).eval e=simulate U r (fun i x=>e (i,x)) f) ∧
    ∀ (k s b : ℕ) (ops : List Op),1 ≤ k → RestrictedSeq k s ops →
      let f:=workloadForest s ops
      let r:=3*((b+16)*Nat.clog 2 s)
      let U:=possibleSymbols r f
      ∀ (requested : ParseForest), (∀x∈requested,x∈f) → ∀ (n w : ℕ) (addr : Fin n→ℕ),
        Function.Injective addr → 0<w → r*(requested.map List.length).sum ≤ n →
        DynBrooks.coinMeasure w {ω | 0<forestEdges (fromTape addr (batch U r requested) ω)} ≤ ENNReal.ofReal (1/(s:ℝ)^b) := by
  refine ⟨fun U r f=>⟨batchDepth U r f,fun e=>batchEval U r e f⟩,?_⟩
  intro k s b ops hk valid f r U requested inside n w addr inj pos enough
  let p:=batch U r requested
  let bad : Transcript (Fin r × ↥U)→Bool:=fun t=>decide (0<forestEdges (p.finish t))
  have transfer:=physical_fixed_workload_parse_depth.2 k s b ops hk valid p.plan n w addr bad inj pos ((batchDepth U r requested).trans enough)
  have dominates (env : World (Fin r × ↥U)) (hr : bad (inspect env p.plan)=true) :
      failed U r f (fun i a=>env (i,a))=true := by
    change decide (0<forestEdges (p.finish (inspect env p.plan)))=true at hr
    have positive : 0<forestEdges (p.finish (inspect env p.plan)) := of_decide_eq_true hr
    rw [finishInspect] at positive
    change 0<forestEdges ((batch U r requested).eval env) at positive
    rw [batchEval,forestEq] at positive
    simp only [forestEdges,List.map_map,List.sum_pos_iff_exists_pos_nat,List.mem_map,Function.comp_apply] at positive
    rcases positive with ⟨_,⟨xs,hx,rfl⟩,nonzero⟩
    apply decide_eq_true
    rw [forestEq]
    simp only [forestEdges,List.map_map,List.sum_pos_iff_exists_pos_nat,List.mem_map,Function.comp_apply]
    exact ⟨_,⟨xs,inside xs hx,rfl⟩,nonzero⟩
  simpa [bad,fromTape,p] using transfer dominates
