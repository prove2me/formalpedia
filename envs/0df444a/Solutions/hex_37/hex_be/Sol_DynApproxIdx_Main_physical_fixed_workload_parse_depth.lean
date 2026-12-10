-- Prove2me | solution 1 for DynApproxIdx.Main.physical_fixed_workload_parse_depth
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T10:31:06.741219+00:00
-- url     : https://prove2.me/submissions/e23aae3a-07a9-466b-9d92-d92bea95dcd6

import Theorems.hex_a3.hex_71.Thm_DynApproxIdx_Main_physical_recompression_transcript_law
import Theorems.hex_59.hex_b3.Thm_DynApproxIdx_Main_fixed_workload_parse_depth
import Definitions.hex_25.hex_66.Def_DynApproxIdx_Main_ForestPartitionTape
open MeasureTheory DynApproxIdx.Main DynApproxIdx.Main.DeferredParseSides DynApproxIdx.Main.ForestPartitionTape
open scoped ENNReal
private theorem uniformPair {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    ((PMF.uniformOfFintype α).bind fun a=>(PMF.uniformOfFintype β).map (Prod.mk a))=PMF.uniformOfFintype (α×β) := by
  classical
  ext ⟨x,y⟩
  rw [PMF.bind_apply,PMF.uniformOfFintype_apply,Fintype.card_prod,Nat.cast_mul,ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))]
  have inner (j : α) : ((PMF.uniformOfFintype β).map (Prod.mk j)) (x,y) = if x=j then (Fintype.card β : ℝ≥0∞)⁻¹ else 0 := by
    by_cases h : x=j
    · subst j;simp [PMF.map_apply]
    · simp [PMF.map_apply,h]
  simp only [inner,PMF.uniformOfFintype_apply]
  simp [mul_ite]
private theorem paired {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α×β→γ) :
    ((PMF.uniformOfFintype α).bind fun a=>(PMF.uniformOfFintype β).map fun b=>f (a,b))=(PMF.uniformOfFintype (α×β)).map f := by
  rw [←uniformPair,PMF.map_bind]
  congr 1;funext a;rw [PMF.map_comp];rfl
private theorem uniformFirst {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α→γ) :
    (PMF.uniformOfFintype (α×β)).map (fun v=>f v.1)=(PMF.uniformOfFintype α).map f := by
  rw [←paired];unfold PMF.map
  congr 1;funext a;exact PMF.bind_const (PMF.uniformOfFintype β) (PMF.pure (f a))
private theorem uniformAcross {α β:Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e:α≃β):
    (PMF.uniformOfFintype α).map e=PMF.uniformOfFintype β:=by
  classical
  ext x
  rw [PMF.map_apply,PMF.uniformOfFintype_apply]
  have h (y:α):x=e y ↔ e.symm x=y:=by
    constructor
    · intro he;simp [he]
    · intro he;rw [←he];simp
  simp [h,Fintype.card_congr e]
private def partitionEquiv (U A:Finset ParseSymbol) (sub:A⊆U):
    World U ≃ ↥A.powerset × World {x:U // x.val∉A} where
  toFun w:= (⟨select U A w, Finset.mem_powerset.mpr (Finset.filter_subset ..)⟩,fun x=>w x.val)
  invFun v:=fun x=> if ha:x.val∈A then decide (x.val∈v.1.val) else v.2 ⟨x,ha⟩
  left_inv w:=by
    funext x;by_cases hx:x.val∈A <;>simp [select,hx,x.property]
  right_inv v:=by
    apply Prod.ext
    · apply Subtype.ext;ext x
      by_cases ha:x∈A
      · have hu:=sub ha;simp [select,ha,hu]
      · have outside:x∉v.1.val:=fun h=>ha (Finset.mem_powerset.mp v.1.property h)
        simp [select,ha,outside]
    · funext x;simp [x.property]
local instance sideNonempty (A:Finset ParseSymbol):Nonempty (↥A.powerset):=⟨⟨∅,Finset.empty_mem_powerset A⟩⟩
private theorem drawSide (U A:Finset ParseSymbol) (sub:A⊆U):
    (PMF.uniformOfFintype (World U)).map (select U A)=(PMF.uniformOfFintype (↥A.powerset)).map Subtype.val:=by
  letI:Nonempty (↥A.powerset):=⟨⟨∅,Finset.empty_mem_powerset _⟩⟩
  let e:=partitionEquiv U A sub
  calc
    _ = (PMF.uniformOfFintype (World U)).map ((fun v : ↥A.powerset × World {x:U // x.val∉A}=>v.1.val) ∘ e):=rfl
    _ = _ :=by rw [←PMF.map_comp,uniformAcross e];exact uniformFirst Subtype.val
private theorem tailNonneg (r:ℕ) (f:ParseForest):0 ≤ depthTail r f:=by
  induction r generalizing f with
  | zero=>simp [depthTail];split <;>norm_num
  | succ r ih=>exact div_nonneg (Finset.sum_nonneg (fun _ _=>ih _)) (Nat.cast_nonneg _)
private theorem firstRound (U:Finset ParseSymbol) (n:ℕ) (f:ParseForest) (sub:forestAlphabet f⊆U):
    ((PMF.uniformOfFintype (Fin (n+1)→World U)).map (failed U (n+1) f)) =
      (PMF.uniformOfFintype (↥(forestAlphabet f).powerset)).bind (fun side=>(PMF.uniformOfFintype (Fin n→World U)).map
        (failed U n (nextForest f side.val))) :=by
  let e:World U × (Fin n→World U) ≃ (Fin (n+1)→World U):=Fin.consEquiv (fun _=>World U)
  rw [←uniformAcross e,PMF.map_comp,←paired]
  let kernel (side:Finset ParseSymbol):=(PMF.uniformOfFintype (Fin n→World U)).map (failed U n (nextForest f side))
  have project (w:World U) (rest:Fin n→World U):
      failed U (n+1) f (e (w,rest))=failed U n (nextForest f (select U (forestAlphabet f) w)) rest:=by
    simp [e,failed,simulate,Fin.consEquiv]
  change ((PMF.uniformOfFintype (World U)).bind fun w=>(PMF.uniformOfFintype (Fin n→World U)).map
    (fun rest=>failed U (n+1) f (e (w,rest))))=_
  simp only [project]
  change ((PMF.uniformOfFintype (World U)).bind (kernel ∘ select U (forestAlphabet f)))=_
  rw [←PMF.bind_map,drawSide U _ sub,PMF.bind_map]
  rfl
private theorem probability (U:Finset ParseSymbol) (r:ℕ) (f:ParseForest) (cover:possibleSymbols r f⊆U):
    ((PMF.uniformOfFintype (Fin r→World U)).map (failed U r f)) true=ENNReal.ofReal (depthTail r f:ℝ):=by
  induction r generalizing f with
  | zero=>
    have h:failed U 0 f=Function.const _ (decide (0<forestEdges f)):=rfl
    rw [h,PMF.map_const]
    by_cases ok:0<forestEdges f <;>simp [depthTail,ok,PMF.pure_apply]
  | succ n ih=>
    let A:=forestAlphabet f
    have sub:A⊆U:=fun i hi=>cover (Finset.mem_union_left _ hi)
    have rest (side:↥A.powerset):possibleSymbols n (nextForest f side.val)⊆U:=by
      intro i hi;exact cover (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨side.val,side.property,hi⟩))
    rw [firstRound U n f sub,PMF.bind_apply,tsum_fintype]
    simp only [PMF.uniformOfFintype_apply]
    have reduce (v:↥A.powerset):((PMF.uniformOfFintype (Fin n→World U)).map (failed U n (nextForest f v.val))) true=ENNReal.ofReal (depthTail n (nextForest f v.val):ℝ):=ih _ (rest v)
    change (∑v:↥A.powerset,(Fintype.card (↥A.powerset):ℝ≥0∞)⁻¹ * _) = _
    simp only [reduce,←Finset.mul_sum,Fintype.card_coe]
    have pos:0<(A.powerset.card:ℝ):=by exact_mod_cast A.powerset_nonempty.card_pos
    rw [show depthTail (n+1) f = (∑ v∈A.powerset,depthTail n (nextForest f v))/(A.powerset.card:ℚ) by rfl]
    push_cast
    rw [ENNReal.ofReal_div_of_pos pos,ENNReal.ofReal_sum_of_nonneg (fun i _=>by exact_mod_cast tailNonneg n (nextForest f i)),ENNReal.ofReal_natCast,div_eq_mul_inv,mul_comm]
    congr 1
    exact Finset.sum_coe_sort A.powerset (fun side=>ENNReal.ofReal (depthTail n (nextForest f side):ℝ))
private theorem eventLe {α:Type} [Fintype α] [Nonempty α] (bad fail:α→Bool) (h:∀w,bad w=true → fail w=true):
    ((PMF.uniformOfFintype α).map bad) true ≤ ((PMF.uniformOfFintype α).map fail) true:=by
  simp only [PMF.map_apply,tsum_fintype]
  apply Finset.sum_le_sum
  intro i _
  cases eq:bad i with
  | false=>simp
  | true=>simp [h i eq]
private theorem boundWorkload : WorkloadEventBound:=by
  intro k s b ops hk valid r f U p n w addr bad inj pos enough implication
  let e:World (Fin r × ↥U) ≃ (Fin r→World U):=Equiv.curry (Fin r) (↥U) Bool
  let undo:World (Fin r × ↥U)→Bool:=fun v=>bad (inspect v p)
  let fail:=failed U r f ∘ e
  have physical:=physical_recompression_transcript_law _ p (fun _=>none) n w addr inj pos enough bad
  have same (env:World (Fin r × ↥U)):overlay (fun _=>none) env=env:=rfl
  simp only [same] at physical
  rw [physical]
  have gate:∀v,undo v=true → fail v=true:=implication
  calc
    _ ≤ ((PMF.uniformOfFintype (World (Fin r × ↥U))).map fail) true:=eventLe undo fail gate
    _ = ((PMF.uniformOfFintype (Fin r→World U)).map (failed U r f)) true:=by
      dsimp only [fail];rw [←PMF.map_comp,uniformAcross e]
    _ = ENNReal.ofReal (depthTail r f:ℝ):=probability _ _ _ (by rfl)
    _ ≤ _:=by
      apply ENNReal.ofReal_le_ofReal
      have tail : depthTail r f ≤ 1/(s:ℚ)^b := (fixed_workload_parse_depth k s b ops hk valid).2.2.2
      have casted : (depthTail r f:ℝ) ≤ ((1/(s:ℚ)^b:ℚ):ℝ) := Rat.cast_le.mpr tail
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_natCast] using casted
theorem solution :
    (∀ (U:Finset ParseSymbol) (r:ℕ) (f:ParseForest),possibleSymbols r f⊆U →
      ((PMF.uniformOfFintype (Fin r→World U)).map (failed U r f)) true=ENNReal.ofReal (depthTail r f:ℝ)) ∧ WorkloadEventBound := by
  exact ⟨probability,boundWorkload⟩
