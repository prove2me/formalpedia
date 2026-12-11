-- Prove2me | Definitions.hex_fd.hex_8e.Def_ZF209Chunk21_g2u
-- name    : ZF209Chunk21_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:24:45.115694+00:00
-- url     : https://prove2.me/theorems/fd8e0a45-d4ba-5e54-9a86-a439f06dd497
-- title:
--   ZF209Chunk21_g2u
-- statement:
--   ZF209Chunk21_g2u is a chunk in the ZF209 development, following the published Def_ZF209Chunk20_g2u chunk. It continues the predecessor argument in the staged cont-26 sequence.

module

public import Definitions.hex_04.hex_ff.Def_ZF209Chunk20_g2u

set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section

section
/-! unit: ExactSourceDecoderEquations (from ProofSources/ExactSourceDecoderEquations.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma sourceLeftGraph_eval (a n : M) : sourceLeftGraph.val.Evalb ![a,n] ↔
 ∃q,unpairLeftGraph.val.Evalb ![a,q] ∧ radix8QuotientGraph.val.Evalb ![q,n] := by
 rw [sourceLeftGraph,compositionGraph_eval]
 constructor
 · rintro ⟨w,ha,hw⟩
   have hv : w=![w 0] := by funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
   exact ⟨w 0,by rw [hv] at ha; exact ha,hw 0⟩
 · rintro ⟨q,ha,hq⟩
   refine ⟨![q],ha,?_⟩
   intro i; have hi : i=0 := Subsingleton.elim _ _; subst i; exact hq

lemma sourceRightGraph_eval (b n : M) : sourceRightGraph.val.Evalb ![b,n] ↔
 ∃q,unpairRightGraph.val.Evalb ![b,q] ∧ radix8QuotientGraph.val.Evalb ![q,n] := by
 rw [sourceRightGraph,compositionGraph_eval]
 constructor
 · rintro ⟨w,hb,hw⟩
   have hv : w=![w 0] := by funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
   exact ⟨w 0,by rw [hv] at hb; exact hb,hw 0⟩
 · rintro ⟨q,hb,hq⟩
   refine ⟨![q],hb,?_⟩
   intro i; have hi : i=0 := Subsingleton.elim _ _; subst i; exact hq

lemma source_decoder_reconstruction (n t a b : M)
 (ht : radix8ResidueGraph.val.Evalb ![t,n])
 (ha : sourceLeftGraph.val.Evalb ![a,n])
 (hb : sourceRightGraph.val.Evalb ![b,n]) : sourceNodeGraph.val.Evalb ![n,t,a,b] := by
 obtain ⟨hlt,q,hq⟩ := (radix8ResidueGraph_eval _ _).mp ht
 obtain ⟨q₁,ha,hq₁⟩ := (sourceLeftGraph_eval _ _).mp ha
 obtain ⟨q₂,hb,hq₂⟩ := (sourceRightGraph_eval _ _).mp hb
 obtain ⟨t₁,ht₁,hn₁⟩ := (radix8QuotientGraph_eval _ _).mp hq₁
 obtain ⟨t₂,ht₂,hn₂⟩ := (radix8QuotientGraph_eval _ _).mp hq₂
 have he₁ := (radix8_unique q₁ q t₁ t ht₁ hlt (hn₁.symm.trans hq)).1
 have he₂ := (radix8_unique q₂ q t₂ t ht₂ hlt (hn₂.symm.trans hq)).1
 subst q₁; subst q₂
 obtain ⟨b',hpa⟩ := (unpairLeftGraph_eval _ _).mp ha
 obtain ⟨a',hpb⟩ := (unpairRightGraph_eval _ _).mp hb
 have hpair := modelCantor_injective (hpa.symm.trans hpb)
 apply (sourceNodeGraph_eval _ _ _ _).mpr
 change n=8*modelCantor a b+t
 simpa only [hpa,hpair.2] using hq

lemma source_decoder_node (t a b : M) (ht : t<8) :
 radix8ResidueGraph.val.Evalb ![t,modelSourceNode t a b] ∧
 sourceLeftGraph.val.Evalb ![a,modelSourceNode t a b] ∧
 sourceRightGraph.val.Evalb ![b,modelSourceNode t a b] := by
 have hq : radix8QuotientGraph.val.Evalb ![modelCantor a b,modelSourceNode t a b] :=
   (radix8QuotientGraph_eval _ _).mpr ⟨t,ht,rfl⟩
 refine ⟨(radix8ResidueGraph_eval _ _).mpr ⟨ht,modelCantor a b,rfl⟩,?_,?_⟩
 · exact (sourceLeftGraph_eval _ _).mpr ⟨modelCantor a b,(unpairLeftGraph_eval _ _).mpr ⟨b,rfl⟩,hq⟩
 · exact (sourceRightGraph_eval _ _).mpr ⟨modelCantor a b,(unpairRightGraph_eval _ _).mpr ⟨a,rfl⟩,hq⟩

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactBinderDescent (from ProofSources/ExactBinderDescent.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma modelSourceNode_left_succ_lt (t a b : M) (ht : 1<t) :
 a+1<modelSourceNode t a b := by
 have hp : modelCantor a b≤8*modelCantor a b := by
   simpa only [one_mul] using (mul_le_mul_of_nonneg_right
     (le_of_lt (model_one_lt_eight (M := M))) (show 0≤modelCantor a b by simp))
 have ha : a≤8*modelCantor a b := le_trans (modelCantor_left_le a b) hp
 have hle : a+1≤8*modelCantor a b+1 := _root_.add_le_add ha (_root_.le_refl _)
 have hlt : 8*modelCantor a b+1<8*modelCantor a b+t := by
   simpa only [add_comm] using (_root_.add_lt_add_left ht (8*modelCantor a b))
 exact lt_of_le_of_lt hle hlt

lemma modelBinderIndex_descent (d t a : M) (ht : 1<t) :
 modelCantor (d+1) a<modelCantor d (modelSourceNode t a 0) := by
 apply modelCantor_sum_lt
 have h := _root_.add_lt_add_left (modelSourceNode_left_succ_lt t a 0 ht) d
 simpa only [add_assoc,add_comm,add_left_comm] using h

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactSourceShiftModel (from ProofSources/ExactSourceShiftModel.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def modelSourceShift (d n : M) : M :=
 let i := modelCantor d n
 znth ((sourceShiftHistory (M := M)).result ![] (i+1)) i

lemma modelSourceShift_step (d n : M) : modelSourceShift d n =
 modelTransformStep shiftIndexGraph shiftIndexGraph_total
   ((sourceShiftHistory (M := M)).result ![] (modelCantor d n)) (modelCantor d n) := by
 unfold modelSourceShift
 rw [show sourceShiftHistory (M := M)=historyConstruction (transformStepGraph shiftIndexGraph)
   (transformStepGraph_total shiftIndexGraph shiftIndexGraph_total) from rfl]
 rw [history_last]
 apply (transformStepGraph_eval shiftIndexGraph shiftIndexGraph_total _ _ _).mp
 exact (graphValue_spec (transformStepGraph shiftIndexGraph)
   (transformStepGraph_total shiftIndexGraph shiftIndexGraph_total) _ _).mpr rfl

lemma modelSourceShift_lookup (d n w : M) (hi : modelCantor d n<w) :
 znth ((sourceShiftHistory (M := M)).result ![] w) (modelCantor d n)=modelSourceShift d n := by
 exact history_stable (transformStepGraph shiftIndexGraph)
   (transformStepGraph_total shiftIndexGraph shiftIndexGraph_total) ![]
   (modelCantor d n) (modelCantor d n+1) w (lt_add_one _) (succ_le_iff_lt.mpr hi)

def sourceShiftGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
 (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((historyBlueprint (transformStepGraph shiftIndexGraph)).resultDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)]) :> (![])))) (znthDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))))))))

lemma sourceShiftGraph_eval (z d n : M) : sourceShiftGraph.val.Evalb ![z,d,n] ↔ z=modelSourceShift d n := by
 let c := sourceShiftHistory (M := M)
 simp [sourceShiftGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq,modelCantor_defined.iff,c.result_defined_iff,znth_defined.iff]
 have hv (x : M) : (fun _ : Fin 1 => x)=![x] := by
   funext j; have hj : j=0 := Subsingleton.elim _ _; subst j; rfl
 simp only [hv]
 simp [modelSourceShift]
 rfl

end ZFR.ArithmeticRepresentation
end

section
/-! unit: GenericSourceTransformModel (from ProofSources/GenericSourceTransformModel.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation.GenericTransform
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable (idx : 𝚺ᴬ₁.Semisentence 3) (hi : GraphTotalIn (M:=M) idx)
noncomputable def transformHistory : PR.Construction M (historyBlueprint (transformStepGraph idx)) :=
 historyConstruction (transformStepGraph idx) (transformStepGraph_total idx hi)
noncomputable def modelTransform (d n : M) : M :=
 znth ((transformHistory idx hi).result ![] (modelCantor d n+1)) (modelCantor d n)
lemma modelTransform_step (d n : M) : modelTransform idx hi d n =
 modelTransformStep idx hi ((transformHistory idx hi).result ![] (modelCantor d n)) (modelCantor d n) := by
 unfold modelTransform transformHistory
 rw [history_last]
 apply (transformStepGraph_eval idx hi _ _ _).mp
 exact (graphValue_spec (transformStepGraph idx) (transformStepGraph_total idx hi) _ _).mpr rfl
lemma modelTransform_lookup (d n w : M) (h:modelCantor d n<w) :
 znth ((transformHistory idx hi).result ![] w) (modelCantor d n)=modelTransform idx hi d n :=
 history_stable (transformStepGraph idx) (transformStepGraph_total idx hi) ![]
 (modelCantor d n) (modelCantor d n+1) w (lt_add_one _) (succ_le_iff_lt.mpr h)
def transformGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
 (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((historyBlueprint (transformStepGraph idx)).resultDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)]) :> (![])))) (znthDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))))))))
lemma transformGraph_eval (z d n : M) : (transformGraph idx).val.Evalb ![z,d,n] ↔ z=modelTransform idx hi d n := by
 let c := transformHistory idx hi
 simp [transformGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons',Matrix.empty_eq,
 modelCantor_defined.iff,c.result_defined_iff,znth_defined.iff]
 have hv (x:M) : (fun _ : Fin 1 => x)=![x] := by
  funext j; have hj:j=0 := Subsingleton.elim _ _; subst j; rfl
 simp only [hv]
 rfl
end ZFR.ArithmeticRepresentation.GenericTransform
end

section
/-! unit: ModelNumeralOrder (from ProofSources/ModelNumeralOrder.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma model_natCast_strictMono : StrictMono (fun n : Nat => (n:M)) := by
 apply strictMono_nat_of_lt_succ
 intro n
 change (n:M)<(n:M)+1
 exact lt_add_one (n:M)

lemma model_natCast_lt {m n : Nat} (h : m<n) : (m:M)<(n:M) :=
 model_natCast_strictMono h

end ZFR.ArithmeticRepresentation
end

section
/-! unit: GenericSourceTransformEquations (from ProofSources/GenericSourceTransformEquations.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation.GenericTransform
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable (idx : 𝚺ᴬ₁.Semisentence 3) (hi : GraphTotalIn (M:=M) idx)

lemma modelTransform_branch (d n t a b : M)
 (ht : radix8ResidueGraph.val.Evalb ![t,n])
 (ha : sourceLeftGraph.val.Evalb ![a,n])
 (hb : sourceRightGraph.val.Evalb ![b,n]) :
 (transformBranchGraph idx).val.Evalb
 ![modelTransform idx hi d n, (transformHistory idx hi).result ![] (modelCantor d n),d,n,t,a,b] := by
 have he := modelTransform_step idx hi d n
 unfold modelTransformStep at he
 have hd : graphValue unpairLeftGraph unpairLeftGraph_total ![modelCantor d n]=d := modelUnpairLeft_pair d n
 have hn : graphValue unpairRightGraph unpairRightGraph_total ![modelCantor d n]=n := modelUnpairRight_pair d n
 rw [hd,hn] at he
 dsimp only at he
 have ht' := (graphValue_spec radix8ResidueGraph radix8ResidueGraph_total t ![n]).mp ht
 have ha' := (graphValue_spec sourceLeftGraph sourceLeftGraph_total a ![n]).mp ha
 have hb' := (graphValue_spec sourceRightGraph sourceRightGraph_total b ![n]).mp hb
 rw [←ht',←ha',←hb'] at he
 exact (graphValue_spec (transformBranchGraph idx)
   (transformBranchGraph_total idx hi) _ _).mpr he

lemma modelTransform_zero (d : M) : modelTransform idx hi d 0=0 := by
 obtain ⟨t,ht,_⟩ := radix8ResidueGraph_total (M := M) ![0]
 obtain ⟨a,ha,_⟩ := sourceLeftGraph_total (M := M) ![0]
 obtain ⟨b,hb,_⟩ := sourceRightGraph_total (M := M) ![0]
 have h := (transformBranchGraph_eval idx hi _ _ _ _ _ _ _).mp
   (modelTransform_branch idx hi d 0 t a b ht ha hb)
 simpa using h

lemma modelTransform_node_branch (d t a b : M) (ht : t<8) :
 (transformBranchGraph idx).val.Evalb
 ![modelTransform idx hi d (modelSourceNode t a b),
 (transformHistory idx hi).result ![] (modelCantor d (modelSourceNode t a b)),
 d,modelSourceNode t a b,t,a,b] := by
 obtain ⟨ht,ha,hb⟩ := source_decoder_node t a b ht
 exact modelTransform_branch idx hi d _ _ _ _ ht ha hb

lemma modelSourceNode_pos_of_tag (t a b : M) (ht : 0<t) : 0<modelSourceNode t a b :=
 lt_of_lt_of_le ht (by simp [modelSourceNode])

lemma modelTransform_binary_left (d t a b : M) (hn : 0<modelSourceNode t a b) :
 znth ((transformHistory idx hi).result ![] (modelCantor d (modelSourceNode t a b)))
  (modelCantor d a)=modelTransform idx hi d a := by
 apply modelTransform_lookup idx hi
 apply modelCantor_sum_lt
 simpa only [add_comm] using (_root_.add_lt_add_left (modelSourceNode_left_lt t a b hn) d)

lemma modelTransform_binary_right (d t a b : M) (hn : 0<modelSourceNode t a b) :
 znth ((transformHistory idx hi).result ![] (modelCantor d (modelSourceNode t a b)))
  (modelCantor d b)=modelTransform idx hi d b := by
 apply modelTransform_lookup idx hi
 apply modelCantor_sum_lt
 simpa only [add_comm] using (_root_.add_lt_add_left (modelSourceNode_right_lt t a b hn) d)

lemma modelTransform_binary (d t a b : M) (ht : t=3 ∨ t=4 ∨ t=5) :
 modelTransform idx hi d (modelSourceNode t a b)=modelSourceNode t (modelTransform idx hi d a) (modelTransform idx hi d b) := by
 have hp : 0<t := by
   rcases ht with h|h|h
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<3 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<4 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<5 by decide))
 have hb : t<8 := by
   rcases ht with h|h|h
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (3:Nat)<8 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (4:Nat)<8 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (5:Nat)<8 by decide))
 have hn := modelSourceNode_pos_of_tag t a b hp
 have h := (transformBranchGraph_eval idx hi _ _ _ _ _ _ _).mp
   (modelTransform_node_branch idx hi d t a b hb)
 rw [modelTransform_binary_left idx hi d t a b hn,modelTransform_binary_right idx hi d t a b hn] at h
 rcases ht with htag|htag|htag <;> subst t <;> simpa [ne_of_gt hn] using h

lemma modelTransform_atomic (d t a b : M) (ht : t=1 ∨ t=2) :
 modelTransform idx hi d (modelSourceNode t a b)=modelSourceNode t
   (graphValue idx hi ![d,a])
   (graphValue idx hi ![d,b]) := by
 have hp : 0<t := by
   rcases ht with h|h
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<1 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<2 by decide))
 have hb : t<8 := by
   rcases ht with h|h
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (1:Nat)<8 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (2:Nat)<8 by decide))
 have hn := modelSourceNode_pos_of_tag t a b hp
 have h := (transformBranchGraph_eval idx hi _ _ _ _ _ _ _).mp
   (modelTransform_node_branch idx hi d t a b hb)
 rcases ht with htag|htag <;> subst t <;> simpa [ne_of_gt hn] using h

lemma modelTransform_binder (d t a : M) (ht : t=6 ∨ t=7) :
 modelTransform idx hi d (modelSourceNode t a 0)=modelSourceNode t (modelTransform idx hi (d+1) a) 0 := by
 have hp : 0<t := by
   rcases ht with h|h
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<6 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<7 by decide))
 have hb : t<8 := by
   rcases ht with h|h
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (6:Nat)<8 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (7:Nat)<8 by decide))
 have hgt : 1<t := by
   rcases ht with h|h
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (1:Nat)<6 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (1:Nat)<7 by decide))
 have hn := modelSourceNode_pos_of_tag t a 0 hp
 have h := (transformBranchGraph_eval idx hi _ _ _ _ _ _ _).mp
   (modelTransform_node_branch idx hi d t a 0 hb)
 rw [modelTransform_lookup idx hi (d+1) a _ (modelBinderIndex_descent d t a hgt)] at h
 rcases ht with htag|htag <;> subst t <;> simpa [ne_of_gt hn] using h


lemma modelTransform_malformed (d n t a b : M)
 (ht : radix8ResidueGraph.val.Evalb ![t,n])
 (ha : sourceLeftGraph.val.Evalb ![a,n])
 (hb : sourceRightGraph.val.Evalb ![b,n])
 (hbad : ¬(t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ ((t=6 ∨ t=7) ∧ b=0))) :
 modelTransform idx hi d n=0 := by
 have h := (transformBranchGraph_eval idx hi _ _ _ _ _ _ _).mp
   (modelTransform_branch idx hi d n t a b ht ha hb)
 rcases h with ⟨_,hz⟩|⟨_,h⟩
 · exact hz
 rcases h with ⟨h,_⟩|⟨h,_⟩|⟨h,hb,_⟩|⟨_,hz⟩
 · exfalso; apply hbad; rcases h with h|h
   · exact Or.inl h
   · exact Or.inr (Or.inl h)
 · exfalso; apply hbad; rcases h with h|h|h
   · exact Or.inr (Or.inr (Or.inl h))
   · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
 · exact False.elim (hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h,hb⟩))))))
 · exact hz

end ZFR.ArithmeticRepresentation.GenericTransform
end

section
/-! unit: ExactSourceShiftEquations (from ProofSources/ExactSourceShiftEquations.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma modelSourceShift_branch (d n t a b : M)
 (ht : radix8ResidueGraph.val.Evalb ![t,n])
 (ha : sourceLeftGraph.val.Evalb ![a,n])
 (hb : sourceRightGraph.val.Evalb ![b,n]) :
 (transformBranchGraph shiftIndexGraph).val.Evalb
 ![modelSourceShift d n, (sourceShiftHistory (M := M)).result ![] (modelCantor d n),d,n,t,a,b] := by
 have he := modelSourceShift_step d n
 unfold modelTransformStep at he
 have hd : graphValue unpairLeftGraph unpairLeftGraph_total ![modelCantor d n]=d := modelUnpairLeft_pair d n
 have hn : graphValue unpairRightGraph unpairRightGraph_total ![modelCantor d n]=n := modelUnpairRight_pair d n
 rw [hd,hn] at he
 dsimp only at he
 have ht' := (graphValue_spec radix8ResidueGraph radix8ResidueGraph_total t ![n]).mp ht
 have ha' := (graphValue_spec sourceLeftGraph sourceLeftGraph_total a ![n]).mp ha
 have hb' := (graphValue_spec sourceRightGraph sourceRightGraph_total b ![n]).mp hb
 rw [←ht',←ha',←hb'] at he
 exact (graphValue_spec (transformBranchGraph shiftIndexGraph)
   (transformBranchGraph_total shiftIndexGraph shiftIndexGraph_total) _ _).mpr he

lemma modelSourceShift_zero (d : M) : modelSourceShift d 0=0 := by
 obtain ⟨t,ht,_⟩ := radix8ResidueGraph_total (M := M) ![0]
 obtain ⟨a,ha,_⟩ := sourceLeftGraph_total (M := M) ![0]
 obtain ⟨b,hb,_⟩ := sourceRightGraph_total (M := M) ![0]
 have h := (transformBranchGraph_eval shiftIndexGraph shiftIndexGraph_total _ _ _ _ _ _ _).mp
   (modelSourceShift_branch d 0 t a b ht ha hb)
 simpa using h

lemma modelSourceShift_node_branch (d t a b : M) (ht : t<8) :
 (transformBranchGraph shiftIndexGraph).val.Evalb
 ![modelSourceShift d (modelSourceNode t a b),
 (sourceShiftHistory (M := M)).result ![] (modelCantor d (modelSourceNode t a b)),
 d,modelSourceNode t a b,t,a,b] := by
 obtain ⟨ht,ha,hb⟩ := source_decoder_node t a b ht
 exact modelSourceShift_branch d _ _ _ _ ht ha hb

lemma modelSourceNode_pos_of_tag (t a b : M) (ht : 0<t) : 0<modelSourceNode t a b :=
 lt_of_lt_of_le ht (by simp [modelSourceNode])

lemma modelSourceShift_binary_left (d t a b : M) (hn : 0<modelSourceNode t a b) :
 znth ((sourceShiftHistory (M := M)).result ![] (modelCantor d (modelSourceNode t a b)))
  (modelCantor d a)=modelSourceShift d a := by
 apply modelSourceShift_lookup
 apply modelCantor_sum_lt
 simpa only [add_comm] using (_root_.add_lt_add_left (modelSourceNode_left_lt t a b hn) d)

lemma modelSourceShift_binary_right (d t a b : M) (hn : 0<modelSourceNode t a b) :
 znth ((sourceShiftHistory (M := M)).result ![] (modelCantor d (modelSourceNode t a b)))
  (modelCantor d b)=modelSourceShift d b := by
 apply modelSourceShift_lookup
 apply modelCantor_sum_lt
 simpa only [add_comm] using (_root_.add_lt_add_left (modelSourceNode_right_lt t a b hn) d)

lemma modelSourceShift_binary (d t a b : M) (ht : t=3 ∨ t=4 ∨ t=5) :
 modelSourceShift d (modelSourceNode t a b)=modelSourceNode t (modelSourceShift d a) (modelSourceShift d b) := by
 have hp : 0<t := by
   rcases ht with h|h|h
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<3 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<4 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<5 by decide))
 have hb : t<8 := by
   rcases ht with h|h|h
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (3:Nat)<8 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (4:Nat)<8 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (5:Nat)<8 by decide))
 have hn := modelSourceNode_pos_of_tag t a b hp
 have h := (transformBranchGraph_eval shiftIndexGraph shiftIndexGraph_total _ _ _ _ _ _ _).mp
   (modelSourceShift_node_branch d t a b hb)
 rw [modelSourceShift_binary_left d t a b hn,modelSourceShift_binary_right d t a b hn] at h
 rcases ht with htag|htag|htag <;> subst t <;> simpa [ne_of_gt hn] using h

lemma modelSourceShift_atomic (d t a b : M) (ht : t=1 ∨ t=2) :
 modelSourceShift d (modelSourceNode t a b)=modelSourceNode t
   (graphValue shiftIndexGraph shiftIndexGraph_total ![d,a])
   (graphValue shiftIndexGraph shiftIndexGraph_total ![d,b]) := by
 have hp : 0<t := by
   rcases ht with h|h
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<1 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<2 by decide))
 have hb : t<8 := by
   rcases ht with h|h
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (1:Nat)<8 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (2:Nat)<8 by decide))
 have hn := modelSourceNode_pos_of_tag t a b hp
 have h := (transformBranchGraph_eval shiftIndexGraph shiftIndexGraph_total _ _ _ _ _ _ _).mp
   (modelSourceShift_node_branch d t a b hb)
 rcases ht with htag|htag <;> subst t <;> simpa [ne_of_gt hn] using h

lemma modelSourceShift_binder (d t a : M) (ht : t=6 ∨ t=7) :
 modelSourceShift d (modelSourceNode t a 0)=modelSourceNode t (modelSourceShift (d+1) a) 0 := by
 have hp : 0<t := by
   rcases ht with h|h
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<6 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (0:Nat)<7 by decide))
 have hb : t<8 := by
   rcases ht with h|h
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (6:Nat)<8 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (7:Nat)<8 by decide))
 have hgt : 1<t := by
   rcases ht with h|h
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (1:Nat)<6 by decide))
   · rw [h]; simpa using (model_natCast_lt (M := M) (show (1:Nat)<7 by decide))
 have hn := modelSourceNode_pos_of_tag t a 0 hp
 have h := (transformBranchGraph_eval shiftIndexGraph shiftIndexGraph_total _ _ _ _ _ _ _).mp
   (modelSourceShift_node_branch d t a 0 hb)
 rw [modelSourceShift_lookup (d+1) a _ (modelBinderIndex_descent d t a hgt)] at h
 rcases ht with htag|htag <;> subst t <;> simpa [ne_of_gt hn] using h


lemma modelSourceShift_malformed (d n t a b : M)
 (ht : radix8ResidueGraph.val.Evalb ![t,n])
 (ha : sourceLeftGraph.val.Evalb ![a,n])
 (hb : sourceRightGraph.val.Evalb ![b,n])
 (hbad : ¬(t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ ((t=6 ∨ t=7) ∧ b=0))) :
 modelSourceShift d n=0 := by
 have h := (transformBranchGraph_eval shiftIndexGraph shiftIndexGraph_total _ _ _ _ _ _ _).mp
   (modelSourceShift_branch d n t a b ht ha hb)
 rcases h with ⟨_,hz⟩|⟨_,h⟩
 · exact hz
 rcases h with ⟨h,_⟩|⟨h,_⟩|⟨h,hb,_⟩|⟨_,hz⟩
 · exfalso; apply hbad; rcases h with h|h
   · exact Or.inl h
   · exact Or.inr (Or.inl h)
 · exfalso; apply hbad; rcases h with h|h|h
   · exact Or.inr (Or.inr (Or.inl h))
   · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
 · exact False.elim (hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h,hb⟩))))))
 · exact hz

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactSourceShiftNat (from ProofSources/ExactSourceShiftNat.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
open C209Soundness

lemma modelSourceNode_nat (t a b : Nat) : modelSourceNode t a b=sourceNode t a b := by
 simp only [modelSourceNode,modelCantor_nat,sourceNode]
 rfl

lemma shiftIndexValue_nat (d i : Nat) :
 graphValue shiftIndexGraph shiftIndexGraph_total ![d,i]=sourceShiftIndex d i := by
 apply (shiftIndexGraph_exact _ _ _).mp
 exact (graphValue_spec shiftIndexGraph shiftIndexGraph_total _ _).mpr rfl

lemma modelSourceShift_nat (d n : Nat) : modelSourceShift d n=sourceShift d n := by
 induction n using Nat.strong_induction_on generalizing d with
 | h n ih =>
  by_cases hn : n=0
  · subst n
    rw [modelSourceShift_zero]
    simp [sourceShift,sourceTransform]
  let t := n%8
  let a := (C209Soundness.unpair (n/8)).1
  let b := (C209Soundness.unpair (n/8)).2
  have ha : a<n := lt_of_le_of_lt (C209Soundness.unpair_left_le (n/8)) (Nat.div_lt_self (by omega) (by omega))
  have hb : b<n := lt_of_le_of_lt (C209Soundness.unpair_right_le (n/8)) (Nat.div_lt_self (by omega) (by omega))
  have he : n=modelSourceNode t a b := by
    rw [modelSourceNode_nat]
    unfold sourceNode
    dsimp [t,a,b]
    rw [C209Soundness.unpair_spec]
    omega
  have htG : radix8ResidueGraph.val.Evalb ![t,n] := (radix8ResidueGraph_nat _ _).mpr rfl
  have haG : sourceLeftGraph.val.Evalb ![a,n] := (sourceLeftGraph_nat _ _).mpr rfl
  have hbG : sourceRightGraph.val.Evalb ![b,n] := (sourceRightGraph_nat _ _).mpr rfl
  change modelSourceShift d n=sourceTransform sourceShiftIndex d n
  rw [sourceTransform,dif_neg hn]
  change modelSourceShift d n =
   if t=1 then sourceNode 1 (sourceShiftIndex d a) (sourceShiftIndex d b)
   else if t=2 then sourceNode 2 (sourceShiftIndex d a) (sourceShiftIndex d b)
   else if t=3 then sourceNode 3 (sourceShift d a) (sourceShift d b)
   else if t=4 then sourceNode 4 (sourceShift d a) (sourceShift d b)
   else if t=5 then sourceNode 5 (sourceShift d a) (sourceShift d b)
   else if t=6 ∧ b=0 then sourceNode 6 (sourceShift (d+1) a) 0
   else if t=7 ∧ b=0 then sourceNode 7 (sourceShift (d+1) a) 0
   else 0
  by_cases h1 : t=1
  · have hm := modelSourceShift_atomic d t a b (Or.inl h1)
    rw [←he,modelSourceNode_nat,shiftIndexValue_nat,shiftIndexValue_nat] at hm
    simpa [h1] using hm
  by_cases h2 : t=2
  · have hm := modelSourceShift_atomic d t a b (Or.inr h2)
    rw [←he,modelSourceNode_nat,shiftIndexValue_nat,shiftIndexValue_nat] at hm
    simpa [h1,h2] using hm
  by_cases h3 : t=3
  · have hm := modelSourceShift_binary d t a b (Or.inl h3)
    rw [←he,modelSourceNode_nat,ih a ha d,ih b hb d] at hm
    simpa [h1,h2,h3] using hm
  by_cases h4 : t=4
  · have hm := modelSourceShift_binary d t a b (Or.inr (Or.inl h4))
    rw [←he,modelSourceNode_nat,ih a ha d,ih b hb d] at hm
    simpa [h1,h2,h3,h4] using hm
  by_cases h5 : t=5
  · have hm := modelSourceShift_binary d t a b (Or.inr (Or.inr h5))
    rw [←he,modelSourceNode_nat,ih a ha d,ih b hb d] at hm
    simpa [h1,h2,h3,h4,h5] using hm
  by_cases h6 : t=6 ∧ b=0
  · have he' : n=modelSourceNode t a 0 := by simpa only [h6.2] using he
    have hm := modelSourceShift_binder d t a (Or.inl h6.1)
    rw [←he',modelSourceNode_nat,ih a ha (d+1)] at hm
    simpa [h1,h2,h3,h4,h5,h6] using hm
  by_cases h7 : t=7 ∧ b=0
  · have he' : n=modelSourceNode t a 0 := by simpa only [h7.2] using he
    have hm := modelSourceShift_binder d t a (Or.inr h7.1)
    rw [←he',modelSourceNode_nat,ih a ha (d+1)] at hm
    simpa [h1,h2,h3,h4,h5,h6,h7] using hm
  · have hbad : ¬(t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ ((t=6 ∨ t=7) ∧ b=0)) := by tauto
    have hm := modelSourceShift_malformed d n t a b htG haG hbG hbad
    simpa [h1,h2,h3,h4,h5,h6,h7] using hm

lemma sourceShiftGraph_nat (z d n : Nat) :
 sourceShiftGraph.val.Evalb ![z,d,n] ↔ z=sourceShift d n := by
 rw [sourceShiftGraph_eval,modelSourceShift_nat]

end ZFR.ArithmeticRepresentation
end

section
/-! unit: GenericSourceTransformNat (from ProofSources/GenericSourceTransformNat.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation.GenericTransform
open C209Soundness
lemma modelTransform_nat (idx : 𝚺ᴬ₁.Semisentence 3) (hi : GraphTotalIn (M:=Nat) idx)
 (f : Nat → Nat → Nat) (hIndex : ∀d i, graphValue idx hi ![d,i]=f d i) (d n : Nat) : modelTransform idx hi d n=(sourceTransform f) d n := by
 induction n using Nat.strong_induction_on generalizing d with
 | h n ih =>
  by_cases hn : n=0
  · subst n
    rw [modelTransform_zero idx hi]
    simp [sourceTransform]
  let t := n%8
  let a := (C209Soundness.unpair (n/8)).1
  let b := (C209Soundness.unpair (n/8)).2
  have ha : a<n := lt_of_le_of_lt (C209Soundness.unpair_left_le (n/8)) (Nat.div_lt_self (by omega) (by omega))
  have hb : b<n := lt_of_le_of_lt (C209Soundness.unpair_right_le (n/8)) (Nat.div_lt_self (by omega) (by omega))
  have he : n=modelSourceNode t a b := by
    rw [modelSourceNode_nat]
    unfold sourceNode
    dsimp [t,a,b]
    rw [C209Soundness.unpair_spec]
    omega
  have htG : radix8ResidueGraph.val.Evalb ![t,n] := (radix8ResidueGraph_nat _ _).mpr rfl
  have haG : sourceLeftGraph.val.Evalb ![a,n] := (sourceLeftGraph_nat _ _).mpr rfl
  have hbG : sourceRightGraph.val.Evalb ![b,n] := (sourceRightGraph_nat _ _).mpr rfl
  change modelTransform idx hi d n=sourceTransform f d n
  rw [sourceTransform,dif_neg hn]
  change modelTransform idx hi d n =
   if t=1 then sourceNode 1 (f d a) (f d b)
   else if t=2 then sourceNode 2 (f d a) (f d b)
   else if t=3 then sourceNode 3 ((sourceTransform f) d a) ((sourceTransform f) d b)
   else if t=4 then sourceNode 4 ((sourceTransform f) d a) ((sourceTransform f) d b)
   else if t=5 then sourceNode 5 ((sourceTransform f) d a) ((sourceTransform f) d b)
   else if t=6 ∧ b=0 then sourceNode 6 ((sourceTransform f) (d+1) a) 0
   else if t=7 ∧ b=0 then sourceNode 7 ((sourceTransform f) (d+1) a) 0
   else 0
  by_cases h1 : t=1
  · have hm := modelTransform_atomic idx hi d t a b (Or.inl h1)
    rw [←he,modelSourceNode_nat,hIndex,hIndex] at hm
    simpa [h1] using hm
  by_cases h2 : t=2
  · have hm := modelTransform_atomic idx hi d t a b (Or.inr h2)
    rw [←he,modelSourceNode_nat,hIndex,hIndex] at hm
    simpa [h1,h2] using hm
  by_cases h3 : t=3
  · have hm := modelTransform_binary idx hi d t a b (Or.inl h3)
    rw [←he,modelSourceNode_nat,ih a ha d,ih b hb d] at hm
    simpa [h1,h2,h3] using hm
  by_cases h4 : t=4
  · have hm := modelTransform_binary idx hi d t a b (Or.inr (Or.inl h4))
    rw [←he,modelSourceNode_nat,ih a ha d,ih b hb d] at hm
    simpa [h1,h2,h3,h4] using hm
  by_cases h5 : t=5
  · have hm := modelTransform_binary idx hi d t a b (Or.inr (Or.inr h5))
    rw [←he,modelSourceNode_nat,ih a ha d,ih b hb d] at hm
    simpa [h1,h2,h3,h4,h5] using hm
  by_cases h6 : t=6 ∧ b=0
  · have he' : n=modelSourceNode t a 0 := by simpa only [h6.2] using he
    have hm := modelTransform_binder idx hi d t a (Or.inl h6.1)
    rw [←he',modelSourceNode_nat,ih a ha (d+1)] at hm
    simpa [h1,h2,h3,h4,h5,h6] using hm
  by_cases h7 : t=7 ∧ b=0
  · have he' : n=modelSourceNode t a 0 := by simpa only [h7.2] using he
    have hm := modelTransform_binder idx hi d t a (Or.inr h7.1)
    rw [←he',modelSourceNode_nat,ih a ha (d+1)] at hm
    simpa [h1,h2,h3,h4,h5,h6,h7] using hm
  · have hbad : ¬(t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ ((t=6 ∨ t=7) ∧ b=0)) := by tauto
    have hm := modelTransform_malformed idx hi d n t a b htG haG hbG hbad
    simpa [h1,h2,h3,h4,h5,h6,h7] using hm

end ZFR.ArithmeticRepresentation.GenericTransform
end

section
/-! unit: NamedTranslation (from ProofSources/NamedTranslation.lean) -/
section
namespace ZFR

/-- Mapping a named variable into a context extended by its nearest binder. -/
def bindName (i : Nat) (ρ : Nat → Nat) : Nat → Nat :=
  fun j => if j = i then 0 else ρ j + 1

/-- Exact named-formula to de Bruijn source translation. Truth is Bot→Bot. -/
def translate (ρ : Nat → Nat) : C209Soundness.Formula → Formula
  | .truth => .imp .bot .bot
  | .mem i j => .mem (ρ i) (ρ j)
  | .eq i j => .eq (ρ i) (ρ j)
  | .imp p q => .imp (translate ρ p) (translate ρ q)
  | .all i p => .all (translate (bindName i ρ) p)

theorem lift_bindName (σ ρ : Nat → Nat) (i : Nat) :
    (fun j => lift σ (bindName i ρ j)) = bindName i (fun j => σ (ρ j)) := by
  funext j
  by_cases h : j = i <;> simp [bindName, h, lift]

/-- Free renaming commutes with translation even through repeated named binders. -/
theorem rename_translate (p : C209Soundness.Formula) (σ ρ : Nat → Nat) :
    rename σ (translate ρ p) = translate (fun j => σ (ρ j)) p := by
  induction p generalizing σ ρ with
  | truth => rfl
  | mem i j => rfl
  | eq i j => rfl
  | imp p q ihp ihq => simp [translate, rename, ihp, ihq]
  | all i p ih =>
      simp only [translate, rename]
      rw [ih, lift_bindName]

/-- Renaming used for a C generalization at label i. It sends i to the new
    eigenvariable and shifts all other free indices. -/
def generalizeMap (i : Nat) : Nat → Nat := bindName i id

theorem generalize_translation (i : Nat) (p : C209Soundness.Formula) :
    rename (generalizeMap i) (translate id p) = translate (bindName i id) p := by
  simpa [generalizeMap] using rename_translate p (bindName i id) id

universe u
/-- Interpretation of a de Bruijn assignment after pushing an eigenvariable. -/
def pushValue {α : Type u} (s : Nat → α) (x : α) : Nat → α
  | 0 => x
  | n + 1 => s n

def eval {α : Type u} (mem : α → α → Prop) : Formula → (Nat → α) → Prop
  | .bot, _ => False
  | .mem i j, s => mem (s i) (s j)
  | .eq i j, s => s i = s j
  | .and p q, s => eval mem p s ∧ eval mem q s
  | .or p q, s => eval mem p s ∨ eval mem q s
  | .imp p q, s => eval mem p s → eval mem q s
  | .all p, s => ∀ x, eval mem p (pushValue s x)
  | .ex p, s => ∃ x, eval mem p (pushValue s x)

theorem pushed_binding {α : Type u} (s : Nat → α) (ρ : Nat → Nat)
    (i : Nat) (x : α) :
    (fun j => pushValue s x (bindName i ρ j)) =
      C209Soundness.update (fun j => s (ρ j)) i x := by
  funext j
  by_cases h : j = i <;> simp [pushValue, bindName, C209Soundness.update, h]

/-- Semantic preservation for the precise translation, including arbitrary
    repeated/shadowing binders. No injectivity or freshness assumption on ρ. -/
theorem eval_translate {α : Type u} (mem : α → α → Prop)
    (p : C209Soundness.Formula) (ρ : Nat → Nat) (s : Nat → α) :
    eval mem (translate ρ p) s ↔ p.eval mem (fun j => s (ρ j)) := by
  induction p generalizing ρ s with
  | truth => simp [translate, eval, C209Soundness.Formula.eval]
  | mem i j => rfl
  | eq i j => rfl
  | imp p q ihp ihq =>
      simp only [translate, eval, C209Soundness.Formula.eval, ihp, ihq]
  | all i p ih =>
      simp only [translate, eval, C209Soundness.Formula.eval]
      constructor
      · intro h x
        have hx := (ih (bindName i ρ) (pushValue s x)).mp (h x)
        rwa [pushed_binding] at hx
      · intro h x
        apply (ih (bindName i ρ) (pushValue s x)).mpr
        rw [pushed_binding]
        exact h x

end ZFR
end


