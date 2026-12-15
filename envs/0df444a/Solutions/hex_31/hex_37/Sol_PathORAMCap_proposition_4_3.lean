-- Prove2me | solution 1 for PathORAMCap.proposition_4_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:37.762702+00:00
-- url     : https://prove2.me/submissions/c47a8d3c-6eaa-4696-8695-04c28914d5dc

import Definitions.hex_9e.hex_c4.Def_PathORAMCap_QLaw
import Definitions.hex_2f.hex_b5.Def_PathORAMCap_Leaf
import Definitions.hex_be.hex_48.Def_PathORAMCap_overflowAux
import Definitions.hex_41.hex_a1.Def_OAI_Combinatorics_TreeEdit_FiniteProbability
import Definitions.hex_88.hex_b0.Def_PathORAMCap_targetLoads
import Definitions.hex_57.hex_86.Def_PathORAMCap_regionF
import Mathlib
import Definitions.hex_98.hex_47.Def_PathORAMCap_stashSize

section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Exposure
noncomputable section

/-- Each bucket records its observed load. Leaf flags record past reads. -/
inductive Tree : ℕ → Type
  | leaf (visited : Bool) : Tree 0
  | node {h : ℕ} (count : ℕ) (left right : Tree h) : Tree (h+1)
deriving DecidableEq

def seen {h : ℕ} : Tree h → Bool
  | .leaf b => b
  | .node _ l r => seen l || seen r

def empty : (h : ℕ) → Tree h
  | 0 => .leaf false
  | h+1 => .node 0 (empty h) (empty h)

def readPath : {h : ℕ} → Tree h → Leaf h → Tree h
  | 0, _, _ => .leaf true
  | _+1, .node a l r, x =>
    if x.head then .node a l (readPath r x.tail) else .node a (readPath l x.tail) r

def assignPath : {h : ℕ} → Tree h → Leaf h → Tree h
  | 0, s, _ => s
  | _+1, .node a l r, x =>
    if x.head then
      if seen r then .node a l (assignPath r x.tail)
      else .node (if seen l then a+1 else a) l r
    else
      if seen l then .node a (assignPath l x.tail) r
      else .node (if seen r then a+1 else a) l r

@[simp] theorem seen_read {h : ℕ} (s : Tree h) (x : Leaf h) : seen (readPath s x) = true := by
  induction s with
  | leaf => rfl
  | node a l r il ir => cases e : x.head <;> simp [readPath,e,seen,il,ir]

@[simp] theorem seen_assign {h : ℕ} (s : Tree h) (x : Leaf h) : seen (assignPath s x) = seen s := by
  induction s with
  | leaf => rfl
  | node a l r il ir =>
    cases e : x.head <;> cases hl : seen l <;> cases hr : seen r <;> simp [assignPath,e,hl,hr,seen,il,ir]

/-- Completed overflow law given the observed part of the tree. A node with
both children visited has revealed its entire load. -/
def loadLaw (a : ℕ) (closed : Bool) : PMF ℕ :=
  if closed then PMF.pure a else geomHalf.bind fun g => PMF.pure (a+g)

def pack (Z : ℕ) (p l r : PMF ℕ) : PMF ℕ :=
  p.bind fun g => l.bind fun i => r.bind fun j => PMF.pure (g+i+j-Z)

def law (Z : ℕ) {h : ℕ} : Tree h → PMF ℕ
  | .leaf _ => PMF.pure 0
  | .node a l r => pack Z (loadLaw a (seen l && seen r)) (law Z l) (law Z r)

@[simp] theorem seen_empty (h : ℕ) : seen (empty h) = false := by
  induction h with
  | zero => rfl
  | succ h ih => simp [empty,seen,ih]

theorem empty_law (Z h : ℕ) : law Z (empty h) = QLaw Z h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [empty,law,loadLaw,pack,ih,QLaw,PMF.bind_pure]

theorem first_read_law (Z : ℕ) {h : ℕ} (s : Tree h) (x : Leaf h) (hs : seen s=false) :
    law Z (readPath s x) = law Z s := by
  induction s with
  | leaf => rfl
  | node a l r il ir =>
    have hh : seen l = false ∧ seen r = false := by simpa [seen] using hs
    cases e : x.head <;> simp [readPath,e,law,hh.1,hh.2,il _ hh.1,ir _ hh.2]

def half : ℝ≥0∞ := ENNReal.ofReal (1/2)

private theorem geom_atom (g : ℕ) : geomHalf g = ENNReal.ofReal (((2:ℝ)^(g+1))⁻¹) := by
  change ENNReal.ofReal (ProbabilityTheory.geometricPMFReal _ g) = _
  congr 1
  simp [ProbabilityTheory.geometricPMFReal,pow_succ,one_div,mul_inv_rev]; ring_nf <;> simp [one_div]

private theorem geom_succ (g : ℕ) : geomHalf (g+1) = half * geomHalf g := by
  rw [geom_atom,geom_atom,half,← ENNReal.ofReal_mul (by norm_num),pow_succ (2:ℝ) (g+1)]
  congr 1; field_simp

/-- A mixture identity stated pointwise, to transport it through PMF binds. -/
def Split (p a b : PMF ℕ) : Prop := ∀ k, p k = half * a k + half * b k

private theorem half_add : half+half=1 := by
  unfold half; rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

private theorem same (p : PMF ℕ) : Split p p p := by
  intro k; rw [← add_mul,half_add,one_mul]

private theorem split_load (a : ℕ) : Split (loadLaw a false) (loadLaw (a+1) false) (loadLaw a true) := by
  intro k
  simp only [loadLaw,Bool.false_eq_true,if_false,if_true,PMF.bind_apply]
  rw [tsum_eq_zero_add' ENNReal.summable,geom_atom 0]
  simp only [zero_add,pow_one,Nat.add_zero]
  rw [show ENNReal.ofReal (2:ℝ)⁻¹ = half by simp [half,one_div]]
  rw [add_comm,ENNReal.tsum_mul_left.symm]
  congr 1
  apply tsum_congr; intro g
  rw [geom_succ,mul_assoc,show a+(g+1)=a+1+g by omega]

private theorem bind_split {p a b : PMF ℕ} (e : Split p a b) (f : ℕ → PMF ℕ) :
    Split (p.bind f) (a.bind f) (b.bind f) := by
  unfold Split at e; intro k; simp only [PMF.bind_apply,e,add_mul,mul_assoc,ENNReal.tsum_add,ENNReal.tsum_mul_left]

private theorem split_bind (p : PMF ℕ) {f a b : ℕ → PMF ℕ} (e : ∀ i, Split (f i) (a i) (b i)) :
    Split (p.bind f) (p.bind a) (p.bind b) := by
  intro k; simp only [PMF.bind_apply, e _ k,mul_add,ENNReal.tsum_add]
  simp_rw [← mul_assoc, mul_comm _ half,mul_assoc,ENNReal.tsum_mul_left]

private theorem left_mix (Z : ℕ) (p r : PMF ℕ) {l a b : PMF ℕ} (e : Split l a b) :
    Split (pack Z p l r) (pack Z p a r) (pack Z p b r) :=
  split_bind p (fun _ => bind_split e _)

private theorem right_mix (Z : ℕ) (p l : PMF ℕ) {r a b : PMF ℕ} (e : Split r a b) :
    Split (pack Z p l r) (pack Z p l a) (pack Z p l b) :=
  split_bind p (fun _ => split_bind l (fun _ => bind_split e _))

/-- Given any revealed tree and any arrival location, a fair choice of assignment
or read preserves the completed overflow law. -/
theorem fair_step (Z : ℕ) {h : ℕ} (s : Tree h) (x : Leaf h) :
    Split (law Z s) (law Z (assignPath s x)) (law Z (readPath s x)) := by
  induction s with
  | leaf => exact same _
  | node a l r il ir =>
    cases dir : x.head
    · cases hl : seen l
      · cases hr : seen r <;> simp only [assignPath,readPath,dir,hl,hr,law,seen_read,
          Bool.false_eq_true,if_true,if_false,Bool.false_and,Bool.true_and,first_read_law Z l x.tail hl]
        · exact same _
        · exact bind_split (split_load a) _
      · simpa [assignPath,readPath,dir,hl,law] using left_mix Z
          (loadLaw a (seen r)) (law Z r) (il x.tail)
    · cases hr : seen r
      · cases hl : seen l <;> simp only [assignPath,readPath,dir,hr,hl,law,seen_read,
          Bool.false_eq_true,if_true,if_false,Bool.and_false,Bool.and_true,first_read_law Z r x.tail hr]
        · exact same _
        · exact bind_split (split_load a) _
      · simpa [assignPath,readPath,dir,hr,law] using right_mix Z
          (loadLaw a (seen l)) (law Z l) (ir x.tail)

end
end PathORAMCap.Exposure
end


section
set_option autoImplicit false
namespace PathORAMCap.Exposure
open Classical
noncomputable section

def visited {h : ℕ} (s : Tree h) : List Bool → Bool
  | [] => seen s
  | b::t => match s with
    | .leaf _ => false
    | .node _ l r => if b then visited r t else visited l t

def tally {h : ℕ} (s : Tree h) : List Bool → ℕ
  | [] => match s with
    | .leaf _ => 0
    | .node a _ _ => a
  | b::t => match s with
    | .leaf _ => 0
    | .node _ l r => if b then tally r t else tally l t

private theorem assign_unseen {h : ℕ} (s : Tree h) (x : Leaf h) (hs : seen s=false) :
    assignPath s x = s := by
  cases s with
  | leaf => rfl
  | node a l r =>
    have hl : seen l=false ∧ seen r=false := by simpa [seen] using hs
    simp [assignPath,hl.1,hl.2]

private theorem assign_left {h : ℕ} (a : ℕ) (l r : Tree h) (x : Leaf h) :
    assignPath (.node a l r) (List.Vector.cons false x) =
    .node (if seen l=false ∧ seen r=true then a+1 else a) (assignPath l x) r := by
  cases e : seen l <;> simp [assignPath,e,assign_unseen,ite_apply] <;> cases seen r <;> rfl

private theorem assign_right {h : ℕ} (a : ℕ) (l r : Tree h) (x : Leaf h) :
    assignPath (.node a l r) (List.Vector.cons true x) =
    .node (if seen r=false ∧ seen l=true then a+1 else a) l (assignPath r x) := by
  cases e : seen r <;> simp [assignPath,e,assign_unseen,ite_apply] <;> cases seen l <;> rfl

theorem visited_read {h : ℕ} (s : Tree h) (x : Leaf h) (t : List Bool) :
    visited (readPath s x) t ↔ visited s t ∨ t <+: x.toList := by
  induction s generalizing t with
  | leaf b =>
    have emp : x.toList = [] := List.eq_nil_of_length_eq_zero x.2
    cases t <;> simp [readPath,visited,seen,emp]
  | node a l r il ir =>
    obtain ⟨b,y,rfl⟩ : ∃ b y, List.Vector.cons b y=x := ⟨_,_,x.cons_head_tail⟩
    cases t with
    | nil => simp [visited]
    | cons c t => cases b <;> cases c <;> simp [readPath,visited,il,ir,List.cons_prefix_cons]

theorem visited_assign {h : ℕ} (s : Tree h) (x : Leaf h) (t : List Bool) :
    visited (assignPath s x) t = visited s t := by
  induction s generalizing t with
  | leaf => rfl
  | node a l r il ir =>
    obtain ⟨b,y,rfl⟩ : ∃ b y, List.Vector.cons b y=x := ⟨_,_,x.cons_head_tail⟩
    cases t with
    | nil => simpa only [visited] using (seen_assign (.node a l r) (List.Vector.cons b y))
    | cons c t => cases b <;> cases c <;> simp [assign_left,assign_right,visited,il,ir]

theorem tally_read {h : ℕ} (s : Tree h) (x : Leaf h) (t : List Bool) :
    tally (readPath s x) t = tally s t := by
  induction s generalizing t with
  | leaf => cases t <;> rfl
  | node a l r il ir =>
    obtain ⟨b,y,rfl⟩ : ∃ b y, List.Vector.cons b y=x := ⟨_,_,x.cons_head_tail⟩
    cases t with
    | nil => cases b <;> rfl
    | cons c t => cases b <;> cases c <;> simp [readPath,tally,il,ir]

def endsAt {h : ℕ} (s : Tree h) (x : Leaf h) (t : List Bool) : Prop :=
  (t <+: x.toList ∧ visited s t) ∧
    ∀ c : Bool, ¬(t++[c] <+: x.toList ∧ visited s (t++[c]))

theorem tally_assign {h : ℕ} (s : Tree h) (x : Leaf h) (t : List Bool) (ht : t.length<h) :
    tally (assignPath s x) t = tally s t + (if endsAt s x t then 1 else 0) := by
  induction s generalizing t with
  | leaf => omega
  | @node h a l r il ir =>
    obtain ⟨b,y,rfl⟩ : ∃ b y, List.Vector.cons b y=x := ⟨_,_,x.cons_head_tail⟩
    cases t with
    | nil =>
      cases b <;> cases hl : seen l <;> cases hr : seen r <;>
        simp [assign_left,assign_right,tally,endsAt,visited,seen,hl,hr,Bool.forall_bool,List.cons_prefix_cons]
    | cons c t =>
      have short : t.length<h := by simp at ht; omega
      cases b <;> cases c <;>
        simp [assign_left,assign_right,tally,endsAt,visited,List.cons_prefix_cons,il _ t short,ir _ t short]

end
end PathORAMCap.Exposure
end


section
set_option autoImplicit false
namespace PathORAMCap.Upper
noncomputable section
abbrev Field := List Bool → ℝ

/-- Nonnegative mixed increments, including a repeated increment. -/
structure IncreasingDifferences (F : Field → ℝ) : Prop where
  mono : ∀ {a b : Field}, a ≤ b → F a ≤ F b
  diff : ∀ {a b c : Field}, a ≤ b → 0 ≤ c → F (a+c)-F a ≤ F (b+c)-F b

private theorem addID {F G : Field → ℝ} (hf : IncreasingDifferences F) (hg : IncreasingDifferences G) :
    IncreasingDifferences (fun a => F a+G a) :=
  ⟨fun h => add_le_add (hf.mono h) (hg.mono h), by
    intro a b c ab hc
    have := hf.diff ab hc; have := hg.diff ab hc; linarith⟩

private theorem cutID {F : Field → ℝ} (hf : IncreasingDifferences F) (z : ℝ) :
    IncreasingDifferences (fun a => max (F a-z) 0) := by
  constructor
  · intro a b h; exact max_le_max (sub_le_sub_right (hf.mono h) _) le_rfl
  · intro a b c ab hc
    have m := hf.mono ab
    have mc := hf.mono (add_le_add ab (le_refl c))
    have inc := hf.diff ab hc
    have pos := hf.mono (show a ≤ a+c from le_add_of_nonneg_right hc)
    have pos' := hf.mono (show b ≤ b+c from le_add_of_nonneg_right hc)
    simp only [max_def]; split_ifs <;> linarith

theorem overflow_id (z : ℝ) (h : ℕ) (v : List Bool) :
    IncreasingDifferences (fun a => overflowAux z h a v) := by
  induction h generalizing v with
  | zero => exact ⟨fun _ => le_rfl, fun _ _ => le_rfl⟩
  | succ h ih =>
    have coord : IncreasingDifferences (fun a : Field => a v) :=
      ⟨fun h => h v, by intro a b c _ _; simp⟩
    exact cutID (addID (addID coord (ih (v++[false]))) (ih (v++[true]))) z

theorem exponential_id {F : Field → ℝ} (hf : IncreasingDifferences F) (u : ℝ) (hu : 1 ≤ u) :
    IncreasingDifferences (fun a => u ^ F a) := by
  have up : 0 < u := by linarith
  constructor
  · intro a b h; exact Real.rpow_le_rpow_of_exponent_le hu (hf.mono h)
  · intro a b c ab hc
    have non : F a ≤ F (a+c) := hf.mono (le_add_of_nonneg_right hc)
    have e (p q : ℝ) : u^p-u^q = u^q*(u^(p-q)-1) := by rw [Real.rpow_sub up]; field_simp
    rw [e (F (a+c)) (F a),e (F (b+c)) (F b)]
    apply mul_le_mul (Real.rpow_le_rpow_of_exponent_le hu (hf.mono ab))
      (sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le hu (hf.diff ab hc)) _)
      _ (Real.rpow_nonneg up.le _)
    exact sub_nonneg.mpr (Real.one_le_rpow hu (sub_nonneg.mpr non))

theorem moment_id (z : ℝ) (h : ℕ) (v : List Bool) (u : ℝ) (hu : 1 ≤ u) :
    IncreasingDifferences (fun a => u ^ overflowAux z h a v) :=
  exponential_id (overflow_id z h v) u hu

/-- Splitting a simultaneous batch into independent draws dominates a single
categorical placement whenever the expected number of hits in each bin agrees. -/
theorem batch_tangent {F : Field → ℝ} (hf : IncreasingDifferences F)
    (a : Field) (xs : List Field) (hx : ∀ x ∈ xs, 0 ≤ x) :
    F a + (xs.map (fun x => F (a+x)-F a)).sum ≤ F (a+xs.sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail : ∀ y ∈ xs, 0 ≤ y := fun y h => hx y (by simp [h])
    have pos : 0 ≤ xs.sum := List.sum_nonneg tail
    have step := hf.diff (show a ≤ a+xs.sum from le_add_of_nonneg_right pos)
      (hx x (by simp))
    have last : a+xs.sum+x = a+(x+xs.sum) := by abel
    rw [last] at step; simp only [List.map_cons,List.sum_cons]; linarith [ih tail]

end
end PathORAMCap.Upper
end


section
set_option autoImplicit false
namespace PathORAMCap.Exposure
open Classical Upper
noncomputable section
abbrev Noise := List Bool → ℕ
def branchNoise (g : ℕ) (l r : Noise) : Noise
  | [] => g
  | b::t => if b then r t else l t
def noiseLaw : ℕ → PMF Noise
  | 0 => PMF.pure 0
  | h+1 => geomHalf.bind fun g => (noiseLaw h).bind fun l => (noiseLaw h).bind fun r =>
      PMF.pure (branchNoise g l r)

def sample (Z : ℕ) {h : ℕ} : Tree h → Noise → ℕ
  | .leaf _,_ => 0
  | .node a l r,g => a+(if seen l && seen r then 0 else g [])+
      sample Z l (fun t => g (false::t)) + sample Z r (fun t => g (true::t)) - Z

theorem sampled_law (Z : ℕ) {h : ℕ} (s : Tree h) :
    law Z s = (noiseLaw h).bind (fun g => PMF.pure (sample Z s g)) := by
  induction s with
  | leaf => simp [noiseLaw,law,sample,PMF.pure_bind]
  | @node h a l r il ir =>
    have load : loadLaw a (seen l && seen r) = geomHalf.bind (fun g =>
        PMF.pure (a+if seen l && seen r then 0 else g)) := by
      cases (seen l && seen r) <;> simp [loadLaw,PMF.bind_const]
    simp only [law,pack,load,il,ir,noiseLaw,PMF.bind_bind,PMF.pure_bind,sample,branchNoise,
      Bool.false_eq_true,if_false,if_true]

def completedField {h : ℕ} (s : Tree h) (g : Noise) (t : List Bool) : ℝ :=
  if t.length < h then ((tally s t + if visited s (t++[false]) && visited s (t++[true]) then 0 else g t : ℕ):ℝ) else 0

private theorem sample_at (Z : ℕ) {h : ℕ} (s : Tree h) (g : Noise) (v : List Bool) (B : Field)
    (e : ∀ t, t.length<h → B (v++t) = completedField s g t) :
    (sample Z s g : ℝ) = overflowAux Z h B v := by
  induction s generalizing g v with
  | leaf => simp [sample,overflowAux]
  | @node h a l r il ir =>
    let c := if seen l && seen r then 0 else g []
    have root : B v = ((a+c:ℕ):ℝ) := by
      simpa [c,completedField,tally,visited] using e [] (by simp)
    have left := il (fun t => g (false::t)) (v++[false]) (fun t ht => by
      simpa [completedField,tally,visited,ht,List.append_assoc] using e (false::t) (by simp; omega))
    have right := ir (fun t => g (true::t)) (v++[true]) (fun t ht => by
      simpa [completedField,tally,visited,ht,List.append_assoc] using e (true::t) (by simp; omega))
    simp only [sample,overflowAux,← left,← right,root]
    change ((a+c+_+_-Z:ℕ):ℝ) = _
    generalize sample Z l (fun t => g (false::t)) = ll
    generalize sample Z r (fun t => g (true::t)) = rr
    by_cases hz : Z ≤ a+c+ll+rr
    · rw [Nat.cast_sub hz]; push_cast
      exact (max_eq_left (by exact sub_nonneg.mpr (by exact_mod_cast hz))).symm
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,max_eq_right]
      exact sub_nonpos.mpr (by exact_mod_cast le_of_not_ge hz)

theorem sample_overflow (Z : ℕ) {h : ℕ} (s : Tree h) (g : Noise) :
    (sample Z s g : ℝ) = overflowAux Z h (completedField s g) [] :=
  sample_at Z s g [] _ (fun _ _ => rfl)

def direction {h : ℕ} (s : Tree h) (x : Leaf h) : Field :=
  fun t => if t.length<h ∧ endsAt s x t then 1 else 0

private theorem field_assign {h : ℕ} (s : Tree h) (x : Leaf h) (g : Noise) :
    completedField (assignPath s x) g = completedField s g + direction s x := by
  funext t; by_cases len : t.length<h
  · simp only [completedField,len,if_true,Pi.add_apply,visited_assign,tally_assign s x t len,
      direction,true_and]
    split_ifs <;> push_cast <;> ring
  · simp [completedField,len,direction]

theorem assignment_mixed {h : ℕ} (Z : ℕ) (s : Tree h) (x y : Leaf h) (g : Noise) (u : ℝ) (hu : 1 ≤ u) :
    u ^ sample Z (assignPath s x) g + u ^ sample Z (assignPath s y) g ≤
      u ^ sample Z s g + u ^ sample Z (assignPath (assignPath s x) y) g := by
  let F := fun a : Field => u ^ overflowAux Z h a []
  have idf : IncreasingDifferences F := moment_id Z h [] u hu
  have v (t : Tree h) : u ^ sample Z t g = F (completedField t g) := by
    rw [← Real.rpow_natCast, sample_at Z t g [] (completedField t g) (fun _ _ => rfl)]
  have pos (z : Leaf h) : 0 ≤ direction s z := by intro t; unfold direction; split <;> norm_num
  have same : direction (assignPath s x) y = direction s y := by
    funext t
    have e : endsAt (assignPath s x) y t ↔ endsAt s y t := by simp only [endsAt,visited_assign]
    by_cases c : t.length<h ∧ endsAt s y t
    · rw [direction,direction,if_pos c,if_pos ⟨c.1,e.mpr c.2⟩]
    · rw [direction,direction,if_neg c,if_neg (fun d => c ⟨d.1,e.mp d.2⟩)]
  have d := idf.diff (show completedField s g ≤ completedField s g+direction s x from
    le_add_of_nonneg_right (pos x)) (pos y)
  simp only [v,field_assign,same]; linarith

end
end PathORAMCap.Exposure
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Exposure
noncomputable section

def moment (p : PMF ℕ) (u : ℝ) : ℝ≥0∞ := ∑' k, p k * ENNReal.ofReal (u^k)

theorem two_moment {p a b : PMF ℕ} (h : Split p a b) (u : ℝ) :
    moment a u + moment b u = 2*moment p u := by
  have eq : moment p u = half*moment a u + half*moment b u := by
    unfold Split at h
    simp only [moment,h,add_mul,mul_assoc,ENNReal.tsum_add,ENNReal.tsum_mul_left]
  rw [eq,mul_add,← mul_assoc,← mul_assoc,show (2:ℝ≥0∞)*half=1 by norm_num [half,ENNReal.ofReal_div_of_pos]; exact ENNReal.mul_inv_cancel (by norm_num) (by simp),one_mul,one_mul]

/-- The same-location fair mixture and the mixed assignment inequality imply
a two-location contraction after averaging the two possible orders. -/
theorem pair_of_assignment_increment {S X : Type} (A R : S → X → S) (V : S → ℝ≥0∞)
    (fair : ∀ s x, V (A s x)+V (R s x)=2*V s)
    (cross : ∀ s x y, V (A s x)+V (A s y) ≤ V s+V (A (A s x) y))
    (s : S) (x y : X) :
    V (R (A s x) y) + V (R (A s y) x) ≤ 2*V s := by
  by_cases hs : V s=⊤
  · simp [hs]
  have finite (t : S) (h : V t ≠ ⊤) (z : X) : V (A t z) ≠ ⊤ ∧ V (R t z) ≠ ⊤ := by
    have h' : V (A t z)+V (R t z) ≠ ⊤ := by rw [fair]; exact ENNReal.mul_ne_top (by simp) h
    exact ENNReal.add_ne_top.mp h'
  have ax := (finite s hs x).1
  have ay := (finite s hs y).1
  have fx := finite (A s x) ax y
  have fy := finite (A s y) ay x
  have rx := congrArg ENNReal.toReal (fair (A s x) y)
  have ry := congrArg ENNReal.toReal (fair (A s y) x)
  have bx := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hs,fx.1⟩) (cross s x y)
  have by' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hs,fy.1⟩) (cross s y x)
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨fx.2,fy.2⟩) (ENNReal.mul_ne_top (by simp) hs)).mp
  simp only [ENNReal.toReal_add ax ay,ENNReal.toReal_add ay ax,ENNReal.toReal_add fx.1 fx.2,
    ENNReal.toReal_add fy.1 fy.2,ENNReal.toReal_add hs fx.1,ENNReal.toReal_add hs fy.1,
    ENNReal.toReal_add fx.2 fy.2,ENNReal.toReal_mul,ENNReal.toReal_ofNat] at *
  linarith

end
end PathORAMCap.Exposure
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Exposure
noncomputable section
private def expect {A : Type} (p : PMF A) (f : A → ℝ≥0∞) := ∑' x, p x*f x

private theorem expect_bind {A B : Type} (p : PMF A) (q : A → PMF B) (f : B → ℝ≥0∞) :
    expect (p.bind q) f = expect p (fun a => expect (q a) f) := by
  unfold expect
  simp only [PMF.bind_apply,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left,mul_assoc]
  exact ENNReal.tsum_comm

theorem moment_as_sample (Z : ℕ) {h : ℕ} (s : Tree h) (u : ℝ) :
    moment (law Z s) u = ∑' g, noiseLaw h g * ENNReal.ofReal (u^sample Z s g) := by
  change expect (law Z s) _ = _
  rw [sampled_law,expect_bind]; simp [expect,PMF.pure_apply]

theorem pair_contraction (Z : ℕ) {h : ℕ} (s : Tree h) (x y : Leaf h) (u : ℝ) (hu : 1 ≤ u) :
    moment (law Z (readPath (assignPath s x) y)) u +
    moment (law Z (readPath (assignPath s y) x)) u ≤ 2*moment (law Z s) u := by
  apply pair_of_assignment_increment assignPath readPath (fun t => moment (law Z t) u)
    (fun t z => two_moment (fair_step Z t z) u)
  intro t i j
  simp only [moment_as_sample,← ENNReal.tsum_add,← mul_add]
  apply ENNReal.tsum_le_tsum; intro g
  apply mul_le_mul_of_nonneg_left _ zero_le
  have non (w : Tree h) : 0 ≤ u^sample Z w g := pow_nonneg (zero_le_one.trans hu) _
  simpa only [ENNReal.ofReal_add (non _) (non _)] using
    ENNReal.ofReal_le_ofReal (assignment_mixed Z t i j g u hu)

private theorem expect_add {A : Type} (p : PMF A) (f g : A → ℝ≥0∞) :
    expect p (fun x => f x+g x) = expect p f+expect p g := by
  simp only [expect,mul_add,ENNReal.tsum_add]

private theorem expect_const {A : Type} (p : PMF A) (c : ℝ≥0∞) :
    expect p (fun _ => c)=c := by simp [expect,ENNReal.tsum_mul_right,PMF.tsum_coe]

private theorem expect_mono {A : Type} (p : PMF A) {f g : A → ℝ≥0∞}
    (h : ∀ a, f a ≤ g a) : expect p f ≤ expect p g :=
  ENNReal.tsum_le_tsum (fun x => mul_le_mul_of_nonneg_left (h x) zero_le)

private theorem expect_swap {A : Type} (p : PMF A) (f : A → A → ℝ≥0∞) :
    expect p (fun x => expect p (fun y => f y x)) = expect p (fun x => expect p (f x)) := by
  simp only [expect,← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]; congr 1; funext x; congr 1; funext y; rw [mul_left_comm]

/-- Each cycle draws an assignment and then a read independently from the same
location distribution. It also allows distributions supported on padded leaves. -/
def cycleMoment {h : ℕ} (p : PMF (Leaf h)) (Z : ℕ) (u : ℝ) : ℕ → Tree h → ℝ≥0∞
  | 0,s => moment (law Z s) u
  | n+1,s => expect p (fun x => expect p (fun y => cycleMoment p Z u n (readPath (assignPath s x) y)))

theorem cycles_contract {h : ℕ} (p : PMF (Leaf h)) (Z : ℕ) (u : ℝ) (hu : 1 ≤ u)
    (n : ℕ) (s : Tree h) : cycleMoment p Z u n s ≤ moment (law Z s) u := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let F := fun x y => moment (law Z (readPath (assignPath s x) y)) u
    let E := expect p (fun x => expect p (F x))
    have hle : cycleMoment p Z u (n+1) s ≤ E :=
      expect_mono p (fun x => expect_mono p (fun y => ih _))
    have bound := expect_mono p (fun x => expect_mono p (fun y => pair_contraction Z s x y u hu))
    change expect p (fun x => expect p (fun y => F x y + F y x)) ≤
      expect p (fun _ => expect p (fun _ => 2*moment (law Z s) u)) at bound
    simp only [expect_add,expect_swap p F,expect_const] at bound
    change E+E ≤ 2*moment (law Z s) u at bound
    rw [← two_mul] at bound
    exact hle.trans ((ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp)).mp bound)

end
end PathORAMCap.Exposure
end


section
set_option autoImplicit false
namespace PathORAMCap.Exposure
/-- The extra bit fixes one child of every terminal bucket for all reads. -/
def pad : {h : ℕ} → Leaf h → Leaf (h+1)
  | 0,_ => List.Vector.cons false List.Vector.nil
  | _+1,x => List.Vector.cons x.head (pad x.tail)

def lift : {h : ℕ} → Tree h → Tree (h+1)
  | 0,.leaf b => .node 0 (.leaf b) (.leaf false)
  | _+1,.node a l r => .node a (lift l) (lift r)

@[simp] theorem seen_lift {h : ℕ} (s : Tree h) : seen (lift s) = seen s := by
  induction s with
  | leaf b => simp [lift,seen]
  | node a l r il ir => simp [lift,seen,il,ir]

@[simp] theorem lift_empty (h : ℕ) : lift (empty h) = empty (h+1) := by
  induction h with
  | zero => rfl
  | succ h ih => simp [empty,lift,ih]

@[simp] theorem read_lift {h : ℕ} (s : Tree h) (x : Leaf h) :
    readPath (lift s) (pad x) = lift (readPath s x) := by
  induction s with
  | leaf b => rfl
  | node a l r il ir => cases dir : x.head <;> simp [lift,pad,readPath,dir,il,ir]

@[simp] theorem assign_lift {h : ℕ} (s : Tree h) (x : Leaf h) :
    assignPath (lift s) (pad x) = lift (assignPath s x) := by
  induction s with
  | leaf b => cases b <;> rfl
  | node a l r il ir => cases dir : x.head <;> cases hl : seen l <;> cases hr : seen r <;>
      simp [lift,pad,assignPath,dir,hl,hr,il,ir]

theorem leaf_is_open {h : ℕ} (s : Tree h) (x : Leaf h) :
    visited (lift s) (x.toList++[true])=false := by
  induction s with
  | leaf b =>
    have e : x.toList=[] := List.eq_nil_of_length_eq_zero x.2
    simp [e,lift,visited,seen]
  | node a l r il ir =>
    obtain ⟨b,y,rfl⟩ : ∃ b y, List.Vector.cons b y=x := ⟨_,_,x.cons_head_tail⟩
    cases b <;> simp [lift,visited,il,ir]

end PathORAMCap.Exposure
end


section
set_option autoImplicit false
namespace PathORAMCap.Upper
open OAI.TreeEdit.FiniteProbability Classical
noncomputable section
theorem avg_mono {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
  unfold mean; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => h i)) (by positivity)

theorem avg_const {A : Type*} [Fintype A] [Nonempty A] (a : ℝ) : mean (fun _ : A => a) = a := by
  have nz : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean,nz,← mul_assoc]

theorem avg_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    mean (fun x => f x+g x) = mean f + mean g := by simp [mean,Finset.sum_add_distrib,mul_add]

theorem avg_sum {I A : Type*} [Fintype I] [Fintype A] (f : I → A → ℝ) :
    mean (fun x => ∑ i, f i x) = ∑ i, mean (f i) := by unfold mean; rw [Finset.sum_comm,Finset.mul_sum]

theorem avg_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ) :
    mean (fun x => f (e x)) = mean f := by simp only [mean,Equiv.sum_comp,Fintype.card_congr e]

theorem avg_pair {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    mean (fun z : A × B => f z.1 z.2) = mean (fun a => mean (f a)) := by
  unfold mean; rw [Fintype.sum_prod_type,← Finset.mul_sum]; simp [Fintype.card_prod,mul_inv_rev,mul_assoc,mul_left_comm]

private theorem avg_coord {I A : Type} [Fintype I] [Fintype A] [Nonempty A] (j : I) (g : A → ℝ) :
    mean (fun z : I → A => g (z j)) = mean g := by
  let f := fun i (a : A) => if i=j then g a else 1
  have fact : mean (fun z : I → A => ∏ i, f i (z i)) = ∏ i, mean (f i) := by
    unfold mean; rw [← Fintype.prod_sum]; simp [Finset.prod_mul_distrib]
  have eq (i) : mean (f i) = if i=j then mean g else 1 := by
    by_cases h : i=j <;> simp [f,h,avg_const]
  simpa [eq,f] using fact

theorem finite_tangent {I : Type*} [Fintype I] {F : Field → ℝ} (hf : IncreasingDifferences F)
    (a : Field) (t : I → Field) (ht : ∀ i, 0 ≤ t i) :
    F a + ∑ i, (F (a+t i)-F a) ≤ F (a+∑ i, t i) := by
  have H (s : Finset I) : F a + ∑ i ∈ s, (F (a+t i)-F a) ≤ F (a+∑ i ∈ s, t i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have pos : 0 ≤ ∑ i ∈ s, t i := Finset.sum_nonneg (fun i _ => ht i)
      have step := hf.diff (show a ≤ a+∑ i ∈ s, t i from le_add_of_nonneg_right pos) (ht j)
      have eq : (a+∑ i ∈ s, t i)+t j = a+(t j+∑ i ∈ s, t i) := by abel
      rw [eq] at step; simp only [Finset.sum_insert hj]; linarith
  exact H _

/-- The components can depend arbitrarily on the outcome. Each shared draw
activates only one component. Independent draws for the components dominate. -/
theorem split_row {I A : Type} [Fintype I] [Fintype A] [Nonempty A] (owner : A → I)
    (load : A → Field) (pos : ∀ y, 0 ≤ load y) (a : Field) {F : Field → ℝ}
    (hf : IncreasingDifferences F) :
    mean (fun y => F (a + load y)) ≤
      mean (fun z : I → A => F (a+∑ i, if owner (z i)=i then load (z i) else 0)) := by
  let t := fun i (y : A) => if owner y=i then load y else 0
  let g := fun i y => F (a+t i y)-F a
  have marginal (i : I) : mean (fun z : I → A => g i (z i)) = mean (g i) := avg_coord i _
  have one (y : A) : F a + ∑ i, g i y = F (a+load y) := by
    have pt (i : I) : g i y = if owner y=i then F (a+load y)-F a else 0 := by
      by_cases h : owner y=i <;> simp [g,t,h]
    simp [pt]
  have lower (z : I → A) : F a + ∑ i, g i (z i) ≤ F (a+∑ i, t i (z i)) :=
    finite_tangent hf a _ (fun i => by dsimp [t]; split <;> simp [pos])
  have h := avg_mono lower
  rw [avg_add,avg_const,avg_sum] at h
  simp_rw [marginal] at h
  rw [← avg_sum,← avg_const (A:=A) (F a),← avg_add] at h
  simpa only [one] using h

theorem translate_avg_id {A : Type} [Fintype A] (t : A → Field) {F : Field → ℝ}
    (hf : IncreasingDifferences F) : IncreasingDifferences (fun a => mean (fun y => F (a+t y))) := by
  constructor
  · intro a b h; exact avg_mono (fun y => hf.mono (add_le_add h (le_refl (t y))))
  · intro a b c ab pos
    have h := avg_mono (fun y => hf.diff (add_le_add ab (le_refl (t y))) pos)
    simpa [mean,Finset.sum_sub_distrib,mul_sub,add_right_comm] using h

end
end PathORAMCap.Upper
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Upper
open Classical OAI.TreeEdit.FiniteProbability
noncomputable section

private theorem leaf_avg_head {A : Type} [Fintype A] (n : ℕ) (f : (Fin (n+1) → A) → ℝ) :
    mean f = mean (fun a => mean (fun t : Fin n → A => f (Fin.cons a t))) := by
  rw [← avg_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A)) f]
  exact avg_pair (fun (a : A) (t : Fin n → A) => f (Fin.cons a t))

/-- Occupancy of a single bin after independent uniform draws. -/
def occupancy {A : Type} [Fintype A] (x : A) {n : ℕ} (y : Fin n → A) : ℕ :=
  ∑ i, if y i=x then 1 else 0

theorem choose_moment {A : Type} [Fintype A] [Nonempty A] (x : A) (n k : ℕ) :
    mean (fun y : Fin n → A => ((occupancy x y).choose k : ℝ)) =
      (n.choose k:ℝ) * ((Fintype.card A:ℝ)⁻¹)^k := by
  let p := (Fintype.card A:ℝ)⁻¹
  have indicator : mean (fun a : A => if a=x then (1:ℝ) else 0)=p := by simp [mean,p]
  induction n generalizing k with
  | zero => cases k <;> simp [occupancy,avg_const]
  | succ n ih =>
    cases k with
    | zero => simp [avg_const]
    | succ k =>
      have pt (a : A) (z : Fin n → A) :
          ((occupancy x (Fin.cons a z)).choose (k+1):ℝ) =
          ((occupancy x z).choose (k+1):ℝ)+(if a=x then (1:ℝ) else 0)*((occupancy x z).choose k:ℝ) := by
        have e : occupancy x (Fin.cons a z) = (if a=x then 1 else 0) + occupancy x z := by
          unfold occupancy
          rw [Fin.sum_univ_succ]; rfl
        rw [e]; by_cases h : a=x
        · simp only [if_pos h,one_mul,Nat.one_add,Nat.choose_succ_succ,Nat.cast_add]; ring
        · simp [h]
      rw [leaf_avg_head n]; simp_rw [pt,avg_add]
      have scale {B : Type} [Fintype B] (c : ℝ) (g : B → ℝ) : mean (fun b => c*g b)=c*mean g := by
        unfold mean; rw [← Finset.mul_sum]; ring
      simp_rw [scale,ih]
      rw [avg_const]
      have mulR (c : ℝ) : mean (fun a : A => (if a=x then (1:ℝ) else 0)*c)=p*c := by
        simp_rw [mul_comm _ c,scale,indicator]
      rw [mulR,Nat.choose_succ_succ,Nat.cast_add,pow_succ]; dsimp [p]; ring

private theorem hinge_choose (m k : ℕ) : m-k ≤ m.choose (k+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ]
    by_cases h : k ≤ m
    · have pos := Nat.choose_pos h; change m-k ≤ m.choose k.succ at ih; omega
    · omega

private theorem factorial_two (k : ℕ) : 2^k ≤ (k+1).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,Nat.factorial_succ]; exact le_trans (Nat.mul_le_mul_right 2 ih) (by nlinarith)

theorem occupancy_call {A : Type} [Fintype A] [Nonempty A] (x : A) (n k : ℕ) (hn : n ≤ Fintype.card A) :
    mean (fun y : Fin n → A => ((occupancy x y-k:ℕ):ℝ)) ≤ ((2:ℝ)⁻¹)^k := by
  have h := avg_mono (fun (y : Fin n → A) => (show ((occupancy x y-k:ℕ):ℝ) ≤ ((occupancy x y).choose (k+1):ℝ) by exact_mod_cast hinge_choose (occupancy x y) k))
  rw [choose_moment] at h
  let p := (Fintype.card A:ℝ)⁻¹
  have np : (n:ℝ)*p ≤ 1 := by
    dsimp [p]; rw [← div_eq_mul_inv,div_le_one (by exact_mod_cast Fintype.card_pos)]; exact_mod_cast hn
  have fac : (0:ℝ)<(k+1).factorial := by positivity
  apply h.trans
  calc
    _ ≤ ((n:ℝ)^(k+1)/(k+1).factorial)*p^(k+1) := mul_le_mul_of_nonneg_right
      (Nat.choose_le_pow_div _ _) (by positivity)
    _ = ((n:ℝ)*p)^(k+1)/(k+1).factorial := by rw [mul_pow]; ring
    _ ≤ 1/(k+1).factorial := div_le_div_of_nonneg_right (pow_le_one₀ (by dsimp [p]; positivity) np) fac.le
    _ ≤ _ := by rw [one_div,inv_pow]; exact inv_anti₀ (by positivity) (by exact_mod_cast factorial_two k)

private theorem geom_atom (g : ℕ) : geomHalf g = ENNReal.ofReal (((2:ℝ)^(g+1))⁻¹) := by
  change ENNReal.ofReal (ProbabilityTheory.geometricPMFReal _ g) = _
  congr 1
  simp [ProbabilityTheory.geometricPMFReal,pow_succ,one_div,mul_inv_rev]; ring_nf <;> simp [one_div]

set_option maxHeartbeats 800000 in
theorem geom_call (k : ℕ) :
    ∑' g : ℕ, geomHalf g * ((g-k:ℕ):ℝ≥0∞) = ENNReal.ofReal ((2:ℝ)⁻¹^k) := by
  let f := fun g : ℕ => geomHalf g * ((g-k:ℕ):ℝ≥0∞)
  have init : ∑ g ∈ Finset.range k, f g = 0 := Finset.sum_eq_zero (fun i hi => by
    simp only [f,Nat.sub_eq_zero_of_le (Finset.mem_range.mp hi).le,Nat.cast_zero,mul_zero])
  have shift := (ENNReal.summable (f:=fun j : ℕ => f (j+k))).sum_add_tsum_nat_add' (f:=f) (k:=k)
  rw [init,zero_add] at shift
  change ∑' g, f g = _
  rw [← shift]
  let a := (2:ℝ)⁻¹
  have term (j : ℕ) : f (j+k) = ENNReal.ofReal (a^(k+1)) * ENNReal.ofReal (j * a^j) := by
    dsimp only [f]
    rw [geom_atom,Nat.add_sub_cancel,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by dsimp [a]; positivity)]
    congr 1; dsimp [a]; rw [inv_pow,inv_pow,show j+k+1=(k+1)+j by omega,pow_add]; ring
  simp_rw [term]; rw [ENNReal.tsum_mul_left]
  have series := hasSum_coe_mul_geometric_of_norm_lt_one (r:=a) (by norm_num [a])
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by dsimp [a]; positivity) series.summable,
    series.tsum_eq,← ENNReal.ofReal_mul (by dsimp [a]; positivity)]
  congr 1; dsimp [a]; rw [pow_succ]; ring

end
end PathORAMCap.Upper
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Upper
open Classical OAI.TreeEdit.FiniteProbability
noncomputable section
private def slope (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => f (j+1)-f j

private def line (f : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then f k else f n+(k-n:ℕ)*slope f n

private theorem line_step (f : ℕ → ℝ) (n k : ℕ) :
    line f (n+1) k = line f n k + (slope f (n+1)-slope f n)*((k-n:ℕ):ℝ) := by
  by_cases h : k ≤ n
  · simp [line,h,h.trans (Nat.le_succ _),Nat.sub_eq_zero_of_le h]
  · have kn : n ≤ k := by omega
    have kn' : n+1 ≤ k := by omega
    by_cases e : k=n+1
    · subst k; simp [line,slope]
    · have lt : ¬k ≤ n+1 := by omega
      simp only [line,if_neg h,if_neg lt,Nat.cast_sub kn,Nat.cast_sub kn',Nat.cast_add_one,slope]
      ring

private theorem line_le (f : ℕ → ℝ) (h : Monotone (slope f)) (n k : ℕ) : line f n k ≤ f k := by
  induction k with
  | zero => simp [line]
  | succ k ih =>
    by_cases le : k+1 ≤ n
    · simp [line,le]
    · have nk : n ≤ k := by omega
      have eq : line f n k = f n+((k-n:ℕ):ℝ)*slope f n := by
        unfold line; split <;> rename_i e
        · have := le_antisymm e nk; subst k; simp
        · rfl
      rw [eq,Nat.cast_sub nk] at ih
      have sl := h (nk.trans (Nat.le_succ _))
      change slope f n ≤ f (k+1)-f k at sl
      simp only [line,if_neg le,Nat.cast_sub (nk.trans (Nat.le_succ _)),Nat.cast_succ]; linarith

/-- A single leaf's full-horizon occupancy is dominated in increasing convex
order by the mission's mean-one geometric load. The right side may be infinite. -/
theorem occupancy_convex {A : Type} [Fintype A] [Nonempty A] (x : A) (n : ℕ)
    (hn : n ≤ Fintype.card A) (f : ℕ → ℝ) (f0 : 0 ≤ f 0) (inc : f 0 ≤ f 1)
    (cv : ∀ k, f (k+1)-f k ≤ f (k+2)-f (k+1)) :
    ENNReal.ofReal (mean (fun y : Fin n → A => f (occupancy x y))) ≤
      ∑' k, geomHalf k * ENNReal.ofReal (f k) := by
  have slopes : Monotone (slope f) := monotone_nat_of_le_succ (fun k => by
    cases k with
    | zero => exact sub_nonneg.mpr inc
    | succ k => exact cv k)
  let X := fun y : Fin n → A => occupancy x y
  let E := fun (g : ℕ → ℝ) => ∑' k, geomHalf k * ENNReal.ofReal (g k)
  have nn (j k : ℕ) : 0 ≤ line f j k := by
    induction j with
    | zero => by_cases h : k=0 <;> simp [line,slope,h,f0]
    | succ j ih =>
      rw [line_step]; exact add_nonneg ih (mul_nonneg (sub_nonneg.mpr (slopes (Nat.le_succ _))) (by positivity))
  have lower (j : ℕ) : ENNReal.ofReal (mean (fun y => line f j (X y))) ≤ E (line f j) := by
    induction j with
    | zero =>
      have c (k : ℕ) : line f 0 k = f 0 := by by_cases h : k=0 <;> simp [line,slope,h]
      simp [c,avg_const,E,ENNReal.tsum_mul_right]
    | succ j ih =>
      let b := slope f (j+1)-slope f j
      have b0 : 0 ≤ b := sub_nonneg.mpr (slopes (Nat.le_succ _))
      have s (k : ℕ) : line f (j+1) k = line f j k + b*((k-j:ℕ):ℝ) := line_step f j k
      have call := ENNReal.ofReal_le_ofReal (occupancy_call x n j hn)
      have non : 0 ≤ mean (fun y => line f j (X y)) := by
        unfold mean; exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun y _ => nn j (X y)))
      have call0 : 0 ≤ mean (fun y => ((X y-j:ℕ):ℝ)) := by unfold mean; positivity
      have scale : mean (fun y => b*((X y-j:ℕ):ℝ)) = b*mean (fun y => ((X y-j:ℕ):ℝ)) := by
        unfold mean; rw [← Finset.mul_sum]; ring
      have et : E (line f (j+1)) = E (line f j) + ENNReal.ofReal b * ENNReal.ofReal ((2:ℝ)⁻¹^j) := by
        unfold E
        simp_rw [s,ENNReal.ofReal_add (nn _ _) (mul_nonneg b0 (Nat.cast_nonneg _)),
          ENNReal.ofReal_mul b0,ENNReal.ofReal_natCast,mul_add,mul_left_comm _ (ENNReal.ofReal b)]
        rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,geom_call]
      simp_rw [s]; rw [avg_add,scale,ENNReal.ofReal_add non (mul_nonneg b0 call0),ENNReal.ofReal_mul b0,et]
      exact add_le_add ih (mul_le_mul_of_nonneg_left call zero_le)
  have lim (y : Fin n → A) : X y ≤ n := by
    have t := Finset.sum_le_sum (s:=Finset.univ) (fun i => fun _ => show (if y i=x then 1 else 0) ≤ (1:ℕ) by split <;> decide)
    simpa [X,occupancy] using t
  have eq (y : Fin n → A) : line f n (X y) = f (X y) := by simp [line,lim]
  apply le_trans _ (ENNReal.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (line_le f slopes n k)) zero_le))
  simpa only [eq] using lower n

end
end PathORAMCap.Upper
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Upper
open OAI.TreeEdit.FiniteProbability
noncomputable section

private theorem coord_head {A : Type} [Fintype A] (n : ℕ) (f : (Fin (n+1) → A) → ℝ) :
    mean f = mean (fun a => mean (fun t : Fin n → A => f (Fin.cons a t))) := by
  rw [← avg_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A)) f]
  exact avg_pair (fun (a : A) (t : Fin n → A) => f (Fin.cons a t))

/-- Expectation after adding independent geometric counts in the given directions. -/
def geometricLoads (F : Field → ℝ) : (m : ℕ) → (Fin m → Field) → Field → ℝ≥0∞
  | 0,_,a => ENNReal.ofReal (F a)
  | m+1,t,a => ∑' k : ℕ, geomHalf k * geometricLoads F m (fun j => t j.succ) (a+k • t 0)

theorem independent_leaves {A : Type} [Fintype A] [Nonempty A] (n : ℕ) (hn : n ≤ Fintype.card A)
    (F : Field → ℝ) (hf : IncreasingDifferences F) (h0 : ∀ a, 0 ≤ F a)
    (m : ℕ) (label : Fin m → A) (t : Fin m → Field) (ht : ∀ i, 0 ≤ t i) (a : Field) :
    ENNReal.ofReal (mean (fun z : Fin m → Fin n → A =>
      F (a+∑ j, (occupancy (label j) (z j)) • t j))) ≤ geometricLoads F m t a := by
  induction m generalizing a with
  | zero => simp [geometricLoads,avg_const]
  | succ m ih =>
    let B := fun (z : Fin m → Fin n → A) => ∑ j, occupancy (label j.succ) (z j) • t j.succ
    let G := fun b : Field => mean (fun z => F (b+B z))
    have gi : IncreasingDifferences G := translate_avg_id B hf
    let v := t 0
    have vn : 0 ≤ v := ht 0
    let f := fun k : ℕ => G (a+k • v)
    have f0 : 0 ≤ f 0 := by
      unfold f G mean
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => h0 _))
    have grow (k : ℕ) : a+k • v ≤ a+(k+1) • v := by
      rw [succ_nsmul,← add_assoc]; exact le_add_of_nonneg_right vn
    have cv (k : ℕ) : f (k+1)-f k ≤ f (k+2)-f (k+1) := by
      have d := gi.diff (grow k) vn
      simpa only [f,succ_nsmul,← add_assoc] using d
    have c := occupancy_convex (label 0) n hn f f0 (gi.mono (grow 0)) cv
    rw [coord_head m]
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,← add_assoc]
    apply c.trans
    unfold geometricLoads
    exact ENNReal.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left
      (ih (fun i => label i.succ) (fun i => t i.succ) (fun i => ht i.succ) (a+k • v)) zero_le)

end
end PathORAMCap.Upper
end


section
set_option autoImplicit false
namespace PathORAMCap
open OAI.TreeEdit.FiniteProbability

private def exchange {N s : ℕ} (b : Fin N) (j : Fin s) (ω : Labels N s) : Labels N s :=
  (Function.update ω.1 b (ω.2 j), Function.update ω.2 j (ω.1 b))

private def exchangeEquiv {N s : ℕ} (b : Fin N) (j : Fin s) : Equiv.Perm (Labels N s) :=
  let inv : Function.Involutive (exchange b j) := by
    intro ω
    apply Prod.ext
    · funext i; by_cases eq : i=b <;> simp [exchange,Function.update,eq]
    · funext i; by_cases eq : i=j <;> simp [exchange,Function.update,eq]
  { toFun := exchange b j, invFun := exchange b j, left_inv := inv, right_inv := inv }

/-- Each access swaps its address's current label with its fresh random input. -/
def labelPermutation {N s : ℕ} (α : Fin s → Fin N) : ℕ → Equiv.Perm (Labels N s)
  | 0 => Equiv.refl _
  | t+1 => if e : t < s then (labelPermutation α t).trans (exchangeEquiv (α ⟨t,e⟩) ⟨t,e⟩)
    else labelPermutation α t

theorem labelPermutation_coords {N s : ℕ} (α : Fin s → Fin N) (ω : Labels N s) (t : ℕ) :
    ((labelPermutation α t) ω).1 = posAfter α ω t ∧
    ∀ j : Fin s, ((labelPermutation α t) ω).2 j =
      if j.val < t then oldLabel α ω j else ω.2 j := by
  induction t with
  | zero => simp [labelPermutation,posAfter]
  | succ t ih =>
    by_cases ht : t < s
    · let j : Fin s := ⟨t,ht⟩
      simp only [labelPermutation,dif_pos ht,Equiv.trans_apply,posAfter]
      change Function.update _ (α j) _ = Function.update _ (α j) _ ∧ _
      constructor
      · rw [ih.1, ih.2 j, if_neg (show ¬ j.val < t by simp [j])]
      · intro k
        change Function.update ((labelPermutation α t) ω).2 j (((labelPermutation α t) ω).1 (α j)) k = _
        by_cases hk : k=j
        · subst k; simp [ih.1,j,oldLabel]
        · rw [Function.update_of_ne hk,ih.2]
          have neq : k.val ≠ t := by intro he; exact hk (Fin.ext he)
          by_cases h : k.val < t <;> simp [h,show (k.val < t+1) ↔ k.val < t by omega]
    · simp only [labelPermutation,dif_neg ht,posAfter]
      exact ⟨ih.1,fun j => by rw [ih.2]; simp [show j.val < t by omega,show j.val < t+1 by omega]⟩

/-- Final labels and old read-path labels have the full joint product-uniform law. -/
theorem mean_final_and_reads {N s : ℕ} (α : Fin s → Fin N) (F : Labels N s → ℝ) :
    mean (fun ω : Labels N s => F (posAfter α ω s, oldLabel α ω)) = mean F := by
  have eq (ω : Labels N s) : (labelPermutation α s) ω = (posAfter α ω s,oldLabel α ω) := by
    apply Prod.ext (labelPermutation_coords α ω s).1
    funext j
    simpa [j.isLt] using (labelPermutation_coords α ω s).2 j
  unfold mean
  simp_rw [← eq]
  rw [Equiv.sum_comp (labelPermutation α s) F]

private theorem last_scan {N : ℕ} (b : Fin N) : lastAccess (fun i => i) N b = b.val := by
  unfold lastAccess
  have eq : (Finset.univ.filter fun j : Fin N => j.val < N ∧ j=b) = {b} := by
    ext j; simp [j.isLt]
  rw [eq]; simp

/-- Deepest common prefix of the block label with a suffix of independent read paths. -/
def scanTarget {N : ℕ} (ω : Labels N N) (b : Fin N) : List Bool :=
  let y := (ω.1 b).toList
  y.take ((Finset.univ.filter (fun j : Fin N => b ≤ j)).sup
    (fun j => (commonPrefix y (ω.2 j).toList).length))

theorem scanTarget_eq {N : ℕ} (ω : Labels N N) (b : Fin N) :
    scanTarget (labelPermutation (fun i => i) N ω) b = target (fun i => i) ω N b := by
  simp only [scanTarget,target,last_scan,(labelPermutation_coords (fun i => i) ω N).1]
  simp only [(labelPermutation_coords (fun i => i) ω N).2,Fin.is_lt,if_true,and_true,Fin.le_def]

end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap
open OAI.TreeEdit.FiniteProbability

/-- A map with constant fibre size preserves the normalized finite average. -/
theorem mean_pullback {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [DecidableEq B] (f : A → B) (fib : ∀ y, Fintype.card A =
      Fintype.card B * (Finset.univ.filter (fun x => f x = y)).card) (F : B → ℝ) :
    mean (fun x => F (f x)) = mean F := by
  classical
  have posA : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have posB : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have card (y : B) : ((Finset.univ.filter (fun x => f x = y)).card:ℝ) =
        (Fintype.card A : ℝ) / Fintype.card B := by
    apply (eq_div_iff posB.ne').mpr
    rw [mul_comm]; exact_mod_cast (fib y).symm
  have sum : (∑ x, F (f x)) = ∑ y, ((Fintype.card A:ℝ)/Fintype.card B)*F y := by
    calc
      _ = ∑ y, ∑ x ∈ Finset.univ.filter (fun x => f x = y), F (f x) :=
        (Finset.sum_fiberwise Finset.univ f (fun x => F (f x))).symm
      _ = _ := by
        apply Finset.sum_congr rfl; intro y _
        rw [← card y,← nsmul_eq_mul,← Finset.sum_const]
        apply Finset.sum_congr rfl; intro x hx
        rw [(Finset.mem_filter.mp hx).2]
  unfold mean; rw [sum,← Finset.mul_sum]
  field_simp

/-- Root overflow from independent block labels and independent read paths. -/
noncomputable def independentScanOverflow (L : ℕ) (ω : Labels (2^L) (2^L)) : ℝ :=
  overflowD 4 L (fun v => (Finset.univ.filter (fun b => scanTarget ω b = v)).card)

private theorem overflow_reindex (L : ℕ) (ω : Labels (2^L) (2^L)) :
    independentScanOverflow L (labelPermutation (fun i => i) (2^L) ω) =
      overflowD 4 (treeDepth (2^L)) (targetLoads (fun i => i) ω (2^L)) := by
  have depth : treeDepth (2^L) = L := by simp [treeDepth,Nat.clog_pow 2 L (by decide)]
  rw [depth]; unfold independentScanOverflow
  congr 1; funext v; unfold targetLoads
  congr 1; ext b
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,scanTarget_eq]
  exact ⟨fun h => ⟨⟨b,b.isLt,rfl⟩,h⟩,And.right⟩

/-- The two remaining comparisons are a pathwise full-scan coupling (Lemma 4.12)
and a moment estimate on two arrays of independent labels. -/
theorem proposition_4_3_of_scan_comparisons (N : ℕ) (hN : 2 ≤ N) (s : ℕ) (hs : 1 ≤ s)
    (α : Fin s → Fin N) (u : ℝ) (hu1 : 1 < u) (hu2 : u < 2)
    (couple : ∃ (Ω' : Type) (_ : Fintype Ω'), Nonempty Ω' ∧
      ∃ (f : Ω' → Labels N s) (g : Ω' → Labels (2 ^ treeDepth N) (2 ^ treeDepth N)),
        (∀ ω : Labels N s, Fintype.card Ω' =
          Fintype.card (Labels N s) * (Finset.univ.filter (fun ω' => f ω' = ω)).card) ∧
        (∀ ω : Labels (2 ^ treeDepth N) (2 ^ treeDepth N), Fintype.card Ω' =
          Fintype.card (Labels (2 ^ treeDepth N) (2 ^ treeDepth N)) *
            (Finset.univ.filter (fun ω' => g ω' = ω)).card) ∧
        ∀ ω' : Ω', (stashSize 4 α (f ω') s : ℝ) ≤
          overflowD 4 (treeDepth (2 ^ treeDepth N))
            (targetLoads (fun i => i) (g ω') (2 ^ treeDepth N)))
    (scan : ENNReal.ofReal (mean (fun ω => u ^ independentScanOverflow (treeDepth N) ω)) ≤
      QMoment 4 (treeDepth N + 1) u) :
    ENNReal.ofReal (mean (fun ω : Labels N s => u ^ stashSize 4 α ω s)) ≤
      QMoment 4 (treeDepth N + 1) u := by
  classical
  obtain ⟨Ω,inst,nonempty,f,g,hf,hg,bound⟩ := couple
  let L := treeDepth N
  let F := fun ω : Labels N s => u ^ stashSize 4 α ω s
  let G := fun ω => u ^ independentScanOverflow L ω
  let e := labelPermutation (fun i : Fin (2^L) => i) (2^L)
  apply le_trans _ scan
  apply ENNReal.ofReal_le_ofReal
  change mean F ≤ mean G
  rw [← mean_pullback f hf F]
  have eq : mean (fun ω => G (e ω)) = mean G := by
    unfold mean; rw [Equiv.sum_comp e G]
  rw [← eq,← mean_pullback g hg]
  unfold mean
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum; intro i _
  change u ^ stashSize 4 α (f i) s ≤ u ^ independentScanOverflow L (e (g i))
  rw [overflow_reindex]
  exact_mod_cast Real.rpow_le_rpow_of_exponent_le hu1.le (bound i)

end PathORAMCap
end


section
open OAI.TreeEdit.FiniteProbability
set_option autoImplicit false
namespace PathORAMCap.Upper
noncomputable section
open Classical

theorem avg_head {A : Type} [Fintype A] (n : ℕ) (f : (Fin (n+1) → A) → ℝ) :
    mean f = mean (fun a => mean (fun t : Fin n → A => f (Fin.cons a t))) := by
  rw [← avg_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A)) f]
  exact avg_pair (fun (a : A) (t : Fin n → A) => f (Fin.cons a t))

def pieces {I A : Type} [Fintype I] (owner : A → I) (load : A → Field) (z : I → A) : Field :=
  ∑ i, if owner (z i)=i then load (z i) else 0

theorem split_array {I A : Type} [Fintype I] [Fintype A] [Nonempty A] (n : ℕ)
    (owner : Fin n → A → I) (load : Fin n → A → Field) (pos : ∀ j y, 0 ≤ load j y)
    (a : Field) {F : Field → ℝ} (hf : IncreasingDifferences F) :
    mean (fun z : Fin n → A => F (a+∑ j, load j (z j))) ≤
      mean (fun z : Fin n → I → A => F (a+∑ j, pieces (owner j) (load j) (z j))) := by
  induction n generalizing a with
  | zero => simp [avg_const]
  | succ n ih =>
    rw [avg_head n,avg_head n (fun z : Fin (n+1) → I → A => _)]
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,← add_assoc]
    let G := fun b : Field => mean (fun z : Fin n → I → A => F
      (b + ∑ j, pieces (owner j.succ) (load j.succ) (z j)))
    have GI : IncreasingDifferences G := translate_avg_id _ hf
    apply le_trans _ (split_row (owner 0) (load 0) (pos 0) a GI)
    apply avg_mono; intro y
    exact ih (fun i => owner i.succ) (fun i => load i.succ) (fun i => pos i.succ) (a+load 0 y)

abbrev ScanLeaf (L : ℕ) := Leaf (treeDepth (2^L))

/-- Conditional target for one assigned leaf with all read paths fixed. -/
def fixedTarget {L : ℕ} (r : Fin (2^L) → ScanLeaf L) (i : Fin (2^L)) (y : ScanLeaf L) :=
  scanTarget (fun _ => y,r) i

def unit (v : List Bool) : Field := fun w => if v=w then 1 else 0

def owner {L : ℕ} (r : Fin (2^L) → ScanLeaf L) (i : Fin (2^L)) (y : ScanLeaf L) : Option (ScanLeaf L) :=
  if fixedTarget r i y = y.toList then some y else none

/-- The internal nodes still receive at most one assignment per slot. Each leaf
is given a separate fresh uniform draw in every slot, even before its first read. -/
def splitLoad {L : ℕ} (r : Fin (2^L) → ScanLeaf L) (i : Fin (2^L))
    (z : Option (ScanLeaf L) → ScanLeaf L) : Field :=
  (if owner r i (z none)=none then unit (fixedTarget r i (z none)) else 0) +
  ∑ x : ScanLeaf L, if z (some x)=x then unit x.toList else 0

private theorem pieces_le {L : ℕ} (r : Fin (2^L) → ScanLeaf L) (i : Fin (2^L))
    (z : Option (ScanLeaf L) → ScanLeaf L) :
    pieces (owner r i) (fun y => unit (fixedTarget r i y)) z ≤ splitLoad r i z := by
  unfold pieces splitLoad; rw [Fintype.sum_option]
  apply add_le_add
  · split_ifs <;> exact le_rfl
  apply Finset.sum_le_sum; intro x _
  by_cases h : fixedTarget r i (z (some x))=(z (some x)).toList
  · by_cases y : z (some x)=x <;> simp [owner,h,y] at * <;> simp_all
  · simp only [owner,if_neg h,reduceCtorEq,if_false]
    split
    · intro w; dsimp [unit]; split <;> norm_num
    · exact le_rfl

private theorem dependent_load {L : ℕ} (a r : Fin (2^L) → ScanLeaf L) :
    (fun v => (((Finset.univ.filter fun i => scanTarget (a,r) i=v).card):ℝ)) =
      ∑ i, unit (fixedTarget r i (a i)) := by
  funext v
  rw [Finset.sum_apply,Finset.natCast_card_filter]
  rfl

def splitMoment (L : ℕ) (u : ℝ) : ℝ :=
  mean (fun r : Fin (2^L) → ScanLeaf L => mean (fun z : Fin (2^L) → Option (ScanLeaf L) → ScanLeaf L =>
    u ^ overflowAux 4 (L+1) (∑ i, splitLoad r i (z i)) []))


private def scanFunction (L : ℕ) (u : ℝ) (a : Field) := u ^ overflowAux 4 (L+1) a []

private theorem scan_point (L : ℕ) (u : ℝ) (ω : Labels (2^L) (2^L)) :
    u ^ independentScanOverflow L ω =
      scanFunction L u (∑ i, unit (fixedTarget ω.2 i (ω.1 i))) := by
  unfold independentScanOverflow overflowD scanFunction
  apply congrArg (fun a : Field => u ^ overflowAux 4 (L+1) a [])
  exact dependent_load (L:=L) ω.1 ω.2

private theorem avg_swap {A : Type} [Fintype A] (f : A → A → ℝ) :
    mean (fun ω : A × A => f ω.2 ω.1) = mean (fun r => mean (f r)) :=
  (avg_equiv (Equiv.prodComm A A) (fun z => f z.1 z.2)).trans (avg_pair f)

private theorem transfer_mean {A B : Type} {ia ja : Fintype A} {ib jb : Fintype B}
    {f : A → ℝ} {g : B → ℝ} (h : @mean A ia f ≤ @mean B ib g) :
    @mean A ja f ≤ @mean B jb g := by
  obtain rfl := Subsingleton.elim ia ja; obtain rfl := Subsingleton.elim ib jb; exact h

private theorem conditioned_le (L : ℕ) (r : Fin (2^L) → ScanLeaf L) (F : Field → ℝ)
    (hf : IncreasingDifferences F) :
    mean (fun a : Fin (2^L) → ScanLeaf L => F (∑ i, unit (fixedTarget r i (a i)))) ≤
    mean (fun z : Fin (2^L) → Option (ScanLeaf L) → ScanLeaf L => F (∑ i, splitLoad r i (z i))) := by
  have pos (i : Fin (2^L)) (y : ScanLeaf L) : 0 ≤ unit (fixedTarget r i y) := by
    intro w; dsimp [unit]; split <;> norm_num
  have sp := split_array (2^L) (owner r) (fun i y => unit (fixedTarget r i y)) pos 0 hf
  simp only [zero_add] at sp
  let H := fun z : Fin (2^L) → Option (ScanLeaf L) → ScanLeaf L =>
    F (∑ i, pieces (owner r i) (fun y => unit (fixedTarget r i y)) (z i))
  have sp' : mean (fun a : Fin (2^L) → ScanLeaf L => F (∑ i, unit (fixedTarget r i (a i)))) ≤
      mean H := transfer_mean sp
  apply sp'.trans
  exact avg_mono (fun z => hf.mono (Finset.sum_le_sum (fun i _ => pieces_le r i (z i))))

theorem scan_le_split (L : ℕ) (u : ℝ) (hu : 1 ≤ u) :
    mean (fun ω => u ^ independentScanOverflow L ω) ≤ splitMoment L u := by
  let X := fun (r a : Fin (2^L) → ScanLeaf L) => scanFunction L u (∑ i, unit (fixedTarget r i (a i)))
  have point := congrArg mean (funext (scan_point L u))
  exact point.le.trans ((avg_swap X).le.trans (avg_mono
    (fun r => conditioned_le L r (scanFunction L u) (moment_id 4 (L+1) [] u hu))))

end
end PathORAMCap.Upper
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Upper
open Classical OAI.TreeEdit.FiniteProbability
noncomputable section

abbrev Draws (L : ℕ) := Fin (2^L) → ScanLeaf L
def internalField {L : ℕ} (r b : Draws L) : Field :=
  ∑ i, if owner r i (b i)=none then unit (fixedTarget r i (b i)) else 0

private def leafIndex (L : ℕ) := (Fintype.equivFin (ScanLeaf L)).symm

private def rearrange (L : ℕ) : (Fin (2^L) → Option (ScanLeaf L) → ScanLeaf L) ≃
    Draws L × (Fin (Fintype.card (ScanLeaf L)) → Draws L) :=
  (Equiv.piComm (fun (_ : Fin (2^L)) (_ : Option (ScanLeaf L)) => ScanLeaf L)).trans
    (Equiv.piOptionEquivProd.trans (Equiv.prodCongr (Equiv.refl _) ((leafIndex L).symm.arrowCongr (Equiv.refl _))))

private theorem all_loads {L : ℕ} (r : Draws L) (z : Fin (2^L) → Option (ScanLeaf L) → ScanLeaf L) :
    ∑ i, splitLoad r i (z i) = internalField r ((rearrange L z).1) +
      ∑ j, occupancy (leafIndex L j) ((rearrange L z).2 j) • unit (leafIndex L j).toList := by
  unfold splitLoad; rw [Finset.sum_add_distrib,Finset.sum_comm]
  congr 1
  rw [← Equiv.sum_comp (leafIndex L) (fun x => ∑ i, if z i (some x)=x then unit x.toList else 0)]
  apply Finset.sum_congr rfl; intro j _
  have coord (i : Fin (2^L)) : (rearrange L z).2 j i = z i (some (leafIndex L j)) := rfl
  unfold occupancy; rw [← Finset.sum_nsmul_assoc]; apply Finset.sum_congr rfl; intro i _
  rw [coord]; by_cases hit : z i (some (leafIndex L j))=leafIndex L j <;> simp [hit]

private theorem split_average (L : ℕ) (u : ℝ) :
    splitMoment L u = mean (fun r : Draws L => mean (fun b : Draws L =>
      mean (fun z : Fin (Fintype.card (ScanLeaf L)) → Draws L =>
      u ^ overflowAux 4 (L+1) (internalField r b +
        ∑ j, occupancy (leafIndex L j) (z j) • unit (leafIndex L j).toList) []))) := by
  unfold splitMoment; congr 1; funext r
  let H := fun (b : Draws L) (z : Fin (Fintype.card (ScanLeaf L)) → Draws L) =>
    u ^ overflowAux 4 (L+1) (internalField r b +
        ∑ j, occupancy (leafIndex L j) (z j) • unit (leafIndex L j).toList) []
  rw [← avg_pair H,← avg_equiv (rearrange L) (fun p => H p.1 p.2)]
  congr 1; funext z
  exact congrArg (fun a => u ^ overflowAux 4 (L+1) a []) (all_loads r z)

def eAvg {A : Type} [Fintype A] (f : A → ℝ≥0∞) : ℝ≥0∞ := (Fintype.card A:ℝ≥0∞)⁻¹ * ∑ x, f x

private theorem avg_le_eAvg {A : Type} [Fintype A] [Nonempty A] {f : A → ℝ} {g : A → ℝ≥0∞}
    (h0 : ∀ x, 0 ≤ f x) (hg : ∀ x, ENNReal.ofReal (f x) ≤ g x) : ENNReal.ofReal (mean f) ≤ eAvg g := by
  unfold mean eAvg
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos),
    ENNReal.ofReal_natCast,ENNReal.ofReal_sum_of_nonneg (fun i _ => h0 i)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hg i)) zero_le

private theorem avg_nonneg {A : Type} [Fintype A] {f : A → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ mean f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => h i))

/-- Internal assignments use the original categorical routing after fixing all the reads.
All terminal leaf loads are independent mean-one geometric variables. -/
def geometricLeafMoment (L : ℕ) (u : ℝ) : ℝ≥0∞ :=
  eAvg (fun r : Draws L => eAvg (fun b : Draws L =>
    geometricLoads (fun a => u ^ overflowAux 4 (L+1) a []) _
      (fun j => unit (leafIndex L j).toList) (internalField r b)))

theorem split_le_geometric (L : ℕ) (u : ℝ) (hu : 1 ≤ u) :
    ENNReal.ofReal (splitMoment L u) ≤ geometricLeafMoment L u := by
  rw [split_average]
  have pos := zero_le_one.trans hu
  apply avg_le_eAvg (fun _ => avg_nonneg (fun _ => avg_nonneg (fun _ => Real.rpow_nonneg pos _)))
  intro r; apply avg_le_eAvg (fun _ => avg_nonneg (fun _ => Real.rpow_nonneg pos _))
  intro b
  apply independent_leaves _ _ _ (moment_id 4 (L+1) [] u hu) (fun _ => Real.rpow_nonneg pos _)
  · intro j w; dsimp [unit]; split <;> norm_num
  · simp [ScanLeaf,Leaf,treeDepth,Nat.clog_pow 2 L (by decide)]

end
end PathORAMCap.Upper
end


section
set_option autoImplicit false
namespace PathORAMCap
open OAI.TreeEdit.FiniteProbability

private theorem lcp (x y : List Bool) :
    (commonPrefix x y <+: x) ∧ (commonPrefix x y <+: y) ∧
      ∀ v : List Bool, v <+: x → v <+: y → v <+: commonPrefix x y := by
  induction x generalizing y with
  | nil => simp [commonPrefix]
  | cons a x ih =>
    cases y with
    | nil => simp [commonPrefix]
    | cons b y =>
      by_cases h : a=b
      · subst b; obtain ⟨hx,hy,hxy⟩ := ih y
        simp only [commonPrefix,if_true,List.cons_prefix_cons,true_and]
        refine ⟨hx,hy,?_⟩
        intro v; cases v with
        | nil => simp
        | cons c v => simp_all [List.cons_prefix_cons]
      · simp only [commonPrefix,if_neg h,List.nil_prefix,true_and]
        intro v; cases v with
        | nil => simp
        | cons c v => simp_all [List.cons_prefix_cons]

/-- A target reaches a prefix exactly when both its assigned leaf and at least
one read path since the block's access reach that prefix. -/
theorem prefix_scanTarget_iff {N : ℕ} (ω : Labels N N) (b : Fin N) (v : List Bool) :
    v <+: scanTarget ω b ↔ v <+: (ω.1 b).toList ∧
      ∃ j : Fin N, b ≤ j ∧ v <+: (ω.2 j).toList := by
  let T := Finset.univ.filter (fun j : Fin N => b ≤ j)
  let f := fun j : Fin N => (commonPrefix (ω.1 b).toList (ω.2 j).toList).length
  change v <+: (ω.1 b).toList.take (T.sup f) ↔ _
  rw [List.prefix_take_iff]
  constructor
  · rintro ⟨hv,hlen⟩
    obtain ⟨j,hj,eq⟩ := Finset.exists_mem_eq_sup T ⟨b,by simp [T]⟩ f
    obtain ⟨hx,hy,_⟩ := lcp (ω.1 b).toList (ω.2 j).toList
    exact ⟨hv,j,(Finset.mem_filter.mp hj).2,(List.prefix_of_prefix_length_le hv hx (show v.length ≤ f j by rwa [← eq])).trans hy⟩
  · rintro ⟨hv,j,hbj,hj⟩
    have pre := (lcp (ω.1 b).toList (ω.2 j).toList).2.2 v hv hj
    exact ⟨hv,pre.length_le.trans (Finset.le_sup (f:=f) (show j ∈ T by simp [T,hbj]))⟩

private theorem avg_pi {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I]
    (f : I → A → ℝ) :
    mean (fun x : I → A => ∏ i, f i (x i)) = ∏ i, mean (f i) := by
  classical
  unfold mean
  rw [← Fintype.prod_sum]
  simp [Finset.prod_mul_distrib,Fintype.card_fun,inv_pow]

private theorem avg_prod {A B : Type*} [Fintype A] [Fintype B] (f : A → ℝ) (g : B → ℝ) :
    mean (fun w : A × B => f w.1*g w.2) = mean f * mean g := by
  unfold mean
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  simp [Fintype.card_prod,mul_inv_rev]; ring

private theorem avg_one {A : Type*} [Fintype A] [Nonempty A] :
    mean (fun _ : A => (1:ℝ)) = 1 := by
  have pos : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  simp only [mean,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ pos.ne']

private theorem avg_compl {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    mean (fun x => 1-f x) = 1-mean f := by
  conv_rhs => lhs; rw [← avg_one (A:=A)]
  simp only [mean,Finset.sum_sub_distrib,mul_sub]

private def bit (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

/-- The single-leaf prefix probability under the uniform leaf law. -/
noncomputable def prefixMass (L : ℕ) (v : List Bool) : ℝ :=
  mean (fun x : Leaf L => bit (v <+: x.toList))

theorem scan_prefix_probability {N : ℕ} (b : Fin N) (v : List Bool) :
    probability (fun ω : Labels N N => v <+: target (fun i => i) ω N b) =
      prefixMass (treeDepth N) v * (1-(1-prefixMass (treeDepth N) v)^(N-b.val)) := by
  classical
  let A := Leaf (treeDepth N)
  let P := fun x : A => v <+: x.toList
  let good := fun y : Fin N → A => bit (P (y b))
  let hit := fun x : Fin N → A => bit (∃ j, b ≤ j ∧ P (x j))
  have leaf : mean good = prefixMass (treeDepth N) v := by
    let f := fun (j : Fin N) (y : A) => if j=b then bit (P y) else (1:ℝ)
    have pt (y : Fin N → A) : (∏ j, f j (y j)) = good y := by simp [f,good]
    rw [show mean good = mean (fun y : Fin N → A => ∏ j, f j (y j)) by simp_rw [pt],avg_pi]
    have fac (j : Fin N) : mean (f j) = if j=b then prefixMass (treeDepth N) v else 1 := by
      by_cases h : j=b <;> simp [f,h,avg_one,prefixMass,P]
      congr 1
    simp_rw [fac]; simp
  let miss := fun (j : Fin N) (y : A) => if b ≤ j ∧ P y then (0:ℝ) else 1
  have pt (x : Fin N → A) : hit x = 1-∏ j, miss j (x j) := by
    by_cases h : ∃ j, b ≤ j ∧ P (x j)
    · obtain ⟨j,hj⟩ := h
      have z : ∏ i, miss i (x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by simp [miss,hj])
      simp [hit,bit,z,show ∃ j, b ≤ j ∧ P (x j) from ⟨j,hj⟩]
    · have zero (j : Fin N) : ¬ (b ≤ j ∧ P (x j)) := fun hj => h ⟨j,hj⟩
      simp [hit,bit,h,miss,zero]
  have fac (j : Fin N) : mean (miss j) = if b ≤ j then 1-prefixMass (treeDepth N) v else 1 := by
    by_cases h : b ≤ j
    · simp only [if_pos h]
      unfold prefixMass; rw [← avg_compl]
      congr 1; funext x; by_cases hx : P x <;> simp_all [miss,prefixMass,P,bit]
    · simp [miss,h,avg_one]
  have hits : mean hit = 1-(1-prefixMass (treeDepth N) v)^(N-b.val) := by
    rw [show hit = _ from funext pt,avg_compl,avg_pi]
    simp_rw [fac]
    rw [← Finset.prod_filter]
    simp [show Finset.univ.filter (fun j : Fin N => b ≤ j) = Finset.Ici b by ext; simp, Fin.card_Ici]
  let F := fun ω : Labels N N => good ω.1 * hit ω.2
  have reflaw : probability (fun ω : Labels N N => v <+: target (fun i => i) ω N b) =
      mean (fun ω => F (labelPermutation (fun i => i) N ω)) := by
    unfold probability
    congr 1; funext ω
    let w := labelPermutation (fun i : Fin N => i) N ω
    have iff : v <+: target (fun i => i) ω N b ↔ P (w.1 b) ∧ ∃ j, b ≤ j ∧ P (w.2 j) := by
      rw [← scanTarget_eq ω b]; exact prefix_scanTarget_iff _ _ _
    by_cases a : P (w.1 b) <;> by_cases c : ∃ j, b ≤ j ∧ P (w.2 j) <;>
      change _ = good w.1 * hit w.2 <;>
      simp [iff,good,hit,bit,a,c]
  rw [reflaw]
  have eq : mean (fun ω => F (labelPermutation (fun i => i) N ω)) = mean F := by
    unfold mean; rw [Equiv.sum_comp _ F]
  rw [eq]
  exact (avg_prod good hit).trans (by rw [leaf,hits])

private def consLeaf (d : ℕ) : (Bool × Leaf d) ≃ Leaf (d+1) where
  toFun x := List.Vector.cons x.1 x.2
  invFun x := (x.head,x.tail)
  left_inv x := by simp
  right_inv x := List.Vector.cons_head_tail x

private theorem prefixMass_cons (L : ℕ) (a : Bool) (v : List Bool) :
    prefixMass (L+1) (a::v) = (2:ℝ)⁻¹ * prefixMass L v := by
  unfold prefixMass mean
  rw [← Equiv.sum_comp (consLeaf L) (fun x => bit (a::v <+: x.toList)),Fintype.sum_prod_type]
  cases a <;> simp [bit,consLeaf,Fintype.sum_bool,Leaf,pow_succ,mul_inv_rev,mul_assoc]

theorem prefixMass_exact (v : List Bool) (L : ℕ) (h : v.length ≤ L) :
    prefixMass L v = (2:ℝ)⁻¹ ^ v.length := by
  induction v generalizing L with
  | nil => simp [prefixMass,bit,avg_one]
  | cons a v ih =>
    cases L with
    | zero => simp at h
    | succ L =>
      rw [prefixMass_cons,ih L (by simpa using h)]
      simp [pow_succ,mul_comm]

/-- Exact marginal law for a prefix of length at most the scan tree depth. -/
theorem full_scan_prefix_law {N : ℕ} (b : Fin N) (v : List Bool) (hv : v.length ≤ treeDepth N) :
    probability (fun ω : Labels N N => v <+: target (fun i => i) ω N b) =
      ((2:ℝ)⁻¹ ^ v.length) * (1-(1-(2:ℝ)⁻¹ ^ v.length)^(N-b.val)) := by
  rw [scan_prefix_probability,prefixMass_exact _ _ hv]

end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap.Boundary
open OAI.TreeEdit.FiniteProbability
open Classical
noncomputable section

/-- Outside leaves have no mark; inside leaves record the next H routing bits. -/
def mark {D H : ℕ} (v : List Bool) (hd : v.length+H ≤ D) (y : Leaf D) : Option (Leaf H) :=
  if v <+: y.toList then some ⟨(y.toList.drop v.length).take H,
    List.length_take_of_le (by simp; omega)⟩ else none

def hits {H : ℕ} (u : Option (Leaf H)) (t : List Bool) : Prop :=
  ∃ x, u = some x ∧ t <+: x.toList

theorem hits_mark {D H : ℕ} (v : List Bool) (hd : v.length+H ≤ D) (y : Leaf D)
    (t : List Bool) (ht : t.length ≤ H) :
    hits (mark v hd y) t ↔ v++t <+: y.toList := by
  by_cases h : v <+: y.toList
  · obtain ⟨s,hs⟩ := h
    simp only [hits,mark,← hs,List.prefix_append,if_true,List.drop_left,
      List.prefix_append_right_inj]
    constructor
    · rintro ⟨x,hx,pt⟩; cases hx
      exact (List.prefix_take_iff.mp pt).1
    · intro pt; exact ⟨_,rfl,List.prefix_take_iff.mpr ⟨pt,ht⟩⟩
  · have no : ¬ v++t <+: y.toList := fun e => h ((List.prefix_append _ _).trans e)
    simp [hits,mark,h,no]

theorem mark_some {D H : ℕ} (v : List Bool) (hd : v.length+H ≤ D) (y : Leaf D) (x : Leaf H) :
    mark v hd y = some x ↔ v++x.toList <+: y.toList := by
  rw [← hits_mark v hd y x.toList (by simp)]
  constructor
  · intro e; exact ⟨x,e,by simp⟩
  · rintro ⟨z,h,p⟩
    have eq : x=z := Subtype.ext (p.eq_of_length (by simp))
    simpa [eq] using h

def mass {H : ℕ} (d : ℕ) (x : Option (Leaf H)) : ℝ :=
  match x with
  | none => 1-(2:ℝ)⁻¹^d
  | some _ => (2:ℝ)⁻¹^(d+H)

theorem mark_law {D H : ℕ} (v : List Bool) (hd : v.length+H ≤ D) (x : Option (Leaf H)) :
    probability (fun y : Leaf D => mark v hd y = x) = mass v.length x := by
  have one : mean (fun _ : Leaf D => (1:ℝ)) = 1 := by simp [mean,Leaf]
  cases x with
  | some x =>
    calc
      _ = prefixMass D (v++x.toList) := by
        unfold probability prefixMass; congr 1; funext a
        change (@ite ℝ (mark v hd a = some x) (Classical.propDecidable _) 1 0) =
          (if v++x.toList <+: a.toList then 1 else 0)
        by_cases h : mark v hd a = some x
        · simp [h,(mark_some v hd a x).mp h]
        · simp [h]; exact mt (mark_some v hd a x).mpr h
      _ = _ := by rw [prefixMass_exact _ _ (by simpa using hd)]; simp [mass]
  | none =>
    calc
      _ = mean (fun y : Leaf D => 1-(if v <+: y.toList then (1:ℝ) else 0)) := by
        unfold probability; congr 1; funext y; by_cases h : v <+: y.toList <;> simp [mark,h]
      _ = mean (fun _ : Leaf D => (1:ℝ)) - prefixMass D v := by
        unfold mean prefixMass
        rw [Finset.sum_sub_distrib,mul_sub]; rfl
      _ = _ := by rw [one,prefixMass_exact _ _ (by omega)]; rfl

end
end PathORAMCap.Boundary
end


section
set_option autoImplicit false
namespace PathORAMCap.Boundary
open Classical
noncomputable section
abbrev Window (n H : ℕ) := Fin n → Option (Leaf H) × Option (Leaf H)

def slot {N n : ℕ} (hn : n ≤ N) : Fin n ↪ Fin N where
  toFun i := ⟨N-n+i.val,by have := i.isLt; omega⟩
  inj' := by intro i j e; apply Fin.ext; have := congrArg Fin.val e; simpa using this

def window {N n H : ℕ} (hn : n ≤ N) (v : List Bool) (hd : v.length+H ≤ treeDepth N)
    (z : Labels N N) : Window n H := fun i =>
  (mark v hd (z.1 (slot hn i)), mark v hd (z.2 (slot hn i)))

def reaches {n H : ℕ} (m : Window n H) (i : Fin n) (t : List Bool) : Prop :=
  hits (m i).1 t ∧ ∃ j, i ≤ j ∧ hits (m j).2 t

def stops {n H : ℕ} (m : Window n H) (i : Fin n) (t : List Bool) : Prop :=
  reaches m i t ∧ ∀ c : Bool, ¬ reaches m i (t++[c])

theorem reaches_iff {N n H : ℕ} (hn : n ≤ N) (v : List Bool) (hd : v.length+H ≤ treeDepth N)
    (z : Labels N N) (i : Fin n) (t : List Bool) (ht : t.length ≤ H) :
    reaches (window hn v hd z) i t ↔ v++t <+: scanTarget z (slot hn i) := by
  rw [prefix_scanTarget_iff]
  unfold reaches window
  simp only [hits_mark _ _ _ _ ht]
  constructor
  · rintro ⟨a,j,hj,h⟩
    exact ⟨a,slot hn j,Nat.add_le_add_left hj _,h⟩
  · rintro ⟨a,j,hj,h⟩
    change N-n+i.val ≤ j.val at hj
    let k : Fin n := ⟨j.val-(N-n),by have := j.isLt; omega⟩
    have eq : slot hn k = j := Fin.ext (by change N-n+(j.val-(N-n))=j.val; omega)
    exact ⟨a,k,(show i.val ≤ j.val-(N-n) by omega),eq ▸ h⟩

private theorem stop_list (w y : List Bool) :
    (w <+: y ∧ ∀ c : Bool, ¬ w++[c] <+: y) ↔ y=w := by
  constructor
  · rintro ⟨⟨s,rfl⟩,h⟩
    cases s with
    | nil => simp
    | cons c s => exact False.elim (h c (by simp))
  · rintro rfl; exact ⟨by simp,fun c h => by have := h.length_le; simp at this⟩

theorem stops_iff {N n H : ℕ} (hn : n ≤ N) (v : List Bool) (hd : v.length+H ≤ treeDepth N)
    (z : Labels N N) (i : Fin n) (t : List Bool) (ht : t.length < H) :
    stops (window hn v hd z) i t ↔ scanTarget z (slot hn i) = v++t := by
  rw [← stop_list]
  unfold stops
  have child (c : Bool) := reaches_iff hn v hd z i (t++[c]) (by simp; omega)
  simp_rw [reaches_iff hn v hd z i t ht.le,child,List.append_assoc]

def score {n H : ℕ} (K : ℕ) (m : Window n H) : ℝ :=
  min (K:ℝ) (overflowAux 3 H (fun t => ((Finset.univ.filter fun i => stops m i t).card:ℝ)) [])

theorem region_score (L H K n : ℕ) (hn : n ≤ 2^L) (v : List Bool)
    (hd : v.length+H ≤ treeDepth (2^L)) (ω : Labels (2^L) (2^L)) :
    regionF L H K n ω v =
      score K (window hn v hd (labelPermutation (fun i => i) (2^L) ω)) := by
  let z := labelPermutation (fun i : Fin (2^L) => i) (2^L) ω
  let m := window hn v hd z
  have load (t : List Bool) (ht : t.length < H) : regionLoad L H n ω v (v++t) =
      (Finset.univ.filter fun i => stops m i t).card := by
    unfold regionLoad
    rw [← Finset.card_map (f:=slot hn)]
    congr 1; ext b
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,List.prefix_append,
      List.length_append,Nat.add_lt_add_iff_left,ht,and_true]
    constructor
    · rintro ⟨hb,he⟩
      let i : Fin n := ⟨b.val-(2^L-n),by have := b.isLt; omega⟩
      have eq : slot hn i = b := Fin.ext (by change 2^L-n+(b.val-(2^L-n))=b.val; omega)
      refine ⟨i,(stops_iff hn v hd z i t ht).mpr ?_,eq⟩
      rw [eq]; exact (scanTarget_eq ω b).trans he
    · rintro ⟨i,hi,rfl⟩
      exact ⟨Nat.le_add_right _ _,(scanTarget_eq ω _).symm.trans ((stops_iff hn v hd z i t ht).mp hi)⟩
  have aux (h : ℕ) (t : List Bool) (len : t.length+h ≤ H) :
      overflowAux 3 h (fun w => (regionLoad L H n ω v w:ℝ)) (v++t) =
      overflowAux 3 h (fun w => ((Finset.univ.filter fun i => stops m i w).card:ℝ)) t := by
    induction h generalizing t with
    | zero => rfl
    | succ h ih =>
      simp only [overflowAux,load t (by omega),List.append_assoc,ih (t++[false]) (by simp; omega),
        ih (t++[true]) (by simp; omega)]
  unfold regionF score
  exact congrArg (min (K:ℝ)) (by simpa using aux H [] (by simp))

end
end PathORAMCap.Boundary
end


section
set_option autoImplicit false
namespace PathORAMCap

/-- Reading distinct coordinates of a uniform array, followed by a bijective
change of variables, gives an exactly uniform finite marginal. -/
theorem uniform_coordinate_fibres {I K X B : Type} [Fintype I] [Fintype K] [DecidableEq K] [Fintype X]
    [Fintype B] [DecidableEq B] (i : I ↪ K) (decode : (I → X) ≃ B) (b : B) :
    Fintype.card (K → X) = Fintype.card B *
      (Finset.univ.filter (fun z : K → X => decode (fun j => z (i j)) = b)).card := by
  classical
  let C := {k : K // k ∉ Set.range i} → X
  let e₁ := Equiv.piEquivPiSubtypeProd (fun k => k ∈ Set.range i) (fun _ => X)
  let e₂ : (Set.range i → X) ≃ (I → X) :=
    (Equiv.ofInjective i i.injective).symm.arrowCongr (Equiv.refl X)
  let e : (K → X) ≃ B × C :=
    e₁.trans ((e₂.trans decode).prodCongr (Equiv.refl C))
  have fst (z) : (e z).1 = decode (fun j => z (i j)) := rfl
  let S := Finset.univ.filter (fun z : K → X => decode (fun j => z (i j)) = b)
  have mem (z) : z ∈ S ↔ (e z).1 = b := by simp [S,fst]
  let fibre : S ≃ C := {
    toFun := fun z => (e z.val).2
    invFun := fun c => ⟨e.symm (b,c),(mem _).mpr (by simp)⟩
    left_inv := by
      intro z; apply Subtype.ext; apply e.injective
      rw [e.apply_symm_apply]
      exact Prod.ext ((mem _).mp z.property).symm rfl
    right_inv := by intro c; simp }
  have eq : S.card = Fintype.card C := by simpa using Fintype.card_congr fibre
  change Fintype.card (K → X) = Fintype.card B * S.card
  rw [eq,Fintype.card_congr e,Fintype.card_prod]

end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap.Boundary
open OAI.TreeEdit.FiniteProbability
open Classical
noncomputable section

private def ind (p : Prop) : ℝ := if p then 1 else 0

private theorem prod_ind {I : Type*} [Fintype I] (p : I → Prop) :
    (∏ i, ind (p i)) = ind (∀ i, p i) := by
  by_cases h : ∀ i, p i
  · simp [ind,h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ind,hi]),ind,if_neg h]

private theorem prod_avg {A B : Type*} [Fintype A] [Fintype B] (f : A → ℝ) (g : B → ℝ) :
    mean (fun z : A × B => f z.1 * g z.2) = mean f * mean g := by
  unfold mean
  rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
  simp [Fintype.card_prod,mul_inv_rev]; ring

private theorem array_law {N n H D : ℕ} (hn : n ≤ N) (v : List Bool) (hd : v.length+H ≤ D)
    (x : Fin n → Option (Leaf H)) :
    mean (fun u : Fin N → Leaf D => ∏ i, ind (mark v hd (u (slot hn i)) = x i)) =
      ∏ i, mass v.length (x i) := by
  let F := fun u : Fin n → Leaf D => ∏ i, ind (mark v hd (u i) = x i)
  have changeVars := mean_pullback (fun (z : Fin N → Leaf D) (i : Fin n) => z (slot hn i))
    (uniform_coordinate_fibres (slot hn) (Equiv.refl _)) F
  rw [changeVars]
  have prodlaw {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] (f : I → A → ℝ) :
      mean (fun u : I → A => ∏ i, f i (u i)) = ∏ i, mean (f i) := by
    unfold mean
    rw [← Fintype.prod_sum]; simp [Finset.prod_mul_distrib]
  dsimp only [F]
  rw [prodlaw (fun i (a : Leaf D) => ind (mark v hd a = x i))]
  exact Finset.prod_congr rfl (fun i _ => mark_law v hd (x i))

def weight {n H : ℕ} (d : ℕ) (m : Window n H) : ℝ :=
  ∏ i, mass d (m i).1 * mass d (m i).2

/-- The joint atom probability of a marked suffix of the actual full scan. -/
theorem window_law {N n H : ℕ} (hn : n ≤ N) (v : List Bool) (hd : v.length+H ≤ treeDepth N)
    (m : Window n H) :
    probability (fun ω : Labels N N =>
      window hn v hd (labelPermutation (fun i => i) N ω) = m) = weight v.length m := by
  let A := Fin N → Leaf (treeDepth N)
  let f := fun u : A => ∏ i, ind (mark v hd (u (slot hn i)) = (m i).1)
  let g := fun u : A => ∏ i, ind (mark v hd (u (slot hn i)) = (m i).2)
  have eq (z : Labels N N) : ind (window hn v hd z = m) = f z.1 * g z.2 := by
    dsimp only [f,g]; rw [prod_ind,prod_ind]
    have iff : window hn v hd z = m ↔
        (∀ i, mark v hd (z.1 (slot hn i)) = (m i).1) ∧
        ∀ i, mark v hd (z.2 (slot hn i)) = (m i).2 := by
      constructor
      · intro h; exact ⟨fun i => congrArg Prod.fst (congrFun h i),fun i => congrArg Prod.snd (congrFun h i)⟩
      · rintro ⟨a,b⟩; exact funext (fun i => Prod.ext (a i) (b i))
    unfold ind; rw [iff]; split_ifs <;> simp_all
  let e := labelPermutation (fun i : Fin N => i) N
  change mean (fun ω => ind (window hn v hd (e ω) = m)) = _
  have perm : mean (fun ω => ind (window hn v hd (e ω) = m)) =
      mean (fun ω => ind (window hn v hd ω = m)) := by
    unfold mean; rw [Equiv.sum_comp e (fun ω => ind (window hn v hd ω = m))]
  rw [perm]; simp_rw [eq]
  rw [prod_avg f g,weight,Finset.prod_mul_distrib]
  exact congrArg₂ (· * ·) (array_law hn v hd _) (array_law hn v hd _)

theorem mean_window {N n H : ℕ} (hn : n ≤ N) (v : List Bool) (hd : v.length+H ≤ treeDepth N)
    (F : Window n H → ℝ) :
    mean (fun ω => F (window hn v hd (labelPermutation (fun i => i) N ω))) =
      ∑ m, weight v.length m * F m := by
  let W := fun ω : Labels N N => window hn v hd (labelPermutation (fun i => i) N ω)
  have pt (ω : Labels N N) : F (W ω) = ∑ m, ind (W ω=m) * F m := by simp [ind,ite_mul]
  change mean (fun ω => F (W ω)) = _
  unfold mean; simp_rw [pt]; rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m _
  rw [← Finset.sum_mul,← mul_assoc]
  exact congrArg (· * F m) (window_law hn v hd m)

end
end PathORAMCap.Boundary
end


section
set_option autoImplicit false
namespace PathORAMCap.RegionCoverage
open OAI.TreeEdit.FiniteProbability
open Classical
noncomputable section
private theorem avg_pi {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I]
    (f : I → A → ℝ) :
    mean (fun x : I → A => ∏ i, f i (x i)) = ∏ i, mean (f i) := by
  classical
  unfold mean
  rw [← Fintype.prod_sum]
  simp [Finset.prod_mul_distrib,Fintype.card_fun,inv_pow]

private theorem avg_prod {A B : Type*} [Fintype A] [Fintype B] (f : A → ℝ) (g : B → ℝ) :
    mean (fun w : A × B => f w.1*g w.2) = mean f * mean g := by
  unfold mean
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  simp [Fintype.card_prod,mul_inv_rev]; ring

private theorem avg_one {A : Type*} [Fintype A] [Nonempty A] :
    mean (fun _ : A => (1:ℝ)) = 1 := by
  have pos : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  simp only [mean,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ pos.ne']

private theorem avg_compl {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    mean (fun x => 1-f x) = 1-mean f := by
  conv_rhs => lhs; rw [← avg_one (A:=A)]
  simp only [mean,Finset.sum_sub_distrib,mul_sub]

/-- A suffix misses a depth-d cylinder with the exact Bernoulli probability. -/
theorem miss_probability {N : ℕ} (b : Fin N) (w : List Bool) (hw : w.length ≤ treeDepth N) :
    probability (fun ω : Labels N N => ¬ ∃ j : Fin N, b ≤ j ∧ w <+: (oldLabel (fun i => i) ω j).toList) =
    (1-(2:ℝ)⁻¹^w.length)^(N-b.val) := by
  let A := Leaf (treeDepth N)
  let miss := fun (j : Fin N) (y : A) => if b ≤ j ∧ w <+: y.toList then (0:ℝ) else 1
  let F := fun ω : Labels N N => (1:ℝ) * ∏ j, miss j (ω.2 j)
  have e : probability (fun ω : Labels N N => ¬ ∃ j : Fin N, b ≤ j ∧ w <+: (oldLabel (fun i => i) ω j).toList) =
      mean (fun ω => F (posAfter (fun i => i) ω N,oldLabel (fun i => i) ω)) := by
    unfold probability; congr 1; funext ω
    by_cases h : ∃ j : Fin N, b ≤ j ∧ w <+: (oldLabel (fun i => i) ω j).toList
    · obtain ⟨j,hj⟩ := h
      have z := Finset.prod_eq_zero (s:=Finset.univ) (f:=fun k => miss k (oldLabel (fun i => i) ω k))
        (Finset.mem_univ j) (by simp [miss,hj])
      simp [F,z,show ∃ j : Fin N, b ≤ j ∧ w <+: (oldLabel (fun i => i) ω j).toList from ⟨j,hj⟩]
    · have no (j : Fin N) : ¬ (b ≤ j ∧ w <+: (oldLabel (fun i => i) ω j).toList) := fun hj => h ⟨j,hj⟩
      simp [F,miss,h,no]
  rw [e,mean_final_and_reads]
  change mean (fun ω : (Fin N → A) × (Fin N → A) => (fun _ => (1:ℝ)) ω.1 *
    (fun y => ∏ j, miss j (y j)) ω.2) = _
  rw [avg_prod (fun _ : Fin N → A => (1:ℝ)) (fun y : Fin N → A => ∏ j, miss j (y j)),avg_one,one_mul,avg_pi]
  have fac (j : Fin N) : mean (miss j) = if b ≤ j then 1-prefixMass (treeDepth N) w else 1 := by
    by_cases hj : b ≤ j
    · rw [if_pos hj]
      unfold prefixMass
      rw [← avg_compl]
      congr 1; funext x
      change miss j x = 1 - (if w <+: x.toList then (1:ℝ) else 0)
      by_cases h : w <+: x.toList <;> simp [miss,hj,h]
    · simp [miss,hj,avg_one]
  simp_rw [fac]
  rw [← Finset.prod_filter]
  simp [show Finset.univ.filter (fun j : Fin N => b ≤ j) = Finset.Ici b by ext; simp,
    Fin.card_Ici,prefixMass_exact _ _ hw]

def Covered {N : ℕ} (ω : Labels N N) (b : Fin N) (v : List Bool) (H : ℕ) : Prop :=
  ∀ x : Leaf H, ∃ j : Fin N, b ≤ j ∧ v ++ x.toList <+: (oldLabel (fun i => i) ω j).toList

theorem failure_probability {N : ℕ} (b : Fin N) (v : List Bool) (H : ℕ)
    (hd : v.length + H ≤ treeDepth N) :
    probability (fun ω : Labels N N => ¬ Covered ω b v H) ≤
      (2:ℝ)^H * (1-(2:ℝ)⁻¹^(v.length+H))^(N-b.val) := by
  let M := fun (x : Leaf H) (ω : Labels N N) => ¬ ∃ j : Fin N, b ≤ j ∧
    v ++ x.toList <+: (oldLabel (fun i => i) ω j).toList
  calc
    _ ≤ ∑ x : Leaf H, probability (M x) := by
      unfold probability mean
      rw [← Finset.mul_sum,Finset.sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum; intro ω _
      split_ifs with h
      · obtain ⟨x,hx⟩ : ∃ x, M x ω := by simpa [Covered,M] using h
        simpa only [if_pos hx] using Finset.single_le_sum (f:=fun x : Leaf H => @ite ℝ (M x ω) (Classical.propDecidable _) 1 0)
          (fun _ _ => by positivity) (Finset.mem_univ x)
      · positivity
    _ = _ := by
      have one (x : Leaf H) : probability (M x) = (1-(2:ℝ)⁻¹^(v.length+H))^(N-b.val) := by
        simpa [M] using miss_probability b (v++x.toList) (by simpa using hd)
      simp [one,Leaf]

/-- Once the suffix covers every boundary prefix, every earlier block targeting
the region reaches at least its boundary. -/
theorem earlier_deep {N : ℕ} (ω : Labels N N) (b a : Fin N) (hab : a ≤ b)
    (v : List Bool) (H : ℕ) (hd : v.length + H ≤ treeDepth N)
    (hc : Covered ω b v H) (hv : v <+: target (fun i => i) ω N a) :
    v.length + H ≤ (target (fun i => i) ω N a).length := by
  let z := labelPermutation (fun i : Fin N => i) N ω
  rw [← scanTarget_eq] at hv ⊢
  obtain ⟨s,hs⟩ := ((prefix_scanTarget_iff z a v).mp hv).1
  have len := (z.1 a).2
  change (z.1 a).toList.length = _ at len
  have eql : v ++ s = (z.1 a).toList := hs
  rw [← eql,List.length_append] at len
  let x : Leaf H := ⟨s.take H, List.length_take_of_le (by omega)⟩
  obtain ⟨j,hj,hit⟩ := hc x
  have read : z.2 j = oldLabel (fun i => i) ω j := by
    simpa [z,j.isLt] using (labelPermutation_coords (fun i : Fin N => i) ω N).2 j
  have ext : v ++ x.toList <+: (z.1 a).toList := by
    rw [← eql]; exact ⟨s.drop H,by simp [x]⟩
  have deep := ((prefix_scanTarget_iff z a (v++x.toList)).mpr
    ⟨ext,j,hab.trans hj,read ▸ hit⟩).length_le
  simpa using deep

theorem regionF_stable (L H K n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ 2^L)
    (ω : Labels (2^L) (2^L)) (v : List Bool) (hd : v.length + H ≤ L)
    (hc : Covered ω ⟨2^L-n,by omega⟩ v H) :
    regionF L H K n ω v = regionF L H K (2^L) ω v := by
  have load (w : List Bool) : regionLoad L H n ω v w = regionLoad L H (2^L) ω v w := by
    unfold regionLoad
    congr 1; ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Nat.sub_self,Nat.zero_le]
    constructor
    · exact And.right
    · intro h
      refine ⟨?_,h⟩
      by_contra! short
      have deep := earlier_deep ω ⟨2^L-n,by omega⟩ a (by exact short.le) v H
        (by simpa [treeDepth,Nat.clog_pow 2 L (by decide)] using hd) hc (h.1.symm ▸ h.2.1)
      rw [h.1] at deep; exact (Nat.not_lt_of_ge deep) h.2.2
  simp only [regionF,load]

/-- The finite suffix loses at most the cap times the boundary-cover failure
probability, for the actual full-scan labels. -/
theorem extension_loss (L H K n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ 2^L)
    (v : List Bool) (hd : v.length + H ≤ L)
    (f : Labels (2^L) (2^L) → ℝ) (cap : ∀ ω, f ω ≤ K)
    (agree : ∀ ω, Covered ω ⟨2^L-n,by omega⟩ v H → f ω ≤ regionF L H K n ω v) :
    mean f - mean (fun ω => regionF L H K n ω v) ≤
      K * 2^H * Real.exp (-((n : ℝ) * (2:ℝ)⁻¹^v.length / 2^H)) := by
  let b : Fin (2^L) := ⟨2^L-n,by omega⟩
  let p := (2:ℝ)⁻¹^(v.length+H)
  let bad := fun ω : Labels (2^L) (2^L) => ¬ Covered ω b v H
  have one (ω : Labels (2^L) (2^L)) :
      f ω - regionF L H K n ω v ≤ (K:ℝ)*(@ite ℝ (bad ω) (Classical.propDecidable _) 1 0) := by
    by_cases h : Covered ω b v H
    · simpa [bad,h] using sub_nonpos.mpr (agree ω h)
    · have nn : 0 ≤ regionF L H K n ω v := by
        unfold regionF; apply le_min (by positivity)
        cases H <;> simp [overflowAux]
      have ub := cap ω
      simp [bad,h]; linarith
  have expect : mean f - mean (fun ω => regionF L H K n ω v) ≤
      K * probability bad := by
    unfold probability mean
    rw [← mul_sub,← Finset.sum_sub_distrib,mul_left_comm]
    conv_rhs => rhs; rw [Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ω _ => one ω)) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have fail := failure_probability b v H (by simpa [treeDepth,Nat.clog_pow 2 L (by decide)] using hd)
  have count : 2^L-b.val=n := by dsimp [b]; omega
  change probability bad ≤ 2^H*(1-p)^(2^L-b.val) at fail
  rw [count] at fail
  have p1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have base : 1-p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have bound := pow_le_pow_left₀ (sub_nonneg.mpr p1) base n
  rw [← Real.exp_nat_mul] at bound
  have scale : (n:ℝ)*(-p) = -((n:ℝ)*(2:ℝ)⁻¹^v.length/2^H) := by
    simp [p,pow_add,inv_pow,div_eq_mul_inv,mul_assoc]
  rw [scale] at bound
  rw [mul_assoc]
  exact expect.trans (mul_le_mul_of_nonneg_left
    (fail.trans (mul_le_mul_of_nonneg_left bound (by positivity))) (by positivity))


/-- The finite suffix loses at most the cap times the boundary-cover failure
probability, for the actual full-scan labels. -/
theorem truncation_loss (L H K n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ 2^L)
    (v : List Bool) (hd : v.length + H ≤ L) :
    mean (fun ω => regionF L H K (2^L) ω v) - mean (fun ω => regionF L H K n ω v) ≤
      K * 2^H * Real.exp (-((n : ℝ) * (2:ℝ)⁻¹^v.length / 2^H)) := by
  apply extension_loss L H K n hn hnN v hd
  · intro ω; exact min_le_left _ _
  · intro ω h; rw [regionF_stable L H K n hn hnN ω v hd h]


end
end PathORAMCap.RegionCoverage
end


section
set_option autoImplicit false
namespace PathORAMCap.ArrivalOverlap
open ProbabilityTheory

/-- Common mass on no arrivals and on one arrival of either kind.
The two count pairs are respectively independent Bernoulli(q) and Poisson(q). -/
noncomputable def simpleMass (q : NNReal) : ℝ :=
  let p₀ := (poissonMeasure q).real {0}
  let p₁ := (poissonMeasure q).real {1}
  min ((1-(q:ℝ))^2) (p₀*p₀) + 2*min ((q:ℝ)*(1-q)) (p₁*p₀)

theorem simpleMass_bounds (q : NNReal) (hq : (q:ℝ) ≤ 1) :
    0 ≤ simpleMass q ∧ simpleMass q ≤ 1 ∧ 1-3*(q:ℝ)^2 ≤ simpleMass q := by
  let x : ℝ := q
  have x0 : 0 ≤ x := q.property
  have x1 : x ≤ 1 := hq
  have e : 1-x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have zz := mul_self_le_mul_self (sub_nonneg.mpr x1) e
  have ee : 1-2*x ≤ Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; linarith [Real.add_one_le_exp (-x + -x)]
  have ss : x*(1-2*x) ≤ Real.exp (-x)*x*Real.exp (-x) := by
    nlinarith [mul_le_mul_of_nonneg_left ee x0]
  have a : x*(1-2*x) ≤ x*(1-x) := by nlinarith [sq_nonneg x]
  unfold simpleMass
  simp only [poissonMeasure_real_singleton,Nat.factorial_zero,Nat.factorial_one,
    Nat.cast_one,pow_zero,pow_one,mul_one,div_one]
  change 0 ≤ min ((1-x)^2) _ + 2*min (x*(1-x)) _ ∧
    min ((1-x)^2) _ + 2*min (x*(1-x)) _ ≤ 1 ∧
    1-3*x^2 ≤ min ((1-x)^2) _ + 2*min (x*(1-x)) _
  rw [min_eq_left (by simpa [pow_two] using zz)]
  have lo := le_min a ss
  have hi := min_le_left (x*(1-x)) (Real.exp (-x)*x*Real.exp (-x))
  have nn : 0 ≤ min (x*(1-x)) (Real.exp (-x)*x*Real.exp (-x)) :=
    le_min (mul_nonneg x0 (sub_nonneg.mpr x1)) (by positivity)
  exact ⟨by positivity, by nlinarith [sq_nonneg x], by nlinarith⟩

/-- Product of the common subprobabilities on n independent slots.
Its missing mass accounts for all simultaneous and multiple arrivals. -/
theorem window_deficit (q : NNReal) (hq : (q:ℝ) ≤ 1) (n : ℕ) :
    1 - simpleMass q ^ n ≤ 3*(n:ℝ)*(q:ℝ)^2 := by
  obtain ⟨h0,h1,hl⟩ := simpleMass_bounds q hq
  induction n with
  | zero => simp
  | succ n ih =>
    have hpower := pow_le_one₀ h0 h1 (n:=n)
    have inc := mul_le_mul_of_nonneg_right hpower (sub_nonneg.mpr h1)
    rw [pow_succ,Nat.cast_succ]
    nlinarith

end PathORAMCap.ArrivalOverlap
end


section
set_option autoImplicit false
open OAI.TreeEdit.FiniteProbability
namespace PathORAMCap
open RegionCoverage ArrivalOverlap

/-- A region score on the real scan can dominate the ideal score up to
the discarded arrival mass. It only has to agree with the scan on coverage. -/
theorem lemma_5_4_of_marked_comparison (L H K d n : ℕ) (hH : 1 ≤ H) (hK : 1 ≤ K) (hd : d + H ≤ L) (hn1 : 1 ≤ n)
    (hn2 : n ≤ 2 ^ L) (v : Leaf d)
    (score : Labels (2^L) (2^L) → ℝ) (cap : ∀ ω, score ω ≤ K)
    (agree : ∀ ω, Covered ω ⟨2^L-n,by omega⟩ v.toList H →
      score ω ≤ regionF L H K n ω v.toList)
    (model : (QCapMean 3 H K).toReal ≤ mean score +
      K * (1-simpleMass ((2:NNReal)⁻¹^d)^n)) :
    (QCapMean 3 H K).toReal - K * 2 ^ H * Real.exp (-((n * (2 : ℝ)⁻¹ ^ d) / 2 ^ H)) -
        3 * K * (n * (2 : ℝ)⁻¹ ^ d) * (2 : ℝ)⁻¹ ^ d ≤
      mean (fun ω : Labels (2 ^ L) (2 ^ L) => regionF L H K n ω v.toList) := by
  have cover := extension_loss L H K n hn1 hn2 v.toList (by simpa using hd) score cap agree
  simp only [List.Vector.toList_length] at cover
  have arr := window_deficit ((2:NNReal)⁻¹^d) (by
    push_cast; exact pow_le_one₀ (by norm_num) (by norm_num)) n
  push_cast at arr
  have loss := mul_le_mul_of_nonneg_left arr (Nat.cast_nonneg K (α:=ℝ))
  nlinarith

end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap.Boundary
open OAI.TreeEdit.FiniteProbability
open RegionCoverage ArrivalOverlap Classical
noncomputable section

theorem region_score_mean (L H K n : ℕ) (hn : n ≤ 2^L) (v : List Bool)
    (hd : v.length+H ≤ L) :
    mean (fun ω => regionF L H K n ω v) =
      ∑ m : Window n H, weight v.length m * score K m := by
  have depth : treeDepth (2^L) = L := by simp [treeDepth,Nat.clog_pow 2 L (by decide)]
  have h : v.length+H ≤ treeDepth (2^L) := by rwa [depth]
  simp_rw [region_score L H K n hn v h]
  exact mean_window hn v h (score K)

def covers {n H : ℕ} (m : Window n H) : Prop :=
  ∀ x : Leaf H, ∃ i, (m i).2 = some x

def envelope {n H : ℕ} (K : ℕ) (m : Window n H) : ℝ :=
  if covers m then score K m else K

private theorem covers_of_covered {N n H : ℕ} (hn : n ≤ N) (npos : 1 ≤ n) (v : List Bool)
    (hd : v.length+H ≤ treeDepth N) (ω : Labels N N)
    (hc : Covered ω ⟨N-n,by omega⟩ v H) :
    covers (window hn v hd (labelPermutation (fun i => i) N ω)) := by
  intro x; obtain ⟨j,hj,hit⟩ := hc x
  change N-n ≤ j.val at hj
  let i : Fin n := ⟨j.val-(N-n),by have := j.isLt; omega⟩
  have eq : slot hn i = j := Fin.ext (by change N-n+(j.val-(N-n))=j.val; omega)
  refine ⟨i, (mark_some v hd _ x).mpr ?_⟩
  rw [eq,(labelPermutation_coords (fun i : Fin N => i) ω N).2,if_pos j.isLt]
  exact hit

/-- The outstanding ideal-law estimate involves only a finite marked window.
Its inputs are independent of the ambient tree and of the chosen region. -/
theorem lemma_5_4_of_window (L H K d n : ℕ) (hH : 1 ≤ H) (hK : 1 ≤ K) (hd : d + H ≤ L)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 2 ^ L) (v : Leaf d)
    (ideal : (QCapMean 3 H K).toReal ≤
      (∑ m : Window n H, weight d m * envelope K m) + K*(1-simpleMass ((2:NNReal)⁻¹^d)^n)) :
    (QCapMean 3 H K).toReal - K * 2 ^ H * Real.exp (-((n * (2 : ℝ)⁻¹ ^ d) / 2 ^ H)) -
        3 * K * (n * (2 : ℝ)⁻¹ ^ d) * (2 : ℝ)⁻¹ ^ d ≤
      mean (fun ω : Labels (2 ^ L) (2 ^ L) => regionF L H K n ω v.toList) := by
  have h : v.toList.length+H ≤ treeDepth (2^L) := by
    simpa [treeDepth,Nat.clog_pow 2 L (by decide)] using hd
  let W := fun ω : Labels (2^L) (2^L) =>
    window hn2 v.toList h (labelPermutation (fun i => i) (2^L) ω)
  apply lemma_5_4_of_marked_comparison L H K d n hH hK hd hn1 hn2 v (fun ω => envelope K (W ω))
  · intro ω; unfold envelope; split
    · exact min_le_left _ _
    · exact le_rfl
  · intro ω hc
    have c : covers (W ω) := covers_of_covered hn2 hn1 v.toList h ω hc
    rw [envelope,if_pos c,region_score L H K n hn2 v.toList h ω]
  · simpa only [W,mean_window,List.Vector.toList_length] using ideal

end
end PathORAMCap.Boundary
end


section
set_option autoImplicit false
namespace PathORAMCap.Boundary
open ArrivalOverlap ProbabilityTheory MeasureTheory Classical
noncomputable section

/-- Probability shared on simple slots, including the uniform boundary location. -/
def commonSlot {H : ℕ} (d : ℕ) (s : Option (Leaf H) × Option (Leaf H)) : ℝ :=
  let q : NNReal := 2⁻¹^d
  let p₀ := (poissonMeasure q).real {0}
  let p₁ := (poissonMeasure q).real {1}
  match s with
  | (none,none) => min ((1-(q:ℝ))^2) (p₀*p₀)
  | (some _,none) | (none,some _) => min ((q:ℝ)*(1-q)) (p₁*p₀) / 2^H
  | (some _,some _) => 0

theorem commonSlot_le {H : ℕ} (d : ℕ) (s : Option (Leaf H) × Option (Leaf H)) :
    0 ≤ commonSlot d s ∧ commonSlot d s ≤ mass d s.1 * mass d s.2 := by
  let q : NNReal := 2⁻¹^d
  let p₀ := (poissonMeasure q).real {0}
  let p₁ := (poissonMeasure q).real {1}
  have q1 : (q:ℝ) ≤ 1 := by dsimp [q]; push_cast; exact pow_le_one₀ (by norm_num) (by norm_num)
  have q0 := q.property
  have a0 := sub_nonneg.mpr q1
  have u0 : 0 ≤ p₀ := measureReal_nonneg
  have u1 : 0 ≤ p₁ := measureReal_nonneg
  have hmin : 0 ≤ min ((q:ℝ)*(1-q)) (p₁*p₀) := le_min (mul_nonneg q0 a0) (mul_nonneg u1 u0)
  have upper := div_le_div_of_nonneg_right (min_le_left ((q:ℝ)*(1-q)) (p₁*p₀))
    (show 0 ≤ (2:ℝ)^H by positivity)
  have cast : (q:ℝ) = (2:ℝ)⁻¹^d := by simp [q]
  have loc : (2:ℝ)⁻¹^(d+H) = (q:ℝ) / 2^H := by simp [cast,pow_add,div_eq_mul_inv]
  rcases s with ⟨a,b⟩; cases a <;> cases b
  · change 0 ≤ min _ (p₀*p₀) ∧ min ((1-(q:ℝ))^2) _ ≤ _
    simp only [mass,← cast]
    exact ⟨le_min (sq_nonneg _) (mul_nonneg u0 u0),(min_le_left _ _).trans_eq (pow_two _)⟩
  · change 0 ≤ min _ (p₁*p₀) / 2^H ∧ min ((q:ℝ)*(1-q)) _ / 2^H ≤ _
    simp only [mass,loc,← cast]; exact ⟨by positivity,upper.trans_eq (by ring)⟩
  · change 0 ≤ min _ (p₁*p₀) / 2^H ∧ min ((q:ℝ)*(1-q)) _ / 2^H ≤ _
    simp only [mass,loc,← cast]; exact ⟨by positivity,upper.trans_eq (by ring)⟩
  · change 0 ≤ (0:ℝ) ∧ 0 ≤ _; simp [mass]

theorem commonSlot_sum (d H : ℕ) :
    (∑ s : Option (Leaf H) × Option (Leaf H), commonSlot d s) = simpleMass ((2:NNReal)⁻¹^d) := by
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_option,commonSlot,simpleMass,Leaf]
  <;> field_simp <;> ring

def commonWeight {H n : ℕ} (d : ℕ) (m : Window n H) : ℝ := ∏ i, commonSlot d (m i)

theorem commonWeight_sum (d H n : ℕ) :
    (∑ m : Window n H, commonWeight d m) = simpleMass ((2:NNReal)⁻¹^d)^n := by
  unfold commonWeight
  rw [← Fintype.prod_sum]
  simp [commonSlot_sum]

theorem commonWeight_le {H n : ℕ} (d : ℕ) (m : Window n H) : commonWeight d m ≤ weight d m :=
  Finset.prod_le_prod (fun i _ => (commonSlot_le d (m i)).1) (fun i _ => (commonSlot_le d (m i)).2)

/-- Poisson slot mass restricted to empty slots or a single uniformly marked arrival. -/
def poissonSimple {H : ℕ} (d : ℕ) (s : Option (Leaf H) × Option (Leaf H)) : ℝ :=
  let q : NNReal := 2⁻¹^d
  let p₀ := (poissonMeasure q).real {0}
  let p₁ := (poissonMeasure q).real {1}
  match s with
  | (none,none) => p₀*p₀
  | (some _,none) | (none,some _) => p₁*p₀ / 2^H
  | (some _,some _) => 0

theorem commonWeight_le_poisson {H n : ℕ} (d : ℕ) (m : Window n H) :
    commonWeight d m ≤ ∏ i, poissonSimple d (m i) := by
  apply Finset.prod_le_prod (fun i _ => (commonSlot_le d (m i)).1)
  intro i _
  rcases m i with ⟨a,b⟩; cases a <;> cases b
  · exact min_le_right _ _
  · exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  · exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  · exact le_rfl

/-- It suffices to see the unused capacity on the common marked histories
inside the ideal model. The ideal histories outside that part may all score K. -/
theorem lemma_5_4_of_common_deficit (L H K d n : ℕ) (hH : 1 ≤ H) (hK : 1 ≤ K)
    (hd : d + H ≤ L) (hn1 : 1 ≤ n) (hn2 : n ≤ 2^L) (v : Leaf d)
    (ideal : (∑ m : Window n H, commonWeight d m * (K - envelope K m)) ≤
      (K:ℝ) - (QCapMean 3 H K).toReal) :
    (QCapMean 3 H K).toReal - K * 2 ^ H * Real.exp (-((n * (2 : ℝ)⁻¹ ^ d) / 2 ^ H)) -
        3 * K * (n * (2 : ℝ)⁻¹ ^ d) * (2 : ℝ)⁻¹ ^ d ≤
      OAI.TreeEdit.FiniteProbability.mean (fun ω : Labels (2 ^ L) (2 ^ L) => regionF L H K n ω v.toList) := by
  apply lemma_5_4_of_window L H K d n hH hK hd hn1 hn2 v
  have nn (m : Window n H) : 0 ≤ envelope K m := by
    unfold envelope; split
    · apply le_min (by positivity)
      cases H <;> simp [overflowAux]
    · positivity
  have cmp := Finset.sum_le_sum (s:=Finset.univ) (fun (m : Window n H) _ =>
    mul_le_mul_of_nonneg_right (commonWeight_le d m) (nn m))
  simp_rw [mul_sub] at ideal
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,commonWeight_sum] at ideal
  linarith


end
end PathORAMCap.Boundary
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Exposure
open Boundary ArrivalOverlap Classical
noncomputable section

def capped (p : PMF ℕ) (K : ℕ) : ℝ≥0∞ := ∑' k, p k * (min K k : ℕ)
def deficit (p : PMF ℕ) (K : ℕ) : ℝ := K - (capped p K).toReal

private theorem capped_le (p : PMF ℕ) (K : ℕ) : capped p K ≤ K := by
  calc
    _ ≤ ∑' k, p k * (K:ℝ≥0∞) := ENNReal.tsum_le_tsum (fun k => by
      apply mul_le_mul_of_nonneg_left _ zero_le; exact_mod_cast min_le_left K k)
    _ = _ := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

theorem deficit_nonneg (p : PMF ℕ) (K : ℕ) : 0 ≤ deficit p K := by
  have := ENNReal.toReal_mono (ENNReal.natCast_ne_top K) (capped_le p K)
  simpa [deficit] using sub_nonneg.mpr this

theorem deficit_pure (a K : ℕ) : deficit (PMF.pure a) K = K-(min K a : ℕ) := by
  simp [deficit,capped,PMF.pure_apply,ite_mul]

theorem split_deficit {p a b : PMF ℕ} (e : Split p a b) (K : ℕ) :
    deficit a K + deficit b K = 2*deficit p K := by
  have c : capped p K = half * capped a K + half * capped b K := by
    unfold Split at e; simp only [capped,e,add_mul,mul_assoc,ENNReal.tsum_add,ENNReal.tsum_mul_left]
  have fin (s : PMF ℕ) : capped s K ≠ ⊤ := ne_top_of_le_ne_top (by simp) (capped_le s K)
  unfold deficit; rw [c,ENNReal.toReal_add (ENNReal.mul_ne_top (by simp [half]) (fin a))
    (ENNReal.mul_ne_top (by simp [half]) (fin b))]
  simp [half,ENNReal.toReal_mul]; ring

abbrev Slot (h : ℕ) := Option (Leaf h) × Option (Leaf h)
def step {h : ℕ} (s : Tree h) (u : Slot h) : Tree h :=
  let s' := u.2.elim s (readPath s)
  u.1.elim s' (assignPath s')

def run {h : ℕ} (s : Tree h) : {n : ℕ} → Window n h → Tree h
  | 0,_ => s
  | _+1,m => step (run s (fun i => m i.succ)) (m 0)

theorem slot_bound (d Z K : ℕ) {h : ℕ} (s : Tree h) :
    (∑ u : Slot h, commonSlot d u * deficit (law Z (step s u)) K) ≤ deficit (law Z s) K := by
  let f := fun t : Tree h => deficit (law Z t) K
  let q : NNReal := 2⁻¹^d
  let z := (ProbabilityTheory.poissonMeasure q).real {0}
  let o := (ProbabilityTheory.poissonMeasure q).real {1}
  let A := min ((1-(q:ℝ))^2) (z*z)
  let B := min ((q:ℝ)*(1-q)) (o*z) / 2^h
  have e (x : Leaf h) : f (assignPath s x) + f (readPath s x) = 2*f s :=
    split_deficit (fair_step Z s x) K
  have total : A + ∑ _x : Leaf h, (B+B) = simpleMass q := by
    rw [← commonSlot_sum d h,Fintype.sum_prod_type]
    simp [Fintype.sum_option,commonSlot,A,B,q,z,o,Leaf] <;> ring
  have lim := (simpleMass_bounds q (by dsimp [q]; push_cast; exact pow_le_one₀ (by norm_num) (by norm_num))).2.1
  have eq : (∑ u : Slot h, commonSlot d u * f (step s u)) =
      (A + ∑ _x : Leaf h, (B+B)) * f s := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_option,commonSlot,step,Option.elim,zero_mul,Finset.sum_const_zero,add_zero]
    change A*f s + (∑ x, B*f (readPath s x)) + (∑ x, B*f (assignPath s x)) = _
    rw [add_assoc,← Finset.sum_add_distrib,add_mul,Finset.sum_mul]
    congr 1; apply Finset.sum_congr rfl; intro x _
    rw [← mul_add,add_comm (f (readPath s x)),e x]; ring
  exact eq.le.trans (by rw [total]; simpa using mul_le_mul_of_nonneg_right lim (deficit_nonneg (law Z s) K))

theorem window_bound (d Z K : ℕ) {h : ℕ} (s : Tree h) (n : ℕ) :
    (∑ m : Window n h, commonWeight d m * deficit (law Z (run s m)) K) ≤ deficit (law Z s) K := by
  induction n with
  | zero => simp [commonWeight,run]
  | succ n ih =>
    let F := fun m : Window (n+1) h => commonWeight d m * deficit (law Z (run s m)) K
    change ∑ m, F m ≤ _
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Slot h)) F,Fintype.sum_prod_type,Finset.sum_comm]
    apply le_trans (Finset.sum_le_sum (fun (m : Window n h) _ => ?_)) ih
    have eq (u : Slot h) : F (Fin.cons u m) =
        commonWeight d m * (commonSlot d u * deficit (law Z (step (run s m) u)) K) := by
      dsimp only [F,commonWeight,run]
      rw [Fin.prod_univ_succ]; simp [mul_left_comm,mul_assoc]
    change (∑ u : Slot h, F (Fin.cons u m)) ≤ _
    simp_rw [eq]; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (slot_bound d Z K _) (Finset.prod_nonneg (fun i _ => (commonSlot_le d (m i)).1))

end
end PathORAMCap.Exposure
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Upper
open Exposure Classical
noncomputable section

theorem ea_mono {A : Type} [Fintype A] {f g : A → ℝ≥0∞} (h : ∀ x, f x ≤ g x) : eAvg f ≤ eAvg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => h x)) zero_le

theorem ea_const {A : Type} [Fintype A] [Nonempty A] (z : ℝ≥0∞) : eAvg (fun _ : A => z)=z := by
  simp only [eAvg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← mul_assoc,ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp),one_mul]

theorem ea_add {A : Type} [Fintype A] (f g : A → ℝ≥0∞) :
    eAvg (fun x => f x+g x) = eAvg f+eAvg g := by simp [eAvg,Finset.sum_add_distrib,mul_add]

theorem ea_equiv {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ≥0∞) :
    eAvg (fun x => f (e x))=eAvg f := by simp only [eAvg,Equiv.sum_comp,Fintype.card_congr e]

theorem ea_pair {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℝ≥0∞) :
    eAvg (fun z : A × B => f z.1 z.2)=eAvg (fun a => eAvg (f a)) := by
  unfold eAvg; rw [Fintype.sum_prod_type,← Finset.mul_sum,Fintype.card_prod,Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)),mul_assoc]

theorem ea_swap {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℝ≥0∞) :
    eAvg (fun a => eAvg (f a)) = eAvg (fun b => eAvg (fun a => f a b)) := by
  rw [← ea_pair f,← ea_pair (fun b a => f a b)]
  exact (ea_equiv (Equiv.prodComm B A) (fun p => f p.1 p.2)).symm

theorem ea_head {A : Type} [Fintype A] (n : ℕ) (f : (Fin (n+1) → A) → ℝ≥0∞) :
    eAvg f=eAvg (fun a => eAvg (fun t : Fin n → A => f (Fin.cons a t))) := by
  rw [← ea_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A)) f]
  exact ea_pair (fun (a : A) (t : Fin n → A) => f (Fin.cons a t))

def value {h : ℕ} (s : Tree h) (u : ℝ) := moment (law 4 (lift s)) u
def post {h : ℕ} (s : Tree h) (u : ℝ) := eAvg (fun y : Leaf h => value (readPath s y) u)

private theorem one_pair {h : ℕ} (s : Tree h) (u : ℝ) (hu : 1 ≤ u) :
    eAvg (fun x : Leaf h => post (assignPath s x) u) ≤ value s u := by
  let F := fun x y => value (readPath (assignPath s x) y) u
  have bound (x y : Leaf h) : F x y+F y x ≤ 2*value s u := by
    simpa only [F,value,assign_lift,read_lift] using pair_contraction 4 (lift s) (pad x) (pad y) u hu
  have a := ea_mono (fun x => ea_mono (fun y => bound x y))
  simp only [ea_const,ea_add] at a
  rw [← ea_swap F,← two_mul] at a
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp)).mp a

def fixedRun {h : ℕ} (s : Tree h) {n : ℕ} (z : Fin n → Leaf h × Leaf h) :=
  run s (fun i => (some (z i).2, some (z i).1))

theorem finite_cycles {h : ℕ} (n : ℕ) (s : Tree h) (u : ℝ) (hu : 1 ≤ u) :
    eAvg (fun z : Fin n → Leaf h × Leaf h => post (fixedRun s z) u) ≤ post s u := by
  induction n with
  | zero => simp [fixedRun,run,ea_const]
  | succ n ih =>
    rw [ea_head n,ea_swap]
    refine (ea_mono (fun t => ?_)).trans ih
    let v := fixedRun s t
    change eAvg (fun p : Leaf h × Leaf h => post (assignPath (readPath v p.1) p.2) u) ≤ post v u
    rw [ea_pair (fun a b => post (assignPath (readPath v a) b) u)]
    exact ea_mono (fun a => one_pair (readPath v a) u hu)

theorem empty_post (h : ℕ) (u : ℝ) : post (empty h) u = QMoment 4 (h+1) u := by
  unfold post value
  have e (x : Leaf h) : law 4 (lift (readPath (empty h) x)) = QLaw 4 (h+1) := by
    rw [← read_lift,lift_empty,first_read_law _ _ _ (seen_empty _),empty_law]
  simp only [e,ea_const]; rfl

end
end PathORAMCap.Upper
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Exposure
open Classical
noncomputable section

def profile {h : ℕ} (g : Noise) (x : Leaf h) := g x.toList
def combine {h : ℕ} (l r : Leaf h → ℕ) (x : Leaf (h+1)) :=
  if x.head then r x.tail else l x.tail

def profileLaw : (h : ℕ) → PMF (Leaf h → ℕ)
  | 0 => geomHalf.bind fun g => PMF.pure (fun _ => g)
  | h+1 => (profileLaw h).bind fun l => (profileLaw h).bind fun r => PMF.pure (combine l r)

theorem leaf_marginal (h : ℕ) :
    (noiseLaw (h+1)).bind (fun g => PMF.pure (profile (h:=h) g)) = profileLaw h := by
  induction h with
  | zero =>
    simp only [noiseLaw,profileLaw,PMF.bind_bind,PMF.pure_bind]
    congr 1; funext g; congr 1; funext x
    simp [profile,List.eq_nil_of_length_eq_zero x.2,branchNoise]
  | succ h ih =>
    have e (g : ℕ) (l r : Noise) : profile (h:=h+1) (branchNoise g l r) = combine (profile l) (profile r) := by
      funext x; obtain ⟨b,t,rfl⟩ : ∃ b t, List.Vector.cons b t=x := ⟨_,_,x.cons_head_tail⟩
      cases b <;> rfl
    conv_lhs => rw [noiseLaw]
    rw [profileLaw,← ih]; simp only [PMF.bind_bind,PMF.pure_bind,e,PMF.bind_const]

private def leafConsEquiv (h : ℕ) : Bool × Leaf h ≃ Leaf (h+1) where
  toFun p := List.Vector.cons p.1 p.2
  invFun x := (x.head,x.tail)
  left_inv := by rintro ⟨b,t⟩; rfl
  right_inv x := x.cons_head_tail

theorem profile_atom (h : ℕ) (k : Leaf h → ℕ) : profileLaw h k = ∏ x, geomHalf (k x) := by
  induction h with
  | zero =>
    have e (j : ℕ) : k=(fun _ => j) ↔ k List.Vector.nil=j := by
      constructor
      · intro he; exact congrFun he List.Vector.nil
      · intro he; funext x
        have nil : x = List.Vector.nil := Subtype.ext (List.eq_nil_of_length_eq_zero x.2)
        rwa [nil]
    have all : (Finset.univ : Finset (Leaf 0)) = {List.Vector.nil} := by
      ext x; simp [show x=List.Vector.nil from Subtype.ext (List.eq_nil_of_length_eq_zero x.2)]
    simp [profileLaw,PMF.bind_apply,PMF.pure_apply,e,all]
  | succ h ih =>
    let l := fun x : Leaf h => k (List.Vector.cons false x)
    let r := fun x : Leaf h => k (List.Vector.cons true x)
    have e (a b : Leaf h → ℕ) : k=combine a b ↔ a=l ∧ b=r := by
      constructor
      · intro he
        exact ⟨funext (fun x => (congrFun he (List.Vector.cons false x)).symm),
          funext (fun x => (congrFun he (List.Vector.cons true x)).symm)⟩
      · rintro ⟨rfl,rfl⟩; funext x
        obtain ⟨z,t,rfl⟩ : ∃ z t, List.Vector.cons z t=x := ⟨_,_,x.cons_head_tail⟩
        cases z <;> rfl
    rw [← Equiv.prod_comp (leafConsEquiv h) (fun x => geomHalf (k x)),Fintype.prod_prod_type,Fintype.prod_bool]
    simp only [profileLaw,PMF.bind_apply,PMF.pure_apply,e,ite_and]
    rw [tsum_eq_single l (fun a ha => by simp [ha])]
    simp [mul_ite,l,r,ih,leafConsEquiv,mul_comm]

end
end PathORAMCap.Exposure
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Upper
open Classical Exposure
noncomputable section

private theorem loads_sum (F : Field → ℝ) (m : ℕ) (t : Fin m → Field) (a : Field) :
    geometricLoads F m t a = ∑' k : Fin m → ℕ, (∏ i, geomHalf (k i)) *
      ENNReal.ofReal (F (a+∑ i, k i • t i)) := by
  induction m generalizing a with
  | zero => simp [geometricLoads]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => ℕ)).tsum_eq (fun k =>
      (∏ i, geomHalf (k i)) * ENNReal.ofReal (F (a+∑ i, k i • t i))),ENNReal.tsum_prod']
    simp only [geometricLoads,ih,← ENNReal.tsum_mul_left,Fin.consEquiv_apply,Fin.prod_univ_succ,
      Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,← add_assoc,mul_assoc]

theorem geometric_as_profile {h m : ℕ} (e : Fin m ≃ Leaf h) (F : Field → ℝ) (a : Field)
    (t : Leaf h → Field) :
    geometricLoads F m (fun j => t (e j)) a =
      ∑' k : Leaf h → ℕ, profileLaw h k * ENNReal.ofReal (F (a+∑ x, k x • t x)) := by
  rw [loads_sum,← (e.arrowCongr (Equiv.refl ℕ)).tsum_eq]
  apply tsum_congr; intro k
  rw [profile_atom,← Equiv.prod_comp e,← Equiv.sum_comp e]
  simp

theorem geometric_as_noise {h m : ℕ} (e : Fin m ≃ Leaf h) (F : Field → ℝ) (a : Field) (t : Leaf h → Field) :
    geometricLoads F m (fun j => t (e j)) a =
      ∑' g, noiseLaw (h+1) g * ENNReal.ofReal (F (a+∑ x, (g x.toList) • t x)) := by
  rw [geometric_as_profile e,← leaf_marginal]
  simp only [PMF.bind_apply,← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr; intro g
  simp [PMF.pure_apply,profile]

end
end PathORAMCap.Upper
end


section
set_option autoImplicit false
namespace PathORAMCap.Exposure
open Boundary Classical
noncomputable section

private theorem empty_visit (h : ℕ) (t : List Bool) : visited (empty h) t=false := by
  induction h generalizing t with
  | zero => cases t <;> rfl
  | succ h ih => cases t <;> simp [visited,empty,ih,seen,seen_empty]

private theorem empty_tally (h : ℕ) (t : List Bool) : tally (empty h) t=0 := by
  induction h generalizing t with
  | zero => cases t <;> rfl
  | succ h ih => cases t <;> simp [tally,empty,ih]

def preRead {h : ℕ} (s : Tree h) (r : Option (Leaf h)) := r.elim s (readPath s)

private theorem visit_pre {h : ℕ} (s : Tree h) (r : Option (Leaf h)) (t : List Bool) :
    visited (preRead s r) t ↔ hits r t ∨ visited s t := by
  cases r <;> simp [preRead,hits,visited_read,or_comm]

private theorem visit_step {h : ℕ} (s : Tree h) (u : Slot h) (t : List Bool) :
    visited (step s u) t ↔ hits u.2 t ∨ visited s t := by
  rcases u with ⟨a,r⟩; cases a <;> simpa only [step,preRead,Option.elim,visited_assign] using visit_pre s r t

theorem visits {h n : ℕ} (m : Window n h) (t : List Bool) :
    visited (run (empty h) m) t ↔ ∃ i, hits (m i).2 t := by
  induction n with
  | zero => simp [run,empty_visit]
  | succ n ih => rw [run,visit_step,ih,Fin.exists_fin_succ]

private theorem stop_succ {h n : ℕ} (m : Window (n+1) h) (i : Fin n) (t : List Bool) :
    stops m i.succ t ↔ stops (fun j => m j.succ) i t := by
  have reach (u : List Bool) : reaches m i.succ u ↔ reaches (fun j => m j.succ) i u := by
    unfold reaches; rw [Fin.exists_fin_succ]; simp
  simp only [stops,reach]

private theorem head_tally {h n : ℕ} (m : Window (n+1) h) (t : List Bool) (ht : t.length<h) :
    tally (run (empty h) m) t = tally (run (empty h) (fun i => m i.succ)) t +
      (if stops m 0 t then 1 else 0) := by
  let s := run (empty h) (fun i => m i.succ)
  let p := preRead s (m 0).2
  have pre (u : List Bool) : visited p u ↔ ∃ j : Fin (n+1), hits (m j).2 u := by
    rw [Fin.exists_fin_succ,← visits,← visit_pre]
  have samecount : tally p t = tally s t := by
    dsimp [p,preRead]; cases (m 0).2 <;> simp [Option.elim,tally_read]
  have reach (u) : reaches m 0 u ↔ hits (m 0).1 u ∧ visited p u := by
    simp [reaches,pre]
  change tally ((m 0).1.elim p (assignPath p)) t = tally s t + _
  cases a : (m 0).1 with
  | none =>
    have no : ¬stops m 0 t := fun e => by simpa [a,hits] using ((reach t).mp e.1).1
    simpa [no] using samecount
  | some x =>
    have eq : stops m 0 t ↔ endsAt p x t := by simp [stops,endsAt,reach,a,hits]
    simp [Option.elim,tally_assign p x t ht,samecount,eq]

theorem counts {h n : ℕ} (m : Window n h) (t : List Bool) (ht : t.length<h) :
    tally (run (empty h) m) t = (Finset.univ.filter (fun i => stops m i t)).card := by
  induction n with
  | zero => simp [run,empty_tally]
  | succ n ih =>
    rw [head_tally m t ht,ih]
    simp only [Finset.card_filter,Fin.sum_univ_succ,stop_succ,add_comm]

def full {h : ℕ} (s : Tree h) : Prop := ∀ x : Leaf h, visited s x.toList

private theorem full_seen {h : ℕ} (s : Tree h) (f : full s) : seen s=true := by
  induction s with
  | leaf b => simpa [visited,seen] using f List.Vector.nil
  | @node h a l r il ir =>
    have fl : full l := fun x => by simpa [visited] using f (List.Vector.cons false x)
    simp [seen,il fl]

def packed (Z : ℕ) {h : ℕ} : Tree h → ℕ
  | .leaf _ => 0
  | .node a l r => a + packed Z l + packed Z r - Z

private theorem law_full (Z : ℕ) {h : ℕ} (s : Tree h) (f : full s) :
    law Z s = PMF.pure (packed Z s) := by
  induction s with
  | leaf => rfl
  | node a l r il ir =>
    have fl : full l := fun x => by simpa [visited] using f (List.Vector.cons false x)
    have fr : full r := fun x => by simpa [visited] using f (List.Vector.cons true x)
    simp [law,packed,full_seen l fl,full_seen r fr,loadLaw,pack,il fl,ir fr,PMF.pure_bind]

private theorem pack_eq (Z : ℕ) {h : ℕ} (s : Tree h) (v : List Bool) (A : List Bool → ℝ)
    (eq : ∀ t : List Bool, t.length<h → (tally s t:ℝ)=A (v++t)) :
    (packed Z s : ℝ) = overflowAux Z h A v := by
  induction s generalizing v with
  | leaf => simp [packed,overflowAux]
  | @node h a l r il ir =>
    have root : (a:ℝ)=A v := by simpa [tally] using eq [] (by simp)
    have left := il (v++[false]) (fun t ht => by simpa [tally,List.append_assoc] using eq (false::t) (by simp; omega))
    have right := ir (v++[true]) (fun t ht => by simpa [tally,List.append_assoc] using eq (true::t) (by simp; omega))
    simp only [packed,overflowAux]
    by_cases hz : Z ≤ a+packed Z l+packed Z r
    · rw [Nat.cast_sub hz]; push_cast
      rw [← root,← left,← right,max_eq_left]; exact sub_nonneg.mpr (by exact_mod_cast hz)
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,← root,← left,← right,max_eq_right]
      exact sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge hz))

theorem covered_law {h n : ℕ} (m : Window n h) (f : covers m) (K : ℕ) :
    deficit (law 3 (run (empty h) m)) K = K - score K m := by
  let s := run (empty h) m
  have fullS : full s := by
    intro x; obtain ⟨i,hit⟩ := f x
    exact (visits m x.toList).mpr ⟨i,x,hit,by simp⟩
  have packed_eq := pack_eq 3 s [] (fun t => ((Finset.univ.filter fun i => stops m i t).card:ℝ))
    (fun t ht => by simpa [s] using congrArg (fun z : ℕ => (z:ℝ)) (counts m t ht))
  norm_num only [Nat.cast_ofNat] at packed_eq
  change deficit (law 3 s) K = _
  rw [law_full _ _ fullS,deficit_pure,score,Nat.cast_min,← packed_eq]

end
end PathORAMCap.Exposure
end


section
set_option autoImplicit false
namespace PathORAMCap.Upper
open Classical Exposure Boundary
noncomputable section
def scanWindow {L : ℕ} (r b : Draws L) : Window (2^L) (treeDepth (2^L)) :=
  fun i => (some (b i),some (r i))

private theorem full_stop {L : ℕ} (r b : Draws L) (i : Fin (2^L)) (v : List Bool) :
    stops (scanWindow r b) i v ↔ scanTarget (b,r) i = v := by
  have e (t : List Bool) : reaches (scanWindow r b) i t ↔ t <+: scanTarget (b,r) i := by
    simp [prefix_scanTarget_iff,reaches,scanWindow,hits]
  simp only [stops,e]; constructor
  · rintro ⟨⟨w,eq⟩,h⟩; cases w with
    | nil => simpa using eq.symm
    | cons c tail => exact False.elim (h c ⟨tail,by simpa [List.append_assoc] using eq⟩)
  · rintro eq; rw [eq]; exact ⟨by simp,fun c h => by have := h.length_le; simp at this⟩

theorem full_scan_internal {L : ℕ} (r b : Draws L) (t : List Bool) (ht : t.length<treeDepth (2^L)) :
    internalField r b t = tally (run (empty _) (scanWindow r b)) t := by
  rw [counts _ _ ht,Finset.natCast_card_filter]
  unfold internalField; rw [Finset.sum_apply]; apply Finset.sum_congr rfl; intro i _
  have same : scanTarget (b,r) i = fixedTarget r i (b i) := rfl
  have neq : t ≠ (b i).toList := fun e => by rw [e] at ht; simpa using ht
  by_cases h : fixedTarget r i (b i) = (b i).toList
  · simp [owner,h,full_stop,same,unit,Ne.symm neq]
  · simp [owner,h,full_stop,same,unit]

end
end PathORAMCap.Upper
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap.Upper
open Classical Exposure
noncomputable section

private theorem lift_count {h : ℕ} (s : Tree h) (t : List Bool) (ht : t.length<h) :
    tally (lift s) t = tally s t := by
  induction s generalizing t with
  | leaf => omega
  | node a l r il ir =>
    cases t with
    | nil => rfl
    | cons b t => cases b <;> simp [lift,tally,il,ir,show t.length<_ by simp at ht; omega]

private theorem internal_short {L : ℕ} (r b : Draws L) (t : List Bool) (ht : treeDepth (2^L) ≤ t.length) :
    internalField r b t = 0 := by
  unfold internalField; rw [Finset.sum_apply]; apply Finset.sum_eq_zero; intro i _
  have pre : fixedTarget r i (b i) <+: (b i).toList := List.take_prefix _ _
  by_cases e : fixedTarget r i (b i)=t
  · have full : fixedTarget r i (b i)=(b i).toList := pre.eq_of_length_le (by simpa [e] using ht)
    simp [owner,full]
  · unfold owner; split_ifs <;> simp [unit,e]

private def leaves {h : ℕ} (g : Noise) : Field := ∑ x : Leaf h, g x.toList • unit x.toList

private theorem leaf_off {h : ℕ} (g : Noise) (t : List Bool) (ht : t.length ≠ h) : leaves (h:=h) g t=0 := by
  unfold leaves; rw [Finset.sum_apply]; apply Finset.sum_eq_zero; intro x _
  have e : x.toList ≠ t := fun he => ht (by rw [← he]; exact x.2)
  simp [Pi.smul_apply,unit,e]

private theorem leaf_on {h : ℕ} (g : Noise) (x : Leaf h) : leaves (h:=h) g x.toList=g x.toList := by
  unfold leaves; rw [Finset.sum_apply,Finset.sum_eq_single x]
  · simp [Pi.smul_apply,unit]
  · intro y _ neq
    have e : y.toList ≠ x.toList := fun he => neq (Subtype.ext he)
    simp [Pi.smul_apply,unit,e]
  · simp

def endTree {L : ℕ} (r b : Draws L) := run (empty _) (scanWindow r b)

private theorem terminal_field {L : ℕ} (r b : Draws L) (y : ScanLeaf L) (g : Noise) :
    internalField r b + leaves (h:=treeDepth (2^L)) g ≤ completedField (lift (readPath (endTree r b) y)) g := by
  let D := treeDepth (2^L)
  let s := readPath (endTree r b) y
  intro t; change internalField r b t + leaves (h:=D) g t ≤ completedField (lift s) g t
  rcases lt_trichotomy t.length D with lt | eq | gt
  · rw [leaf_off g t lt.ne,add_zero,full_scan_internal r b t lt]
    unfold completedField; rw [if_pos (show t.length<D+1 by omega),lift_count s t lt]
    dsimp only [s]; rw [tally_read]; exact_mod_cast Nat.le_add_right _ _
  · let x : Leaf D := ⟨t,eq⟩
    have on := leaf_on g x
    change leaves (h:=D) g t = g t at on
    have open' := leaf_is_open s x
    change visited (lift s) (t++[true])=false at open'
    rw [on,internal_short r b t eq.ge,zero_add]
    unfold completedField; rw [if_pos (show t.length<treeDepth (2^L)+1 by change t.length<D+1; omega)]
    simp only [open',Bool.and_false,
      Bool.false_eq_true,if_false]
    exact_mod_cast Nat.le_add_left _ _
  · rw [leaf_off g t gt.ne',internal_short r b t gt.le,zero_add]
    unfold completedField; split <;> positivity

def completedValue {h : ℕ} (s : Tree h) (u : ℝ) := moment (law 4 (lift s)) u

theorem geometric_below_terminal (L : ℕ) (u : ℝ) (hu : 1 ≤ u) (r b : Draws L) (y : ScanLeaf L) :
    geometricLoads (fun a => u ^ overflowAux 4 (L+1) a []) _
      (fun j => unit (((Fintype.equivFin (ScanLeaf L)).symm j).toList)) (internalField r b) ≤
    completedValue (readPath (endTree r b) y) u := by
  let D := treeDepth (2^L)
  have depth : D=L := by simp [D,treeDepth,Nat.clog_pow 2 L (by decide)]
  rw [geometric_as_noise (h:=D) (Fintype.equivFin (ScanLeaf L)).symm _ _ (fun x => unit x.toList),
    completedValue,moment_as_sample]
  apply ENNReal.tsum_le_tsum; intro g
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.rpow_natCast,sample_overflow]
  apply Real.rpow_le_rpow_of_exponent_le hu
  change overflowAux 4 (L+1) (internalField r b+leaves (h:=D) g) [] ≤ overflowAux 4 (D+1) _ []
  conv_lhs => arg 2; rw [← depth]
  exact (overflow_id 4 (D+1) []).mono (terminal_field r b y g)

end
end PathORAMCap.Upper
end


section
set_option autoImplicit false
namespace PathORAMCap
namespace FullScan

/-- The final positions in the padded scan are indexed by increasing last-access
time. Earlier positions use independent padding labels. -/
structure Slots (N s M : ℕ) (α : Fin s → Fin N) where
  block : Fin M ↪ Fin N ⊕ Fin M
  path : Fin M ↪ Fin s ⊕ Fin M
  slot : Fin N → Fin M
  slot_block : ∀ b, IsCreated α s b → block (slot b) = Sum.inl b
  suffix_path : ∀ b, IsCreated α s b → ∀ j, slot b ≤ j →
    ∃ t : Fin s, path j = Sum.inl t ∧ lastAccess α s b ≤ t.val

private theorem final_time {N s : ℕ} {α : Fin s → Fin N} {b : Fin N} (hb : IsCreated α s b) :
    ∃ t : Fin s, α t=b ∧ lastAccess α s b=t.val := by
  obtain ⟨j,ht,hj⟩ := hb
  unfold lastAccess
  let S := Finset.univ.filter (fun i : Fin s => i.val < s ∧ α i=b)
  obtain ⟨t,mem,eq⟩ := Finset.exists_mem_eq_sup S ⟨j,by simp [S,ht,hj]⟩ Fin.val
  exact ⟨t,(Finset.mem_filter.mp mem).2.2,eq⟩

private def padded {k M : ℕ} {A : Type} (c : Fin k ↪ A) (j : Fin M) : A ⊕ Fin M :=
  if h : M-k ≤ j.val ∧ j.val-(M-k)<k then Sum.inl (c ⟨j.val-(M-k),h.2⟩) else Sum.inr j

private theorem padded_inj {k M : ℕ} {A : Type} (c : Fin k ↪ A) :
    Function.Injective (padded (M:=M) c) := by
  intro i j h
  unfold padded at h
  split at h <;> split at h <;> simp_all
  rename_i hi hj
  apply Fin.ext
  omega

noncomputable def lastSlots {N s M : ℕ} (α : Fin s → Fin N) (hm : 0<M) (hNM : N≤M) : Slots N s M α := by
  classical
  let J := Finset.univ.filter fun j : Fin s => lastAccess α s (α j)=j.val
  let k := J.card
  let t : Fin k ↪o Fin s := J.orderEmbOfFin rfl
  have time (i : Fin k) : lastAccess α s (α (t i))=(t i).val :=
    (Finset.mem_filter.mp (J.orderEmbOfFin_mem rfl i)).2
  let addr : Fin k ↪ Fin N := ⟨fun i => α (t i),by
    intro i j eq; apply t.injective; apply Fin.ext
    rw [← time i,← time j]; exact congrArg (lastAccess α s) eq⟩
  have size : k ≤ M := by
    have h := Fintype.card_le_of_injective addr addr.injective
    simp only [Fintype.card_fin] at h; omega
  have covered (b : Fin N) (hb : IsCreated α s b) : ∃ i : Fin k, addr i=b := by
    obtain ⟨j,aj,hj⟩ := final_time hb
    have mem : j ∈ J := by simp [J,aj,hj]
    let i := (J.orderIsoOfFin rfl).symm ⟨j,mem⟩
    refine ⟨i,?_⟩
    change α (J.orderEmbOfFin rfl i) = b
    rw [← Finset.coe_orderIsoOfFin_apply]
    simpa [i] using aj
  let place (i : Fin k) : Fin M := ⟨M-k+i.val,by have := i.isLt; omega⟩
  let slot (b : Fin N) : Fin M := if hb : IsCreated α s b then place (covered b hb).choose else ⟨0,hm⟩
  have atPlace {A : Type} (c : Fin k ↪ A) (i : Fin k) :
      padded c (place i)=Sum.inl (c i) := by simp [padded,place,i.isLt]
  refine ⟨⟨padded addr,padded_inj addr⟩,⟨padded t.toEmbedding,padded_inj _⟩,slot,?_,?_⟩
  · intro b hb
    change padded addr (slot b)=Sum.inl b
    simp [slot,hb,atPlace,(covered b hb).choose_spec]
  · intro b hb j le
    let i := (covered b hb).choose
    have ei : addr i=b := (covered b hb).choose_spec
    have start : M-k+i.val ≤ j.val := by simpa [slot,hb,place,i,Fin.le_def] using le
    have hj := j.isLt
    let l : Fin k := ⟨j.val-(M-k),by omega⟩
    refine ⟨t l,?_,?_⟩
    · change padded t.toEmbedding j=_
      simp [padded,show M-k ≤ j.val by omega,show j.val-(M-k)<k by omega,l]
    · rw [← ei]; change lastAccess α s (α (t i)) ≤ _
      rw [time]
      exact t.monotone (show i ≤ l by change i.val ≤ j.val-(M-k); omega)

end FullScan
end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap
namespace Transport

inductive Cut where
  | empty
  | node (left right : Cut)

def Cut.height : Cut → ℕ
  | .empty => 0
  | .node l r => max l.height r.height + 1

def Cut.score (Z : ℝ) (A : List Bool → ℝ) : Cut → List Bool → ℝ
  | .empty, _ => 0
  | .node l r, v => A v - Z + l.score Z A (v++[false]) + r.score Z A (v++[true])

private theorem score_le (Z : ℝ) (A : List Bool → ℝ) (v : List Bool) (h : ℕ)
    (t : Cut) (ht : t.height ≤ h) : t.score Z A v ≤ overflowAux Z h A v := by
  induction h generalizing t v with
  | zero => cases t <;> simp_all [Cut.height,Cut.score,overflowAux]
  | succ h ih =>
    cases t with
    | empty => exact le_max_right _ _
    | node l r =>
      simp [Cut.height] at ht
      apply le_trans _ (le_max_left _ _)
      simp only [Cut.score]
      linarith [ih (v++[false]) l ht.1, ih (v++[true]) r ht.2]

private theorem witness (Z : ℝ) (A : List Bool → ℝ) (v : List Bool) (h : ℕ) :
    ∃ t : Cut, t.height ≤ h ∧ t.score Z A v = overflowAux Z h A v := by
  induction h generalizing v with
  | zero => exact ⟨.empty,le_rfl,rfl⟩
  | succ h ih =>
    obtain ⟨l,hl,el⟩ := ih (v++[false])
    obtain ⟨r,hr,er⟩ := ih (v++[true])
    simp only [overflowAux]
    by_cases pos : 0 ≤ A v + overflowAux Z h A (v++[false]) + overflowAux Z h A (v++[true]) - Z
    · exact ⟨.node l r,by simpa [Cut.height] using And.intro hl hr,
        by simp only [Cut.score,el,er,max_eq_left pos]; ring⟩
    · exact ⟨.empty,Nat.zero_le _,by simp [Cut.score,max_eq_right (le_of_not_ge pos)]⟩

def Cut.hit : Cut → List Bool → ℕ
  | .empty, _ => 0
  | .node _ _, [] => 1
  | .node l _, false::w => l.hit w
  | .node _ r, true::w => r.hit w

private theorem hit_le_one (t : Cut) (w : List Bool) : t.hit w ≤ 1 := by
  induction t generalizing w with
  | empty => exact Nat.zero_le _
  | node l r hl hr => cases w with
    | nil => rfl
    | cons b w => cases b <;> first | exact hl _ | exact hr _

private theorem hit_prefix (t : Cut) (u w : List Bool) (hu : u <+: w) : t.hit w ≤ t.hit u := by
  induction t generalizing u w with
  | empty => rfl
  | node l r hl hr =>
    cases u with
    | nil => exact hit_le_one _ _
    | cons b u =>
      cases w with
      | nil => simp at hu
      | cons c w =>
        obtain ⟨rfl,h⟩ := List.cons_prefix_cons.mp hu
        cases b <;> first | exact hl _ _ h | exact hr _ _ h

def Cut.count : Cut → ℕ
  | .empty => 0
  | .node l r => 1+l.count+r.count

private theorem score_atoms {ι : Type*} (T : Finset ι) (x : ι → List Bool)
    (Z : ℝ) (t : Cut) (v : List Bool) :
    t.score Z (fun w => ((T.filter (fun i => x i=w)).card:ℝ)) v =
    (∑ i ∈ T, (if v <+: x i then (t.hit ((x i).drop v.length):ℝ) else 0)) - Z*t.count := by
  induction t generalizing v with
  | empty => simp [Cut.score,Cut.count,Cut.hit]
  | node l r hl hr =>
    rw [Cut.score,hl,hr,Cut.count,Finset.natCast_card_filter]; push_cast
    have point (i : ι) : (if x i=v then (1:ℝ) else 0) +
        (if v++[false] <+: x i then (l.hit ((x i).drop (v++[false]).length):ℝ) else 0) +
        (if v++[true] <+: x i then (r.hit ((x i).drop (v++[true]).length):ℝ) else 0) =
        (if v <+: x i then ((Cut.node l r).hit ((x i).drop v.length):ℝ) else 0) := by
      by_cases h : v <+: x i
      · obtain ⟨s,hs⟩ := h
        have ne (b : Bool) : ¬ v++[b] <+: v := by intro e; simpa using e.length_le
        cases s with
        | nil => simp [← hs,ne,Cut.hit]
        | cons b s =>
          cases b <;> simp [← hs,Cut.hit,List.drop_length_add_append]
      · have n (b : Bool) : ¬ v++[b] <+: x i := fun hh => h ((List.prefix_append _ _).trans hh)
        have ne : x i ≠ v := by rintro e; exact h (e ▸ List.prefix_rfl)
        simp [ne,h,n]
    have tot := Finset.sum_congr (s₁:=T) rfl (fun i _ => point i)
    simp only [Finset.sum_add_distrib] at tot
    linarith

/-- Injecting the source blocks into a larger target set and moving their targets
toward the root can only increase overflow. -/
theorem overflow_of_prefix_injection {ι κ : Type*} [Fintype κ] (Z L : ℕ)
    (T : Finset ι) (x : ι → List Bool) (y : κ → List Bool) (f : ι → κ)
    (inj : Set.InjOn f (T : Set ι)) (hprefix : ∀ i ∈ T, y (f i) <+: x i) :
    overflowD Z L (fun w => (T.filter (fun i => x i=w)).card) ≤
      overflowD Z L (fun w => (Finset.univ.filter (fun j => y j=w)).card) := by
  classical
  unfold overflowD
  obtain ⟨t,ht,eq⟩ := witness (Z:ℝ) (fun w => ((T.filter (fun i => x i=w)).card:ℝ)) [] (L+1)
  rw [← eq]
  apply le_trans _ (score_le _ _ _ _ t ht)
  rw [score_atoms,score_atoms]
  simp only [List.nil_prefix,if_true,List.length_nil,List.drop_zero,sub_le_sub_iff_right]
  calc
    _ ≤ ∑ i ∈ T, (t.hit (y (f i)):ℝ) := Finset.sum_le_sum (fun i hi => by exact_mod_cast hit_prefix t _ _ (hprefix i hi))
    _ = ∑ j ∈ T.image f, (t.hit (y j):ℝ) := by rw [Finset.sum_image (fun i hi j hj h => inj hi hj h)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)

end Transport
end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap
namespace FullScan

private def leafCast {L D : ℕ} (e : L = D) : Leaf L ≃ Leaf D := Equiv.cast (congrArg Leaf e)
private theorem cast_bits {L D : ℕ} (e : L=D) (v : Leaf L) : (leafCast e v).toList = v.toList := by
  subst D; rfl

private def rawTarget {N s : ℕ} (α : Fin s → Fin N) (w : Labels N s) (b : Fin N) : List Bool :=
  let y := (w.1 b).toList
  y.take ((Finset.univ.filter (fun j : Fin s => lastAccess α s b ≤ j.val ∧ j.val < s)).sup
      (fun j => (commonPrefix y (w.2 j).toList).length))

private theorem recover {N s : ℕ} (α : Fin s → Fin N) (ω : Labels N s) (b : Fin N) :
    rawTarget α (labelPermutation α s ω) b = target α ω s b := by
  simp only [rawTarget,target,(labelPermutation_coords α ω s).1,
    (labelPermutation_coords α ω s).2,Fin.is_lt,if_true]

/-- Marginally uniform actual and full scans whose root overflows are ordered,
before using any relation between an operational stash and packing. -/
theorem overflow_coupling (N s M : ℕ) (α : Fin s → Fin N) (hM : 0<M) (large : N≤M)
    (D : treeDepth N = treeDepth M) :
    ∃ (Ω : Type) (_ : Fintype Ω), Nonempty Ω ∧
      ∃ (f : Ω → Labels N s) (g : Ω → Labels M M),
        (∀ y, Fintype.card Ω = Fintype.card (Labels N s) * (Finset.univ.filter (fun z => f z=y)).card) ∧
        (∀ y, Fintype.card Ω = Fintype.card (Labels M M) * (Finset.univ.filter (fun z => g z=y)).card) ∧
        ∀ z (Z : ℕ), overflowD Z (treeDepth N) (targetLoads α (f z) s) ≤
          overflowD Z (treeDepth M) (targetLoads (fun i => i) (g z) M) := by
  classical
  let T := lastSlots α hM large
  let K := (Fin N ⊕ Fin M) ⊕ (Fin s ⊕ Fin M)
  let X := Leaf (treeDepth N)
  let A : Fin N ⊕ Fin s ↪ K := Function.Embedding.inl.sumMap Function.Embedding.inl
  let B := T.block.sumMap T.path
  let da := (Equiv.sumArrowEquivProdArrow (Fin N) (Fin s) X).trans (labelPermutation α s).symm
  let db := (((Equiv.refl (Fin M ⊕ Fin M)).arrowCongr (leafCast D)).trans
    (Equiv.sumArrowEquivProdArrow (Fin M) (Fin M) (Leaf (treeDepth M)))).trans
    (labelPermutation (fun i => i) M).symm
  let f (z : K → X) := da (fun j => z (A j))
  let g (z : K → X) := db (fun j => z (B j))
  refine ⟨K → X,inferInstance,inferInstance,f,g,uniform_coordinate_fibres A da,
    uniform_coordinate_fibres B db,?_⟩
  intro z Z
  let a : Labels N s := (fun i => z (.inl (.inl i)),fun j => z (.inr (.inl j)))
  let c : Labels M M := (fun i => leafCast D (z (.inl (T.block i))), fun j => leafCast D (z (.inr (T.path j))))
  have ea : labelPermutation α s (f z) = a := (labelPermutation α s).apply_symm_apply _
  have ec : labelPermutation (fun i => i) M (g z) = c := (labelPermutation (fun i => i) M).apply_symm_apply _
  let ts := Finset.univ.filter (IsCreated α s)
  have hs (b : Fin N) (hb : b ∈ ts) : IsCreated α s b := (Finset.mem_filter.mp hb).2
  have inj : Set.InjOn T.slot (ts : Set (Fin N)) := by
    intro b hb c hc he
    have t := congrArg T.block he
    rw [T.slot_block b (hs b hb),T.slot_block c (hs c hc)] at t
    exact Sum.inl.inj t
  have pre (b : Fin N) (hb : b ∈ ts) :
      target (fun i => i) (g z) M (T.slot b) <+: target α (f z) s b := by
    rw [← scanTarget_eq,ec,← recover,ea]
    have same : (c.1 (T.slot b)).toList = (a.1 b).toList := by
      change (leafCast D (z (.inl (T.block (T.slot b))))).toList = _
      rw [cast_bits,T.slot_block _ (hs b hb)]
    unfold scanTarget rawTarget
    simp only [same]
    apply List.take_prefix_take_left
    apply Finset.sup_le; intro j hj
    obtain ⟨t,et,order⟩ := T.suffix_path b (hs b hb) j (Finset.mem_filter.mp hj).2
    have bits : (c.2 j).toList = (a.2 t).toList := by
      change (leafCast D (z (.inr (T.path j)))).toList = _
      rw [cast_bits,et]
    rw [bits]
    exact Finset.le_sup (f:=fun j : Fin s => (commonPrefix (a.1 b).toList (a.2 j).toList).length)
      (show t ∈ Finset.univ.filter (fun j : Fin s => lastAccess α s b ≤ j.val ∧ j.val < s) by simp [order])
  have tr := Transport.overflow_of_prefix_injection Z (treeDepth N) ts (target α (f z) s)
    (target (fun i => i) (g z) M) T.slot inj pre
  have allC (b : Fin M) : IsCreated (fun i => i) M b := ⟨b,b.isLt,rfl⟩
  unfold targetLoads
  simpa only [ts,Finset.filter_filter,allC,true_and,D] using tr

end FullScan

/-- The only premise is the upper packing bound at the terminal time of the
given execution. The construction and both finite marginals are proved here. -/
theorem lemma_4_12_of_terminal_upper (N : ℕ) (hN : 2 ≤ N) (s : ℕ) (hs : 1 ≤ s) (α : Fin s → Fin N) 
    (pack : ∀ ω : Labels N s, (stashSize 4 α ω s : ℝ) ≤
      overflowD 4 (treeDepth N) (targetLoads α ω s)) :
    ∃ (Ω' : Type) (_ : Fintype Ω'), Nonempty Ω' ∧
      ∃ (f : Ω' → Labels N s) (g : Ω' → Labels (2 ^ treeDepth N) (2 ^ treeDepth N)),
        (∀ ω : Labels N s, Fintype.card Ω' =
          Fintype.card (Labels N s) * (Finset.univ.filter (fun ω' => f ω' = ω)).card) ∧
        (∀ ω : Labels (2 ^ treeDepth N) (2 ^ treeDepth N), Fintype.card Ω' =
          Fintype.card (Labels (2 ^ treeDepth N) (2 ^ treeDepth N)) *
            (Finset.univ.filter (fun ω' => g ω' = ω)).card) ∧
        ∀ ω' : Ω', (stashSize 4 α (f ω') s : ℝ) ≤
          overflowD 4 (treeDepth (2 ^ treeDepth N))
            (targetLoads (fun i => i) (g ω') (2 ^ treeDepth N)) := by
  obtain ⟨Ω,inst,ne,f,g,hf,hg,le⟩ := FullScan.overflow_coupling N s (2^treeDepth N) α
    (by positivity) (Nat.le_pow_clog (by decide) N)
    (by simp [treeDepth,Nat.clog_pow 2 _ (by decide)])
  exact ⟨Ω,inst,ne,f,g,hf,hg,fun z => (pack (f z)).trans (le z 4)⟩

end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap
namespace Refill

def first {N : ℕ} (E : Finset (Fin N)) (Z : ℕ) :=
  E.filter fun b => (E.filter fun j => j < b).card < Z

theorem first_card {N : ℕ} (E : Finset (Fin N)) (Z : ℕ) : (first E Z).card = min Z E.card := by
  classical
  let F := first E Z
  have sub : F ⊆ E := Finset.filter_subset _ _
  have upper : F.card ≤ Z := by
    by_cases h : F.Nonempty
    · let m := F.max' h
      have hm : m ∈ F := Finset.max'_mem _ _
      have ub := (Finset.mem_filter.mp hm).2
      have subset : F.erase m ⊆ E.filter (fun j => j < m) := by
        intro j hj
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
        exact Finset.mem_filter.mpr ⟨sub mem,lt_of_le_of_ne (Finset.le_max' _ _ mem) ne⟩
      have e := Finset.card_erase_add_one hm
      have k := Finset.card_le_card subset
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  apply le_antisymm (le_min upper (Finset.card_le_card sub))
  by_cases hn : (E \ F).Nonempty
  · let b := (E \ F).min' hn
    have mem := Finset.mem_sdiff.mp (Finset.min'_mem _ hn)
    have lb : Z ≤ (E.filter (fun j => j < b)).card := by
      by_contra! sm
      exact mem.2 (Finset.mem_filter.mpr ⟨mem.1,sm⟩)
    have subset : E.filter (fun j => j < b) ⊆ F := by
      intro j hj
      obtain ⟨inE,small⟩ := Finset.mem_filter.mp hj
      by_contra no
      have le := Finset.min'_le _ j (Finset.mem_sdiff.mpr ⟨inE,no⟩)
      exact (not_lt_of_ge le) small
    exact (min_le_left _ _).trans (lb.trans (Finset.card_le_card subset))
  · have eq : E=F := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.not_nonempty_iff_eq_empty.mp hn)) sub
    exact (min_le_right _ _).trans (le_of_eq (congrArg Finset.card eq))

def elig {N L : ℕ} (st : ORAMState N L) (v : List Bool) : Finset (Fin N) :=
  Finset.univ.filter fun b => (st.created b && (st.loc b).isNone && decide (v <+: (st.pos b).toList)) = true

theorem location {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (x : Leaf L) (l : ℕ) (b : Fin N) :
    (refillLevel Z st x l).loc b =
      if b ∈ first (elig st (x.toList.take l)) Z then some (x.toList.take l) else st.loc b := by
  unfold refillLevel first elig
  simp [Finset.filter_filter]

def bucket {N L : ℕ} (st : ORAMState N L) (v : List Bool) :=
  Finset.univ.filter (fun b => st.loc b = some v)

theorem bucket_after {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (x : Leaf L) (l : ℕ) (w : List Bool)
    (empty : bucket st (x.toList.take l) = ∅) :
    bucket (refillLevel Z st x l) w =
      if w=x.toList.take l then first (elig st w) Z else bucket st w := by
  classical
  ext b
  have missing : st.loc b ≠ some (x.toList.take l) := by
    intro eq; have mem : b ∈ bucket st (x.toList.take l) := by simp [bucket,eq]
    simp [empty] at mem
  by_cases sel : b ∈ first (elig st (x.toList.take l)) Z
  · have h := (Finset.mem_filter.mp sel).1
    have none : st.loc b = Option.none := by simpa [elig] using (show (st.loc b).isNone = true from
      ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ((Finset.mem_filter.mp h).2)).1).2))
    by_cases eq : w=x.toList.take l
    · subst w; simp [bucket,location,sel]
    · simp [bucket,location,sel,eq,Ne.symm eq,none]
  · by_cases eq : w=x.toList.take l
    · subst w; simp [bucket,location,sel,missing]
    · simp [bucket,location,sel,eq]
end Refill
end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap
namespace LocalPacking

abbrev Node := List Bool
def Below (v : Node) (o : Option Node) : Prop := match o with
  | none => False
  | some w => v <+: w
instance (v : Node) (o : Option Node) : Decidable (Below v o) := by
  cases o <;> unfold Below <;> infer_instance

private noncomputable def ind (p : Prop) : ℝ := by classical exact if p then 1 else 0

private theorem split_node (v : Node) (o : Option Node) :
    ind (Below v o) = ind (o = some v) + ind (Below (v++[false]) o) + ind (Below (v++[true]) o) := by
  cases o with
  | none => simp [Below,ind]
  | some w =>
    by_cases h : v <+: w
    · obtain ⟨s,rfl⟩ := h
      cases s with
      | nil =>
        have ne (b : Bool) : ¬ v++[b] <+: v := by intro hh; simpa using hh.length_le
        simp [Below,ind,ne]
      | cons b s => cases b <;> simp [Below,ind]
    · have no (b : Bool) : ¬ v++[b] <+: w := fun hh => h ((List.prefix_append _ _).trans hh)
      have ne : w ≠ v := by rintro rfl; exact h (by simp)
      simp [Below,ind,h,no,ne]

section
variable {ι : Type*} (T : Finset ι) (x : ι → Node) (loc : ι → Option Node)
private noncomputable def mass (g : ι → Option Node) (v : Node) :=
  ∑ b ∈ T, ind (Below v (g b))
private noncomputable def atoms (g : ι → Option Node) (v : Node) :=
  ∑ b ∈ T, ind (g b = some v)
private theorem mass_split (g : ι → Option Node) (v : Node) :
    mass T g v = atoms T g v + mass T g (v++[false]) + mass T g (v++[true]) := by
  unfold mass atoms
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun b _ => split_node v (g b))

/-- A feasible packing puts each stored block on an ancestor of its target. -/
def Feasible : Prop := ∀ b ∈ T, ∀ w, loc b = some w → w <+: x b
/-- Any bucket with an eligible block stranded above it is full. -/
def Saturated (Z : ℕ) : Prop := ∀ v b, b ∈ T → v <+: x b → ¬ Below v (loc b) →
    Z ≤ (T.filter (fun i => loc i = some v)).card
def WithinCapacity (Z : ℕ) : Prop := ∀ v, (T.filter (fun i => loc i = some v)).card ≤ Z

private theorem atoms_card (v : Node) :
    atoms T loc v = ((T.filter (fun b => loc b=some v)).card:ℝ) := by
  classical
  unfold atoms
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl; intro b _
  by_cases h : loc b=some v <;> simp [ind,h]

private noncomputable def gap (v : Node) := mass T (fun b => some (x b)) v - mass T loc v

private theorem gap_nn (feas : Feasible T x loc) (v : Node) : 0 ≤ gap T x loc v := by
  classical
  apply sub_nonneg.mpr
  apply Finset.sum_le_sum; intro b hb
  cases eq : loc b with
  | none => by_cases h : v <+: x b <;> simp [Below,ind,h]
  | some w =>
    have hw := feas b hb w eq
    by_cases h : v <+: w
    · simp [Below,ind,h,h.trans hw]
    · by_cases e : v <+: x b <;> simp [Below,ind,h,e]

private theorem full_of_gap (Z : ℕ) (sat : Saturated T x loc Z) (v : Node) (hg : 0 < gap T x loc v) :
    (Z:ℝ) ≤ atoms T loc v := by
  classical
  by_contra! h
  rw [atoms_card] at h
  have hn : (T.filter (fun b => loc b=some v)).card < Z := by exact_mod_cast h
  have sub : mass T (fun b => some (x b)) v ≤ mass T loc v := by
    apply Finset.sum_le_sum; intro b hb
    by_cases hx : v <+: x b
    · have yes : Below v (loc b) := by
        by_contra no; exact (Nat.not_le_of_lt hn) (sat v b hb hx no)
      change ind (v <+: x b) ≤ ind (Below v (loc b)); simp [ind,hx,yes]
    · change ind (v <+: x b) ≤ ind (Below v (loc b)); by_cases h : Below v (loc b) <;> simp [ind,hx,h]
  exact (not_lt_of_ge sub) (sub_pos.mp hg)

/-- Conservation of subtree load plus capacity and saturation identify root
overflow with the number of unplaced blocks. -/
theorem stash_eq_overflow (Z L : ℕ) (feas : Feasible T x loc) (cap : WithinCapacity T loc Z)
    (sat : Saturated T x loc Z) (depth : ∀ b ∈ T, (x b).length ≤ L) :
    ((T.filter (fun b => loc b=none)).card:ℝ) =
      overflowD Z L (fun v => (T.filter (fun b => x b=v)).card) := by
  classical
  let A := fun v => ((T.filter (fun b => x b=v)).card:ℝ)
  have eqAux (h : ℕ) (v : Node) (len : h+v.length=L+1) :
      gap T x loc v = overflowAux Z h A v := by
    induction h generalizing v with
    | zero =>
      have nod (b) (hb : b ∈ T) : ¬v <+: x b := by
        intro e; have := e.length_le; have := depth b hb; omega
      have flow : mass T (fun b => some (x b)) v = 0 := by
        apply Finset.sum_eq_zero; intro b hb; simp [Below,ind,nod b hb]
      have nn := gap_nn _ _ _ feas v
      have pos : 0 ≤ mass T loc v := Finset.sum_nonneg (fun b _ => by unfold ind; split <;> norm_num)
      simp only [gap,flow,zero_sub] at nn ⊢
      change -mass T loc v = 0
      linarith
    | succ h ih =>
      have step (b : Bool) := ih (v++[b]) (by simp; omega)
      have exactA : atoms T (fun b => some (x b)) v = A v := by
        rw [atoms_card]; simp [A]
      have conserve : gap T x loc v = A v + gap T x loc (v++[false]) + gap T x loc (v++[true]) - atoms T loc v := by
        unfold gap; rw [mass_split T _ v,mass_split T loc v,exactA]; ring
      have cz : atoms T loc v ≤ Z := by rw [atoms_card]; exact_mod_cast cap v
      rw [overflowAux,← step false,← step true]
      by_cases hg : 0 < gap T x loc v
      · have hi := full_of_gap _ _ _ Z sat v hg
        rw [← le_antisymm cz hi,← conserve,max_eq_left hg.le]
      · have zero := le_antisymm (le_of_not_gt hg) (gap_nn _ _ _ feas v)
        rw [max_eq_right (by linarith),zero]
  have root := eqAux (L+1) [] (by simp)
  change _ = overflowAux Z (L+1) A []
  rw [← root]
  unfold gap mass
  rw [Finset.natCast_card_filter,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro b _
  cases eq : loc b <;> simp [Below,ind,eq]
end
end LocalPacking
end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap.Refill
open LocalPacking

def put {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (v : Node) : ORAMState N L :=
  {st with loc := fun b => if b ∈ first (elig st v) Z then some v else st.loc b}

theorem refill_eq_put {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (x : Leaf L) (l : ℕ) :
    refillLevel Z st x l = put Z st (x.toList.take l) := by
  exact congrArg (fun f => ORAMState.mk st.pos st.created f) (funext (location Z st x l))

private theorem sel_info {N L Z : ℕ} {st : ORAMState N L} {v : Node} {b : Fin N}
    (h : b ∈ first (elig st v) Z) :
    st.created b = true ∧ st.loc b=none ∧ v <+: (st.pos b).toList := by
  have h' := (Finset.mem_filter.mp h).1
  simpa [elig,and_assoc] using h'

private theorem put_bucket {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (v w : Node)
    (empty : bucket st v = ∅) : bucket (put Z st v) w =
      if w=v then first (elig st v) Z else bucket st w := by
  ext b
  have missing : st.loc b ≠ some v := by
    intro eq; have mem : b ∈ bucket st v := by simp [bucket,eq]
    simp [empty] at mem
  by_cases sel : b ∈ first (elig st v) Z
  · obtain ⟨_,hn,_⟩ := sel_info sel
    by_cases eq : w=v
    · subst w; simp [bucket,put,sel]
    · rw [if_neg eq]; simp only [bucket,Finset.mem_filter,Finset.mem_univ,true_and]; simp [put,sel,Ne.symm eq,hn]
  · by_cases eq : w=v
    · subst w; simp [bucket,put,sel,missing]
    · rw [if_neg eq]; simp only [bucket,Finset.mem_filter,Finset.mem_univ,true_and]; simp [put,sel]

def run {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (vs : List Node) := vs.foldl (put Z) st

theorem run_fields {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (vs : List Node) :
    (run Z st vs).created=st.created ∧ (run Z st vs).pos=st.pos := by
  induction vs generalizing st with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs ih => exact ih (put Z st v)

theorem run_loc {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (vs : List Node) (b : Fin N) :
    (run Z st vs).loc b = st.loc b ∨
    (st.loc b=none ∧ ∃ w∈vs, (run Z st vs).loc b=some w ∧
       st.created b=true ∧ w <+: (st.pos b).toList) := by
  induction vs generalizing st with
  | nil => exact Or.inl rfl
  | cons v vs ih =>
    change (run Z (put Z st v) vs).loc b = _ ∨ _
    rcases ih (put Z st v) with eq | ⟨hn,w,hw,placed,c,p⟩
    · by_cases sel : b ∈ first (elig st v) Z
      · obtain ⟨cc,n,pre⟩ := sel_info sel
        exact Or.inr ⟨n,v,List.mem_cons_self,eq.trans (by simp [put,sel]),cc,pre⟩
      · exact Or.inl (eq.trans (by simp [put,sel]))
    · have n : st.loc b=none := by by_cases h : b ∈ first (elig st v) Z <;> simp_all [put]
      exact Or.inr ⟨n,w,List.mem_cons_of_mem _ hw,placed,c,p⟩

def Ready {N L : ℕ} (st : ORAMState N L) (v : Node) : Prop :=
  bucket st v = ∅ ∧ ∀ b, st.created b=true → v <+: (st.pos b).toList →
      st.loc b=none ∨ Below v (st.loc b)

def NoVacancy {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (v : Node) : Prop :=
  ∀ b, st.created b=true → v <+: (st.pos b).toList → ¬ Below v (st.loc b) →
    Z ≤ (bucket st v).card

theorem run_other {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (vs : List Node) (v : Node)
    (no : v ∉ vs) : bucket (run Z st vs) v = bucket st v := by
  ext b; simp only [bucket,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases run_loc Z st vs b with eq | ⟨n,w,hw,eq,_,_⟩
  · rw [eq]
  · have ne : w ≠ v := by rintro rfl; exact no hw
    simp [n,eq,ne]

private theorem put_full {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (v : Node) (ready : Ready st v) :
    NoVacancy Z (put Z st v) v := by
  intro b c p outside
  change st.created b=true at c
  change v <+: (st.pos b).toList at p
  have ns : b ∉ first (elig st v) Z := by
    intro inF; apply outside; simp [put,inF,Below]
  have none : st.loc b=none := (ready.2 b c p).resolve_right (by simpa [put,ns] using outside)
  have e : b ∈ elig st v := by simp [elig,c,p,none]
  have rank : Z ≤ ((elig st v).filter (fun j => j < b)).card := by
    by_contra! small; exact ns (Finset.mem_filter.mpr ⟨e,small⟩)
  rw [put_bucket _ _ _ _ ready.1,if_pos rfl,first_card]
  exact le_min le_rfl (rank.trans (Finset.card_le_card (Finset.filter_subset _ _)))

theorem run_packed {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (vs : List Node)
    (ord : vs.Pairwise fun u v => v <+: u ∧ u ≠ v)
    (ready : ∀ v ∈ vs, Ready st v) (cap : ∀ v, (bucket st v).card ≤ Z) :
    (∀ v, (bucket (run Z st vs) v).card ≤ Z) ∧ ∀ v ∈ vs, NoVacancy Z (run Z st vs) v := by
  induction vs generalizing st with
  | nil => exact ⟨cap,by simp⟩
  | cons v vs ih =>
    obtain ⟨ord1,ord2⟩ := List.pairwise_cons.mp ord
    have rv := ready v List.mem_cons_self
    let st' := put Z st v
    have r' (w) (hw : w ∈ vs) : Ready st' w := by
      have rw' := ready w (List.mem_cons_of_mem v hw)
      have o := ord1 w hw
      refine ⟨?_,?_⟩
      · simpa [st',put_bucket _ _ _ _ rv.1,Ne.symm o.2] using rw'.1
      · intro b c p
        by_cases sel : b ∈ first (elig st v) Z
        · exact Or.inr (by simpa [st',put,sel,Below] using o.1)
        · simpa [st',put,sel] using rw'.2 b c p
    have c' (w) : (bucket st' w).card ≤ Z := by
      rw [show st'=put Z st v from rfl,put_bucket _ _ _ _ rv.1]; split
      · rw [first_card]; exact min_le_left _ _
      · exact cap w
    obtain ⟨cAll,sat⟩ := ih st' ord2 r' c'
    refine ⟨cAll,?_⟩
    intro w hw; rcases List.mem_cons.mp hw with eq | hh
    · subst w
      have no : v ∉ vs := fun h => (ord1 v h).2 rfl
      intro b c p outside
      change Z ≤ (bucket (run Z st' vs) v).card
      rw [run_other _ _ _ _ no]
      apply put_full Z st v rv b
      · change (run Z st' vs).created b=true at c; rwa [(run_fields Z st' vs).1] at c
      · change v <+: ((run Z st' vs).pos b).toList at p; rwa [(run_fields Z st' vs).2] at p
      · intro pre; apply outside
        rcases run_loc Z st' vs b with eq | ⟨n,_⟩
        · change Below v ((run Z st' vs).loc b); rwa [eq]
        · change Below v (st'.loc b) at pre; rw [n] at pre; exact False.elim pre
    · exact sat w hh
end PathORAMCap.Refill
end


section
set_option autoImplicit false
namespace PathORAMCap.Refill
open LocalPacking

def pathNodes {L : ℕ} (x : Leaf L) : List Node :=
  (List.range (L+1)).reverse.map (fun l => x.toList.take l)

theorem in_path {L : ℕ} (x : Leaf L) (w : Node) : w ∈ pathNodes x ↔ w <+: x.toList := by
  simp only [pathNodes,List.mem_map,List.mem_reverse,List.mem_range]
  constructor
  · rintro ⟨l,_,rfl⟩; apply List.take_prefix
  · intro pre
    refine ⟨w.length,?_,(List.prefix_iff_eq_take.mp pre).symm⟩
    have h := pre.length_le
    simpa using Nat.lt_succ_of_le (show w.length ≤ L by simpa using h)

theorem path_order {L : ℕ} (x : Leaf L) : (pathNodes x).Pairwise fun u v => v <+: u ∧ u ≠ v := by
  apply List.pairwise_map.mpr
  apply List.pairwise_reverse.mpr
  apply List.pairwise_lt_range.imp_of_mem
  intro i j hi hj lt
  obtain hi' : i ≤ L := by simpa [Nat.lt_succ_iff] using hi
  obtain hj' : j ≤ L := by simpa [Nat.lt_succ_iff] using hj
  refine ⟨List.take_prefix_take_left lt.le,?_⟩
  intro eq
  have := congrArg List.length eq
  simp [hi',hj',Nat.min_eq_left] at this
  omega

def prep {N L : ℕ} (st : ORAMState N L) (a : Fin N) (U : Leaf L) : ORAMState N L :=
  { pos := Function.update st.pos a U
    created := Function.update st.created a true
    loc := fun b => match st.loc b with
      | some w => if w <+: (st.pos a).toList then none else some w
      | none => none }

theorem access_run {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (a : Fin N) (U : Leaf L) :
    access Z st a U = run Z (prep st a U) (pathNodes (st.pos a)) := by
  unfold access run pathNodes
  rw [List.foldl_map]
  simp only [refill_eq_put]
  first | rfl | (congr 1; unfold prep; congr 1; funext b; cases eq : st.loc b <;> simp [eq])

theorem prep_loc {N L : ℕ} (st : ORAMState N L) (a b : Fin N) (U : Leaf L) (w : Node) :
    (prep st a U).loc b=some w ↔ st.loc b=some w ∧ ¬w <+: (st.pos a).toList := by
  unfold prep
  cases eq : st.loc b with
  | none => simp [eq]
  | some u => by_cases h : u <+: (st.pos a).toList <;> by_cases e : u=w <;> simp_all

def PathLegal {N L : ℕ} (st : ORAMState N L) := ∀ b w, st.loc b=some w → w <+: (st.pos b).toList

theorem prep_ready {N L : ℕ} (st : ORAMState N L) (legal : PathLegal st) (a : Fin N)
    (U : Leaf L) (v : Node) (hv : v <+: (st.pos a).toList) : Ready (prep st a U) v := by
  constructor
  · ext b; simp [bucket,prep_loc,hv]
  · intro b _ p
    cases e : (prep st a U).loc b with
    | none => exact Or.inl rfl
    | some w =>
      obtain ⟨old,off⟩ := (prep_loc _ _ _ _ _).mp e
      have pre := legal b w old
      have ne : b ≠ a := by rintro rfl; exact off pre
      have y : v <+: (st.pos b).toList := by simpa [prep,Function.update_of_ne ne] using p
      exact Or.inr ((List.prefix_or_prefix_of_prefix pre y).resolve_left (fun h => off (h.trans hv)))

theorem prep_off {N L : ℕ} (st : ORAMState N L) (a : Fin N) (U : Leaf L) (v : Node)
    (h : ¬ v <+: (st.pos a).toList) : bucket (prep st a U) v = bucket st v := by
  ext b; simp [bucket,prep_loc,h]

theorem access_capacity {N L : ℕ} (Z : ℕ) (st : ORAMState N L) (a : Fin N) (U : Leaf L)
    (legal : PathLegal st) (cap : ∀ v, (bucket st v).card ≤ Z) :
    (∀ v, (bucket (access Z st a U) v).card ≤ Z) ∧
    ∀ v, v <+: (st.pos a).toList → NoVacancy Z (access Z st a U) v := by
  let x := st.pos a
  have ready (v) (hv : v ∈ pathNodes x) := prep_ready st legal a U v ((in_path _ _).mp hv)
  have preCap (v) : (bucket (prep st a U) v).card ≤ Z := by
    by_cases hv : v <+: x.toList
    · simp [(prep_ready st legal a U v hv).1]
    · simpa [prep_off _ _ _ _ hv] using cap v
  obtain ⟨c,n⟩ := run_packed Z _ _ (path_order x) ready preCap
  rw [access_run]
  exact ⟨c,fun v hv => n v ((in_path _ _).mpr hv)⟩
end PathORAMCap.Refill
end


section
set_option autoImplicit false
namespace PathORAMCap
namespace History
private theorem lcp (x y : List Bool) :
    (commonPrefix x y <+: x) ∧ (commonPrefix x y <+: y) ∧
      ∀ v : List Bool, v <+: x → v <+: y → v <+: commonPrefix x y := by
  induction x generalizing y with
  | nil => simp [commonPrefix]
  | cons a x ih =>
    cases y with
    | nil => simp [commonPrefix]
    | cons b y =>
      by_cases h : a=b
      · subst b; obtain ⟨hx,hy,hxy⟩ := ih y
        simp only [commonPrefix,if_true,List.cons_prefix_cons,true_and]
        refine ⟨hx,hy,?_⟩
        intro v; cases v with
        | nil => simp
        | cons c v => simp_all [List.cons_prefix_cons]
      · simp only [commonPrefix,if_neg h,List.nil_prefix,true_and]
        intro v; cases v with
        | nil => simp
        | cons c v => simp_all [List.cons_prefix_cons]


theorem created_step {N s t : ℕ} (α : Fin s → Fin N) (ht : t<s) (b : Fin N) :
    IsCreated α (t+1) b ↔ b=α ⟨t,ht⟩ ∨ IsCreated α t b := by
  constructor
  · rintro ⟨j,hj,e⟩
    by_cases eq : j.val=t
    · left; simpa [show j=⟨t,ht⟩ from Fin.ext eq] using e.symm
    · exact Or.inr ⟨j,by omega,e⟩
  · rintro (rfl|⟨j,hj,h⟩)
    · exact ⟨⟨t,ht⟩,by simp,rfl⟩
    · exact ⟨j,by omega,h⟩

theorem last_le {N s : ℕ} (α : Fin s → Fin N) (t : ℕ) (b : Fin N) :
    lastAccess α t b ≤ t := by
  apply Finset.sup_le; intro j hj
  exact (Finset.mem_filter.mp hj).2.1.le

theorem last_step {N s t : ℕ} (α : Fin s → Fin N) (ht : t<s) (b : Fin N) :
    lastAccess α (t+1) b = if b=α ⟨t,ht⟩ then t else lastAccess α t b := by
  let k : Fin s := ⟨t,ht⟩
  let S := Finset.univ.filter (fun j : Fin s => j.val<t ∧ α j=b)
  by_cases hb : b=α k
  · rw [if_pos hb]
    have le : lastAccess α (t+1) b ≤ t := by
      apply Finset.sup_le; intro j hj
      have := (Finset.mem_filter.mp hj).2.1; omega
    exact le_antisymm le (Finset.le_sup (f:=Fin.val) (show k ∈ Finset.univ.filter
      (fun j : Fin s => j.val<t+1 ∧ α j=b) by simp [k,hb]))
  · rw [if_neg hb]; unfold lastAccess
    congr 1; ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hj,e⟩; refine ⟨?_,e⟩
      by_contra! bad
      exact hb (e.symm.trans (congrArg α (Fin.ext (by change j.val=t; omega) : j=k)))
    · rintro ⟨hj,e⟩; exact ⟨by omega,e⟩

theorem pre_iff {N s : ℕ} (α : Fin s → Fin N) (ω : Labels N s) (t : ℕ) (b : Fin N)
    (hb : IsCreated α t b) (v : List Bool) :
    v <+: target α ω t b ↔ v <+: (posAfter α ω t b).toList ∧
      ∃ j : Fin s, lastAccess α t b ≤ j.val ∧ j.val<t ∧ v <+: (oldLabel α ω j).toList := by
  let S := Finset.univ.filter (fun j : Fin s => j.val<t ∧ α j=b)
  obtain ⟨j,hj,e⟩ := hb
  obtain ⟨last,hl,eq⟩ := Finset.exists_mem_eq_sup S ⟨j,by simp [S,hj,e]⟩ Fin.val
  let T := Finset.univ.filter (fun j : Fin s => lastAccess α t b ≤ j.val ∧ j.val<t)
  have nonempty : T.Nonempty := ⟨last,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,eq.le,(Finset.mem_filter.mp hl).2.1⟩⟩
  let y := (posAfter α ω t b).toList
  let f := fun j : Fin s => (commonPrefix y (oldLabel α ω j).toList).length
  change v <+: y.take (T.sup f) ↔ _
  rw [List.prefix_take_iff]
  constructor
  · rintro ⟨hv,hlen⟩
    obtain ⟨i,hi,ee⟩ := Finset.exists_mem_eq_sup T nonempty f
    obtain ⟨hx,hy,_⟩ := lcp y (oldLabel α ω i).toList
    exact ⟨hv,i,(Finset.mem_filter.mp hi).2.1,(Finset.mem_filter.mp hi).2.2,
      (List.prefix_of_prefix_length_le hv hx (show v.length ≤ f i by rwa [← ee])).trans hy⟩
  · rintro ⟨hv,i,h1,h2,h3⟩
    have pre := (lcp y (oldLabel α ω i).toList).2.2 v hv h3
    exact ⟨hv,pre.length_le.trans (Finset.le_sup (f:=f) (show i ∈ T by simp [T,h1,h2]))⟩

def Active {N s : ℕ} (α : Fin s → Fin N) (ω : Labels N s) (t : ℕ) (b : Fin N) (v : List Bool) :=
  IsCreated α t b ∧ v <+: target α ω t b

/-- Reading a path refreshes exactly its prefixes. At all other nodes the active
target set is unchanged. -/
theorem active_step {N s t : ℕ} (α : Fin s → Fin N) (ω : Labels N s) (ht : t<s) (b : Fin N)
    (v : List Bool) : Active α ω (t+1) b v ↔
    if v <+: (oldLabel α ω ⟨t,ht⟩).toList then
      IsCreated α (t+1) b ∧ v <+: (posAfter α ω (t+1) b).toList
    else Active α ω t b v := by
  let k : Fin s := ⟨t,ht⟩
  by_cases hp : v <+: (oldLabel α ω k).toList
  · rw [if_pos hp]
    constructor
    · rintro ⟨c,p⟩; exact ⟨c,((pre_iff α ω _ b c v).mp p).1⟩
    · rintro ⟨c,p⟩; refine ⟨c,(pre_iff α ω _ b c v).mpr ⟨p,k,?_,by simp [k],hp⟩⟩
      rw [last_step α ht]; split <;> first | exact le_rfl | exact last_le _ _ _
  · rw [if_neg hp]
    by_cases eq : b=α k
    · subst b
      have noOld : ¬ Active α ω t (α k) v := by
        rintro ⟨c,e⟩; exact hp ((pre_iff _ _ _ _ c _).mp e).1
      have noNew : ¬ Active α ω (t+1) (α k) v := by
        rintro ⟨c,e⟩
        obtain ⟨_,j,hj,lt,p⟩ := (pre_iff _ _ _ _ c _).mp e
        rw [last_step α ht,if_pos rfl] at hj
        exact hp ((show j=k from Fin.ext (by change j.val=t; omega)) ▸ p)
      exact iff_of_false noNew noOld
    · have created : IsCreated α (t+1) b ↔ IsCreated α t b := by rw [created_step α ht]; simp [eq,k] at *
      have pos : posAfter α ω (t+1) b = posAfter α ω t b := by simp [posAfter,ht,Function.update_of_ne eq,k] at *
      unfold Active
      constructor
      · rintro ⟨c,e⟩
        obtain ⟨p,j,hj,lt,pj⟩ := (pre_iff _ _ _ _ c _).mp e
        rw [last_step α ht,if_neg eq] at hj
        have ne : j.val ≠ t := by intro e; exact hp ((show j=k from Fin.ext e) ▸ pj)
        exact ⟨created.mp c,(pre_iff _ _ _ _ (created.mp c) _).mpr ⟨pos ▸ p,j,hj,by omega,pj⟩⟩
      · rintro ⟨c,e⟩
        obtain ⟨p,j,hj,lt,pj⟩ := (pre_iff _ _ _ _ c _).mp e
        exact ⟨created.mpr c,(pre_iff _ _ _ _ (created.mpr c) _).mpr
          ⟨pos.symm ▸ p,j,by rwa [last_step α ht,if_neg eq],by omega,pj⟩⟩

end History
end PathORAMCap
end


section
set_option autoImplicit false
namespace PathORAMCap
open LocalPacking Refill History

private structure Valid {N s : ℕ} (Z : ℕ) (α : Fin s → Fin N) (ω : Labels N s) (t : ℕ)
    (st : ORAMState N (treeDepth N)) : Prop where
  pos : st.pos = posAfter α ω t
  created : ∀ b, st.created b=true ↔ IsCreated α t b
  stored : ∀ b w, st.loc b=some w → Active α ω t b w
  cap : ∀ v, (bucket st v).card ≤ Z
  full : ∀ v b, Active α ω t b v → ¬ Below v (st.loc b) → Z ≤ (bucket st v).card

private theorem valid_step {N s t Z : ℕ} (α : Fin s → Fin N) (ω : Labels N s) (ht : t<s)
    (st : ORAMState N (treeDepth N)) (old : Valid Z α ω t st) :
    Valid Z α ω (t+1) (access Z st (α ⟨t,ht⟩) (ω.2 ⟨t,ht⟩)) := by
  let k : Fin s := ⟨t,ht⟩
  let a := α k
  let U := ω.2 k
  let x := st.pos a
  let readySt := prep st a U
  let vs := pathNodes x
  let next := access Z st a U
  change Valid Z α ω (t+1) next
  have readEq : x = oldLabel α ω k := congrFun old.pos a
  have runEq : next = run Z readySt vs := access_run _ _ _ _
  have fields := run_fields Z readySt vs
  have pos : next.pos = posAfter α ω (t+1) := by
    rw [runEq,fields.2]
    change Function.update st.pos a U = _
    simp only [posAfter,dif_pos ht,old.pos]; rfl
  have cr (b) : next.created b=true ↔ IsCreated α (t+1) b := by
    rw [runEq,fields.1,created_step α ht]
    change Function.update st.created a true b = true ↔ b=a ∨ _
    by_cases h : b=a <;> simp [h,old.created]
  have legal : PathLegal st := by
    intro b w e
    obtain ⟨c,h⟩ := old.stored b w e
    rw [old.pos]; exact ((pre_iff α ω t b c w).mp h).1
  obtain ⟨cap,packed⟩ := access_capacity Z st a U legal old.cap
  refine ⟨pos,cr,?_,cap,?_⟩
  · intro b w placed
    have ee : (run Z readySt vs).loc b=some w := runEq ▸ placed
    rcases run_loc Z readySt vs b with unchanged | ⟨_,u,hu,eu,cc,pu⟩
    · obtain ⟨orig,off⟩ := (prep_loc st a b U w).mp (unchanged.symm.trans ee)
      exact (active_step α ω ht b w).mpr (by
        rw [if_neg (show ¬w <+: (oldLabel α ω k).toList by rwa [← readEq])]
        exact old.stored b w orig)
    · have uw := Option.some.inj (eu.symm.trans ee)
      subst w
      have on := (in_path x u).mp hu
      have c : next.created b = true := by rwa [runEq,fields.1]
      have p : u <+: (posAfter α ω (t+1) b).toList := by rw [← pos,runEq,fields.2]; exact pu
      apply (active_step α ω ht b u).mpr
      rw [if_pos (show u <+: (oldLabel α ω k).toList by rwa [← readEq])]
      exact ⟨(cr b).mp c,p⟩
  · intro v b active outside
    by_cases on : v <+: x.toList
    · have cc := (cr b).mpr active.1
      have pre := ((pre_iff α ω _ b active.1 v).mp active.2).1
      exact packed v on b cc (pos ▸ pre) outside
    · have activeOld : Active α ω t b v := by
        have hh := (active_step α ω ht b v).mp active
        rwa [if_neg (show ¬v <+: (oldLabel α ω k).toList by rwa [← readEq])] at hh
      have no : v ∉ vs := by simpa [vs,in_path] using on
      rw [runEq,run_other _ _ _ _ no,show bucket readySt v=bucket st v from prep_off st a U v on]
      apply old.full v b activeOld
      intro prev
      cases e : st.loc b with
      | none => simp [e,Below] at prev
      | some w =>
        have vw : v <+: w := by simpa [e,Below] using prev
        have oldloc : readySt.loc b=some w := (prep_loc _ _ _ _ _).mpr ⟨e,fun h => on (vw.trans h)⟩
        apply outside
        rw [runEq]
        rcases run_loc Z readySt vs b with keep | ⟨hn,_⟩
        · rw [keep,oldloc]; exact vw
        · simp [hn] at oldloc

private theorem valid_at {N s : ℕ} (Z : ℕ) (α : Fin s → Fin N) (ω : Labels N s) (t : ℕ) (ht : t ≤ s) :
    Valid Z α ω t (stateAt Z (treeDepth N) α ω.1 ω.2 t) := by
  induction t with
  | zero =>
    refine ⟨rfl,?_,?_,?_,?_⟩
    · intro b; simp [stateAt,ORAMState.init,IsCreated]
    · intro b w; simp [stateAt,ORAMState.init]
    · intro v; simp [stateAt,ORAMState.init,bucket]
    · intro v b h; obtain ⟨⟨j,hj,_⟩,_⟩ := h; omega
  | succ t ih =>
    have lt : t<s := by omega
    rw [stateAt,dif_pos lt]
    exact valid_step α ω lt _ (ih (by omega))

/-- At each time the operational stash equals root overflow of the target loads. -/
theorem packing_at {N s : ℕ} (Z : ℕ) (α : Fin s → Fin N) (ω : Labels N s) (t : ℕ) (ht : t ≤ s) :
    (stashSize Z α ω t : ℝ) = overflowD Z (treeDepth N) (targetLoads α ω t) := by
  classical
  let st := stateAt Z (treeDepth N) α ω.1 ω.2 t
  let T := Finset.univ.filter (IsCreated α t)
  have val : Valid Z α ω t st := valid_at Z α ω t ht
  have mem (b : Fin N) : b ∈ T ↔ IsCreated α t b := by simp [T]
  have bucketEq (v : Node) : T.filter (fun b => st.loc b=some v) = bucket st v := by
    ext b; simp only [Finset.mem_filter,mem,bucket,Finset.mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨(val.stored b v h).1,h⟩⟩
  have feas : Feasible T (target α ω t) st.loc := fun b _ w e => (val.stored b w e).2
  have cap : WithinCapacity T st.loc Z := fun v => by rw [bucketEq]; exact val.cap v
  have sat : Saturated T (target α ω t) st.loc Z := by
    intro v b hb pre outside; rw [bucketEq]; exact val.full v b ⟨(mem b).mp hb,pre⟩ outside
  have depth (b : Fin N) (_ : b ∈ T) : (target α ω t b).length ≤ treeDepth N := by
    simp [target,List.length_take]
  have eq := stash_eq_overflow T (target α ω t) st.loc Z (treeDepth N) feas cap sat depth
  have stash : stashSize Z α ω t = (T.filter (fun b => st.loc b=none)).card := by
    change (Finset.univ.filter (fun b => st.created b=true ∧ st.loc b=none)).card = _
    congr 1; ext b; simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem,val.created]
  rw [stash]
  unfold targetLoads
  simpa only [T,Finset.filter_filter,targetLoads] using eq

end PathORAMCap
end


section
set_option autoImplicit false
open scoped ENNReal
open OAI.TreeEdit.FiniteProbability
namespace PathORAMCap
/-- The internal-node comparison is the remaining premise for Proposition 4.3. -/
theorem proposition_4_3_of_internal_bound (N : ℕ) (hN : 2 ≤ N) (s : ℕ) (hs : 1 ≤ s) (α : Fin s → Fin N)
    (u : ℝ) (hu1 : 1 < u) (hu2 : u < 2)
    (internal : Upper.geometricLeafMoment (treeDepth N) u ≤ QMoment 4 (treeDepth N + 1) u) :
    ENNReal.ofReal (mean (fun ω : Labels N s => u ^ stashSize 4 α ω s)) ≤
      QMoment 4 (treeDepth N + 1) u := by
  apply proposition_4_3_of_scan_comparisons N hN s hs α u hu1 hu2
    (lemma_4_12_of_terminal_upper N hN s hs α (fun ω => (packing_at 4 α ω s le_rfl).le))
  exact (ENNReal.ofReal_le_ofReal (Upper.scan_le_split _ u hu1.le)).trans
    ((Upper.split_le_geometric _ u hu1.le).trans internal)

end PathORAMCap
end


section
set_option autoImplicit false
open scoped ENNReal
namespace PathORAMCap
open Upper Exposure
open OAI.TreeEdit.FiniteProbability
noncomputable section

/-- The extra read after the scan preserves its observed internal counts.
Averaging over this read pairs every assignment with an independent read. -/
theorem geometric_scan_comparison (L : ℕ) (u : ℝ) (hu : 1 ≤ u) :
    geometricLeafMoment L u ≤ QMoment 4 (L+1) u := by
  let D := treeDepth (2^L)
  let P := fun (r b : Draws L) => post (endTree r b) u
  have local_le (r b : Draws L) : geometricLoads (fun a => u ^ overflowAux 4 (L+1) a []) _
      (fun j => unit (((Fintype.equivFin (ScanLeaf L)).symm j).toList)) (internalField r b) ≤ P r b := by
    rw [← ea_const (A:=ScanLeaf L) (geometricLoads _ _ _ _)]
    exact ea_mono (fun y => geometric_below_terminal L u hu r b y)
  have first : geometricLeafMoment L u ≤ eAvg (fun r => eAvg (P r)) :=
    ea_mono (fun r => ea_mono (local_le r))
  let e := Equiv.arrowProdEquivProdArrow (Fin (2^L)) (fun _ => ScanLeaf L) (fun _ => ScanLeaf L)
  have rel : eAvg (fun r => eAvg (P r)) =
      eAvg (fun z : Fin (2^L) → ScanLeaf L × ScanLeaf L => post (fixedRun (empty D) z) u) := by
    exact (ea_pair P).symm.trans (ea_equiv e (fun z => P z.1 z.2)).symm
  have depth : D = L := by simp [D,treeDepth,Nat.clog_pow 2 L (by decide)]
  exact first.trans (rel.le.trans ((finite_cycles (2^L) (empty D) u hu).trans
    (by rw [empty_post,depth])))

theorem capacity_four_scan (L : ℕ) (u : ℝ) (hu : 1 ≤ u) :
    ENNReal.ofReal (mean (fun ω => u ^ independentScanOverflow L ω)) ≤ QMoment 4 (L+1) u :=
  (ENNReal.ofReal_le_ofReal (scan_le_split L u hu)).trans
    ((split_le_geometric L u hu).trans (geometric_scan_comparison L u hu))

theorem actual_capacity_four_moment (N : ℕ) (hN : 2 ≤ N) (s : ℕ) (hs : 1 ≤ s)
    (α : Fin s → Fin N) (u : ℝ) (hu1 : 1 < u) (hu2 : u < 2) :
    ENNReal.ofReal (mean (fun ω : Labels N s => u ^ stashSize 4 α ω s)) ≤
      QMoment 4 (treeDepth N + 1) u :=
  proposition_4_3_of_internal_bound N hN s hs α u hu1 hu2 (geometric_scan_comparison _ _ hu1.le)

end
end PathORAMCap
end

open PathORAMCap OAI.TreeEdit.FiniteProbability
theorem solution (N : ℕ) (hN : 2 ≤ N) (s : ℕ) (hs : 1 ≤ s) (α : Fin s → Fin N)
    (u : ℝ) (hu1 : 1 < u) (hu2 : u < 2) :
    ENNReal.ofReal (mean (fun ω : Labels N s => u ^ stashSize 4 α ω s)) ≤
      QMoment 4 (treeDepth N + 1) u :=
  actual_capacity_four_moment N hN s hs α u hu1 hu2
#print axioms solution
