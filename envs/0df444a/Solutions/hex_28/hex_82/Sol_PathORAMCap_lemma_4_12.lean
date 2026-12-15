-- Prove2me | solution 1 for PathORAMCap.lemma_4_12
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:43.613155+00:00
-- url     : https://prove2.me/submissions/b445d18d-854e-4bf4-8eff-9dce5cf9168a

import Definitions.hex_98.hex_47.Def_PathORAMCap_stashSize
import Definitions.hex_be.hex_48.Def_PathORAMCap_overflowAux
import Definitions.hex_88.hex_b0.Def_PathORAMCap_targetLoads
import Definitions.hex_41.hex_a1.Def_OAI_Combinatorics_TreeEdit_FiniteProbability
import Mathlib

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

open PathORAMCap
theorem solution (N : ℕ) (hN : 2 ≤ N) (s : ℕ) (hs : 1 ≤ s) (α : Fin s → Fin N) :
    ∃ (Ω' : Type) (_ : Fintype Ω'), Nonempty Ω' ∧
      ∃ (f : Ω' → Labels N s) (g : Ω' → Labels (2 ^ treeDepth N) (2 ^ treeDepth N)),
        (∀ ω : Labels N s, Fintype.card Ω' =
          Fintype.card (Labels N s) * (Finset.univ.filter (fun ω' => f ω' = ω)).card) ∧
        (∀ ω : Labels (2 ^ treeDepth N) (2 ^ treeDepth N), Fintype.card Ω' =
          Fintype.card (Labels (2 ^ treeDepth N) (2 ^ treeDepth N)) *
            (Finset.univ.filter (fun ω' => g ω' = ω)).card) ∧
        ∀ ω' : Ω', (stashSize 4 α (f ω') s : ℝ) ≤
          overflowD 4 (treeDepth (2 ^ treeDepth N))
            (targetLoads (fun i => i) (g ω') (2 ^ treeDepth N)) := lemma_4_12_of_terminal_upper N hN s hs α (fun ω => (packing_at 4 α ω s le_rfl).le)
#print axioms solution
