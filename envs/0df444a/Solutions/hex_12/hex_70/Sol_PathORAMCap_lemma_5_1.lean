-- Prove2me | solution 1 for PathORAMCap.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:47.514527+00:00
-- url     : https://prove2.me/submissions/286c6dd0-1035-4e2e-978b-ec389bbd3e17

import Definitions.hex_98.hex_47.Def_PathORAMCap_stashSize
import Definitions.hex_be.hex_48.Def_PathORAMCap_overflowAux
import Definitions.hex_88.hex_b0.Def_PathORAMCap_targetLoads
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

private def splitLeaf (d : ℕ) : (Bool × Leaf d) ≃ Leaf (d+1) where
  toFun x := List.Vector.cons x.1 x.2
  invFun x := (x.head,x.tail)
  left_inv x := by simp
  right_inv x := List.Vector.cons_head_tail x

private theorem overflow_order (Z Z' : ℝ) (hz : Z ≤ Z') (A B : List Bool → ℝ)
    (h : ℕ) (v : List Bool) (load : ∀ w, v <+: w → w.length<v.length+h → A w≤B w) :
    overflowAux Z' h A v ≤ overflowAux Z h B v := by
  induction h generalizing v with
  | zero => rfl
  | succ h ih =>
    have child (b : Bool) : overflowAux Z' h A (v++[b]) ≤ overflowAux Z h B (v++[b]) := by
      apply ih; intro w hp hl
      apply load _ ((List.prefix_append v [b]).trans hp)
      simp at hl ⊢; omega
    apply max_le_max _ le_rfl
    have root := load v (by simp) (by omega)
    linarith [child false,child true]

/-- Removing targets and increasing capacity both decrease root overflow. -/
theorem packing_order (Z Z' L : ℕ) (hz : Z ≤ Z') (A B : List Bool → ℕ)
    (load : ∀ w : List Bool, w.length ≤ L → A w ≤ B w) :
    overflowD Z' L A ≤ overflowD Z L B := by
  apply overflow_order _ _ (by exact_mod_cast hz)
  intro w _ hl; exact_mod_cast load _ (by simpa using hl)

private theorem levels (Z : ℝ) (A : List Bool → ℝ) (h d : ℕ) (v : List Bool)
    (hA : ∀ w, 0≤A w) :
    (∑ x : Leaf d, overflowAux Z h A (v++x.toList)) - Z*((2:ℝ)^d-1) ≤
      overflowAux Z (h+d) A v := by
  induction d generalizing v with
  | zero =>
    have eq (x : Leaf 0) : x.toList=[] := by rw [List.Vector.eq_nil x]; rfl
    simp [eq]
  | succ d ih =>
    have splitSum : (∑ x : Leaf (d+1), overflowAux Z h A (v++x.toList)) =
        (∑ x : Leaf d, overflowAux Z h A ((v++[false])++x.toList)) +
        ∑ x : Leaf d, overflowAux Z h A ((v++[true])++x.toList) := by
      rw [← (splitLeaf d).sum_comp (fun x => overflowAux Z h A (v++x.toList)), Fintype.sum_prod_type]
      simp [splitLeaf,Fintype.sum_bool,List.append_assoc,add_comm]
    rw [splitSum,pow_succ]
    change _ ≤ max (A v + overflowAux Z (h+d) A (v++[false]) + overflowAux Z (h+d) A (v++[true]) - Z) 0
    apply le_trans _ (le_max_left _ _)
    linarith [ih (v++[false]), ih (v++[true]),hA v]

/-- The remaining premise is the packing identity for this execution at its
terminal time. The aggregation, including its loss, is unconditional. -/
theorem lemma_5_2_of_packing (Z N s : ℕ) (hZ : 0 < Z) (hs : 1 ≤ s) (α : Fin s → Fin N)
    (ω : Labels N s) (d : ℕ) (hd : d ≤ treeDepth N) (T : Leaf d → Finset (Fin N))
    (hT : ∀ v b, b ∈ T v → IsCreated α s b ∧ v.toList <+: target α ω s b)
    (F : Leaf d → ℝ) (hF0 : ∀ v, 0 ≤ F v)
    (hFW : ∀ v, F v ≤ overflowAux Z (treeDepth N - d + 1)
      (fun w => (((T v).filter (fun b => target α ω s b = w)).card : ℝ)) v.toList)
    (pack : (stashSize Z α ω s : ℝ) = overflowD Z (treeDepth N) (targetLoads α ω s)) :
    ∑ v, F v - (Z : ℝ) * ((2 : ℝ) ^ d - 1) ≤ stashSize Z α ω s := by
  rw [pack]; unfold overflowD
  let h := treeDepth N-d+1
  let A := fun w => (targetLoads α ω s w : ℝ)
  have bound (v : Leaf d) : F v ≤ overflowAux Z h A v.toList := by
    apply (hFW v).trans; apply overflow_order _ _ le_rfl
    intro w _ _
    change (((T v).filter (fun b => target α ω s b=w)).card : ℝ) ≤ (targetLoads α ω s w : ℝ)
    exact_mod_cast Finset.card_le_card (show (T v).filter (fun b => target α ω s b=w) ⊆
        Finset.univ.filter (fun b => IsCreated α s b ∧ target α ω s b=w) from by
      intro b hb
      obtain ⟨inT,eq⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hT v b inT).1,eq⟩)
  have all := levels (Z:ℝ) A h d [] (fun _ => Nat.cast_nonneg _)
  simp only [List.nil_append] at all
  rw [show treeDepth N+1=h+d by dsimp [h]; omega]
  exact (sub_le_sub_right (Finset.sum_le_sum (fun v _ => bound v)) _).trans all

end PathORAMCap

namespace PathORAMCap

private theorem overflow_nonneg (Z : ℝ) (A : List Bool → ℝ) (h : ℕ) (w : List Bool) :
    0 ≤ overflowAux Z h A w := by cases h <;> simp [overflowAux]

private theorem height_mono (Z : ℝ) (A : List Bool → ℝ) (h H : ℕ) (le : h≤H) (w : List Bool) :
    overflowAux Z h A w ≤ overflowAux Z H A w := by
  induction h generalizing H w with
  | zero => exact overflow_nonneg _ _ _ _
  | succ h ih =>
    cases H with
    | zero => omega
    | succ H =>
      simp only [overflowAux]
      exact max_le_max (by linarith [ih H (by omega) (w++[false]),ih H (by omega) (w++[true])]) le_rfl

/-- A depth cut may use shorter local subtrees, larger local bucket capacity,
and pointwise lower local loads. Each ancestor costs at most one bucket. -/
theorem packing_cut_domination (Z Z' L H d : ℕ) (hz : Z≤Z') (hd : d≤L)
    (hh : H≤L-d+1) (A : List Bool → ℕ) (B : Leaf d → List Bool → ℕ)
    (dom : ∀ v w, B v w≤A w) (F : Leaf d → ℝ)
    (localBound : ∀ v, F v ≤ overflowAux Z' H (fun w => (B v w:ℝ)) v.toList) :
    ∑ v, F v - (Z:ℝ)*((2:ℝ)^d-1) ≤ overflowD Z L A := by
  let h := L-d+1
  have hF (v : Leaf d) : F v ≤ overflowAux Z h (fun w => (A w:ℝ)) v.toList := by
    apply (localBound v).trans
    apply le_trans _ (height_mono _ _ H h hh _)
    apply overflow_order _ _ (by exact_mod_cast hz)
    intro w _ _; exact_mod_cast dom v w
  have cut := levels (Z:ℝ) (fun w => (A w:ℝ)) h d [] (fun _ => by positivity)
  simp only [List.nil_append] at cut
  unfold overflowD
  rw [show L+1=h+d by dsimp [h]; omega]
  exact (sub_le_sub_right (Finset.sum_le_sum fun v _ => hF v) _).trans cut

end PathORAMCap

open PathORAMCap
theorem solution (Z : ℕ) (hZ : 0 < Z) :
    (∀ (N s : ℕ), 1 ≤ s → ∀ (α : Fin s → Fin N) (ω : Labels N s) (t : ℕ), t ≤ s →
        (stashSize Z α ω t : ℝ) = overflowD Z (treeDepth N) (targetLoads α ω t)) ∧
    (∀ (L : ℕ) (A' A : List Bool → ℕ), (∀ v : List Bool, v.length ≤ L → A' v ≤ A v) →
        overflowD Z L A' ≤ overflowD Z L A) ∧
    (∀ (Z' L : ℕ) (A : List Bool → ℕ), Z ≤ Z' → overflowD Z' L A ≤ overflowD Z L A) := by
  refine ⟨fun N s _ α ω t ht => packing_at Z α ω t ht,?_,?_⟩
  · intro L A' A h
    exact packing_order Z Z L le_rfl A' A h
  · intro Z' L A h
    exact packing_order Z Z' L h A A (fun _ _ => le_rfl)
#print axioms solution
