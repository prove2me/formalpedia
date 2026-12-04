-- Prove2me | solution 1 for CatalanHashing.Dynamic.graveyard_routed_searches
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T14:00:29.360689+00:00
-- url     : https://prove2.me/submissions/63c1f872-2d0f-40cb-a24e-74366b7d5844

import Theorems.hex_13.hex_22.Thm_CatalanHashing_Dynamic_graveyard_window_kernels

open CatalanHashing.Dynamic CatalanHashing.Dynamic.BufferedRows
open CatalanHashing.Dynamic.WindowRouting CatalanHashing.Dynamic.WindowKernels
open MeasureTheory
open scoped ENNReal NNReal

namespace RoutedMachine

variable {M N w b : ℕ} {α : Type}

private def gather : List (ℕ × Key w) → (List unitInterval → Prog M w b) → Prog M w b
  | [], k => k []
  | (j,x)::xs, k => .hash j x fun u => gather xs (fun us => k (u::us))

private theorem gather_exec (xs : List (ℕ × Key w)) (k : List unitInterval → Prog M w b)
    (ω : Omega w) (mem : Memory M w b) :
    (gather xs k).exec ω mem = (k (xs.map ω)).exec ω mem := by
  induction xs generalizing k with
  | nil => rfl
  | cons q xs ih => exact ih _

private theorem gather_bound (xs : List (ℕ × Key w)) (k : List unitInterval → Prog M w b)
    (n : ℕ) (h : ∀ us, (k us).GlobalBounded n) : (gather xs k).GlobalBounded n := by
  induction xs generalizing k with
  | nil => exact h []
  | cons q xs ih => exact fun u => ih _ (fun us => h (u::us))

private def draw (k : α → Prog M w b) : Draw w α → Prog M w b
  | .pure x => k x
  | .sample s next => gather s.requests fun us => draw k (next (s.statistic us))

private theorem draw_exec (k : α → Prog M w b) (d : Draw w α) (ω : Omega w)
    (mem : Memory M w b) : (draw k d).exec ω mem = (k (d.eval ω)).exec ω mem := by
  induction d with
  | pure => rfl
  | sample s next ih => rw [draw,gather_exec]; exact ih _

private theorem draw_bound (k : α → Prog M w b) (d : Draw w α) (n : ℕ)
    (h : ∀ x, (k x).GlobalBounded n) : (draw k d).GlobalBounded n := by
  induction d with
  | pure x => exact h x
  | sample s next ih => exact gather_bound _ _ _ (fun _ => ih _)

private def probe (stop : Cell w b → Bool)
    (k : Option (Fin M × Cell w b) → Prog M w b) : List (Fin M) → Prog M w b
  | [] => k none
  | i::is => .read i fun c => if stop c then k (some (i,c)) else probe stop k is

private theorem probe_exec (stop : Cell w b → Bool)
    (k : Option (Fin M × Cell w b) → Prog M w b) (is : List (Fin M))
    (ω : Omega w) (m : Memory M w b) :
    (probe stop k is).exec ω m = let p := prefixRead m stop is
      let o := (k p.1).exec ω m
      {o with touched := p.2 ∪ o.touched} := by
  induction is with
  | nil => simp [probe,prefixRead]
  | cons i is ih =>
    cases h : stop (m i) <;> simp [probe,prefixRead,Prog.exec,h,ih]

private theorem probe_bound (stop : Cell w b → Bool)
    (k : Option (Fin M × Cell w b) → Prog M w b) (is : List (Fin M)) (n : ℕ)
    (hk : ∀ p, (k p).GlobalBounded n) : (probe stop k is).GlobalBounded n := by
  induction is with
  | nil => exact hk none
  | cons i is ih =>
    intro c
    by_cases h : stop c = true
    · simpa [h] using hk (some (i,c))
    · simpa [h] using ih

private def load : List (Fin M) → (List (Cell w b) → Prog M w b) → Prog M w b
  | [], k => k []
  | i::is, k => .read i fun c => load is (fun cs => k (c::cs))

private theorem load_exec (ω : Omega w) (m : Memory M w b) (is : List (Fin M))
    (k : List (Cell w b) → Prog M w b) :
    (load is k).exec ω m = let o := (k (is.map m)).exec ω m
      {o with touched := is.toFinset ∪ o.touched} := by
  induction is generalizing k with
  | nil => simp [load]
  | cons i is ih => simp [load,Prog.exec,ih]

private theorem load_bound (is : List (Fin M)) (k : List (Cell w b) → Prog M w b) (n : ℕ)
    (h : ∀ xs, (k xs).GlobalBounded n) : (load is k).GlobalBounded n := by
  induction is generalizing k with
  | nil => exact h []
  | cons i is ih => exact fun x => ih _ (fun xs => h (x::xs))

private theorem bind_eval {β : Type} (d : Draw w α) (k : α → Draw w β) (ω : Omega w) :
    (d.bind k).eval ω = (k (d.eval ω)).eval ω := by
  induction d with
  | pure => rfl
  | sample s next ih => exact ih _

private def answer (a : Answer w) : Prog M w b → Prog M w b
  | .read i k => .read i fun c => answer a (k c)
  | .write i c p => .write i c (answer a p)
  | .hash j x k => .hash j x fun u => answer a (k u)
  | .halt _ g => .halt a g

private theorem answer_exec (a : Answer w) (p : Prog M w b) (ω : Omega w) (m : Memory M w b) :
    (answer a p).exec ω m = {p.exec ω m with ans := a} := by
  induction p generalizing m with
  | read i k ih => simp [answer,Prog.exec,ih]
  | write i c p ih => simp [answer,Prog.exec,ih]
  | hash j x k ih => exact ih _ _
  | halt => rfl

private theorem answer_bound (a : Answer w) (p : Prog M w b) (n : ℕ)
    (h : p.GlobalBounded n) : (answer a p).GlobalBounded n := by
  induction p with
  | read i k ih => exact fun c => ih c (h c)
  | write i c p ih => exact ih h
  | hash j x k ih => exact fun u => ih u (h u)
  | halt => exact h

private def race (inspect : List (Cell w b) → Draw w (Evidence w))
    (finish : List (Cell w b) → Answer w → Prog M w b) :
    List (List (Fin M)) → List (Cell w b) → Prog M w b
  | [], seen => answer none (finish seen none)
  | is::rest, seen => load is fun cells =>
    let now := seen ++ cells
    draw (fun e => match e.decision with
      | some a => answer a (finish now a)
      | none => race inspect finish rest now) (inspect now)

private theorem race_exec (inspect : List (Cell w b) → Draw w (Evidence w))
    (finish : List (Cell w b) → Answer w → Prog M w b)
    (rounds : List (List (Fin M))) (seen : List (Cell w b)) (ω : Omega w) (m : Memory M w b) :
    (race inspect finish rounds seen).exec ω m =
      let p := (firstDecision inspect m rounds seen).eval ω
      let o := (finish p.1 p.2.1).exec ω m
      {o with ans := p.2.1, touched := ((rounds.take p.2.2).flatten).toFinset ∪ o.touched} := by
  induction rounds generalizing seen with
  | nil => simp [race,firstDecision,Draw.eval,answer_exec]
  | cons is rest ih =>
    simp only [race,load_exec,draw_exec,firstDecision,bind_eval]
    cases h : ((inspect (seen ++ is.map m)).eval ω).decision with
    | some a => simp [Draw.eval,answer_exec]
    | none => simp [ih,bind_eval,Draw.eval,Finset.union_assoc]

private theorem race_bound (inspect : List (Cell w b) → Draw w (Evidence w))
    (finish : List (Cell w b) → Answer w → Prog M w b) (n : ℕ)
    (h : ∀ xs a, (finish xs a).GlobalBounded n)
    (rounds : List (List (Fin M))) (seen : List (Cell w b)) :
    (race inspect finish rounds seen).GlobalBounded n := by
  induction rounds generalizing seen with
  | nil => exact answer_bound _ _ _ (h _ _)
  | cons is rest ih =>
    apply load_bound
    intro cells
    apply draw_bound
    intro e
    cases e.decision with
    | some a => exact answer_bound _ _ _ (h _ _)
    | none => exact ih _

private def access (B r : ℕ) : Access M w b → Prog M w b
  | .read i k => .read i fun c => access B r (k c)
  | .write i c p => .write i c (access B r p)
  | .sample s k => gather s.requests fun us => access B r (k (s.statistic us))
  | .probe is stop k => probe stop (fun p => access B r (k p)) is
  | .race rounds inspect k => race inspect (fun cs a => access B r (k cs a)) rounds []
  | .halt a g => .halt a (BitVec.ofNat w r :: g.take B)

private def withCounter (r : ℕ) (o : Outcome M w b) : Outcome M w b :=
  {o with glob := BitVec.ofNat w r :: o.glob}

private theorem access_exec (B r : ℕ) (p : Access M w b) (ω : Omega w) (m : Memory M w b) :
    (access B r p).exec ω m = withCounter r (p.eval B ω m) := by
  induction p generalizing m with
  | read i k ih => simp [access, Prog.exec, Access.eval, ih, withCounter]
  | write i c p ih => simp [access, Prog.exec, Access.eval, ih, withCounter]
  | sample s k ih => rw [access,gather_exec]; exact ih _ _
  | probe is stop k ih => simp [access,probe_exec,Access.eval,ih,withCounter]
  | race rounds inspect k ih => simp [access,race_exec,Access.eval,ih,withCounter]
  | halt => rfl

private theorem access_bound (B r : ℕ) (p : Access M w b) :
    (access B r p).GlobalBounded (B+1) := by
  induction p with
  | read i k ih => exact ih
  | write i c p ih => exact ih
  | sample s k ih => exact gather_bound _ _ _ (fun _ => ih _)
  | probe is stop k ih => exact probe_bound _ _ _ _ ih
  | race rounds inspect k ih => exact race_bound _ _ _ ih _ _
  | halt => simp [access,Prog.GlobalBounded]

private def store (dest : Memory M w b) (g : GlobalState w) : List (Fin M) → Prog M w b
  | [] => .halt none g
  | i::is => .write i (dest i) (store dest g is)

private theorem store_exec (ω : Omega w) (m dest : Memory M w b)
    (g : GlobalState w) (is : List (Fin M)) :
    (store dest g is).exec ω m =
      ⟨none,fun i => if i ∈ is then dest i else m i,g,is.toFinset⟩ := by
  induction is generalizing m with
  | nil => simp [store,Prog.exec]
  | cons i is ih =>
    simp only [store,Prog.exec,ih,List.toFinset_cons]
    congr 1
    funext j
    by_cases h : j=i <;> by_cases h' : j∈is <;> simp [h,h',Function.update]

private theorem store_bound (dest : Memory M w b) (g : GlobalState w) (is : List (Fin M))
    (n : ℕ) (h : g.length ≤ n) : (store dest g is).GlobalBounded n := by
  induction is with
  | nil => exact h
  | cons i is ih => exact ih

private def imageOf (xs : List (Cell w b)) : Memory M w b := fun i => xs[i.val]?.getD (0,0)

private theorem image_read (m : Memory M w b) : imageOf ((List.finRange M).map m) = m := by
  funext i
  simp [imageOf,i.isLt]

private def rebuild (K : Kernels M w b) (op : Op w) (g : GlobalState w) (B r : ℕ) :
    Prog M w b :=
  load (List.finRange M) fun cells =>
    draw (fun (p : Memory M w b × GlobalState w) =>
      store p.1 (BitVec.ofNat w r :: p.2.take B) (List.finRange M))
      (K.rebuild op (imageOf cells) g)

private theorem rebuild_exec (K : Kernels M w b) (op : Op w) (g : GlobalState w) (B r : ℕ)
    (ω : Omega w) (m : Memory M w b) :
    (rebuild K op g B r).exec ω m =
      let p := (K.rebuild op m g).eval ω
      withCounter r ⟨none,p.1,p.2.take B,Finset.univ⟩ := by
  simp [rebuild,load_exec,image_read,draw_exec,store_exec,withCounter]

private theorem rebuild_bound (K : Kernels M w b) (op : Op w) (g : GlobalState w) (B r : ℕ) :
    (rebuild K op g B r).GlobalBounded (B+1) := by
  apply load_bound
  intro xs
  apply draw_bound
  intro p
  apply store_bound
  simp

private def residue (g : GlobalState w) := (g.head?.getD 0).toNat

private def machine (K : Kernels M w b) (T B : ℕ) : Dictionary M w b where
  prog op g :=
    let q := residue g + op.rebuildWords
    if q < T then access B (q % T) (K.ordinary op g.tail)
    else rebuild K op g.tail B (q % T)

private theorem crossing (v x T : ℕ) (hT : 0 < T) :
    v/T = (v+x)/T ↔ v%T + x < T := by
  have hx : v+x = (v%T+x)+T*(v/T) := by
    have hv := Nat.mod_add_div v T
    omega
  rw [hx, Nat.add_mul_div_left _ _ hT]
  constructor
  · intro he
    have hz : (v%T+x)/T = 0 := by omega
    exact (Nat.div_eq_zero_iff.mp hz).resolve_left hT.ne'
  · intro he
    rw [Nat.div_eq_of_lt he,Nat.zero_add]

private theorem oneStep (K : Kernels M w b) (T B v : ℕ) (hT : 0<T)
    (op : Op w) (g : GlobalState w) (hg : residue g = v%T)
    (ω : Omega w) (m : Memory M w b) :
    (((machine K T B).prog op g).exec ω m) =
      withCounter ((v+op.rebuildWords)%T) (step K T B v ω op m g.tail) := by
  simp only [machine, step, hg, crossing _ _ _ hT, Nat.mod_add_mod]
  split
  · exact access_exec _ _ _ _ _
  · exact rebuild_exec _ _ _ _ _ _ _

private theorem trace_sim (K : Kernels M w b) (T B : ℕ) (hT : 0<T) (fit : T ≤ 2^w)
    (ops : List (Op w)) (ω : Omega w) (m : Memory M w b) (v : ℕ)
    (g : GlobalState w) (hg : residue g = v%T) :
    traceFrom (machine K T B) ω m g ops = trace K T B ω v m g.tail ops := by
  induction ops generalizing v m g with
  | nil => rfl
  | cons op ops ih =>
    simp only [traceFrom,trace,oneStep K T B v hT op g hg,withCounter]
    congr 1
    apply ih
    have lt := (Nat.mod_lt (v+op.rebuildWords) hT).trans_le fit
    simp [residue, BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]

private theorem run_trace (D : Dictionary M w b) (ops : List (Op w)) (ω : Omega w)
    (m : Memory M w b) (g : GlobalState w) :
    D.runFrom ω m g ops = (traceFrom D ω m g ops).map (fun p => (p.1,cyclicSpan M p.2)) := by
  induction ops generalizing m g with
  | nil => rfl
  | cons op ops ih => simp [Dictionary.runFrom,traceFrom,ih]

/-- A continuation may use the very same random oracle. This form permits
adaptive memory, repeated keys, and correlations between all operations. -/
private theorem select_event (s : Observation w) (E : ℕ → Omega w → Prop)
    (hE : ∀ n, MeasurableSet {ω | E n ω}) :
    MeasurableSet {ω | E (s.eval ω) ω} := by
  have eq : {ω | E (s.eval ω) ω} =
      ⋃ n : ℕ, {ω | s.eval ω = n} ∩ {ω | E n ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff]
    constructor
    · intro h; exact ⟨_,rfl,h⟩
    · rintro ⟨n,rfl,h⟩; exact h
  rw [eq]
  exact MeasurableSet.iUnion fun n =>
    (s.measurable_statistic (measurableSet_singleton n)).inter (hE n)

private theorem draw_event (d : Draw w α) (E : α → Omega w → Prop)
    (hE : ∀ x, MeasurableSet {ω | E x ω}) : MeasurableSet {ω | E (d.eval ω) ω} := by
  induction d with
  | pure x => exact hE x
  | sample s next ih => exact select_event s _ ih

private theorem access_event (p : Access M w b) (B : ℕ) (m : Memory M w b)
    (E : Outcome M w b → Omega w → Prop) (hE : ∀ o, MeasurableSet {ω | E o ω}) :
    MeasurableSet {ω | E (p.eval B ω m) ω} := by
  induction p generalizing m E with
  | read i k ih => exact ih (m i) m _ (fun o => hE {o with touched := insert i o.touched})
  | write i c p ih => exact ih (Function.update m i c) _ (fun o => hE {o with touched := insert i o.touched})
  | sample s k ih => exact select_event s _ (fun n => ih n m E hE)
  | probe is stop k ih =>
    let pair := prefixRead m stop is
    exact ih pair.1 m _ (fun o => hE {o with touched := pair.2 ∪ o.touched})
  | race rounds inspect k ih =>
    exact draw_event (firstDecision inspect m rounds []) (fun p ω =>
      let o := (k p.1 p.2.1).eval B ω m
      E {o with ans := p.2.1, touched := ((rounds.take p.2.2).flatten).toFinset ∪ o.touched} ω)
      (fun p => ih p.1 p.2.1 m _ (fun o =>
        hE {o with ans := p.2.1, touched := ((rounds.take p.2.2).flatten).toFinset ∪ o.touched}))
  | halt a g => exact hE _

private theorem step_event (K : Kernels M w b) (T B v : ℕ)
    (op : Op w) (m : Memory M w b) (g : GlobalState w)
    (E : Outcome M w b → Omega w → Prop) (hE : ∀ o, MeasurableSet {ω | E o ω}) :
    MeasurableSet {ω | E (step K T B v ω op m g) ω} := by
  by_cases h : v/T = (v+op.rebuildWords)/T
  · simpa only [step,if_pos h] using access_event (K.ordinary op g) B m E hE
  · simp only [step,if_neg h]
    exact draw_event (K.rebuild op m g) _ (fun p => hE ⟨none,p.1,p.2.take B,Finset.univ⟩)

private theorem trace_event (K : Kernels M w b) (T B : ℕ) (ops : List (Op w))
    (v : ℕ) (m : Memory M w b) (g : GlobalState w)
    (E : List (Answer w × Finset (Fin M)) → Prop) :
    MeasurableSet {ω | E (trace K T B ω v m g ops)} := by
  induction ops generalizing v m g E with
  | nil => simpa only [trace] using (MeasurableSet.const (α := Omega w) (E []))
  | cons op ops ih =>
    exact step_event K T B v op m g _ (fun o =>
      ih (v+op.rebuildWords) o.mem o.glob (fun tail => E ((o.ans,o.touched)::tail)))

private theorem at_trace (K : Kernels M w b) (T B : ℕ) (ω : Omega w) (ops : List (Op w))
    (v : ℕ) (m : Memory M w b) (g : GlobalState w) (i : ℕ) (hi : i < ops.length) :
    (trace K T B ω v m g ops)[i]? =
      let p := before K T B ω v m g ops i
      let o := step K T B p.1 ω ops[i] p.2.1 p.2.2
      some (o.ans,o.touched) := by
  induction ops generalizing i v m g with
  | nil => simp at hi
  | cons op ops ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _ _ _ _ (by simpa using hi)

private theorem decision_sound (e : Evidence w) (ins old a : Answer w)
    (h : e.agrees ins old) (ha : e.decision = some a) : a = ins.or old := by
  obtain ⟨hi,ho,hd⟩ := h
  cases hI : e.inserted with
  | none => simp [Evidence.decision,hI] at ha
  | some x =>
    have eq := hi x hI
    subst ins
    cases x with
    | some v => simpa [Evidence.decision,hI,eq_comm] using ha
    | none =>
      by_cases hit : (e.clear && e.descriptorHit) = true
      · have eq := hd hit
        simp [Evidence.decision,hI,hit] at ha
        simp [ha,eq]
      · exact ho a (by simpa [Evidence.decision,hI,hit] using ha)

private theorem first_sound (inspect : List (Cell w b) → Draw w (Evidence w))
    (rounds : List (List (Fin M))) (seen : List (Cell w b)) (ω : Omega w) (m : Memory M w b)
    (target : Answer w)
    (h : ∀ cs ∈ prefixes m rounds seen, ∀ a, ((inspect cs).eval ω).decision = some a → a = target)
    (ready : target = none ∨ ∃ cs ∈ prefixes m rounds seen, ((inspect cs).eval ω).decision.isSome) :
    ((firstDecision inspect m rounds seen).eval ω).2.1 = target := by
  induction rounds generalizing seen with
  | nil =>
    rcases ready with hn | ⟨cs,hcs,_⟩
    · exact hn.symm
    · exact (List.not_mem_nil hcs).elim
  | cons is rest ih =>
    let now := seen ++ is.map m
    cases e : ((inspect now).eval ω).decision with
    | some a =>
      simpa only [firstDecision,bind_eval,← show now = seen ++ is.map m from rfl,e,Draw.eval]
        using h now (List.mem_cons_self ..) a e
    | none =>
      have hr : target = none ∨ ∃ cs ∈ prefixes m rest now, ((inspect cs).eval ω).decision.isSome := by
        rcases ready with hn | ⟨cs,hcs,hp⟩
        · exact Or.inl hn
        · rcases List.mem_cons.mp hcs with rfl | tail
          · simp_all [now]
          · exact Or.inr ⟨cs,tail,hp⟩
      simpa only [firstDecision,bind_eval,← show now = seen ++ is.map m from rfl,e,Draw.eval] using
        ih now (fun cs hcs => h cs (List.mem_cons_of_mem _ hcs)) hr

private theorem home_read (q : ℕ) (k : Key w) (ω : Omega w) :
    (homeObservation q k).eval ω = home q ω k := rfl

private theorem budget_cover {G S : ℕ} (P : Tables G S w b) (H : ℕ) (hm : 0 < slots G S)
    (gs : 0 < G*S) (T B : ℕ) (σ : List (Op w)) (ω : Omega w) (i : Fin σ.length)
    (a u : ℕ) (h : budgetAt P H hm T B σ ω i a u) :
    ∃ t < G*S, Covered G S t a u (footprint (P.kernels H hm) T B σ ω i) := by
  let p := before (P.kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i.val
  rw [footprint,record,at_trace _ _ _ _ _ _ _ _ _ i.isLt]
  change ∃ t < G*S, Covered G S t a u (step _ T B p.1 ω σ[i] p.2.1 p.2.2).touched
  change stepBudget P H hm T B p.1 ω σ[i] p.2.1 p.2.2 a u at h
  cases eq : σ[i] with
  | insert k v => simpa [eq,stepBudget] using h
  | delete k => simpa [eq,stepBudget] using h
  | query k =>
    let t := home (G*S) ω k
    have ht : t < G*S := lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
    refine ⟨t,ht,?_⟩
    simp only [eq,stepBudget] at h
    obtain ⟨ha,hu,hf⟩ := h
    simp only [step,Op.rebuildWords,Nat.add_zero,Tables.kernels,Access.eval,home_read]
    intro x hx
    rcases Finset.mem_union.mp hx with beforeFinish | afterFinish
    · rcases round_prefix_covered G S H t (G*S) _ hm x beforeFinish with
        ⟨d,hd,hx⟩ | ⟨d,hd,c,hx⟩
      · exact Or.inl ⟨d,hd.trans_le ha,hx⟩
      · exact Or.inr ⟨d,hd.trans_le hu,c,hx⟩
    · exact hf x afterFinish

private def value (r : Overlay w) (k : Key w) : Answer w :=
  (r.inserted k).or (if k ∈ r.deleted then none else r.base.lookup k)

private theorem lookup_cons (p : Key w × Value w) (s : LiveSet w) (k : Key w) :
    LiveSet.lookup (p::s) k = if p.1 = k then some p.2 else s.lookup k := by
  by_cases h : p.1 = k <;> simp [LiveSet.lookup,h]

private theorem absent (s : LiveSet w) (k : Key w) (h : k ∉ keys s) : s.lookup k = none := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    simp [keys] at h
    rw [lookup_cons,if_neg (Ne.symm h.1)]
    exact ih (by simpa [keys] using h.2)

private theorem routed_value (r : Overlay w) (h f : Key w → ℕ) (k : Key w) :
    routed r h f k = value r k := by
  classical
  unfold routed value
  dsimp only
  apply congrArg ((r.inserted k).or ·)
  split
  next yes =>
    obtain ⟨clear,z,hz,dead,hh,hf⟩ := yes
    by_cases hk : k ∈ keys r.base
    · have eq := clear z hz k hk hh rfl hf
      simp [eq ▸ dead]
    · simp [absent _ _ hk]
  next => rfl

private theorem query_answer {G S : ℕ} (P : Tables G S w b) (H : ℕ) (hm : 0 < slots G S)
    (T B N : ℕ) (σ : List (Op w)) (ω : Omega w) (i : Fin σ.length)
    (k : Key w) (eq : σ[i] = .query k) (h : certificatesAt P H hm T B σ ω i k) :
    (record (P.kernels H hm) T B σ ω i).map Prod.fst =
      some (routed (stateAt T σ i) (home (G*S) ω) (finger N ω) k) := by
  rw [record,at_trace _ _ _ _ _ _ _ _ _ i.isLt,routed_value]
  change σ[i.val] = .query k at eq
  simp only [eq]
  simp only [step,Op.rebuildWords,Nat.add_zero,Tables.kernels,Access.eval,home_read,
    Option.map_some,Option.some.injEq]
  obtain ⟨agree,ready⟩ := h
  exact first_sound _ _ _ _ _ _ (fun cs hc a ha => decision_sound _ _ _ a (agree cs hc) ha) ready

private theorem bounded_mono (p : Prog M w b) {n m : ℕ} (hle : n ≤ m)
    (h : p.GlobalBounded n) : p.GlobalBounded m := by
  induction p with
  | read i k ih => exact fun c => ih c (h c)
  | write i c p ih => exact ih h
  | hash j x k ih => exact fun u => ih u (h u)
  | halt a g => exact le_trans h hle

private theorem all_bound (K : Kernels M w b) (T B n : ℕ) (h : B+1 ≤ n) :
    (machine K T B).GlobalBounded n := by
  intro op g _
  apply bounded_mono _ h
  dsimp only [machine]
  split
  · exact access_bound _ _ _
  · exact rebuild_bound _ _ _ _ _

end RoutedMachine

open RoutedMachine

theorem solution :
    ∀ δ : ℝ, 0 < δ → ∃ A : ℝ≥0, ∃ L cw b cg : ℕ, 4096 ≤ L ∧
      ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε → ε < 1/2 → (L : ℝ) < ε*N →
      ∀ w : ℕ, (cw : ℝ) * Real.logb 2 N ≤ w →
      ∀ G S : ℕ, (∃ k : ℕ, G = 2^k) → 0 < S →
        64 * ⌈ε*N/L⌉₊ ≤ G → G ≤ 128 * ⌈ε*N/L⌉₊ →
        slots G S ≤ N → (1-ε)*N ≤ (1-ε/2)*(G*S : ℕ) →
        ∃ D : Dictionary (slots G S) w (b+2), D.GlobalBounded (globalAllowance N cg) ∧
          ∀ σ : List (Op w), Valid N ε σ →
            (∀ i : Fin σ.length, ∀ B : Finset (Fin (slots G S)),
              MeasurableSet {ω | touchedAt D σ ω i = B}) ∧
            (∀ᵐ ω ∂(omegaMeasure w), ∀ i : Fin σ.length, ∀ k : Key w, σ[i] = .query k →
              ((D.run ω σ)[i.val]?).map Prod.fst = some
                (routed (stateAt ⌈ε*N/L⌉₊ σ i) (home (G*S) ω) (finger N ω) k)) ∧
            ∀ e : ℕ, let I := windowIndices ⌈ε*N/L⌉₊ σ e
              64 * (∑ i ∈ I, σ[i].rebuildWords) ≤ G →
              ∃ a u : Fin σ.length → Omega w → ℕ,
                (∀ᵐ ω ∂(omegaMeasure w), ∀ i ∈ I,
                  ω ∉ bad N (keys (stateAt ⌈ε*N/L⌉₊ σ i.val).base) → ∃ t < G*S,
                  Covered G S t (a i ω) (u i ω) (touchedAt D σ ω i)) ∧
                (∫⁻ ω, ∑ i ∈ I,
                  (goodCharge N (keys (stateAt ⌈ε*N/L⌉₊ σ i.val).base) ω
                    (a i ω + 1 + ⌈1 / ε⌉₊ * (u i ω + 1)) : ℝ≥0∞) ∂(omegaMeasure w)) ≤
                  (A : ℝ≥0∞) * ∑ i ∈ I, ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i]) := by
  intro δ hd
  obtain ⟨A,L,cw,b,cg,hL,H⟩ := graveyard_window_kernels δ hd
  refine ⟨A,L,cw+1,b,cg+1,hL,?_⟩
  intro N hN ε he half large w hw G S pow hS lo hi cap density
  have nr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have log0 : 0 ≤ Real.logb 2 N := Real.logb_nonneg (by norm_num) nr
  push_cast at hw
  have childw : (cw:ℝ)*Real.logb 2 N ≤ w := by nlinarith
  have word : Real.logb 2 N ≤ w := by nlinarith [mul_nonneg (Nat.cast_nonneg cw : (0:ℝ) ≤ cw) log0]
  have fitN : N ≤ 2^w := by
    have hr := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by linarith : (0:ℝ)<N)).mp word
    rw [Real.rpow_natCast] at hr
    exact_mod_cast hr
  let T := ⌈ε*N/L⌉₊
  let B := globalAllowance N cg
  have lpos : (0:ℝ)<L := by exact_mod_cast (by omega : 0<L)
  have ht : 0<T := Nat.ceil_pos.mpr (div_pos (mul_pos he (by linarith)) lpos)
  have fit : T ≤ 2^w := by
    apply le_trans _ fitN
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ lpos).mpr
    have l1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1≤L)
    nlinarith [mul_nonneg (sub_nonneg.mpr l1) (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  obtain ⟨P,Kspec⟩ := H N hN ε he half large w childw G S pow hS lo hi cap density
  have hm : 0 < slots G S := by
    obtain ⟨k,rfl⟩ := pow
    unfold slots
    positivity
  let K := P.kernels ⌈1/ε⌉₊ hm
  refine ⟨machine K T B,all_bound _ _ _ _ ?_,?_⟩
  · change cg * _ + 1 ≤ (cg+1)*_
    rw [Nat.add_mul,Nat.one_mul]
    have pos : 0 < (Nat.clog 2 N + 1)^2 := by positivity
    omega
  intro σ valid
  have sim (ω : Omega w) := trace_sim K T B ht fit σ ω
    (initialMemory (slots G S) w (b+2)) 0 [] (by simp [residue])
  have touch (ω : Omega w) (i : Fin σ.length) :
      touchedAt (machine K T B) σ ω i = footprint K T B σ ω i := by
    simp only [touchedAt,footprint,record,sim,List.tail_nil]
  have ans (ω : Omega w) (i : Fin σ.length) :
      (((machine K T B).run ω σ)[i.val]?).map Prod.fst =
        (record K T B σ ω i).map Prod.fst := by
    simp only [Dictionary.run,run_trace,sim,List.getElem?_map, record,List.tail_nil,Option.map_map]
    rfl
  obtain ⟨queries,windows⟩ := Kspec σ valid
  refine ⟨?_,?_,?_⟩
  · intro i X
    simp only [touch]
    exact trace_event K T B σ 0 _ [] (fun tr => ((tr[i.val]?).map Prod.snd).getD ∅ = X)
  · filter_upwards [queries] with ω h
    intro i k eq
    rw [ans]
    exact query_answer P _ hm _ _ N σ ω i k eq (h i k eq)
  · intro e I hv
    obtain ⟨a,u,cover,estimate⟩ := windows e hv
    refine ⟨a,u,?_,estimate⟩
    filter_upwards [cover] with ω hc
    intro i hi good
    rw [touch]
    apply budget_cover P _ hm _ _ _ _ _ _ _ _ (hc i hi good)
    obtain ⟨k,rfl⟩ := pow
    positivity
