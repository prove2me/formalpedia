-- Prove2me | Definitions.hex_ba.hex_e7.Def_CatalanHashing_Dynamic_LowLoadMachine
-- name    : CatalanHashing_Dynamic_LowLoadMachine
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T15:43:42.324192+00:00
-- url     : https://prove2.me/theorems/bae766db-6d2c-5836-955c-90c777d5229b
-- title:
--   A three-lane low-load dictionary with coded primary symbols and a strided backup
-- statement:
--   The three physical lanes store primary code symbols, packed primary and membership headers, and backup chunks. A permanent membership position identifies all size-class copies of a key. The backup allocator supplies doubling, strided levels to each class. Copies have a fixed padded length within their class, so resurrecting a copy preserves both its capacity and its priority. The machine checks exact keys before returning a dictionary answer. On an erasure-code miss it can restore lost symbols from backup.
--
--   Each operation is a finite program that accesses rows at offsets from the hashed home. The execution reads successively longer prefixes until the program has enough rows and commits its changes inside that prefix. Proofs in this definition relate full-image execution to these physical reads and writes, including query prefix decisions and the exact final image. The only persistent data outside the three lanes are the allocated levels serialized as word-bounded records.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing, §§5–6 and Appendix C. https://arxiv.org/html/2611.05235v1#A3

import Definitions.hex_f0.hex_93.Def_CatalanHashing_Dynamic_ThreeLaneBuffer
import Definitions.hex_c1.hex_4b.Def_CatalanHashing_Dynamic_Buddy

namespace CatalanHashing.Dynamic.ForwardBuffer
open ThreeLaneBuffer WindowKernels WindowRouting WindowCharges

abbrev Row (w b : ℕ) := Fin 3 → Cell w b

/-- A successful pass returns an answer and may replace rows already seen.
Offsets refer to the original cyclic home throughout the operation. -/
structure Patch (w b : ℕ) where
  answer : Answer w
  globals : GlobalState w
  change : List (ℕ × Row w b)

abbrev Action (w b : ℕ) := Op w → GlobalState w → ℕ → ℕ → List (Row w b) → Option (Patch w b)

def row {G w b : ℕ} (m : Image G w b) (q : Fin G) : Row w b := fun l => m (q,l)

def putRow {G w b : ℕ} (m : Image G w b) (q : Fin G) (x : Row w b) : Image G w b :=
  fun p => if p.1=q then x p.2 else m p

def writeRow {G w b : ℕ} (q : Fin G) (x : Row w b) (next : Program G w b) : Program G w b :=
  .write (q,0) (x 0) (.write (q,1) (x 1) (.write (q,2) (x 2) next))

def readRow {G w b : ℕ} (q : Fin G) (next : Row w b → Program G w b) : Program G w b :=
  .read (q,0) fun a => .read (q,1) fun b' => .read (q,2) fun c =>
    next (fun l => if l=0 then a else if l=1 then b' else c)

def addresses {G : ℕ} (q : Fin G) : Finset (Address G) := {(q,0),(q,1),(q,2)}

theorem readRow_eval {G w b : ℕ} (q : Fin G) (next : Row w b → Program G w b)
    (B : ℕ) (ω : Omega w) (m : Image G w b) :
    (readRow q next).eval B ω m =
      let o := (next (row m q)).eval B ω m
      {o with touched := addresses q ∪ o.touched} := by
  have eq : (fun l : Fin 3 => if l=0 then m (q,0) else if l=1 then m (q,1) else m (q,2))=row m q := by
    funext l; fin_cases l <;> rfl
  simp [readRow,Program.eval,eq,addresses,Finset.insert_union]

theorem writeRow_eval {G w b : ℕ} (q : Fin G) (x : Row w b) (next : Program G w b)
    (B : ℕ) (ω : Omega w) (m : Image G w b) :
    (writeRow q x next).eval B ω m =
      let o := next.eval B ω (putRow m q x)
      {o with touched := addresses q ∪ o.touched} := by
  have eq : Function.update (Function.update (Function.update m (q,0) (x 0)) (q,1) (x 1)) (q,2) (x 2)=putRow m q x := by
    funext ⟨g,l⟩
    by_cases hg : g=q
    · subst g; fin_cases l <;> simp [putRow,Function.update]
    · fin_cases l <;> simp [putRow,Function.update,hg]
  simp [writeRow,Program.eval,eq,addresses,Finset.insert_union]

/-- Discard changes outside the inspected prefix. A correct patch writes only
to offsets in that prefix. -/
def commit {G w b : ℕ} (q : Fin G) (n : ℕ) (p : Patch w b) : Program G w b :=
  p.change.foldr (fun s next => if s.1<n then writeRow (shift q s.1) s.2 next else next) (.halt p.answer p.globals)

def applyPatch {G w b : ℕ} (q : Fin G) (n : ℕ) (p : Patch w b) (m : Image G w b) : Image G w b :=
  p.change.foldl (fun mem s => if s.1<n then putRow mem (shift q s.1) s.2 else mem) m

def receipt {G w b : ℕ} (q : Fin G) (n : ℕ) (ss : List (ℕ × Row w b)) : Finset (Address G) :=
  (ss.filter fun s => s.1<n).foldr (fun s seen => addresses (shift q s.1) ∪ seen) ∅

theorem commit_eval {G w b : ℕ} (q : Fin G) (n : ℕ) (p : Patch w b)
    (B : ℕ) (ω : Omega w) (m : Image G w b) :
    (commit q n p).eval B ω m = ⟨p.answer,applyPatch q n p m,p.globals.take B,receipt q n p.change⟩ := by
  obtain ⟨a,g,changes⟩ := p
  induction changes generalizing m with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.1<n
    · simp only [commit,List.foldr_cons,if_pos h]
      rw [writeRow_eval]
      change let o := (commit q n ⟨a,g,xs⟩).eval B ω (putRow m (shift q x.1) x.2)
             {o with touched := addresses (shift q x.1) ∪ o.touched} = _
      rw [ih]
      simp [applyPatch,receipt,h]
    · simpa only [commit,applyPatch,receipt,List.foldr_cons,List.foldl_cons,if_neg h,List.filter_cons,
        decide_eq_false_iff_not.mpr h,Bool.false_eq_true,↓reduceIte] using ih m

def pass {G w b : ℕ} (q : Fin G) (f : List (Row w b) → Option (Patch w b)) (g : GlobalState w) :
    ℕ → List (Row w b) → Program G w b
  | 0, seen => match f seen with
    | some p => commit q seen.length p
    | none => .halt none g
  | left+1, seen => match f seen with
    | some p => commit q seen.length p
    | none => readRow (shift q seen.length) fun x => pass q f g left (seen++[x])

/-- A hash statistic in a bounded integer range. Distinct keys have independent
statistics because this observation uses only the dedicated fingerprint coordinate. -/
noncomputable def hashObservation {w : ℕ} (modulus : ℕ) (k : Key w) : Observation w where
  requests := [(1,k)]
  statistic xs := min (modulus-1) (bin modulus (xs.head?.getD 0))
  measurable_statistic := by
    simp only [List.map_cons,List.map_nil,List.head?_cons,Option.getD_some]
    unfold bin; fun_prop

noncomputable def compile {G w b : ℕ} [NeZero G] (modulus : ℕ) (act : Action w b) : Buffer G w b where
  inspect k g home observed := .sample (hashObservation modulus k) fun f =>
    .pure ((act (.query k) g home f observed).map Patch.answer)
  ordinary op g := .sample (homeObservation G (opKey op)) fun t =>
    .sample (hashObservation modulus (opKey op)) fun f =>
      pass ⟨t%G,Nat.mod_lt _ (NeZero.pos G)⟩ (act op g t f) g G []

end CatalanHashing.Dynamic.ForwardBuffer


namespace CatalanHashing.Dynamic.ForwardBuffer
open ThreeLaneBuffer WindowKernels WindowRouting WindowCharges

private theorem succ_scan {G w b : ℕ} (m : Image G w b) (q : Fin G) (n : ℕ) :
    scan m q (n+1)=scan m q n++[row m (shift q n)] := by simp [scan,List.range_succ]; rfl

def within {G : ℕ} (q : Fin G) (n : ℕ) (xs : Finset (Address G)) : Prop :=
  ∀ p ∈ xs, ∃ j<n, p.1=shift q j

private theorem mem_addresses {G : ℕ} (q : Fin G) (p : Address G) (hp : p∈addresses q) : p.1=q := by
  simp only [addresses,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> rfl

private theorem receipt_within {G w b : ℕ} (q : Fin G) (n : ℕ) (xs : List (ℕ × Row w b)) :
    within q n (receipt q n xs) := by
  induction xs with
  | nil => simp [receipt,within]
  | cons x xs ih =>
    by_cases h : x.1<n
    · intro p hp
      simp only [receipt,List.filter_cons,decide_eq_true h,↓reduceIte,List.foldr_cons,Finset.mem_union] at hp
      rcases hp with a | a
      · exact ⟨_,h,mem_addresses _ _ a⟩
      · exact ih _ a
    · simpa [receipt,h] using ih

/-- If a prefix of length at most the remaining cycle suffices, the program returns
the first successful patch. Reads and writes both stay in that very prefix. -/
theorem pass_spec {G w b : ℕ} (q : Fin G) (f : List (Row w b) → Option (Patch w b))
    (g : GlobalState w) (B : ℕ) (ω : Omega w) (m : Image G w b) (left start last : ℕ)
    (lo : start ≤ last) (up : last ≤ start+left) (ready : (f (scan m q last)).isSome) :
    let o := (pass q f g left (scan m q start)).eval B ω m
    ∃ n, start≤n ∧ n≤last ∧ ∃ pat, f (scan m q n)=some pat ∧
      o.answer=pat.answer ∧ o.glob=pat.globals.take B ∧ o.mem=applyPatch q n pat m ∧
      within q n o.touched := by
  have nlen (i : ℕ) : (scan m q i).length=i := by simp [scan]
  induction left generalizing start with
  | zero =>
    have eq : start=last := by omega
    subst last
    obtain ⟨pat,hit⟩ := Option.isSome_iff_exists.mp ready
    refine ⟨start,le_rfl,le_rfl,pat,hit,?_⟩
    simp only [pass,hit,nlen,commit_eval]
    exact ⟨trivial,trivial,trivial,receipt_within q start pat.change⟩
  | succ left ih =>
    cases hit : f (scan m q start) with
    | some pat =>
      refine ⟨start,le_rfl,lo,pat,hit,?_⟩
      simp only [pass,hit,nlen,commit_eval]
      exact ⟨trivial,trivial,trivial,receipt_within q start pat.change⟩
    | none =>
      have strict : start < last := by
        by_contra! fail
        have eq : start=last := by omega
        simp [←eq,hit] at ready
      obtain ⟨n,low,high,pat,ok,ans,glob,mem,touches⟩ := ih (start+1) (by omega) (by omega)
      refine ⟨n,by omega,high,pat,ok,?_⟩
      simp only [pass,hit,nlen,readRow_eval,←succ_scan]
      refine ⟨ans,glob,mem,?_⟩
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact ⟨start,by omega,mem_addresses _ _ hp⟩
      · exact touches _ hp

end CatalanHashing.Dynamic.ForwardBuffer

namespace CatalanHashing.Dynamic.BufferPass
open ForwardBuffer

/-- Finite relative-address accesses. Asking for an unseen row suspends a pass. -/
inductive Cmd (w : ℕ) (α : Type) where
  | ret (a : α)
  | fail
  | read (d : ℕ) (next : Row w 1 → Cmd w α)
  | write (d : ℕ) (r : Row w 1) (next : Cmd w α)

def Cmd.thenDo {w : ℕ} {α β : Type} (f : α → Cmd w β) : Cmd w α → Cmd w β
  | .ret a => f a
  | .fail => .fail
  | .read d next => .read d (fun r => (next r).thenDo f)
  | .write d r next => .write d r (next.thenDo f)

instance (w : ℕ) : Monad (Cmd w) where
  pure := .ret
  bind p f := p.thenDo f

structure Result (w : ℕ) (α : Type) where
  value : α
  rows : List (Row w 1)
  need : ℕ

def Cmd.exec {w : ℕ} {α : Type} : Cmd w α → List (Row w 1) → Option (Result w α)
  | .ret a,rows => some ⟨a,rows,0⟩
  | .fail,_ => none
  | .read d next,rows => do
    let v ← rows[d]?
    let done ← (next v).exec rows
    return {done with need:=max (d+1) done.need}
  | .write d r next,rows => do
    if d<rows.length then
      let done ← next.exec (rows.set d r)
      return {done with need:=max (d+1) done.need}
    else none

theorem exec_then {w : ℕ} {α β : Type} (p : Cmd w α) (f : α → Cmd w β) (rows : List (Row w 1)) :
    (p.thenDo f).exec rows = (do
      let a ← p.exec rows
      let b ← (f a.value).exec a.rows
      return {b with need:=max a.need b.need}) := by
  induction p generalizing rows with
  | ret a =>
    cases h : (f a).exec rows <;> simp [Cmd.thenDo,Cmd.exec,h]
  | fail => rfl
  | read d n ih =>
    cases hr : rows[d]? with
    | none => simp [Cmd.thenDo,Cmd.exec,hr]
    | some v =>
      cases a : (n v).exec rows with
      | none => simp [Cmd.thenDo,Cmd.exec,hr,ih,a]
      | some v' =>
        cases b : (f v'.value).exec v'.rows <;> simp [Cmd.thenDo,Cmd.exec,hr,ih,a,b,max_assoc]
  | write d r n ih =>
    by_cases inRange : d<rows.length
    · cases a : n.exec (rows.set d r) with
      | none => simp [Cmd.thenDo,Cmd.exec,inRange,ih,a]
      | some v => cases b : (f v.value).exec v.rows <;> simp [Cmd.thenDo,Cmd.exec,inRange,ih,a,b,max_assoc]
    · simp [Cmd.thenDo,Cmd.exec,inRange]

theorem bounded {w : ℕ} {α : Type} (p : Cmd w α) (rows : List (Row w 1)) (v : Result w α)
    (h : p.exec rows=some v) : v.need ≤ rows.length ∧ v.rows.length=rows.length := by
  induction p generalizing rows v with
  | ret a => cases h; simp
  | fail => contradiction
  | read d n ih =>
    simp only [Cmd.exec] at h
    cases hr : rows[d]? with
    | none => simp [hr] at h
    | some r =>
      cases hv : (n r).exec rows with
      | none => simp [hr,hv] at h
      | some b =>
        simp [hr,hv] at h
        subst v
        have dBound := (List.getElem?_eq_some_iff.mp hr).1
        exact ⟨max_le (by omega) (ih _ _ _ hv).1,(ih _ _ _ hv).2⟩
  | write d r n ih =>
    simp only [Cmd.exec] at h
    split at h
    next dBound =>
      cases hv : n.exec (rows.set d r) with
      | none => simp [hv] at h
      | some b =>
        simp [hv] at h
        subst v
        simpa only [List.length_set] using And.intro
          (max_le (by simpa using dBound : d+1 ≤ (rows.set d r).length) (ih _ _ hv).1) (ih _ _ hv).2
    next => contradiction

theorem extend {w : ℕ} {α : Type} (p : Cmd w α) (pre tail : List (Row w 1)) (v : Result w α)
    (h : p.exec pre=some v) :
    p.exec (pre++tail)=some {v with rows:=v.rows++tail} := by
  induction p generalizing pre v with
  | ret a => cases h; rfl
  | fail => contradiction
  | read d next ih =>
    dsimp only [Cmd.exec] at h ⊢
    cases hr : pre[d]? with
    | none => simp [hr] at h
    | some r =>
      cases hv : (next r).exec pre with
      | none => simp [hr,hv] at h
      | some b =>
        simp [hr,hv] at h
        subst v
        have lt := (List.getElem?_eq_some_iff.mp hr).1
        simp [List.getElem?_append_left lt,hr,ih _ _ _ hv]
  | write d r next ih =>
    dsimp only [Cmd.exec] at h ⊢
    split at h
    next lt =>
      cases hv : next.exec (pre.set d r) with
      | none => simp [hv] at h
      | some b =>
        simp [hv] at h; subst v
        simp [show d<(pre++tail).length by simp; omega,List.set_append,lt,ih _ _ hv]; omega
    next => contradiction

theorem restrict {w : ℕ} {α : Type} (p : Cmd w α) (pre tail : List (Row w 1)) (v : Result w α)
    (h : p.exec (pre++tail)=some v) (covered : v.need ≤ pre.length) :
    ∃ b, p.exec pre=some b ∧ b.value=v.value ∧ b.need=v.need ∧ v.rows=b.rows++tail := by
  induction p generalizing pre v with
  | ret a => cases h; exact ⟨_,rfl,rfl,rfl,rfl⟩
  | fail => contradiction
  | read d next ih =>
    dsimp only [Cmd.exec] at h ⊢
    cases hr : (pre++tail)[d]? with
    | none => simp [hr] at h
    | some r =>
      cases hv : (next r).exec (pre++tail) with
      | none => simp [hr,hv] at h
      | some b =>
        simp [hr,hv] at h; subst v
        obtain ⟨dBound,bBound⟩ := max_le_iff.mp covered
        have lt : d<pre.length := by omega
        rw [List.getElem?_append_left lt] at hr
        obtain ⟨small,ok,ans,need,rows⟩ := ih _ _ _ hv bBound
        exact ⟨{small with need:=max (d+1) small.need},by simp [hr,ok],ans,by simp [need],rows⟩
  | write d r next ih =>
    dsimp only [Cmd.exec] at h ⊢
    split at h
    next inRange =>
      cases hv : next.exec ((pre++tail).set d r) with
      | none => simp [hv] at h
      | some b =>
        simp [hv] at h; subst v
        obtain ⟨dBound,bBound⟩ := max_le_iff.mp covered
        have lt : d<pre.length := by omega
        rw [List.set_append,if_pos lt] at hv
        obtain ⟨small,ok,ans,need,rows⟩ := ih _ _ hv (by simpa using bBound)
        exact ⟨{small with need:=max (d+1) small.need},by simp [lt,ok],ans,by simp [need],rows⟩
    next => contradiction

end CatalanHashing.Dynamic.BufferPass

namespace CatalanHashing.Dynamic.BufferWords

/-- A cell header can store a fixed number of fields in mixed radix. We use
little-endian digits so the all-zero tuple has the initial word as its encoding. -/
def number (Q : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::as => a + Q*number Q as

def digits (Q : ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,x => x%Q :: digits Q n (x/Q)

theorem number_lt {Q : ℕ} (hq : 0<Q) (as : List ℕ) (ha : ∀ a ∈ as, a<Q) :
    number Q as < Q^as.length := by
  induction as with
  | nil => simp [number]
  | cons a as ih =>
    have small := ha a (by simp)
    have tail := ih (fun b hb => ha b (by simp [hb]))
    simp only [number,List.length_cons,pow_succ]
    nlinarith [Nat.mul_le_mul_left Q (Nat.succ_le_of_lt tail)]

theorem digits_number {Q : ℕ} (hq : 0<Q) (as : List ℕ) (ha : ∀ a ∈ as, a<Q) :
    digits Q as.length (number Q as)=as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have small := ha a (by simp)
    have tail := ih (fun b hb => ha b (by simp [hb]))
    simp [digits,number,Nat.mod_eq_of_lt small,Nat.div_eq_of_lt small,Nat.add_mul_div_right _ _ hq,tail,Nat.mul_comm Q]

def pack {w : ℕ} (Q : ℕ) (as : List ℕ) : Word w := BitVec.ofNat w (number Q as)

theorem unpack {Q w : ℕ} (hq : 0<Q) (as : List ℕ) (ha : ∀ a ∈ as, a<Q) (enough : Q^as.length ≤ 2^w) :
    digits Q as.length (pack (w:=w) Q as).toNat=as := by
  rw [pack,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ((number_lt hq as ha).trans_le enough)]
  exact digits_number hq as ha

theorem zero_digits (Q n : ℕ) : digits Q n 0 = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [digits,List.replicate_succ,ih]

/-- Fields store offset, size class and symbol index in the primary array. -/
structure Symbol where
  owner : ℕ
  cls : ℕ
  index : ℕ
deriving DecidableEq

/-- The directory stores the fingerprint and current copy's dimensions,
endpoint and live bit. All old class copies remain in backup chunks. -/
structure Record where
  fingerprint : ℕ
  cls : ℕ
  keyLength : ℕ
  valueLength : ℕ
  extent : ℕ
  live : Bool
deriving DecidableEq

structure Headers where
  symbol : Option Symbol
  entry : Option Record
deriving DecidableEq

def Headers.fields (h : Headers) : List ℕ :=
  let a := match h.symbol with
    | none => [0,0,0,0]
    | some s => [1,s.owner,s.cls,s.index]
  let b := match h.entry with
    | none => [0,0,0,0,0,0,0]
    | some r => [1,r.fingerprint,r.cls,r.keyLength,r.valueLength,r.extent,r.live.toNat]
  a++b

def Headers.parse (xs : List ℕ) : Headers := match xs with
  | [p,owner,c,j,f,fp,cl,k,v,d,l] =>
    ⟨if p=1 then some ⟨owner,c,j⟩ else none,if f=1 then some ⟨fp,cl,k,v,d,decide (l=1)⟩ else none⟩
  | _ => ⟨none,none⟩

theorem length_fields (h : Headers) : h.fields.length=11 := by
  cases h with | mk s e => cases s <;> cases e <;> rfl

theorem parse_fields (h : Headers) : Headers.parse h.fields = h := by
  cases h with | mk s e =>
    cases s <;> cases e <;> simp [Headers.parse,Headers.fields]

def Headers.encode {w : ℕ} (Q : ℕ) (h : Headers) : Word w := pack Q h.fields
def Headers.decode {w : ℕ} (Q : ℕ) (v : Word w) := Headers.parse (digits Q 11 v.toNat)

theorem headers_roundtrip {w Q : ℕ} (hq : 0<Q) (enough : Q^11 ≤ 2^w) (h : Headers)
    (small : ∀ a ∈ h.fields, a<Q) : Headers.decode Q (h.encode (w:=w) Q)=h := by
  rw [Headers.decode,←length_fields h,Headers.encode,unpack hq _ small (by simpa [length_fields] using enough),parse_fields]

theorem headers_zero {w : ℕ} (Q : ℕ) : Headers.decode Q (0:Word w)=⟨none,none⟩ := by
  change Headers.parse (digits Q 11 ((BitVec.ofNat w 0).toNat)) = _
  rw [BitVec.toNat_ofNat,Nat.zero_mod,zero_digits]; rfl

end CatalanHashing.Dynamic.BufferWords

namespace CatalanHashing.Dynamic.BackupLevels
open BufferWords

structure Level where
  cls : ℕ
  level : ℕ
  depth : ℕ
  phase : ℕ
  used : ℕ
deriving DecidableEq

def Level.width (l : Level) := 2^(l.cls+2)
def Level.stride (l : Level) := 2^l.depth
def Level.span (l : Level) := l.width*l.stride
def Level.chunks (l : Level) (K : ℕ) := 2^(K-l.depth-(l.cls+2))

def depthAt (K : ℕ) (base : ℕ → ℕ) (i j : ℕ) := min (base i) (K-(i+3))-j

/-- Number chunks in the cyclic order starting *one* physical chunk ahead.
The logical home is exactly floor(t/span), a uniform chunk for a uniform home.
Every actual cell of that chunk then lies forward of the original home. -/
def Level.offset (l : Level) (G t d j : ℕ) :=
  ((t/l.span+d+1)*l.span + l.phase + j*l.stride - t)%G

def memIndex (l : Level) (G z j : ℕ) :=
  ((z+1)*l.span + l.phase + j*l.stride)%G

theorem span_pos (l : Level) : 0<l.span := by unfold Level.span Level.width Level.stride; positivity

theorem geometry (l : Level) (K : ℕ) (fit : l.depth+l.cls+2≤K) :
    l.chunks K*l.span=2^K := by
  dsimp [Level.chunks,Level.span,Level.width,Level.stride]
  rw [←pow_add,←pow_add,show K-l.depth-(l.cls+2)+(l.cls+2+l.depth)=K by omega]

theorem offset_bound (l : Level) (G t d j : ℕ) (hp : l.phase<l.stride) (hj : j<l.width) :
    l.offset G t d j < (d+2)*l.span := by
  have n := Nat.mod_add_div t l.span
  have room := Nat.mod_lt t (span_pos l)
  have within : l.phase+j*l.stride < l.span := by
    have h := Nat.mul_le_mul_right l.stride (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at h; change _ < l.width*l.stride; omega
  apply lt_of_le_of_lt (Nat.mod_le _ _) _
  simp only [Nat.add_mul,Nat.one_mul,Nat.two_mul]
  rw [Nat.mul_comm (t/l.span) l.span]; omega

theorem physical_index (l : Level) (G t d j : ℕ) :
    (t+l.offset G t d j)%G = memIndex l G (t/l.span+d) j := by
  have below := Nat.mod_lt t (span_pos l)
  have div := Nat.mod_add_div t l.span
  have next : t ≤ (t/l.span+d+1)*l.span+l.phase+j*l.stride := by
    simp only [Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_comm (t/l.span) l.span]; omega
  simp only [Level.offset,memIndex,Nat.add_mod_mod]
  congr 1; omega

noncomputable def pick (K : ℕ) (s : BuddyState) (d : ℕ) : Option BuddyState := by
  classical
  exact if h : ∃ s',AllocStep K s d s' then some h.choose else none

/-- Reconstruct free buddy blocks solely from the chronological sequence of
allocation depths. Counts and offsets need no second persistent allocator. -/
noncomputable def allocator (K : ℕ) : List Level → BuddyState
  | [] => BuddyState.init
  | l::ls => let old := allocator K ls; (pick K old l.depth).getD old

noncomputable def reserve (K : ℕ) (base : ℕ → ℕ) (cls : ℕ) (levels : List Level) :
    Option (List Level × Level) := do
  let current := levels.find? fun l => l.cls=cls
  if let some l := current then
    if l.used < l.chunks K / 2 then
      let fresh := {l with used:=l.used+1}
      return (levels.map (fun z => if z.cls=cls ∧ z.level=l.level then fresh else z),fresh)
  let j := (current.map fun z => z.level+1).getD 0
  let depth := depthAt K base cls j
  let alloc ← pick K (allocator K levels) depth
  let (_,phase) ← alloc.allocated.head?
  let l : Level := ⟨cls,j,depth,phase,1⟩
  return (l::levels,l)

def serialize {w : ℕ} (levels : List Level) : GlobalState w :=
  levels.flatMap fun l => [l.cls,l.level,l.depth,l.phase,l.used].map (BitVec.ofNat w)

def parse {w : ℕ} : GlobalState w → List Level
  | c::j::d::a::n::ls => ⟨c.toNat,j.toNat,d.toNat,a.toNat,n.toNat⟩::parse ls
  | _ => []

theorem parse_serialize {w : ℕ} (ls : List Level)
    (bounds : ∀ l ∈ ls, ∀ a ∈ [l.cls,l.level,l.depth,l.phase,l.used], a<2^w) :
    parse (serialize (w:=w) ls) = ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have h := bounds l (by simp)
    have smaller := ih (fun z hz => bounds z (by simp [hz]))
    change _::parse (serialize (w:=w) ls)=l::ls
    rw [smaller]
    obtain ⟨c,j,d,a,n⟩ := l
    simp_all [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]

theorem serialize_length {w : ℕ} (ls : List Level) : (serialize (w:=w) ls).length=5*ls.length := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    change (List.length (_ :: _ :: _ :: _ :: _ :: serialize (w:=w) ls)) = _
    simp [ih,Nat.mul_add]

end CatalanHashing.Dynamic.BackupLevels

namespace CatalanHashing.Dynamic.BufferAction

open BackupLevels BufferWords ForwardBuffer BufferPass
noncomputable section
abbrev R (w : ℕ) := Row w 1
abbrev M (w : ℕ) := Cmd w

/-- Each lookup or change to an unseen row suspends the pass. -/
def readAt {w : ℕ} (d : ℕ) : M w (R w) := .read d .ret
def writeAt {w : ℕ} (d : ℕ) (r : R w) : M w Unit := .write d r (.ret ())

def laneWord {w : ℕ} (d : ℕ) (l : Fin 3) : M w (Cell w 1) := do return (←readAt d) l
def putWord {w : ℕ} (d : ℕ) (l : Fin 3) (x : Cell w 1) : M w Unit := do
  let r ← readAt d
  writeAt d (Function.update r l x)

def setHeaders {w : ℕ} (Q d : ℕ) (f : Headers → Headers) : M w Unit := do
  let h := Headers.decode Q (←laneWord d 1).1
  putWord d 1 ((f h).encode Q,0)

structure DirectoryScan where
  records : List (ℕ × Record)
  free : Option ℕ

def directory {w : ℕ} (Q f : ℕ) : ℕ → ℕ → M w DirectoryScan
  | 0,_ => pure ⟨[],none⟩
  | left+1,d => do
    let h := Headers.decode Q (←laneWord d 1).1
    match h.entry with
    | none => return ⟨[],some d⟩
    | some r =>
      let rest ← directory Q f left (d+1)
      return if r.fingerprint=f then {rest with records:=(d,r)::rest.records} else rest

structure Chunk where
  owner : ℕ
  keyLength : ℕ
  valueLength : ℕ
deriving DecidableEq

def Chunk.encode {w : ℕ} (Q : ℕ) (c : Chunk) : Cell w 1 :=
  (pack Q [c.owner,c.keyLength,c.valueLength],1)
def Chunk.decode {w : ℕ} (Q : ℕ) (word : Cell w 1) : Option Chunk :=
  if word.2=0 then none else
    match digits Q 3 word.1.toNat with
    | [p,k,v] => some ⟨p,k,v⟩
    | _ => none

inductive Probe where
  | free (d : ℕ)
  | found (d : ℕ) (c : Chunk)
  | full

def probe {w : ℕ} (Q G t id : ℕ) (l : Level) : ℕ → ℕ → M w Probe
  | 0,_ => pure .full
  | left+1,d => do
    match Chunk.decode Q (←laneWord (l.offset G t d 0) 2) with
    | none => return .free d
    | some c => if c.owner=id then return .found d c else probe Q G t id l left (d+1)

abbrev Location := Level × ℕ × Chunk

def findCopy {w : ℕ} (Q G K t id cls : ℕ) : List Level → M w (Option Location)
  | [] => pure none
  | l::ls => do
    if l.cls=cls then
      match ←probe Q G t id l (l.chunks K) 0 with
      | .found d c => return some (l,d,c)
      | _ => pure ()
    findCopy Q G K t id cls ls

def getCopy {w : ℕ} (G t : ℕ) (atChunk : Location) : M w (List (Word w)) :=
  (List.range (atChunk.2.2.keyLength+atChunk.2.2.valueLength)).mapM fun j => do
    return (←laneWord (atChunk.1.offset G t atChunk.2.1 (j+1)) 2).1

def writeCopy {w : ℕ} (Q G t d : ℕ) (l : Level) (c : Chunk) (xs : List (Word w)) : M w Unit := do
  putWord (l.offset G t d 0) 2 (c.encode Q)
  for (a,j) in xs.zipIdx do putWord (l.offset G t d (j+1)) 2 (a,0)

structure Codebook (w : ℕ) where
  encode : (s : ℕ) → (Fin s → Word w) → Fin (2*s) → Word w
  decode : (s : ℕ) → (Fin (2*s) → Option (Word w)) → Option (Fin s → Word w)

def dim (cls : ℕ) := 2^(cls+1)
def ahead (y : Symbol) (id cls : ℕ) := y.cls<cls ∨ y.cls=cls ∧ y.owner < id
instance (y : Symbol) (id cls : ℕ) : Decidable (ahead y id cls) := by unfold ahead; infer_instance

/-- Replace every eligible primary symbol in the prefix until the doubled
codeword is exhausted. A successful pass returns its exclusive endpoint. -/
def place {w : ℕ} (Q id cls : ℕ) : ℕ → ℕ → ℕ → List (Word w) → M w (Option ℕ)
  | _,d,_,[] => pure (some d)
  | 0,_,_,_::_ => pure none
  | left+1,d,index,a::as => do
    let h := Headers.decode Q (←laneWord d 1).1
    if h.symbol.any (fun y => decide (ahead y id cls)) then
      place Q id cls left (d+1) index (a::as)
    else
      putWord d 0 (a,0)
      putWord d 1 (({h with symbol:=some ⟨id,cls,index⟩}:Headers).encode Q,0)
      place Q id cls left (d+1) (index+1) as

def inflate {w : ℕ} (code : Codebook w) (Q G id cls : ℕ) (words : List (Word w)) : M w (Option ℕ) :=
  let s := dim cls
  let data (i : Fin s) := words[i.val]?.getD 0
  place Q id cls G 0 0 (List.ofFn (code.encode s data))

def recoverPrimary {w : ℕ} (code : Codebook w) (Q id cls extent : ℕ) : M w (Option (List (Word w))) := do
  let pairs ← (List.range extent).filterMapM fun d => do
    let row ← readAt d
    return (Headers.decode Q (row 1).1).symbol.bind fun h =>
      if h.owner=id ∧ h.cls=cls then some (h.index,(row 0).1) else none
  let s := dim cls
  let sample (j : Fin (2*s)) := pairs.lookup j.val
  if (Finset.univ.filter fun j => (sample j).isSome).card < s then return none
  return (code.decode s sample).map List.ofFn

def required {w : ℕ} {α : Type} (a : Option α) : M w α := a.elim .fail .ret

/-- Compare keys even on a fingerprint match. Dead records remain available for
reusing permanent identifiers across resurrections and changes of size class. -/
def identify {w : ℕ} (Q G K t : ℕ) (levels : List Level) (k : Key w) :
    List (ℕ × Record) → M w (Option ℕ)
  | [] => pure none
  | (d,r)::rs => do
    let found ← findCopy Q G K t ((t+d)%G) r.cls levels
    if let some c := found then
      let data ← getCopy G t c
      if data.take c.2.2.keyLength = k.val then return some d
    identify Q G K t levels k rs

def lookup {w : ℕ} (code : Codebook w) (Q G K t : ℕ) (levels : List Level)
    (k : Key w) (deleting : Bool) : List (ℕ × Record) → M w (Answer w)
  | [] => pure none
  | (d,r)::rs => do
    if r.live then
      let id := (t+d)%G
      let fromPrimary ← recoverPrimary code Q id r.cls r.extent
      let words ← match fromPrimary with
        | some xs => pure (some xs)
        | none => do
          let loc ← findCopy Q G K t id r.cls levels
          match loc with
          | none => pure none
          | some c => return some (← getCopy G t c)
      if let some xs := words then
        if xs.take r.keyLength=k.val then
          if deleting then
            setHeaders Q d fun h => {h with entry:=some {r with live:=false}}
          else if fromPrimary.isNone then
            let finish ← required (←inflate code Q G id r.cls xs)
            setHeaders Q d fun h => {h with entry:=some {r with extent:=finish}}
          return some ((xs.drop r.keyLength).take r.valueLength)
    lookup code Q G K t levels k deleting rs

def store {w : ℕ} (code : Codebook w) (Q G K t fp : ℕ) (base : ℕ → ℕ)
    (levels : List Level) (dir : DirectoryScan) (k : Key w) (v : Value w) : M w (List Level) := do
  let known ← identify Q G K t levels k dir.records
  let d ← required (known.or dir.free)
  let id := (t+d)%G
  let cls := Nat.log 2 (itemLength k v)
  let prev ← findCopy Q G K t id cls levels
  let (levels,l,j) ← match prev with
    | some (l,j,_) => pure (levels,l,j)
    | none => do
      let (more,l) ← required (reserve K base cls levels)
      match ←probe Q G t id l (l.chunks K) 0 with
      | .free j => pure (more,l,j)
      | _ => required none
  let words := k.val++v
  writeCopy Q G t j l ⟨id,k.val.length,v.length⟩ words
  let extent ← required (←inflate code Q G id cls words)
  setHeaders Q d fun h => {h with entry:=some ⟨fp,cls,k.val.length,v.length,extent,true⟩}
  return levels

def instructions {w : ℕ} (code : Codebook w) (Q G K : ℕ) (base : ℕ → ℕ) (op : Op w)
    (g : GlobalState w) (t fp : ℕ) : M w (Answer w × List Level) := do
      let levels := parse g
      let dir ← directory Q fp G 0
      match op with
      | .query k => return (←lookup code Q G K t levels k false dir.records,levels)
      | .delete k => return (←lookup code Q G K t levels k true dir.records,levels)
      | .insert k v => return (none,←store code Q G K t fp base levels dir k v)
def action {w : ℕ} (code : Codebook w) (Q G K : ℕ) (base : ℕ → ℕ) : Action w 1 :=
  fun op g t fp seen => do
    let report ← (instructions code Q G K base op g t fp).exec seen
    return ⟨report.value.1,serialize report.value.2,report.rows.zipIdx.map fun (r,j) => (j,r)⟩

end
end CatalanHashing.Dynamic.BufferAction

namespace CatalanHashing.Dynamic.BufferExecution
open ThreeLaneBuffer WindowRouting WindowCharges WindowKernels ForwardBuffer BufferAction BufferPass

theorem distance_lt {m : ℕ} (a b : Fin m) : cdist a b < m :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)

theorem distance_shift {m : ℕ} (a : Fin m) (j : ℕ) (hj : j < m) :
    cdist a (shift a j) = j := by
  change (((a.val + j) % m) + m - a.val) % m = j
  by_cases h : a.val + j < m
  · rw [Nat.mod_eq_of_lt h]
    have hsum : a.val + j + m - a.val = j + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · have hmod : (a.val + j) % m = a.val + j - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := a.isLt; omega)]
    rw [hmod]
    have hsum : a.val + j - m + m - a.val = j := by omega
    rw [hsum, Nat.mod_eq_of_lt hj]

theorem shift_distance {m : ℕ} (a b : Fin m) : shift a (cdist a b) = b := by
  apply Fin.ext
  change (a.val + ((b.val + m - a.val) % m)) % m = b.val
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : a.val ≤ b.val
  · have hmod : (b.val + m - a.val) % m = b.val - a.val := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      have hsub : b.val + m - a.val - m = b.val - a.val := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt hb]
  · rw [Nat.mod_eq_of_lt (by omega : b.val + m - a.val < m)]
    rw [show a.val + (b.val + m - a.val) = b.val + m by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private theorem sh_eq {G : ℕ} (q : Fin G) {a b : ℕ} (ha : a<G) (hb : b<G) :
    shift q a=shift q b ↔ a=b := by
  constructor
  · intro eq
    have h := congrArg (cdist q) eq
    simpa only [distance_shift q a ha,distance_shift q b hb] using h
  · rintro rfl; rfl

private theorem put_at {G w : ℕ} (m : Image G w 1) (q : Fin G) (i j : ℕ) (hi : i<G) (hj : j<G)
    (v : R w) :
    row (putRow m (shift q i) v) (shift q j) = if j=i then v else row m (shift q j) := by
  by_cases eq : j=i
  · subst j; funext l; simp [row,putRow]
  · funext l; simp [row,putRow,eq,(sh_eq q hj hi).not.mpr eq]

private def block {G w : ℕ} (q : Fin G) (m : Image G w 1) (start : ℕ) (xs : List (R w)) : Image G w 1 :=
  (xs.zipIdx start).foldl (fun mem rd => putRow mem (shift q rd.2) rd.1) m

private theorem block_at {G w : ℕ} (q : Fin G) (m : Image G w 1) (start : ℕ) (xs : List (R w))
    (bound : start+xs.length ≤ G) (j : ℕ) (hj : j<G) :
    row (block q m start xs) (shift q j) =
      if j<start then row m (shift q j) else (xs[j-start]?).getD (row m (shift q j)) := by
  induction xs generalizing m start with
  | nil => simp [block]
  | cons x xs ih =>
    have hs : start<G := by simp at bound; omega
    change row (block q (putRow m (shift q start) x) (start+1) xs) _ = _
    rw [ih _ _ (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bound),put_at _ _ _ _ hs hj]
    rcases lt_trichotomy j start with low | eq | high
    · simp [low,show j<start+1 by omega,low.ne]
    · subst j; simp
    · have sub : j-start=j-(start+1)+1 := by omega
      simp [show ¬j<start+1 by omega,show ¬j<start by omega,high.ne',sub]

private theorem apply_block {G w : ℕ} (q : Fin G) (m : Image G w 1) (a : Answer w) (g : GlobalState w)
    (xs : List (R w)) (n : ℕ) (hn : xs.length≤n) :
    applyPatch q n ⟨a,g,xs.zipIdx.map (fun (r,j) => (j,r))⟩ m = block q m 0 xs := by
  have aux (ys : List (R w)) (mem : Image G w 1) (start : ℕ) (h : start+ys.length≤n) :
      ((ys.zipIdx start).map fun (r,j) => (j,r)).foldl
        (fun s p => if p.1<n then putRow s (shift q p.1) p.2 else s) mem = block q mem start ys := by
    induction ys generalizing mem start with
    | nil => rfl
    | cons y ys ih =>
      have small : start<n := by simp at h; omega
      simp only [List.zipIdx_cons,List.map_cons,List.foldl_cons,if_pos small]
      exact ih _ _ (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h)
  exact aux xs m 0 (by simpa using hn)

def imageFrom {G w : ℕ} (q : Fin G) (xs : List (R w)) : Image G w 1 :=
  fun p => ((xs[cdist q p.1]?).getD (fun _ => (0,0))) p.2

private theorem take_scan {G w : ℕ} (m : Image G w 1) (q : Fin G) (n : ℕ) (bound : n≤G) :
    (scan m q G).take n=scan m q n := by simp [scan,← List.map_take,List.take_range,Nat.min_eq_left bound]

private theorem fill {G w : ℕ} (m : Image G w 1) (q : Fin G) (n : ℕ) (hn : n≤G)
    (xs : List (R w)) (len : xs.length=n) :
    block q m 0 xs = imageFrom q (xs ++ (scan m q G).drop n) := by
  funext p
  let j := cdist q p.1
  have lt : j<G := distance_lt .. 
  have value := block_at q m 0 xs (by omega) j lt
  have eq : shift q j=p.1 := shift_distance q p.1
  rw [eq] at value
  change row (block q m 0 xs) p.1 p.2 = _
  rw [value]
  simp only [Nat.not_lt_zero,if_false,Nat.sub_zero,imageFrom]
  change (xs[j]?).getD _ p.2 = ((xs++_)[j]?).getD _ p.2
  by_cases inside : j<n
  · have idx : j<xs.length := by omega
    rw [List.getElem?_append_left idx,List.getElem?_eq_getElem idx]; rfl
  · have idx : xs.length≤j := by omega
    rw [List.getElem?_append_right idx,List.getElem?_eq_none (by omega : xs.length ≤ j),
      List.getElem?_drop,len,show n+(j-n)=j by omega]
    simp [scan,lt,eq,row]

private theorem home_value {G w : ℕ} [NeZero G] (k : Key w) (ω : Omega w) :
    (homeObservation G k).eval ω = (canonical G (ω (0,k))).val := by
  change min _ _ = min _ _
  rw [min_comm]; rfl

noncomputable def fingerprint {w : ℕ} (F : ℕ) (ω : Omega w) (k : Key w) := (hashObservation F k).eval ω

noncomputable def cpu {G w : ℕ} [NeZero G] (code : Codebook w) (Q K F : ℕ) (base : ℕ → ℕ)
    (op : Op w) (ω : Omega w) (g : GlobalState w) :=
  let q := canonical G (ω (0,opKey op))
  instructions code Q G K base op g q.val (fingerprint F ω (opKey op))

/-- A full-image calculation and the actual bounded prefix pass have the same
answer, new globals, and new image. The maximum requested offset controls
the complete physical footprint. -/
theorem execute {G w : ℕ} [NeZero G] (code : Codebook w) (Q K F cap : ℕ) (base : ℕ → ℕ)
    (op : Op w) (ω : Omega w) (m : Image G w 1) (g : GlobalState w) (res : Result w (Answer w × List BackupLevels.Level))
    (ok : (cpu (G:=G) code Q K F base op ω g).exec (scan m (canonical G (ω (0,opKey op))) G)=some res) :
    let q := canonical G (ω (0,opKey op))
    let P := compile F (action code Q G K base)
    let a := (P.ordinary op g).eval cap ω m
    a.answer=res.value.1 ∧ a.glob=(BackupLevels.serialize res.value.2).take cap ∧
      a.mem=imageFrom q res.rows ∧ within q res.need a.touched := by
  let q := canonical G (ω (0,opKey op))
  let f := fingerprint F ω (opKey op)
  let work := cpu (G:=G) code Q K F base op ω g
  let act := action code Q G K base op g q.val f
  have full : work.exec (scan m q G)=some res := ok
  have cutoff := (bounded _ _ _ full).1
  have small : res.need≤G := by simpa [scan] using cutoff
  have splitN (n : ℕ) (ng : n≤G) : scan m q n ++ (scan m q G).drop n=scan m q G := by
    rw [←take_scan m q n ng,List.take_append_drop]
  have ready : (act (scan m q res.need)).isSome := by
    have ext : work.exec (scan m q res.need ++ (scan m q G).drop res.need) = some res := by rw [splitN _ small]; exact full
    obtain ⟨b,hit,_⟩ := restrict _ _ _ _ ext (by simp [scan])
    change ((do let o ← work.exec (scan m q res.need)
                return (⟨o.value.1,BackupLevels.serialize o.value.2,o.rows.zipIdx.map fun (rr,j) => (j,rr)⟩:Patch w 1)) : Option (Patch w 1)).isSome
    simp [hit]
  have witness := pass_spec q act g cap ω m G 0 res.need (Nat.zero_le _) (by omega) ready
  obtain ⟨n,_,ncut,p,active,ans,globals,im,cover⟩ := witness
  have ng : n≤G := by omega
  change (do let o ← work.exec (scan m q n)
             return (⟨o.value.1,BackupLevels.serialize o.value.2,o.rows.zipIdx.map fun (rr,j) => (j,rr)⟩:Patch w 1)) = some p at active
  cases hit : work.exec (scan m q n) with
  | none => simp [hit] at active
  | some a =>
    simp [hit] at active; subst p
    have ext := extend work _ ((scan m q G).drop n) _ hit
    rw [splitN n ng,full] at ext
    have equal := Option.some.inj ext
    have l : a.rows.length=n := by simpa [scan] using (bounded _ _ _ hit).2
    have same : ((compile (G:=G) F (action code Q G K base)).ordinary op g).eval cap ω m =
        (pass q act g G []).eval cap ω m := by
      simp only [compile,Program.eval,home_value]
      have rem : (⟨q.val%G,Nat.mod_lt _ (NeZero.pos G)⟩ : Fin G) = q :=
        Fin.ext (Nat.mod_eq_of_lt q.isLt)
      change (pass _ act g G []).eval cap ω m=_
      rw [rem]
    dsimp only
    rw [same]
    refine ⟨ans.trans (congrArg (fun z => z.value.1) equal.symm),?_,?_,?_⟩
    · rw [equal]; exact globals
    · simp only [scan,List.range_zero,List.map_nil] at im
      rw [im,apply_block _ _ _ _ _ _ l.le,fill m q n ng _ l,equal]
    · intro y hy
      obtain ⟨j,hj,hy⟩ := cover y hy
      exact ⟨j,by omega,hy⟩

end CatalanHashing.Dynamic.BufferExecution

namespace CatalanHashing.Dynamic.BufferExecution
open ThreeLaneBuffer WindowRouting WindowCharges WindowKernels ForwardBuffer BufferAction BufferPass

theorem inspect_full {G w : ℕ} [NeZero G] (code : Codebook w) (Q K F : ℕ) (base : ℕ → ℕ)
    (k : Key w) (ω : Omega w) (m : Image G w 1) (g : GlobalState w) (res : Result w (Answer w × List BackupLevels.Level))
    (ok : (cpu (G:=G) code Q K F base (.query k) ω g).exec (scan m (canonical G (ω (0,k))) G)=some res)
    (n : ℕ) (hn : n≤G) :
    let q := canonical G (ω (0,k))
    let out := ((compile (G:=G) F (action code Q G K base)).inspect k g q.val (scan m q n)).eval ω
    (∀ a, out=some a → a=res.value.1) ∧ (res.need≤n → out.isSome) ∧ (n=G → out.isSome) := by
  let q := canonical G (ω (0,k))
  let prog := cpu (G:=G) code Q K F base (.query k) ω g
  let value := (prog.exec (scan m q n)).map (fun r => r.value.1)
  have full : prog.exec (scan m q G)=some res := ok
  have splitN : scan m q n ++ (scan m q G).drop n = scan m q G := by
    rw [←take_scan m q n hn,List.take_append_drop]
  have lim : res.need≤G := by simpa [scan] using (bounded _ _ _ full).1
  have complete (h : res.need≤n) : value.isSome := by
    have ext := full
    rw [←splitN] at ext
    obtain ⟨b,hit,_⟩ := restrict _ _ _ _ ext (by simpa [scan] using h)
    simp [value,hit]
  have same : ((compile (G:=G) F (action code Q G K base)).inspect k g q.val (scan m q n)).eval ω = value := by
    dsimp only [compile,Draw.eval,action,value]
    change (Option.map Patch.answer (do let r ← prog.exec (scan m q n)
                                        return (⟨r.value.1,BackupLevels.serialize r.value.2,r.rows.zipIdx.map fun (rr,j)=>(j,rr)⟩:Patch w 1))) = _
    cases prog.exec (scan m q n) <;> rfl
  dsimp only; rw [same]
  refine ⟨?_,complete,fun eq => complete (eq ▸ lim)⟩
  intro a ha
  cases hp : prog.exec (scan m q n) with
  | none => simp [value,hp] at ha
  | some v =>
    have ext := extend prog _ ((scan m q G).drop n) _ hp
    rw [splitN,full] at ext
    simp [value,hp] at ha
    rw [Option.some.inj ext,←ha]

end CatalanHashing.Dynamic.BufferExecution

namespace CatalanHashing.Dynamic.LowLoadTrace
open ThreeLaneBuffer WindowRouting WindowCharges BufferAction BufferPass BufferExecution
open scoped Classical

/-- Only an indexed set of surviving symbols is needed to recover a padded copy. -/
def GoodCode {w : ℕ} (code : Codebook w) : Prop :=
  ∀ (s : ℕ), 2*s ≤ 2^w → ∀ (v : Fin s → Word w) (obs : Fin (2*s) → Option (Word w)),
    (∀ j a, obs j=some a → a=code.encode s v j) →
    s ≤ (Finset.univ.filter (fun j => (obs j).isSome)).card → code.decode s obs=some v

def DepthBudget (δ C : ℝ) (base : ℕ → ℕ) : Prop :=
  (∀ I : Finset ℕ, ∑ i ∈ I, (1:ℝ)/2^(base i) ≤ 1/8) ∧
  ∀ s : ℕ, 1 ≤ s → (2:ℝ)^(base (Nat.log 2 s)) ≤ C*(logC s)^(1+δ)

def fieldRadix (N : ℕ) := N^4+N+4

abbrev Snap (G w : ℕ) := Image G w 1 × GlobalState w
abbrev Reply (w : ℕ) := Result w (Answer w × List BackupLevels.Level)

noncomputable def run {G w : ℕ} [NeZero G] (code : Codebook w) (N K : ℕ) (base : ℕ → ℕ)
    (op : Op w) (ω : Omega w) (p : Snap G w) : Option (Reply w) :=
  (cpu (G:=G) code (fieldRadix N) K (N^4) base op ω p.2).exec (scan p.1 (canonical G (ω (0,opKey op))) G)

/-- Reference execution using all rows. Its cost statistic is the greatest
relative address needed by the instructions, plus one for a nonempty footprint. -/
noncomputable def runBefore {G w : ℕ} [NeZero G] (code : Codebook w) (N K T : ℕ) (base : ℕ → ℕ)
    (ω : Omega w) (σ : List (Op w)) : ℕ → Snap G w
  | 0 => (zero G w 1,[])
  | i+1 =>
    let p := runBefore code N K T base ω σ i
    match σ[i]? with
    | none => p
    | some op =>
      if rebuildEpoch T σ i = rebuildEpoch T σ (i+1) then
        match run code N K base op ω p with
        | none => p
        | some res => (imageFrom (canonical G (ω (0,opKey op))) res.rows,
            (BackupLevels.serialize res.value.2).take (globalAllowance N 8))
      else (zero G w 1,[])

noncomputable def fullSpan {G w : ℕ} [NeZero G] (code : Codebook w) (N K T : ℕ) (base : ℕ → ℕ)
    (σ : List (Op w)) (i : Fin σ.length) (ω : Omega w) : ℕ :=
  ((run code N K base σ[i] ω (runBefore (G:=G) code N K T base ω σ i)).map Result.need).getD G

/-- Totality at all complete query/deletion passes, exact answers in the
insertion dictionary, and a completed pass at every ordinary update. -/
noncomputable def fullAt {G w : ℕ} [NeZero G] (code : Codebook w) (N K T : ℕ) (base : ℕ → ℕ)
    (σ : List (Op w)) (ω : Omega w) (i : Fin σ.length) : Prop :=
  let p := runBefore (G:=G) code N K T base ω σ i
  let r := stateAt T σ i
  (∀ k : Key w, ∃ a, run code N K base (.query k) ω p=some a ∧ a.value.1=r.inserted k) ∧
    (∀ k : Key w, σ[i]=.delete k → ∃ a, run code N K base (.delete k) ω p=some a ∧ a.value.1=r.inserted k) ∧
    (i ∈ ordinaryIndices T σ → (run code N K base σ[i] ω p).isSome)

noncomputable def machine {G w : ℕ} [NeZero G] (code : Codebook w) (N K : ℕ) (base : ℕ → ℕ) : Buffer G w 1 :=
  ForwardBuffer.compile (N^4) (action code (fieldRadix N) G K base)

theorem equivalent {G w : ℕ} [NeZero G] (code : Codebook w) (N K T : ℕ) (base : ℕ → ℕ)
    (ω : Omega w) (σ : List (Op w)) (h : ∀ i : Fin σ.length, fullAt (G:=G) code N K T base σ ω i)
    (i : ℕ) (hi : i≤σ.length) :
    (machine (G:=G) code N K base).before T (globalAllowance N 8) ω σ i =
      runBefore (G:=G) code N K T base ω σ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have lt : i<σ.length := by omega
    let ix : Fin σ.length := ⟨i,lt⟩
    let p := runBefore (G:=G) code N K T base ω σ i
    simp only [Buffer.before,runBefore,List.getElem?_eq_getElem lt,ih lt.le]
    split
    next same =>
      have ordinary : ix ∈ ordinaryIndices T σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩
      obtain ⟨out,ok⟩ := Option.isSome_iff_exists.mp ((h ix).2.2 ordinary)
      have result := execute code (fieldRadix N) K (N^4) (globalAllowance N 8) base σ[ix] ω p.1 p.2 out ok
      change (_,_) = match run code N K base σ[ix] ω p with | none => _ | some r => _
      rw [ok]; exact Prod.ext result.2.2.1 result.2.1
    next => rfl

theorem native_correct {G w : ℕ} [NeZero G] (code : Codebook w) (N K T : ℕ) (base : ℕ → ℕ)
    (ω : Omega w) (σ : List (Op w)) (h : ∀ i : Fin σ.length, fullAt (G:=G) code N K T base σ ω i)
    (i : Fin σ.length) : nativeAt (machine (G:=G) code N K base) T (globalAllowance N 8) σ ω i := by
  unfold nativeAt
  rw [equivalent _ _ _ _ _ _ _ h _ i.isLt.le]
  let p := runBefore (G:=G) code N K T base ω σ i
  constructor
  · intro k
    dsimp only
    intro n leG
    obtain ⟨r,hr,ans⟩ := (h i).1 k
    have reads := inspect_full code (fieldRadix N) K (N^4) base k ω p.1 p.2 r hr n leG
    exact ⟨fun a hd => (reads.1 a hd).trans ans,reads.2.2⟩
  · intro k eq
    obtain ⟨r,hr,ans⟩ := (h i).2.1 k eq
    exact (execute code (fieldRadix N) K (N^4) (globalAllowance N 8) base (.delete k) ω p.1 p.2 r hr).1.trans ans

theorem native_cost {G w : ℕ} [NeZero G] (code : Codebook w) (N K T : ℕ) (base : ℕ → ℕ)
    (ω : Omega w) (σ : List (Op w)) (h : ∀ i : Fin σ.length, fullAt (G:=G) code N K T base σ ω i)
    (i : Fin σ.length) (ordinary : i ∈ ordinaryIndices T σ) :
    let D := fullSpan (G:=G) code N K T base σ i ω
    nativeCost (machine (G:=G) code N K base) T (globalAllowance N 8) σ ω i D D := by
  let p := runBefore (G:=G) code N K T base ω σ i
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp ((h i).2.2 ordinary)
  have d : fullSpan (G:=G) code N K T base σ i ω = r.need := by simp only [fullSpan,hr,Option.map_some,Option.getD_some]
  dsimp only; rw [d]
  unfold nativeCost
  rw [equivalent _ _ _ _ _ _ _ h _ i.isLt.le]
  have exec := execute code (fieldRadix N) K (N^4) (globalAllowance N 8) base σ[i] ω p.1 p.2 r hr
  refine ⟨exec.2.2.2,?_⟩
  intro eq n leG beyond
  let k := opKey σ[i]
  have hq : run code N K base (.query k) ω p=some r := by
    change σ[i]=.query k at eq
    rw [←eq]; exact hr
  exact (inspect_full code (fieldRadix N) K (N^4) base k ω p.1 p.2 r hq n leG).2.1 beyond.le

end CatalanHashing.Dynamic.LowLoadTrace


