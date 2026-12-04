-- Prove2me | Definitions.hex_f5.hex_d7.Def_CatalanHashing_Dynamic_ExactLookupMachine
-- name    : CatalanHashing_Dynamic_ExactLookupMachine
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T16:23:59.681435+00:00
-- url     : https://prove2.me/theorems/f5d7fbbb-1fe5-56dd-9646-dc4143dc6727
-- title:
--   Three-lane machine with exact validation of recovered backup words
-- statement:
--   The lookup instruction reads a candidate's padded primary words or its exact backup words, compares the full stored key, and then executes deletion or restoration when required. A successful backup read supplies bytes to the same continuation as a primary read. This definition reuses the permanent directory, erasure code, allocator, and store instruction of LowLoadMachine. It supplies the corrected ordinary program, prefix inspection, full-image reference evaluator, and proofs transferring reference answers and scan bounds to the physical three-lane interface.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing, §§5–6 and Appendix C. https://arxiv.org/html/2611.05235v1#A3

import Definitions.hex_ba.hex_e7.Def_CatalanHashing_Dynamic_LowLoadMachine
namespace CatalanHashing.Dynamic.ExactLookup
open BufferAction BackupLevels BufferWords ForwardBuffer BufferPass
noncomputable section

/-- Read the candidate's bytes. The caller validates the key and performs its
operation on the decoded or backed-up bytes through the same continuation. -/
def readWords {w : ℕ} (Q G K t id cls : ℕ) (ls : List Level) (primary : Option (List (Word w))) : M w (Option (List (Word w))) :=
  match primary with
  | some xs => pure (some xs)
  | none => do
    let loc ← findCopy Q G K t id cls ls
    match loc with
    | none => pure none
    | some c => return some (←getCopy G t c)

def checkedLookup {w : ℕ} (code : Codebook w) (Q G K t : ℕ) (levels : List Level)
    (k : Key w) (deleting : Bool) : List (ℕ × Record) → M w (Answer w)
  | [] => pure none
  | (d,r)::rs => do
    if r.live then
      let id := (t+d)%G
      let fromPrimary ← recoverPrimary code Q id r.cls r.extent
      let words ← readWords Q G K t id r.cls levels fromPrimary
      if let some xs := words then
        if xs.take r.keyLength=k.val then
          if deleting then
            setHeaders Q d fun h => {h with entry:=some {r with live:=false}}
          else if fromPrimary.isNone then
            let finish ← required (←inflate code Q G id r.cls xs)
            setHeaders Q d fun h => {h with entry:=some {r with extent:=finish}}
          return some ((xs.drop r.keyLength).take r.valueLength)
    checkedLookup code Q G K t levels k deleting rs

def checkedInstructions {w : ℕ} (code : Codebook w) (Q G K : ℕ) (base : ℕ → ℕ) (op : Op w)
    (g : GlobalState w) (t fp : ℕ) : M w (Answer w × List Level) := do
      let levels := parse g
      let dir ← directory Q fp G 0
      match op with
      | .query k => return (←checkedLookup code Q G K t levels k false dir.records,levels)
      | .delete k => return (←checkedLookup code Q G K t levels k true dir.records,levels)
      | .insert k v => return (none,←store code Q G K t fp base levels dir k v)
def checkedAction {w : ℕ} (code : Codebook w) (Q G K : ℕ) (base : ℕ → ℕ) : Action w 1 :=
  fun op g t fp seen => do
    let report ← (checkedInstructions code Q G K base op g t fp).exec seen
    return ⟨report.value.1,serialize report.value.2,report.rows.zipIdx.map fun (r,j) => (j,r)⟩


end
open ThreeLaneBuffer WindowRouting WindowCharges WindowKernels BufferExecution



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


noncomputable def checkedCpu {G w : ℕ} [NeZero G] (code : Codebook w) (Q K F : ℕ) (base : ℕ → ℕ)
    (op : Op w) (ω : Omega w) (g : GlobalState w) :=
  let q := canonical G (ω (0,opKey op))
  checkedInstructions code Q G K base op g q.val (fingerprint F ω (opKey op))

/-- A full-image calculation and the actual bounded prefix pass have the same
answer, new globals, and new image. The maximum requested offset controls
the complete physical footprint. -/
theorem checkedExecute {G w : ℕ} [NeZero G] (code : Codebook w) (Q K F cap : ℕ) (base : ℕ → ℕ)
    (op : Op w) (ω : Omega w) (m : Image G w 1) (g : GlobalState w) (res : Result w (Answer w × List BackupLevels.Level))
    (ok : (checkedCpu (G:=G) code Q K F base op ω g).exec (scan m (canonical G (ω (0,opKey op))) G)=some res) :
    let q := canonical G (ω (0,opKey op))
    let P := compile F (checkedAction code Q G K base)
    let a := (P.ordinary op g).eval cap ω m
    a.answer=res.value.1 ∧ a.glob=(BackupLevels.serialize res.value.2).take cap ∧
      a.mem=imageFrom q res.rows ∧ within q res.need a.touched := by
  let q := canonical G (ω (0,opKey op))
  let f := fingerprint F ω (opKey op)
  let work := checkedCpu (G:=G) code Q K F base op ω g
  let act := checkedAction code Q G K base op g q.val f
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
    have same : ((compile (G:=G) F (checkedAction code Q G K base)).ordinary op g).eval cap ω m =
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


open ThreeLaneBuffer WindowRouting WindowCharges WindowKernels ForwardBuffer BufferAction BufferPass

theorem checkedInspect {G w : ℕ} [NeZero G] (code : Codebook w) (Q K F : ℕ) (base : ℕ → ℕ)
    (k : Key w) (ω : Omega w) (m : Image G w 1) (g : GlobalState w) (res : Result w (Answer w × List BackupLevels.Level))
    (ok : (checkedCpu (G:=G) code Q K F base (.query k) ω g).exec (scan m (canonical G (ω (0,k))) G)=some res)
    (n : ℕ) (hn : n≤G) :
    let q := canonical G (ω (0,k))
    let out := ((compile (G:=G) F (checkedAction code Q G K base)).inspect k g q.val (scan m q n)).eval ω
    (∀ a, out=some a → a=res.value.1) ∧ (res.need≤n → out.isSome) ∧ (n=G → out.isSome) := by
  let q := canonical G (ω (0,k))
  let prog := checkedCpu (G:=G) code Q K F base (.query k) ω g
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
  have same : ((compile (G:=G) F (checkedAction code Q G K base)).inspect k g q.val (scan m q n)).eval ω = value := by
    dsimp only [compile,Draw.eval,checkedAction,value]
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


open LowLoadTrace
open scoped Classical
noncomputable def runExact {G w : ℕ} [NeZero G] (code : Codebook w) (N K : ℕ) (base : ℕ → ℕ)
    (op : Op w) (ω : Omega w) (p : Snap G w) : Option (Reply w) :=
  (checkedCpu (G:=G) code (fieldRadix N) K (N^4) base op ω p.2).exec (scan p.1 (canonical G (ω (0,opKey op))) G)

/-- Reference execution using all rows. Its cost statistic is the greatest
relative address needed by the instructions, plus one for a nonempty footprint. -/
noncomputable def beforeExact {G w : ℕ} [NeZero G] (code : Codebook w) (N K T : ℕ) (base : ℕ → ℕ)
    (ω : Omega w) (σ : List (Op w)) : ℕ → Snap G w
  | 0 => (zero G w 1,[])
  | i+1 =>
    let p := beforeExact code N K T base ω σ i
    match σ[i]? with
    | none => p
    | some op =>
      if rebuildEpoch T σ i = rebuildEpoch T σ (i+1) then
        match runExact code N K base op ω p with
        | none => p
        | some res => (imageFrom (canonical G (ω (0,opKey op))) res.rows,
            (BackupLevels.serialize res.value.2).take (globalAllowance N 8))
      else (zero G w 1,[])

noncomputable def spanExact {G w : ℕ} [NeZero G] (code : Codebook w) (N K T : ℕ) (base : ℕ → ℕ)
    (σ : List (Op w)) (i : Fin σ.length) (ω : Omega w) : ℕ :=
  ((runExact code N K base σ[i] ω (beforeExact (G:=G) code N K T base ω σ i)).map Result.need).getD G

/-- Totality at all complete query/deletion passes, exact answers in the
insertion dictionary, and a completed pass at every ordinary update. -/
noncomputable def validExact {G w : ℕ} [NeZero G] (code : Codebook w) (N K T : ℕ) (base : ℕ → ℕ)
    (σ : List (Op w)) (ω : Omega w) (i : Fin σ.length) : Prop :=
  let p := beforeExact (G:=G) code N K T base ω σ i
  let r := stateAt T σ i
  (∀ k : Key w, ∃ a, runExact code N K base (.query k) ω p=some a ∧ a.value.1=r.inserted k) ∧
    (∀ k : Key w, σ[i]=.delete k → ∃ a, runExact code N K base (.delete k) ω p=some a ∧ a.value.1=r.inserted k) ∧
    (i ∈ ordinaryIndices T σ → (runExact code N K base σ[i] ω p).isSome)

noncomputable def machineExact {G w : ℕ} [NeZero G] (code : Codebook w) (N K : ℕ) (base : ℕ → ℕ) : Buffer G w 1 :=
  ForwardBuffer.compile (N^4) (checkedAction code (fieldRadix N) G K base)

theorem referenceExact {G w : ℕ} [NeZero G] (code : Codebook w) (N K T : ℕ) (base : ℕ → ℕ)
    (ω : Omega w) (σ : List (Op w)) (h : ∀ i : Fin σ.length, validExact (G:=G) code N K T base σ ω i)
    (i : ℕ) (hi : i≤σ.length) :
    (machineExact (G:=G) code N K base).before T (globalAllowance N 8) ω σ i =
      beforeExact (G:=G) code N K T base ω σ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have lt : i<σ.length := by omega
    let ix : Fin σ.length := ⟨i,lt⟩
    let p := beforeExact (G:=G) code N K T base ω σ i
    simp only [Buffer.before,beforeExact,List.getElem?_eq_getElem lt,ih lt.le]
    split
    next same =>
      have ordinary : ix ∈ ordinaryIndices T σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩
      obtain ⟨out,ok⟩ := Option.isSome_iff_exists.mp ((h ix).2.2 ordinary)
      have result := checkedExecute code (fieldRadix N) K (N^4) (globalAllowance N 8) base σ[ix] ω p.1 p.2 out ok
      change (_,_) = match runExact code N K base σ[ix] ω p with | none => _ | some r => _
      rw [ok]; exact Prod.ext result.2.2.1 result.2.1
    next => rfl

theorem correctExact {G w : ℕ} [NeZero G] (code : Codebook w) (N K T : ℕ) (base : ℕ → ℕ)
    (ω : Omega w) (σ : List (Op w)) (h : ∀ i : Fin σ.length, validExact (G:=G) code N K T base σ ω i)
    (i : Fin σ.length) : nativeAt (machineExact (G:=G) code N K base) T (globalAllowance N 8) σ ω i := by
  unfold nativeAt
  rw [referenceExact _ _ _ _ _ _ _ h _ i.isLt.le]
  let p := beforeExact (G:=G) code N K T base ω σ i
  constructor
  · intro k
    dsimp only
    intro n leG
    obtain ⟨r,hr,ans⟩ := (h i).1 k
    have reads := checkedInspect code (fieldRadix N) K (N^4) base k ω p.1 p.2 r hr n leG
    exact ⟨fun a hd => (reads.1 a hd).trans ans,reads.2.2⟩
  · intro k eq
    obtain ⟨r,hr,ans⟩ := (h i).2.1 k eq
    exact (checkedExecute code (fieldRadix N) K (N^4) (globalAllowance N 8) base (.delete k) ω p.1 p.2 r hr).1.trans ans

theorem costExact {G w : ℕ} [NeZero G] (code : Codebook w) (N K T : ℕ) (base : ℕ → ℕ)
    (ω : Omega w) (σ : List (Op w)) (h : ∀ i : Fin σ.length, validExact (G:=G) code N K T base σ ω i)
    (i : Fin σ.length) (ordinary : i ∈ ordinaryIndices T σ) :
    let D := spanExact (G:=G) code N K T base σ i ω
    nativeCost (machineExact (G:=G) code N K base) T (globalAllowance N 8) σ ω i D D := by
  let p := beforeExact (G:=G) code N K T base ω σ i
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp ((h i).2.2 ordinary)
  have d : spanExact (G:=G) code N K T base σ i ω = r.need := by simp only [spanExact,hr,Option.map_some,Option.getD_some]
  dsimp only; rw [d]
  unfold nativeCost
  rw [referenceExact _ _ _ _ _ _ _ h _ i.isLt.le]
  have exec := checkedExecute code (fieldRadix N) K (N^4) (globalAllowance N 8) base σ[i] ω p.1 p.2 r hr
  refine ⟨exec.2.2.2,?_⟩
  intro eq n leG beyond
  let k := opKey σ[i]
  have hq : runExact code N K base (.query k) ω p=some r := by
    change σ[i]=.query k at eq
    rw [←eq]; exact hr
  exact (checkedInspect code (fieldRadix N) K (N^4) base k ω p.1 p.2 r hq n leG).2.1 beyond.le


end CatalanHashing.Dynamic.ExactLookup


