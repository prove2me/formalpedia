-- Prove2me | solution 1 for MixedORAM.PublicRead.theorem_A_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:02.759216+00:00
-- url     : https://prove2.me/submissions/18c9a57e-bc91-4036-a1a1-5cc3d77c0b3b

import Definitions.hex_3b.hex_d4.Def_KarpLiptonOM_Circuit_eval
import Definitions.hex_32.hex_82.Def_MixedORAM_PublicRead_CompPrivacy
import Definitions.hex_ef.hex_92.Def_MixedORAM_PublicRead_Epochs
import Mathlib
import Definitions.hex_69.hex_36.Def_MixedORAM_PublicRead_Frontier
import Definitions.hex_ab.hex_08.Def_LaconicBarrier_PolyTimeOn
import Definitions.hex_79.hex_12.Def_MixedORAM_PublicRead_Model
import Definitions.hex_eb.hex_ea.Def_MixedORAM_PublicRead_RandomAccessCode
import Definitions.hex_bd.hex_79.Def_MixedORAM_PublicRead_Workload

/- CrossingCircuitCompiler -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

/-- A Boolean formula whose leaves name existing wires. -/
inductive Expr
  | lit (b : Bool)
  | wire (i : ℕ)
  | neg (p : Expr)
  | conj (p q : Expr)
  | disj (p q : Expr)

def Expr.eval (v : List Bool) : Expr → Bool
  | .lit b => b
  | .wire i => v.getD i false
  | .neg p => !(p.eval v)
  | .conj p q => p.eval v && q.eval v
  | .disj p q => p.eval v || q.eval v

def Expr.cost : Expr → ℕ
  | .lit _ | .wire _ => 1
  | .neg p => p.cost+1
  | .conj p q | .disj p q => p.cost+q.cost+1

def Expr.Valid (n : ℕ) : Expr → Prop
  | .wire i => i<n
  | .lit _ => True
  | .neg p => p.Valid n
  | .conj p q | .disj p q => p.Valid n ∧ q.Valid n

/-- Compile a formula using its starting wire count. Every formula emits
at least one gate; its last gate holds the result. -/
def Expr.emit (p : Expr) (n : ℕ) : List Gate := match p with
  | .lit b => [.const b]
  | .wire i => [.and i i]
  | .neg u => u.emit n ++ [.not (n+u.cost-1)]
  | .conj u v => u.emit n ++ v.emit (n+u.cost) ++ [.and (n+u.cost-1) (n+u.cost+v.cost-1)]
  | .disj u v => u.emit n ++ v.emit (n+u.cost) ++ [.or (n+u.cost-1) (n+u.cost+v.cost-1)]

private def step (v : List Bool) (g : Gate) := v ++ [match g with
  | .const b => b
  | .not i => !(v.getD i false)
  | .and i j => v.getD i false && v.getD j false
  | .or i j => v.getD i false || v.getD j false]

private def Ordered (n : ℕ) (gs : List Gate) :=
  ∀ (j : ℕ) (hj : j<gs.length), ∀ i∈gs[j].refs, i<n+j

private theorem ordered_append {n : ℕ} {x y : List Gate} (hx : Ordered n x) (hy : Ordered (n+x.length) y) :
    Ordered n (x++y) := by
  intro j hj i hi
  by_cases h : j<x.length
  · rw [List.getElem_append_left h] at hi; exact hx j h i hi
  · rw [List.getElem_append_right (by omega : x.length≤j)] at hi
    simp only [List.length_append] at hj
    have := hy (j-x.length) (by omega) i hi; omega

private theorem ordered_one {n : ℕ} {g : Gate} (h : ∀ i∈g.refs, i<n) : Ordered n [g] := by
  intro j hj i hi
  have : j=0 := by simpa using hj
  subst j; exact h i hi

theorem Expr.emit_length (p : Expr) (n : ℕ) : (p.emit n).length=p.cost := by
  induction p generalizing n <;> simp [emit,cost, Nat.add_assoc, *]

private theorem Expr.cost_pos (p : Expr) : 0<p.cost := by cases p <;> simp [cost]

private theorem Expr.mono {n m : ℕ} (p : Expr) (h : n ≤ m) (v : p.Valid n) : p.Valid m := by
  induction p with
  | wire i => exact Nat.lt_of_lt_of_le v h
  | lit b => trivial
  | neg p ih => exact ih v
  | conj p q ih jh | disj p q ih jh => exact ⟨ih v.1,jh v.2⟩

theorem Expr.emit_ordered (p : Expr) (n : ℕ) (ok : p.Valid n) : Ordered n (p.emit n) := by
  induction p generalizing n with
  | lit b => apply ordered_one; simp [Gate.refs]
  | wire i => apply ordered_one; simpa [Gate.refs,Valid] using ok
  | neg p ih =>
    apply ordered_append (ih n ok); apply ordered_one
    simp [Gate.refs,emit_length]; have := p.cost_pos; omega
  | conj p q ih jh | disj p q ih jh =>
    apply ordered_append
    · apply ordered_append (ih n ok.1)
      rw [emit_length]; exact jh _ (q.mono (by omega) ok.2)
    · apply ordered_one; simp [Gate.refs,emit_length]
      have := p.cost_pos; have := q.cost_pos; omega

private theorem stable (p : Expr) (v extra : List Bool) (h : p.Valid v.length) :
    p.eval (v++extra)=p.eval v := by
  induction p with
  | wire i => simp [Expr.eval,List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  | lit b => rfl
  | neg p ih => exact congrArg (!·) (ih h)
  | conj _ _ ih jh | disj _ _ ih jh => simp [Expr.eval,ih h.1,jh h.2]

/-- Appending gates preserves every previous wire and writes the formula's
value at the last wire. -/
private theorem meaning (p : Expr) (v : List Bool) (h : p.Valid v.length) :
    ∃ mid : List Bool, mid.length+1=p.cost ∧
      (p.emit v.length).foldl step v = v++mid++[p.eval v] := by
  induction p generalizing v with
  | lit b => exact ⟨[],rfl,by simp [Expr.emit,Expr.eval,step]⟩
  | wire i => exact ⟨[],rfl,by simp [Expr.emit,Expr.eval,step]⟩
  | neg p ih =>
    obtain ⟨xs,hx,eq⟩ := ih v h
    refine ⟨xs++[p.eval v],by simp [Expr.cost,hx],?_⟩
    simp only [Expr.emit,List.foldl_append,eq,List.foldl_cons,List.foldl_nil,step,Expr.eval]
    rw [show v.length+p.cost-1=(v++xs).length by simp; omega]
    simp [List.getD_eq_getElem?_getD,List.append_assoc]
  | conj p q ih jh | disj p q ih jh =>
    obtain ⟨xs,hx,eq⟩ := ih v h.1
    let v' := v++xs++[p.eval v]
    have len : v'.length=v.length+p.cost := by simp [v'] <;> omega
    have inc : v.length≤v'.length := by omega
    obtain ⟨ys,hy,ey⟩ := jh v' (q.mono inc h.2)
    have st : q.eval v'=q.eval v := by simpa [v',List.append_assoc] using stable q v (xs++[p.eval v]) h.2
    let ys' := xs++[p.eval v]++ys++[q.eval v]
    refine ⟨ys',by simp [ys',Expr.cost]; omega,?_⟩
    simp only [Expr.emit,List.foldl_append,eq,← len,ey,st,List.foldl_cons,List.foldl_nil,step,Expr.eval]
    have idx : v.length+p.cost-1=(v++xs).length := by simp; omega
    have idy : v'.length+q.cost-1=(v'++ys).length := by simp; omega
    simp only [← len] at idx
    rw [idx,idy]
    have first : (v'++ys++[q.eval v]).getD (v++xs).length false=p.eval v := by
      rw [List.getD_append _ _ _ _ (by simp [v'] <;> omega),List.getD_append _ _ _ _ (by simp [v'])]
      simp [v',List.getD_eq_getElem?_getD]
    have last : (v'++ys++[q.eval v]).getD (v'++ys).length false=q.eval v := by
      simp [List.getD_eq_getElem?_getD]
    rw [show (q.emit v'.length).foldl step (v++xs++[p.eval v]) = v'++ys++[q.eval v] by simpa only [st] using ey,first,last]
    simp [ys',v',List.append_assoc]

def Expr.rename (f : ℕ → ℕ) : Expr → Expr
  | .lit b => .lit b
  | .wire i => .wire (f i)
  | .neg p => .neg (p.rename f)
  | .conj p q => .conj (p.rename f) (q.rename f)
  | .disj p q => .disj (p.rename f) (q.rename f)

private theorem rename_cost (p : Expr) (f : ℕ → ℕ) : (p.rename f).cost=p.cost := by
  induction p <;> simp [Expr.rename,Expr.cost, *]

private theorem rename_valid (p : Expr) {n m : ℕ} (f : ℕ → ℕ) (h : p.Valid n)
    (ok : ∀ i<n, f i < m) : (p.rename f).Valid m := by
  induction p with
  | lit b => trivial
  | wire i => exact ok i h
  | neg p ih => exact ih h
  | conj p q ih jh | disj p q ih jh => exact ⟨ih h.1,jh h.2⟩

private theorem rename_eval (p : Expr) (f : ℕ → ℕ) (v w : List Bool) (h : p.Valid v.length)
    (ok : ∀ i<v.length, w.getD (f i) false=v.getD i false) :
    (p.rename f).eval w=p.eval v := by
  induction p with
  | lit b => rfl
  | wire i => exact ok i h
  | neg p ih => exact congrArg (!·) (ih h)
  | conj p q ih jh | disj p q ih jh => simp [Expr.eval,Expr.rename,ih h.1,jh h.2]

def rowsEval (v : List Bool) (rows : List Expr) := rows.foldl (fun u p => u++[p.eval u]) v

def rowsValid (n : ℕ) (rows : List Expr) := ∀ i (h : i<rows.length), rows[i].Valid (n+i)

private theorem length_run (gs : List Gate) (v : List Bool) :
    (gs.foldl step v).length=v.length+gs.length := by
  induction gs generalizing v with
  | nil => simp
  | cons g gs ih => simp [List.foldl,ih,step]; omega

private theorem compileAux (rows : List Expr) {n m : ℕ} (ok : rowsValid n rows)
    (f : ℕ → ℕ) (bound : ∀ i<n, f i < m) :
    ∃ gs : List Gate, ∃ out : ℕ → ℕ, Ordered m gs ∧ gs.length=(rows.map Expr.cost).sum ∧
      (∀ i<n+rows.length, out i < m+gs.length) ∧
      ∀ (v w : List Bool), v.length=n → w.length=m →
      (∀ i<n, w.getD (f i) false=v.getD i false) → ∀ i<n+rows.length,
        (gs.foldl step w).getD (out i) false=(rowsEval v rows).getD i false := by
  induction rows generalizing n m f with
  | nil =>
    exact ⟨[],f,by simp [Ordered],rfl,by simpa using bound,by
      intro v w hv hw agree; simpa [rowsEval] using agree⟩
  | cons p ps ih =>
    have valid := ok 0 (by simp)
    change p.Valid (n+0) at valid
    let q := p.rename f
    let gs := q.emit m
    have len : gs.length=p.cost := (q.emit_length m).trans (rename_cost ..)
    let loc (i : ℕ) := if i=n then m+p.cost-1 else f i
    have room : ∀ i<n+1, loc i < m+p.cost := by
      intro i hi; dsimp [loc]; split_ifs with h
      · have := p.cost_pos; omega
      · have := bound i (by omega); omega
    have tail : rowsValid (n+1) ps := by
      intro i hi; have hh := ok (i+1) (by simp; omega)
      change (ps[i]).Valid (n+(i+1)) at hh; convert hh using 1 <;> omega
    obtain ⟨rest,out,ord,size,endb,meaning'⟩ := ih tail loc room
    refine ⟨gs++rest,out,ordered_append (q.emit_ordered _ (rename_valid _ _ valid bound)) (by simpa [len] using ord),
      by simp [len,size],by simpa [len,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using endb,?_⟩
    intro v w hv hw agree i hi
    obtain ⟨mid,hmid,hm⟩ := meaning q w (by rw [hw]; exact rename_valid _ _ valid bound)
    have sem := rename_eval p f v w (hv ▸ valid) (by simpa [hv] using agree)
    have eq : gs.foldl step w = w++mid++[p.eval v] := by simpa [gs,q,hw,sem] using hm
    rw [List.foldl_append]
    apply meaning' (v++[p.eval v]) (gs.foldl step w) (by simp [hv]) (by simp [length_run,hw,len]) _ i (by simp at hi; omega)
    intro j hj; by_cases h : j=n
    · subst j; simp only [loc,if_pos rfl,eq]
      have last : m+p.cost-1=(w++mid).length := by rw [rename_cost] at hmid; simp [hw]; omega
      rw [last,← hv]; simp [List.getD_eq_getElem?_getD]
    · have hj' : j<n := by omega
      simp only [loc,if_neg h,eq]
      rw [List.getD_append _ _ _ _ (by simp [hw]; have := bound j hj'; omega),
        List.getD_append _ _ _ _ (hw ▸ bound j hj'),List.getD_append _ _ _ _ (hv ▸ hj')]
      exact agree j hj'

/-- A table of formulas may refer to inputs and any earlier row. Compiling
the table pays the sum of the individual formula sizes, even for shared rows.
One final gate copies the selected logical output. -/
theorem compile_rows (n : ℕ) (rows : List Expr) (ok : rowsValid n rows) (i : ℕ) (hi : i<n+rows.length) :
    ∃ C : Circuit n, C.gates.length=(rows.map Expr.cost).sum+1 ∧
      ∀ v : List Bool, v.length=n → C.eval v = (rowsEval v rows).getD i false := by
  obtain ⟨gs,out,ord,size,bound,sem⟩ := compileAux rows ok id (fun _ h => h)
  let copy := Gate.and (out i) (out i)
  let C : Circuit n := ⟨gs++[copy],ordered_append ord (ordered_one (by simpa [copy,Gate.refs] using bound i hi))⟩
  refine ⟨C,by simp [C,size],?_⟩
  intro v hv
  have eq := sem v v hv hv (fun _ _ => rfl) i hi
  change (((gs++[copy]).foldl step v).drop v.length).getLastD false = _
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,step,copy,Bool.and_self]
  rw [List.drop_append_of_le_length (by rw [length_run]; omega)]
  simpa [step] using eq

/-- Unroll a finite table whose rows refer only to inputs and earlier rows.
The invariant supplies the intended value of every logical wire as a
function of the original input. -/
theorem compile_table (n count limit : ℕ) (row : ℕ → Expr) (value : List Bool → ℕ → Bool)
    (valid : ∀ i<count, (row i).Valid (n+i)) (cost : ∀ i<count, (row i).cost≤limit)
    (inputs : ∀ v : List Bool, v.length=n → ∀ i<n, value v i=v.getD i false)
    (correct : ∀ v : List Bool, v.length=n → ∀ i<count, ∀ w : List Bool, w.length=n+i →
      (∀ j<n+i, w.getD j false=value v j) → (row i).eval w=value v (n+i))
    (j : ℕ) (hj : j<n+count) :
    ∃ C : Circuit n, C.gates.length≤count*limit+1 ∧ ∀ v : List Bool, v.length=n → C.eval v=value v j := by
  let rows (t : ℕ) := (List.range t).map row
  have snoc (i : ℕ) : rows (i+1)=rows i++[row i] := by simp [rows,List.range_succ]
  have len (i : ℕ) : (rows i).length=i := by simp [rows]
  have bound (t : ℕ) (ht : t≤count) : ((rows t).map Expr.cost).sum≤t*limit := by
    induction t with
    | zero => simp [rows]
    | succ t ih =>
      rw [snoc,List.map_append,List.sum_append,Nat.succ_mul]
      simpa using Nat.add_le_add (ih (by omega)) (cost t (by omega))
  have laws (v : List Bool) (hv : v.length=n) (t : ℕ) (ht : t≤count) :
      (rowsEval v (rows t)).length=n+t ∧
      ∀ i<n+t, (rowsEval v (rows t)).getD i false=value v i := by
    induction t with
    | zero => simpa [rows,rowsEval,hv] using (show v.length=n ∧ ∀ i<n, v.getD i false=value v i from
        ⟨hv,fun i hi => (inputs v hv i hi).symm⟩)
    | succ t ih =>
      obtain ⟨ll,agree⟩ := ih (by omega)
      let w := rowsEval v (rows t)
      change w.length=n+t at ll
      have he := correct v hv t (by omega) w ll agree
      rw [snoc]; simp only [rowsEval,List.foldl_append,List.foldl_cons,List.foldl_nil]; change (w++[(row t).eval w]).length=_ ∧ _
      constructor
      · simp only [List.length_append,List.length_singleton,ll]; omega
      · intro i hi; change (w++[_]).getD i false=_
        by_cases h : i<n+t
        · rw [List.getD_append _ _ _ _ (by change i<w.length; omega)]; exact agree i h
        · have eq : i=n+t := by omega
          rw [eq,← ll,List.getD_eq_getElem?_getD,List.getElem?_concat_length]
          change (row t).eval w=value v w.length; rw [ll]; exact he
  have wf : rowsValid n (rows count) := by
    intro i hi
    simpa [rows] using valid i (by simpa [rows] using hi)
  obtain ⟨C,size,output⟩ := compile_rows n (rows count) wf j (by simpa [len] using hj)
  exact ⟨C,by rw [size]; exact Nat.add_le_add_right (bound count le_rfl) 1,
    fun v hv => (output v hv).trans ((laws v hv count le_rfl).2 j hj)⟩

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingCircuitEmbedding -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

private def gateRow (base : ℕ) : Gate → Expr
  | .const b => .lit b
  | .not i => .neg (.wire (base+i))
  | .and i j => .conj (.wire (base+i)) (.wire (base+j))
  | .or i j => .disj (.wire (base+i)) (.wire (base+j))

private def gateVal (v : List Bool) : Gate → Bool
  | .const b => b
  | .not i => !(v.getD i false)
  | .and i j => v.getD i false && v.getD j false
  | .or i j => v.getD i false || v.getD j false

private def gateValues : List Gate → List Bool → List Bool
  | [], _ => []
  | g::gs, v =>
    let b := gateVal v g
    b :: gateValues gs (v++[b])

private theorem len_values (gs : List Gate) (v : List Bool) : (gateValues gs v).length=gs.length := by
  induction gs generalizing v <;> simp [gateValues, *]

private theorem fold_values (gs : List Gate) (v : List Bool) :
    gs.foldl (fun w g => w++[gateVal w g]) v=v++gateValues gs v := by
  induction gs generalizing v with
  | nil => simp [gateValues]
  | cons g gs ih => simp [List.foldl_cons,ih,gateValues,List.append_assoc]

private theorem eval_values {n : ℕ} (C : Circuit n) (v : List Bool) :
    C.eval v=(gateValues C.gates v).getLastD false := by
  change ((C.gates.foldl (fun w g => w++[gateVal w g]) v).drop v.length).getLastD false=_
  rw [fold_values]; simp

private theorem gate_rows (gs : List Gate) (w v : List Bool) :
    rowsEval (w++v) (gs.map (gateRow w.length))=(w++v)++gateValues gs v := by
  have wire (x : List Bool) (i : ℕ) : (w++x).getD (w.length+i) false=x.getD i false := by
    rw [List.getD_append_right _ _ _ _ (by omega)]; simp
  have one (x : List Bool) (g : Gate) : (gateRow w.length g).eval (w++x)=gateVal x g := by
    cases g <;> simp [gateRow,Expr.eval,gateVal,wire,-List.getD_eq_getElem?_getD]
  induction gs generalizing v with
  | nil => simp [rowsEval,gateValues]
  | cons g gs ih =>
    simp only [List.map_cons,rowsEval,List.foldl_cons,one]
    rw [List.append_assoc]
    change rowsEval (w++(v++[gateVal v g])) _=_
    rw [ih]; simp [gateValues,List.append_assoc]

/-- Append a published circuit after any earlier rows. Its inputs occupy
the contiguous block beginning at base. The extra row copies the answer
or emits false for a circuit with no gates. -/
def embeddedRows {n : ℕ} (base : ℕ) (C : Circuit n) : List Expr :=
  C.gates.map (gateRow base) ++
  [if C.gates.isEmpty then .lit false else .wire (base+n+C.gates.length-1)]

theorem embedded_valid {n : ℕ} (base : ℕ) (C : Circuit n) :
    rowsValid (base+n) (embeddedRows base C) := by
  intro j hj
  unfold embeddedRows at hj ⊢
  by_cases h : j < C.gates.length
  · rw [List.getElem_append_left (by simpa using h),List.getElem_map]
    have valid := C.wf j h
    cases eq : C.gates[j] <;> rw [eq] at valid <;> simp_all [Gate.refs,gateRow,Expr.Valid] <;> omega
  · simp only [List.length_append,List.length_map,List.length_singleton] at hj
    obtain rfl : j=C.gates.length := by omega
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_map,Nat.sub_self,List.getElem_cons_zero]
    split
    · trivial
    · change base+n+C.gates.length-1 < base+n+C.gates.length
      have : 0 < C.gates.length := by cases eq : C.gates <;> simp_all
      omega

theorem embedded_size {n : ℕ} (base : ℕ) (C : Circuit n) :
    (embeddedRows base C).length=C.gates.length+1 ∧
    ((embeddedRows base C).map Expr.cost).sum≤3*C.gates.length+1 := by
  have cost (gs : List Gate) : ((gs.map (gateRow base)).map Expr.cost).sum≤3*gs.length := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      cases g <;> simp only [gateRow,Expr.cost] <;> omega
  constructor
  · simp [embeddedRows]
  · have bound := cost C.gates
    unfold embeddedRows
    rw [List.map_append,List.sum_append]
    split <;> simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost] <;> omega

theorem embedded_eval {n : ℕ} (C : Circuit n) (w x : List Bool) (len : x.length=n) :
    ∃ out : List Bool, out.length=C.gates.length ∧
      rowsEval (w++x) (embeddedRows w.length C)=(w++x)++out++[C.eval x] := by
  let out := gateValues C.gates x
  have size : out.length=C.gates.length := len_values .. 
  refine ⟨out,size,?_⟩
  unfold embeddedRows
  simp only [rowsEval,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change rowsEval (w++x) (C.gates.map _) ++ [Expr.eval (rowsEval (w++x) (C.gates.map (gateRow w.length))) _] = _
  rw [gate_rows]
  change (w++x)++out++[(if C.gates.isEmpty then Expr.lit false else .wire _).eval ((w++x)++out)] = _
  rw [eval_values]
  congr 2
  by_cases empty : C.gates.isEmpty
  · simp [show C.gates=[] by simpa using empty,gateValues,Expr.eval]
  · rw [if_neg empty]; simp only [Expr.eval]
    have pos : 0 < out.length := by rw [size]; cases eq : C.gates <;> simp_all
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_append,len]; omega)]
    rw [show w.length+n+C.gates.length-1-(w++x).length=out.length-1 by simp [len]; omega]
    cases eq : out using List.reverseRecOn with
    | nil => simp [eq] at pos
    | append_singleton ys y =>
      change (ys++[y]).getD ((ys++[y]).length-1) false = out.getLastD false
      rw [eq]; simp [List.getD_eq_getElem?_getD]

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingCircuitCall -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

theorem rowsValid_append {n : ℕ} {xs ys : List Expr}
    (first : rowsValid n xs) (second : rowsValid (n+xs.length) ys) :
    rowsValid n (xs++ys) := by
  intro i hi
  by_cases lt : i < xs.length
  · rw [List.getElem_append_left lt]; exact first i lt
  · rw [List.getElem_append_right (by omega : xs.length ≤ i)]
    simp only [List.length_append] at hi
    have same : n+i=n+xs.length+(i-xs.length) := by omega
    rw [same]; exact second _ (by omega)

private theorem gather (w : List Bool) (refs : List ℕ) (bound : ∀ i∈refs, i<w.length) (extra : List Bool) :
    rowsEval (w++extra) (refs.map Expr.wire) =
      (w++extra)++refs.map (fun i => w.getD i false) := by
  induction refs generalizing extra with
  | nil => simp [rowsEval]
  | cons i refs ih =>
    have lt := bound i (by simp)
    have rest : ∀ h∈refs, h<w.length := fun h hh => bound h (by simp [hh])
    simp only [List.map_cons,rowsEval,List.foldl_cons,Expr.eval,List.getD_append _ _ _ _ lt]
    rw [List.append_assoc]
    change rowsEval (w++(extra++[w.getD i false])) _=_
    rw [ih rest]; simp [List.append_assoc]

/-- Invoke a circuit on any list of earlier wires. A wire may occur more
than once and arguments need not be adjacent. -/
def callRows {n : ℕ} (top : ℕ) (refs : List ℕ) (C : Circuit n) :=
  refs.map Expr.wire ++ embeddedRows top C

theorem call_valid {n top : ℕ} {refs : List ℕ} (C : Circuit n) (len : refs.length=n)
    (bound : ∀ i∈refs, i<top) : rowsValid top (callRows top refs C) := by
  apply rowsValid_append
  · intro j hj
    simp only [List.getElem_map,Expr.Valid]
    have := bound _ (List.getElem_mem (l:=refs) (n:=j) (by simpa using hj))
    omega
  · simpa [len] using embedded_valid top C

theorem call_size {n top : ℕ} {refs : List ℕ} (C : Circuit n) (len : refs.length=n) :
    (callRows top refs C).length=n+C.gates.length+1 ∧
    ((callRows top refs C).map Expr.cost).sum≤n+3*C.gates.length+1 := by
  have price : ((refs.map Expr.wire).map Expr.cost).sum=refs.length := by
    clear len
    induction refs with
    | nil => rfl
    | cons i refs ih => simp only [List.map_cons,List.sum_cons,Expr.cost,List.length_cons,ih]; omega
  obtain ⟨length,cost⟩ := embedded_size top C
  simp only [callRows,List.length_append,List.length_map,len,List.map_append,List.sum_append,price,length]
  omega

theorem call_eval {n : ℕ} (refs : List ℕ) (C : Circuit n) (w : List Bool) (len : refs.length=n)
    (bound : ∀ i∈refs, i<w.length) :
    ∃ hidden : List Bool, hidden.length=n+C.gates.length ∧
      rowsEval w (callRows w.length refs C)=w++hidden++[C.eval (refs.map (fun i => w.getD i false))] := by
  let x := refs.map (fun i => w.getD i false)
  have hx : x.length=n := by simp [x,len]
  obtain ⟨out,size,ev⟩ := embedded_eval C w x hx
  have selected : rowsEval w (refs.map Expr.wire)=w++x := by
    simpa only [List.append_nil,x] using gather w refs bound []
  refine ⟨x++out,by simp [hx,size],?_⟩
  simp only [callRows,rowsEval,List.foldl_append]
  change rowsEval (rowsEval w (refs.map Expr.wire)) (embeddedRows w.length C)=_
  rw [selected,ev]; simp only [List.append_assoc,x]

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingCircuitComposition -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

private def price (n g : ℕ) := n+3*g+1

private theorem parallelRows {n : ℕ} (cs : List (Circuit n)) :
    ∃ rows : List Expr, ∃ refs : List ℕ, rowsValid n rows ∧ refs.length=cs.length ∧
      (∀ i∈refs, i<n+rows.length) ∧
      (rows.map Expr.cost).sum≤(cs.map (fun C => price n C.gates.length)).sum ∧
      ∀ x : List Bool, x.length=n → ∃ tail : List Bool, tail.length=rows.length ∧
        rowsEval x rows=x++tail ∧ refs.map (fun i => (x++tail).getD i false)=cs.map (fun C => C.eval x) := by
  induction cs using List.reverseRecOn with
  | nil => exact ⟨[],[],by simp [rowsValid],rfl,by simp,by simp,fun x _ => ⟨[],rfl,by simp [rowsEval],rfl⟩⟩
  | append_singleton cs C ih =>
    obtain ⟨rows,refs,valid,rlen,low,cost,ev⟩ := ih
    let top := n+rows.length
    let block := callRows top (List.range n) C
    let last := top+n+C.gates.length
    have bound (i : ℕ) (hi : i∈List.range n) : i<top := by
      have := List.mem_range.mp hi; dsimp [top]; omega
    obtain ⟨bl,bc⟩ := call_size (top:=top) (refs:=List.range n) C (by simp)
    change block.length=_ at bl
    refine ⟨rows++block,refs++[last],rowsValid_append valid (call_valid C (by simp) bound),by simp [rlen],?_,?_,?_⟩
    · intro i hi; simp only [List.mem_append,List.mem_singleton] at hi
      simp only [List.length_append,bl]
      rcases hi with hi|rfl
      · have := low i hi; omega
      · dsimp [last,top]; omega
    · simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      dsimp only [price]; change ((rows.map Expr.cost).sum+(block.map Expr.cost).sum)≤_
      dsimp only [price] at cost
      change (block.map Expr.cost).sum ≤ _ at bc
      omega
    · intro x hx
      obtain ⟨tail,ht,hr,hs⟩ := ev x hx
      let w := x++tail
      have hw : w.length=top := by simp [w,top,hx,ht]
      obtain ⟨hidden,hh,hb⟩ := call_eval (List.range n) C w (by simp) (by simpa only [hw] using bound)
      have inputs : (List.range n).map (fun i => w.getD i false)=x := by
        apply List.ext_getElem
        · simp [hx]
        · intro j h1 h2
          simp only [List.getElem_map,List.getElem_range]
          rw [show w.getD j false=x.getD j false from List.getD_append _ _ _ _ h2]
          simp [List.getD_eq_getElem?_getD,h2]
      rw [hw,inputs] at hb
      refine ⟨tail++hidden++[C.eval x],by simp [ht,hh,bl],?_,?_⟩
      · simp only [rowsEval,List.foldl_append] at hr ⊢
        rw [hr]; change rowsEval w block=_
        rw [hb]; simp [w,List.append_assoc]
      · have old (i : ℕ) (hi : i∈refs) :
            (w++(hidden++[C.eval x])).getD i false=w.getD i false :=
          List.getD_append _ _ _ _ (hw ▸ low i hi)
        have lastval : (w++hidden++[C.eval x]).getD last false=C.eval x := by
          have idx : last=(w++hidden).length := by simp [last,hw,hh]; omega
          rw [idx]; simp [List.getD_eq_getElem?_getD]
        simp only [List.map_append,List.map_cons,List.map_nil]
        congr 1
        · rw [←hs]; apply List.map_congr_left; intro i hi
          simpa only [w,List.append_assoc] using old i hi
        · simpa only [List.cons.injEq,and_true,w,List.append_assoc] using lastval

/-- Compose a Boolean circuit with a parallel bank on a common input. Gate
cost is additive in all bank gates, even when the output circuit reuses a value. -/
theorem parallel_compose {n : ℕ} (cs : List (Circuit n)) (D : Circuit cs.length) :
    ∃ C : Circuit n, C.gates.length ≤ (cs.map (fun B => n+3*B.gates.length+1)).sum+
      (cs.length+3*D.gates.length+1)+1 ∧
      ∀ x : List Bool, x.length=n → C.eval x=D.eval (cs.map (fun B => B.eval x)) := by
  obtain ⟨rows,refs,valid,len,bound,price',ev⟩ := parallelRows cs
  let top := n+rows.length
  let block := callRows top refs D
  have ok := rowsValid_append valid (call_valid D len bound)
  obtain ⟨bl,bc⟩ := call_size (top:=top) (refs:=refs) D len
  change block.length=_ at bl
  let last := top+cs.length+D.gates.length
  obtain ⟨C,size,run⟩ := compile_rows n (rows++block) ok last (by simp only [List.length_append,bl]; dsimp [last,top]; omega)
  refine ⟨C,?_,?_⟩
  · rw [size,List.map_append,List.sum_append]; dsimp only [price] at price'
    change (block.map Expr.cost).sum≤_ at bc; omega
  · intro x hx
    obtain ⟨tail,ht,hr,hs⟩ := ev x hx
    have hw : (x++tail).length=top := by simp [top,hx,ht]
    obtain ⟨hidden,hh,hb⟩ := call_eval refs D (x++tail) len (by simpa only [hw] using bound)
    rw [hw,hs] at hb
    rw [run x hx]; simp only [rowsEval,List.foldl_append] at hr ⊢; rw [hr]
    change (rowsEval (x++tail) block).getD last false=_
    rw [hb,show last=(x++tail++hidden).length by simp [last,hw,hh]; omega]
    simp [List.getD_eq_getElem?_getD]

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingPadding -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

def anyWire (start : ℕ) : ℕ → Expr
  | 0 => .lit false
  | k+1 => .disj (anyWire start k) (.wire (start+k))

theorem any_cost (start k : ℕ) : (anyWire start k).cost=2*k+1 := by
  induction k <;> simp [anyWire,Expr.cost, *] <;> omega

theorem any_valid (start k n : ℕ) (h : start+k ≤ n) : (anyWire start k).Valid n := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨ih (by omega),by change start+k < n; omega⟩

theorem any_eval (start k : ℕ) (v : List Bool) : (anyWire start k).eval v=true ↔
    ∃ i, start ≤ i ∧ i < start+k ∧ v.getD i false=true := by
  induction k with
  | zero => simp [anyWire,Expr.eval]; omega
  | succ k ih =>
    simp only [anyWire,Expr.eval,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,ge,lt,bit⟩|bit)
      · exact ⟨i,ge,by omega,bit⟩
      · exact ⟨start+k,by omega,by omega,bit⟩
    · rintro ⟨i,ge,lt,bit⟩; by_cases l : i < start+k
      · exact Or.inl ⟨i,ge,l,bit⟩
      · obtain rfl : i=start+k := by omega
        exact Or.inr bit

/-- On a padded string with room for the final one, there is a set bit
strictly after offset i exactly when i is part of the original string. -/
theorem later_bit_iff (s : List Bool) (n i : ℕ) (room : s.length < n) :
    (∃ j, i < j ∧ j < n ∧ (LaconicBarrier.padIn n s).getD j false=true) ↔ i < s.length := by
  constructor
  · rintro ⟨j,hj,jn,bit⟩
    by_contra! hi
    have gt : s.length < j := by omega
    unfold LaconicBarrier.padIn at bit
    rw [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt jn,List.getElem?_append_right gt.le] at bit
    cases eq : j-s.length with
    | zero => omega
    | succ k => simp [eq,List.getElem?_replicate,show k<n by omega] at bit
  · intro hi; refine ⟨s.length,hi,room,?_⟩
    simp [LaconicBarrier.padIn,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt room]

/-- A linear gate bound suffices to exclude all offsets in the padding.
Offset j is relative to the payload after the advice and overflow bits. -/
theorem payload_guard_circuit (n j : ℕ) (h : j+3 ≤ n) :
    ∃ C : Circuit n, C.gates.length ≤ 2*n+2 ∧ ∀ s : List Bool, s.length+2 < n →
      (C.eval (LaconicBarrier.padIn n ([false,false]++s))=true ↔ j < s.length) := by
  let first := j+3
  let p := anyWire first (n-first)
  have valid : p.Valid n := any_valid _ _ _ (by dsimp [first]; omega)
  obtain ⟨C,size,ev⟩ := compile_rows n [p] (by
    intro i hi
    have : i=0 := by simpa using hi
    subst i; exact valid) n (by simp)
  refine ⟨C,by rw [size]; simp only [p,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero,any_cost]; omega,?_⟩
  intro s room
  let text := [false,false]++s
  let bits := LaconicBarrier.padIn n text
  have len : bits.length=n := by simp [bits,LaconicBarrier.padIn]; omega
  rw [ev bits len]
  change (bits++[p.eval bits]).getD n false=true ↔ _
  rw [← len,List.getD_eq_getElem?_getD,List.getElem?_concat_length]
  change (anyWire first (n-first)).eval bits=true ↔ _
  rw [any_eval,show first+(n-first)=n by dsimp [first]; omega]
  have eq := later_bit_iff text n (j+2) (by simp [text]; omega)
  have length : text.length=2+s.length := by simp [text]; omega
  constructor
  · rintro ⟨i,hi,lt,bit⟩
    have bound := eq.mp ⟨i,by change j+3 ≤ i at hi; omega,lt,bit⟩
    omega
  · intro lt
    obtain ⟨i,hi,hn,bit⟩ := eq.mpr (by omega)
    exact ⟨i,by dsimp [first]; omega,hn,bit⟩

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingDetector -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

private def anyE (n : ℕ) (f : ℕ → Expr) : Expr := match n with
  | 0 => .lit false
  | m+1 => .disj (anyE m f) (f m)

private def allE (n : ℕ) (f : ℕ → Expr) : Expr := match n with
  | 0 => .lit true
  | m+1 => .conj (allE m f) (f m)

private theorem anyE_eval (n : ℕ) (f : ℕ → Expr) (v : List Bool) :
    (anyE n f).eval v=true ↔ ∃ i < n, (f i).eval v=true := by
  induction n with
  | zero => simp [anyE,Expr.eval]
  | succ m ih =>
    simp only [anyE,Expr.eval,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,hi,h⟩|h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨m,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      by_cases small : i < m
      · exact Or.inl ⟨i,small,h⟩
      · obtain rfl : i=m := by omega
        exact Or.inr h

private theorem allE_eval (n : ℕ) (f : ℕ → Expr) (v : List Bool) :
    (allE n f).eval v=true ↔ ∀ i < n, (f i).eval v=true := by
  induction n with
  | zero => simp [allE,Expr.eval]
  | succ m ih =>
    simp only [allE,Expr.eval,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨first,last⟩ i hi
      by_cases h : i < m
      · exact first i h
      · obtain rfl : i=m := by omega
        exact last
    · intro h; exact ⟨fun i hi => h i (by omega),h m (by omega)⟩

private theorem gates (n M : ℕ) (f : ℕ → Expr) (h : ∀ i < n, (f i).cost ≤ M) :
    (anyE n f).cost ≤ 1+n*(M+1) ∧ (allE n f).cost ≤ 1+n*(M+1) := by
  induction n with
  | zero => simp [anyE,allE,Expr.cost]
  | succ n ih =>
    obtain ⟨x,y⟩ := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    simp only [anyE,allE,Expr.cost,Nat.succ_mul]; omega

private theorem wf (n N : ℕ) (f : ℕ → Expr) (h : ∀ i < n, (f i).Valid N) :
    (anyE n f).Valid N ∧ (allE n f).Valid N := by
  induction n with
  | zero => exact ⟨trivial,trivial⟩
  | succ n ih =>
    obtain ⟨x,y⟩ := ih (fun i hi => h i (by omega))
    exact ⟨⟨x,h n (by omega)⟩,y,h n (by omega)⟩

private def eqBit (u w : Expr) := Expr.disj (.conj u w) (.conj (.neg u) (.neg w))

private theorem eqBit_eval (u w : Expr) (v : List Bool) :
    (eqBit u w).eval v=true ↔ u.eval v=w.eval v := by
  simp only [eqBit,Expr.eval]; cases u.eval v <;> cases w.eval v <;> decide

/-- One block per bit offset: active request probe, qualifying source,
qualifying destination read, then the address bits. -/
private def feature (a i d : ℕ) : Expr := .wire (i*(a+3)+d)
private def same (a i j : ℕ) := allE a (fun b => eqBit (feature a i (3+b)) (feature a j (3+b)))
private def clearGap (a i j : ℕ) := allE j (fun h =>
  if i < h then .neg (.conj (feature a h 0) (same a h j)) else .lit true)
def latestReadExpr (a j : ℕ) : Expr :=
  .conj (feature a j 2) (anyE j (fun i => .conj (.conj (feature a i 1) (same a i j)) (clearGap a i j)))

/-- Polynomial gate count for the predecessor test at one destination.
Every intervening active probe is tested, including writes and reads. -/
theorem latest_read_cost (a j : ℕ) :
    (latestReadExpr a j).cost ≤ 4+j*(6+10*a+j*(5+10*a)) := by
  have eqc (i h : ℕ) : (same a i h).cost ≤ 1+a*10 :=
    (gates a 9 _ (by intro b _; simp [eqBit,feature,Expr.cost])).2
  have gapc (i : ℕ) : (clearGap a i j).cost ≤ 1+j*(5+10*a) := by
    refine (gates j (4+10*a) _ ?_).2.trans_eq (by ring)
    intro h _; split
    · simp only [feature,Expr.cost]; have := eqc h j; omega
    · change 1 ≤ 4+10*a; omega
  have outer := (gates j (5+10*a+j*(5+10*a)) (fun i => Expr.conj (.conj (feature a i 1) (same a i j)) (clearGap a i j)) (by
    intro i _; simp only [feature,Expr.cost]; have := eqc i j; have := gapc i; omega)).1
  dsimp only [latestReadExpr,Expr.cost,feature]
  unfold feature at outer
  nlinarith

private theorem same_eval (a i j : ℕ) (v : List Bool) : (same a i j).eval v=true ↔
    ∀ b < a, v.getD (i*(a+3)+(3+b)) false=v.getD (j*(a+3)+(3+b)) false := by
  simp only [same,allE_eval,eqBit_eval,feature,Expr.eval]

theorem latest_read_semantics (a j : ℕ) (v : List Bool) :
    (latestReadExpr a j).eval v=true ↔
      v.getD (j*(a+3)+2) false=true ∧ ∃ i < j, v.getD (i*(a+3)+1) false=true ∧
      (∀ b < a, v.getD (i*(a+3)+(3+b)) false=v.getD (j*(a+3)+(3+b)) false) ∧
      ∀ h, i < h → h < j → v.getD (h*(a+3)) false=true →
        ¬∀ b < a, v.getD (h*(a+3)+(3+b)) false=v.getD (j*(a+3)+(3+b)) false := by
  simp only [latestReadExpr,Expr.eval,Bool.and_eq_true,anyE_eval,clearGap,allE_eval,feature,same_eval]
  constructor
  · rintro ⟨dst,i,hi,⟨src,eq⟩,gap⟩
    refine ⟨dst,i,hi,src,eq,?_⟩
    intro h lo lt active same'
    have bad := gap h lt
    simp only [if_pos lo,Expr.eval,Nat.add_zero,active,(same_eval ..).mpr same'] at bad; contradiction
  · rintro ⟨dst,i,hi,src,eq,gap⟩
    refine ⟨dst,i,hi,⟨src,eq⟩,?_⟩
    intro h lt; by_cases lo : i < h
    · have rule := gap h lo lt
      by_cases bit : v.getD (h*(a+3)) false=true
      · have off := Bool.eq_false_iff.mpr (fun on => rule bit ((same_eval ..).mp on))
        simp only [if_pos lo,Expr.eval,Nat.add_zero,bit,off]; rfl
      · simp only [if_pos lo,Expr.eval,Nat.add_zero,Bool.eq_false_iff.mpr bit,Bool.false_and,Bool.not_false]
    · simp [lo,Expr.eval]

theorem latest_read_circuit (a n j : ℕ) (hj : j < n) :
    ∃ C : Circuit (n*(a+3)), C.gates.length ≤ 5+j*(6+10*a+j*(5+10*a)) ∧
      ∀ v : List Bool, v.length=n*(a+3) → C.eval v=(latestReadExpr a j).eval v := by
  let N := n*(a+3)
  have slot (i b : ℕ) (hi : i < n) (hb : b < a+3) : (feature a i b).Valid N := by
    have lim := Nat.mul_le_mul_right (a+3) (show i+1 ≤ n from hi)
    rw [Nat.succ_mul] at lim
    change i*(a+3)+b < n*(a+3); omega
  have sw (i : ℕ) (hi : i < n) : (same a i j).Valid N := by
    apply (wf _ _ _ ?_).2
    intro b h; have x := slot i (3+b) hi (by omega); have y := slot j (3+b) hj (by omega)
    exact ⟨⟨x,y⟩,x,y⟩
  have valid : (latestReadExpr a j).Valid N := by
    refine ⟨slot j 2 hj (by omega),(wf _ _ _ ?_).1⟩
    intro i hi
    refine ⟨⟨slot i 1 (by omega) (by omega),sw i (by omega)⟩,(wf _ _ _ ?_).2⟩
    intro h lt; split
    · exact ⟨slot h 0 (by omega) (by omega),sw h (by omega)⟩
    · trivial
  let f := latestReadExpr a j
  obtain ⟨C,size,ev⟩ := compile_rows N [f] (by
    intro i hi; obtain rfl : i=0 := by simpa using hi
    exact valid) N (by simp)
  refine ⟨C,by rw [size]; simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero];
               have := latest_read_cost a j; dsimp [f]; omega,?_⟩
  intro v hv; rw [ev v hv]
  change (v++[f.eval v]).getD N false=f.eval v
  change (v++[f.eval v]).getD (n*(a+3)) false=f.eval v
  rw [← hv]; simp [List.getD_eq_getElem?_getD]

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingParser -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
/-- Read a prefix of the symbol stream. A zero begins a boundary, and a one
begins a probe with a direction bit and a address bits. The prefix must end
at a symbol boundary and contain exactly k request delimiters. -/
def aligned (a : ℕ) (v : List Bool) (k : ℕ) : Bool :=
  match v with
  | [] => decide (k=0)
  | false::tail => match k with
    | 0 => false
    | k+1 => aligned a tail k
  | true::tail => if a+1≤tail.length then aligned a (tail.drop (a+1)) k else false
termination_by v.length
decreasing_by all_goals simp_wf; all_goals omega

private theorem probe_code {a : ℕ} (q : Probe a) :
    encSym (some q) = true :: q.isWrite :: List.ofFn (fun i : Fin a => q.addr.getLsbD i) := rfl

private theorem skip_probe {a : ℕ} (q : Probe a) (v : List Bool) (k : ℕ) :
    aligned a (encSym (some q)++v) k = aligned a v k := by
  rw [probe_code]; simp only [List.cons_append,aligned]
  simp

private def marks {a : ℕ} (s : List (Option (Probe a))) := (s.filter Option.isNone).length

/-- The parser accepts a prefix of the actual trace symbol code exactly at
the offsets between whole symbols with the specified number of delimiters. -/
theorem aligned_prefix_iff {a : ℕ} (s : List (Option (Probe a))) (i k : ℕ)
    (hi : i ≤ (s.flatMap encSym).length) :
    aligned a ((s.flatMap encSym).take i) k = true ↔
      ∃ pre tail, s=pre++tail ∧ i=(pre.flatMap encSym).length ∧ k=marks pre := by
  induction s generalizing i k with
  | nil =>
    have : i=0 := by simpa using hi
    subst i; simp [aligned,marks]
  | cons h s ih =>
    cases i with
    | zero =>
      simp only [List.take_zero,aligned,decide_eq_true_eq]
      constructor
      · rintro rfl; exact ⟨[],h::s,rfl,rfl,rfl⟩
      · rintro ⟨pre,t,_,hl,hk⟩
        cases pre with
        | nil => exact hk
        | cons b bs => cases b <;> simp [encSym,List.flatMap_cons] at hl
    | succ j =>
      have hlen : (encSym h).length>0 := by cases h <;> simp [encSym]
      have split : (∃ pre tail, h::s=pre++tail ∧ j+1=(pre.flatMap encSym).length ∧ k=marks pre) ↔
          ∃ pre tail, s=pre++tail ∧ j+1=(encSym h).length+(pre.flatMap encSym).length ∧
            k=(if h.isNone then 1 else 0)+marks pre := by
        constructor
        · rintro ⟨pre,t,eq,hl,hk⟩
          cases pre with
          | nil => simp at hl
          | cons x xs =>
            obtain ⟨rfl,eq'⟩ := List.cons.inj eq
            exact ⟨xs,t,eq',by simpa [List.flatMap_cons] using hl,by cases h <;> simpa [marks,List.filter_cons,Nat.add_comm] using hk⟩
        · rintro ⟨pre,t,rfl,hl,hk⟩
          exact ⟨h::pre,t,rfl,by simpa [List.flatMap_cons] using hl,by cases h <;> simpa [marks,List.filter_cons,Nat.add_comm] using hk⟩
      rw [split]; clear split
      cases h with
      | none =>
        cases k with
        | zero => simp [List.flatMap_cons,encSym,aligned] <;> intros <;> omega
        | succ k =>
          simp only [List.flatMap_cons,encSym,List.singleton_append,List.take_succ_cons]
          rw [aligned,ih j k (by simpa [List.flatMap_cons,encSym] using hi)]
          simp [Nat.add_comm 1]
      | some q =>
        let head := encSym (some q)
        have hl : head.length=a+2 := by simp [head,encSym] <;> omega
        simp only [List.flatMap_cons] at hi ⊢
        by_cases enough : head.length≤j+1
        · rw [List.take_append,List.take_of_length_le enough]
          rw [skip_probe,ih _ k (by change j+1-head.length ≤ _; rw [List.length_append] at hi; change j+1≤head.length+(s.flatMap encSym).length at hi; omega)]
          simp only [Option.isNone_some,Bool.false_eq_true,if_false,Nat.zero_add]
          change (∃ pre tail, _ ∧ j+1-head.length=_ ∧ _) ↔ ∃ pre tail, _ ∧ j+1=head.length+_ ∧ _
          constructor <;> rintro ⟨pre,t,eq,ij,hk⟩ <;> exact ⟨pre,t,eq,by omega,hk⟩
        · have short : j+1<head.length := Nat.lt_of_not_ge enough
          rw [List.take_append_of_le_length (by exact short.le)]
          rw [probe_code,List.take_succ_cons,aligned,if_neg (by simp only [List.length_take]; omega)]
          simp only [Bool.false_eq_true,false_iff]; rintro ⟨pre,t,_,eq,_⟩
          change j+1=head.length+_ at eq; omega

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingTraceOffsets -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit

/-- Decode the state immediately before a request probe. k counts the
preprocessing delimiter as well as delimiters after earlier requests. -/
theorem probe_offset_iff {a : ℕ} (s : List (Option (Probe a))) (j k : ℕ) (hj : j≤(s.flatMap encSym).length) :
    (aligned a ((s.flatMap encSym).take j) k=true ∧ (s.flatMap encSym).getD j false=true) ↔
      ∃ pre q tail, s=pre++some q::tail ∧ j=(pre.flatMap encSym).length ∧ k=(pre.filter Option.isNone).length := by
  rw [aligned_prefix_iff _ _ _ hj]
  constructor
  · rintro ⟨⟨pre,tail,rfl,rfl,rfl⟩,bit⟩
    cases tail with
    | nil => simp [List.getD_eq_getElem?_getD] at bit
    | cons x xs =>
      cases x with
      | none => simp [List.flatMap_append,List.flatMap_cons,encSym,List.getD_eq_getElem?_getD] at bit
      | some q => exact ⟨pre,q,xs,rfl,rfl,rfl⟩
  · rintro ⟨pre,q,tail,rfl,rfl,rfl⟩
    refine ⟨⟨pre,some q::tail,rfl,rfl,rfl⟩,?_⟩
    simp [List.flatMap_append,List.flatMap_cons,encSym,List.getD_eq_getElem?_getD]

/-- At a genuine probe offset, fixed wires hold the direction and all
address bits in the order used by the mission's circuit encoding. -/
theorem probe_payload_bits {a : ℕ} (pre tail : List (Option (Probe a))) (q : Probe a) :
    let j := (pre.flatMap encSym).length
    let v := (pre++some q::tail).flatMap encSym
    v.getD (j+1) false=q.isWrite ∧ ∀ t : Fin a, v.getD (j+2+t.val) false=q.addr.getLsbD t := by
  dsimp only
  rw [List.flatMap_append,List.flatMap_cons]
  constructor
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [encSym,List.getD_eq_getElem?_getD]
  · intro t
    rw [List.getD_append_right _ _ _ _ (by omega)]
    rw [show (pre.flatMap encSym).length+2+(t:ℕ)-(pre.flatMap encSym).length=t.val+1+1 by omega]
    simp [encSym,List.getD_eq_getElem?_getD,List.getElem?_append,t.isLt]

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingEdgeFlags -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit

def prior {a : ℕ} (xs : List (ℕ × Probe a)) (j : ℕ) (q : Probe a) :=
  ((xs.take j).reverse.find? (fun z => decide (z.2.addr=q.addr)))

private theorem prior_iff {a : ℕ} (xs : List (ℕ × Probe a)) (j : ℕ) (q : Probe a) (z : ℕ × Probe a) :
    prior xs j q=some z ↔ z.2.addr=q.addr ∧ ∃ left gap,
      xs.take j=left++z::gap ∧ ∀ y∈gap, y.2.addr≠q.addr := by
  rw [prior,List.find?_eq_some_iff_append]
  simp only [decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · rintro ⟨same,l,r,eq,miss⟩
    refine ⟨same,r.reverse,l.reverse,?_,?_⟩
    · simpa [List.reverse_append,List.append_assoc] using congrArg List.reverse eq
    · simpa using miss
  · rintro ⟨same,l,r,eq,miss⟩
    refine ⟨same,r.reverse,l.reverse,?_,?_⟩
    · simp [eq,List.reverse_append,List.append_assoc]
    · simpa using miss

def edgeAt {a : ℕ} (xs : List (ℕ × Probe a)) (j : ℕ) : Option (ℕ × ℕ) :=
  match xs[j]? with
  | some (t,q) => if q.isWrite then none else (prior xs j q).map (fun z => (z.1,t))
  | none => none

def edgeFlags {a : ℕ} (tr : ReqTrace a) (p : ℕ × ℕ → Bool) : List Bool :=
  let xs := indexedProbes tr
  (List.range xs.length).map (fun j => (edgeAt xs j).any p)

/-- One Boolean flag per destination probe. A read contributes iff an earlier
probe satisfies the endpoint test and no intervening probe touches its address. -/
theorem edge_flag_iff {a : ℕ} (xs : List (ℕ × Probe a)) (j : ℕ) (p : ℕ × ℕ → Bool) :
    (edgeAt xs j).any p=true ↔ ∃ t q z left gap,
      xs[j]?=some (t,q) ∧ q.isWrite=false ∧ z.2.addr=q.addr ∧
      xs.take j=left++z::gap ∧ (∀ y∈gap, y.2.addr≠q.addr) ∧ p (z.1,t)=true := by
  cases dest : xs[j]? with
  | none => simp [edgeAt,dest]
  | some destProbe =>
    obtain ⟨t,q⟩ := destProbe
    cases wr : q.isWrite
    · simp only [edgeAt,dest,wr,Bool.false_eq_true,if_false]
      constructor
      · intro h
        cases eq : prior xs j q with
        | none => simp [eq] at h
        | some z =>
          obtain ⟨same,left,gap,split,miss⟩ := (prior_iff ..).mp eq
          exact ⟨t,q,z,left,gap,rfl,wr,same,split,miss,by simpa [eq] using h⟩
      · rintro ⟨_,_,z,left,gap,eq,_,same,split,miss,flag⟩
        injection eq with eq'; cases eq'
        rw [(prior_iff ..).mpr ⟨same,left,gap,split,miss⟩]; exact flag
    · simp [edgeAt,dest,wr]

private theorem countFlags {α β : Type} (l : List α) (g : α → Option β) (p : β → Bool) :
    ((l.map (fun x => (g x).any p)).count true) = ((l.filterMap g).filter p).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases eq : g x with
    | none => simp [eq,ih]
    | some z => cases hz : p z <;> simp [eq,hz,ih,List.filter_cons]

/-- Counting the flags gives exactly the mission's younger and direct
dependency-edge counts, including repeated probes within one request. -/
theorem crossing_flag_counts {a : ℕ} (tr : ReqTrace a) (e s ℓ : ℕ) :
    (edgeFlags tr (fun uv => decide (inEpoch e s ℓ uv.1 ∧ inYounger e s uv.2))).count true=edgesE e s ℓ tr ∧
    (edgeFlags tr (fun uv => decide (inEpoch e s ℓ uv.1 ∧ e≤uv.2))).count true=edgesD e s ℓ tr := by
  unfold edgesE edgesD depEdges edgeFlags
  rw [countFlags,countFlags]; exact ⟨rfl,rfl⟩

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingLayout -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
abbrev Slot (a : ℕ) := Option (ℕ × Probe a)

/-- One slot per bit of the symbol payload. A request probe occupies its
leading tag bit; delimiters, preprocessing and internal bits are empty. -/
def layout {a : ℕ} (k : ℕ) : List (Option (Probe a)) → List (Slot a)
  | [] => []
  | none::s => none :: layout (k+1) s
  | some q::s => (if k=0 then none else some (k-1,q)) ::
      List.replicate (a+1) none ++ layout k s

theorem layout_len {a : ℕ} (s : List (Option (Probe a))) (k : ℕ) :
    (layout k s).length=(s.flatMap encSym).length := by
  induction s generalizing k with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [layout,encSym,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem layout_append {a : ℕ} (p s : List (Option (Probe a))) (k : ℕ) :
    layout k (p++s)=layout k p ++ layout (k+(p.filter Option.isNone).length) s := by
  induction p generalizing k with
  | nil => simp [layout]
  | cons x xs ih => cases x <;> simp [layout,List.filter_cons,ih,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem block_layout {a : ℕ} (ps : List (Probe a)) (k : ℕ) :
    (layout k (ps.map some)).filterMap id = if k=0 then [] else ps.map (fun q => (k-1,q)) := by
  induction ps with
  | nil => simp [layout]
  | cons q ps ih =>
    by_cases hk : k=0 <;> simp [layout,hk,List.filterMap_append,List.filterMap_replicate] at ih ⊢ <;> exact ih

/-- Removing empty slots gives exactly the mission's indexed request probes
in order, even for empty requests and nonempty preprocessing. -/
theorem layout_indexedProbes {a : ℕ} (tr : Trace a) :
    (layout 0 (flatTrace tr)).filterMap id=indexedProbes tr.2 := by
  have blocks (r : List (List (Probe a))) (t : ℕ) :
      (layout (t+1) (r.flatMap (fun ps => ps.map some ++ [none]))).filterMap id =
        (r.zipIdx t).flatMap (fun pt => pt.1.map (fun q => (pt.2,q))) := by
    induction r generalizing t with
    | nil => simp [layout]
    | cons ps r ih =>
      simp only [List.flatMap_cons,List.zipIdx_cons]
      rw [List.append_assoc,layout_append,List.filterMap_append,block_layout]
      have zero : ((ps.map some).filter Option.isNone).length=0 := by simp [List.filter_map]
      simpa [zero,layout] using congrArg ((ps.map (fun q => (t,q))) ++ ·) (ih (t+1))
  have zero : ((tr.1.map some).filter Option.isNone).length=0 := by simp [List.filter_map]
  unfold flatTrace indexedProbes
  rw [List.append_assoc,layout_append,List.filterMap_append,block_layout,zero]
  simpa [layout] using blocks tr.2 0

theorem layout_some_iff {a : ℕ} (s : List (Option (Probe a))) (j k : ℕ) (q : Probe a) :
    (layout 0 s).getD j none=some (k,q) ↔
      ∃ pre tail, s=pre++some q::tail ∧ j=(pre.flatMap encSym).length ∧ k+1=(pre.filter Option.isNone).length := by
  have gen (s : List (Option (Probe a))) (d i : ℕ) :
      (layout d s).getD i none=some (k,q) →
      ∃ pre tail, s=pre++some q::tail ∧ i=(pre.flatMap encSym).length ∧ k+1=d+(pre.filter Option.isNone).length := by
    induction s generalizing d i with
    | nil => simp [layout]
    | cons x xs ih =>
      cases x with
      | none =>
        cases i with
        | zero => simp [layout]
        | succ i =>
          intro h
          obtain ⟨p,t,eq,hi,hk⟩ := ih (d+1) i (by simpa [layout,List.getD_eq_getElem?_getD] using h)
          exact ⟨none::p,t,by simp [eq],by simp [List.flatMap_cons,encSym,hi],by simp [List.filter_cons]; omega⟩
      | some z =>
        cases i with
        | zero =>
          intro h; simp only [layout,List.getD_cons_zero] at h
          split at h
          · contradiction
          · cases h
            exact ⟨[],xs,rfl,rfl,by simp; omega⟩
        | succ i =>
          intro h
          change (List.replicate (a+1) none ++ layout d xs).getD i none=some (k,q) at h
          by_cases lt : i<a+1
          · rw [List.getD_append _ _ _ _ (by simpa using lt)] at h
            simp [List.getD_eq_getElem?_getD,List.getElem?_replicate,lt] at h
          · rw [List.getD_append_right _ _ _ _ (by simp; omega)] at h
            simp only [List.length_replicate] at h
            obtain ⟨p,t,eq,hi,hk⟩ := ih d _ h
            refine ⟨some z::p,t,by simp [eq],?_,by simpa [List.filter_cons] using hk⟩
            simp only [List.flatMap_cons,List.length_append,encSym,List.length_cons,List.length_ofFn]
            omega
  constructor
  · simpa using gen s 0 j
  · rintro ⟨p,t,rfl,rfl,hk⟩
    rw [layout_append,← layout_len p 0,List.getD_append_right _ _ _ _ le_rfl]
    simp [layout,← hk]

/-- Identify a nonempty layout slot directly from the existing parser,
direction wire and address wires. -/
theorem layout_slot_decode {a : ℕ} (s : List (Option (Probe a))) (j k : ℕ) (q : Probe a)
    (hj : j≤(s.flatMap encSym).length) :
    let v := s.flatMap encSym
    (layout 0 s).getD j none=some (k,q) ↔
      aligned a (v.take j) (k+1)=true ∧ v.getD j false=true ∧
      v.getD (j+1) false=q.isWrite ∧ ∀ t : Fin a, v.getD (j+2+t.val) false=q.addr.getLsbD t := by
  dsimp only
  rw [layout_some_iff]
  constructor
  · rintro ⟨p,t,rfl,rfl,hk⟩
    have hit := (probe_offset_iff (p++some q::t) _ _ hj).mpr ⟨p,q,t,rfl,rfl,hk⟩
    exact ⟨hit.1,hit.2,probe_payload_bits p t q⟩
  · rintro ⟨aligned',tag,dir,addr⟩
    obtain ⟨p,z,t,rfl,rfl,hk⟩ := (probe_offset_iff s j (k+1) hj).mp ⟨aligned',tag⟩
    obtain ⟨dir',addr'⟩ := probe_payload_bits p t z
    have same : z.addr=q.addr := BitVec.eq_of_getLsbD_eq (fun i hi =>
      (addr' ⟨i,hi⟩).symm.trans (addr ⟨i,hi⟩))
    have eq : z=q := by cases z; cases q; congr 1; exact dir'.symm.trans dir
    exact ⟨p,t,by rw [eq],rfl,hk⟩

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingSparseEdges -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit

private def compressed {a : ℕ} (s : List (Slot a)) := s.filterMap id

private def lastProbe {a : ℕ} (s : List (Slot a)) (addr : BitVec a) :=
  (compressed s).reverse.find? (fun z => decide (z.2.addr=addr))

private theorem lastProbe_iff {a : ℕ} (s : List (Slot a)) (addr : BitVec a) (z : ℕ × Probe a) :
    lastProbe s addr=some z ↔ z.2.addr=addr ∧ ∃ i, i < s.length ∧ s.getD i none=some z ∧
      ∀ h, i < h → h < s.length → ∀ y, s.getD h none=some y → y.2.addr≠addr := by
  induction s using List.reverseRecOn with
  | nil => simp [lastProbe,compressed]
  | append_singleton s x ih =>
    have front (i : ℕ) (hi : i < s.length) := List.getD_append s [x] none i hi
    have last : (s++[x]).getD s.length none=x := by simp [List.getD_eq_getElem?_getD]
    have keep (miss : ∀ y, x=some y → y.2.addr≠addr)
        (same : lastProbe (s++[x]) addr=lastProbe s addr) :
        lastProbe (s++[x]) addr=some z ↔ z.2.addr=addr ∧ ∃ i, i < (s++[x]).length ∧ (s++[x]).getD i none=some z ∧
          ∀ h, i < h → h < (s++[x]).length → ∀ y, (s++[x]).getD h none=some y → y.2.addr≠addr := by
      rw [same,ih,List.length_append,List.length_singleton]
      constructor
      · rintro ⟨za,i,hi,atI,clear'⟩
        refine ⟨za,i,by omega,(front i hi).trans atI,?_⟩
        intro h lo bound y atH
        by_cases hh : h < s.length
        · exact clear' h lo hh y ((front h hh).symm.trans atH)
        · have eq : h=s.length := by omega
          subst h; exact miss y (last.symm.trans atH)
      · rintro ⟨za,i,hi,atI,clear'⟩
        have lt : i < s.length := by
          by_contra! ge
          obtain rfl : i=s.length := by omega
          exact (miss z (last.symm.trans atI)) za
        exact ⟨za,i,lt,(front i lt).symm.trans atI,fun h lo bound y atH =>
          clear' h lo (by omega) y ((front h bound).trans atH)⟩
    cases x with
    | none => exact keep (by simp) (by simp [lastProbe,compressed])
    | some q =>
      by_cases hit : q.2.addr=addr
      · have found : lastProbe (s++[some q]) addr=some q := by simp [lastProbe,compressed,hit]
        rw [found,List.length_append,List.length_singleton]
        constructor
        · rintro eq; cases eq
          exact ⟨hit,s.length,by omega,last,by intro h lo bound; omega⟩
        · rintro ⟨_,i,hi,atI,clear'⟩
          by_cases lt : i < s.length
          · exact False.elim ((clear' s.length lt (by omega) q last) hit)
          · obtain rfl : i=s.length := by omega
            exact last.symm.trans atI
      · exact keep (by rintro y eq; cases eq; exact hit) (by simp [lastProbe,compressed,hit])

/-- The flag at physical bit offset j; holes and writes have zero flag. -/
def sparseFlag {a : ℕ} (s : List (Slot a)) (j : ℕ) (p : ℕ × ℕ → Bool) : Bool :=
  match s.getD j none with
  | none => false
  | some (t,q) => !q.isWrite && (lastProbe (s.take j) q.addr).any (fun z => p (z.1,t))

theorem sparse_flag_iff {a : ℕ} (s : List (Slot a)) (j : ℕ) (p : ℕ × ℕ → Bool) (hj : j < s.length) :
    sparseFlag s j p=true ↔ ∃ t q z i, s.getD j none=some (t,q) ∧ q.isWrite=false ∧ i < j ∧
      s.getD i none=some z ∧ z.2.addr=q.addr ∧ p (z.1,t)=true ∧
      ∀ h, i < h → h < j → ∀ y, s.getD h none=some y → y.2.addr≠q.addr := by
  have get (i : ℕ) (hi : i < j) : (s.take j).getD i none=s.getD i none := by
    simp [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hi]
  have size : (s.take j).length=j := by simp [hj.le]
  unfold sparseFlag
  cases dest : s.getD j none with
  | none => simp
  | some pair =>
    obtain ⟨t,q⟩ := pair
    constructor
    · intro flag
      obtain ⟨read,edge⟩ := Bool.and_eq_true_iff.mp flag
      cases eq : lastProbe (s.take j) q.addr with
      | none => simp [eq] at edge
      | some z =>
        obtain ⟨addr,i,hi,atI,clear'⟩ := (lastProbe_iff ..).mp eq
        rw [size] at hi clear'
        exact ⟨t,q,z,i,rfl,by simpa using read,hi,(get i hi).symm.trans atI,addr,
          by simpa [eq] using edge, fun h lo bound y atH => clear' h lo bound y ((get h bound).trans atH)⟩
    · rintro ⟨_,_,z,i,eq,read,hi,atI,addr,accept,clear'⟩
      injection eq with eq'; cases eq'
      have found : lastProbe (s.take j) q.addr=some z := by
        apply (lastProbe_iff ..).mpr; rw [size]
        exact ⟨addr,i,hi,(get i hi).trans atI,fun h lo bound y atH => clear' h lo bound y ((get h bound).symm.trans atH)⟩
      simp [read,found,accept]

private theorem dense_index_count {a : ℕ} (s : List (Slot a)) (f : ℕ → Bool) (base : ℕ) :
    ((List.range s.length).map (fun j => (s.getD j none).isSome && f (base+(compressed (s.take j)).length))).count true =
      ((List.range' base (compressed s).length).map f).count true := by
  induction s generalizing base with
  | nil => simp [compressed]
  | cons x xs ih =>
    rw [List.length_cons,List.range_succ_eq_map]
    cases x with
    | none => simpa [compressed,Function.comp_def,List.getD_eq_getElem?_getD] using ih base
    | some z =>
      have eq := ih (base+1)
      have cs : compressed (some z::xs)=z::compressed xs := rfl
      rw [cs,List.length_cons,List.range'_succ]
      simp [compressed,Function.comp_def,List.getD_eq_getElem?_getD,Nat.add_assoc,Nat.add_comm] at eq ⊢
      simp only [List.count_cons]; omega

/-- One flag per bit offset has the same count as one flag per actual probe. -/
theorem sparse_flag_count {a : ℕ} (tr : Trace a) (p : ℕ × ℕ → Bool) :
    let s := layout 0 (flatTrace tr)
    ((List.range s.length).map (fun j => sparseFlag s j p)).count true=(edgeFlags tr.2 p).count true := by
  let s := layout 0 (flatTrace tr)
  have proj : compressed s=indexedProbes tr.2 := layout_indexedProbes tr
  let f := fun j => (edgeAt (compressed s) j).any p
  have one (j : ℕ) (hj : j < s.length) : sparseFlag s j p = ((s.getD j none).isSome && f ((compressed (s.take j)).length)) := by
    let l := s.take j
    let r := s.drop (j+1)
    have cut : s=l++s[j]::r := by simp [l,r,List.getElem_cons_drop hj]
    cases eq : s[j] with
    | none => simp [sparseFlag,List.getD_eq_getElem?_getD,hj,eq]
    | some pair =>
      obtain ⟨t,q⟩ := pair
      rw [eq] at cut
      have splice : compressed s=compressed l++(t,q)::compressed r := by
        conv_lhs => rw [cut]
        simp [compressed]
      simp only [sparseFlag,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,eq,Option.getD_some,
        Option.isSome_some,Bool.true_and]
      change _ = (edgeAt (compressed s) (compressed l).length).any p
      rw [splice]
      cases wr : q.isWrite <;> simp [edgeAt,prior,lastProbe,l,wr,Option.any_map]
  dsimp only
  have eq := List.map_congr_left (l:=List.range s.length) (fun j hj => one j (List.mem_range.mp hj))
  rw [eq]
  have counted := dense_index_count s f 0
  simpa [Nat.zero_add,List.range_eq_range',f,proj,edgeFlags] using counted

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingDetectorCorrect -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit

/-- Interface between the trace parser and the edge detector. Address bits
at unoccupied offsets may take arbitrary values. -/
structure FeatureSpec {a : ℕ} (s : List (Slot a)) (src dst : ℕ → Bool) (v : List Bool) : Prop where
  active : ∀ i < s.length, v.getD (i*(a+3)) false = (s.getD i none).isSome
  source : ∀ i < s.length, v.getD (i*(a+3)+1) false = (s.getD i none).any (fun z => src z.1)
  dest : ∀ i < s.length, v.getD (i*(a+3)+2) false = (s.getD i none).any (fun z => !z.2.isWrite && dst z.1)
  address : ∀ i < s.length, ∀ z, s.getD i none=some z → ∀ b : Fin a,
    v.getD (i*(a+3)+(3+b.val)) false = z.2.addr.getLsbD b.val

theorem detector_matches_sparse {a : ℕ} {s : List (Slot a)} {src dst : ℕ → Bool} {v : List Bool}
    (H : FeatureSpec s src dst v) (j : ℕ) (hj : j < s.length) :
    (latestReadExpr a j).eval v=sparseFlag s j (fun uv => src uv.1 && dst uv.2) := by
  apply Bool.eq_iff_iff.mpr
  rw [latest_read_semantics,sparse_flag_iff _ _ _ hj]
  have bits {i k : ℕ} (hi : i < s.length) (hk : k < s.length)
      {z y : ℕ × Probe a} (iz : s.getD i none=some z) (ky : s.getD k none=some y) :
      (∀ b < a, v.getD (i*(a+3)+(3+b)) false=v.getD (k*(a+3)+(3+b)) false) ↔ z.2.addr=y.2.addr := by
    constructor
    · intro eq; apply BitVec.eq_of_getLsbD_eq
      intro b hb
      exact (H.address i hi z iz ⟨b,hb⟩).symm.trans ((eq b hb).trans (H.address k hk y ky ⟨b,hb⟩))
    · intro eq b hb
      rw [H.address i hi z iz ⟨b,hb⟩, H.address k hk y ky ⟨b,hb⟩,eq]
  constructor
  · rintro ⟨dest,i,lt,src',eq,clear'⟩
    have hi : i < s.length := by omega
    rw [H.dest j hj] at dest
    rw [H.source i hi] at src'
    cases dj : s.getD j none with
    | none => rw [dj] at dest; contradiction
    | some y =>
      obtain ⟨t,q⟩ := y
      cases si : s.getD i none with
      | none => rw [si] at src'; contradiction
      | some z =>
        have read : q.isWrite=false ∧ dst t=true := by rw [dj] at dest; simpa using dest
        have source : src z.1=true := by rw [si] at src'; exact src'
        refine ⟨t,q,z,i,rfl,read.1,lt,si,(bits hi hj si dj).mp eq,by simp [source,read.2],?_⟩
        intro h lo bound y hy same
        have hh : h < s.length := by omega
        exact clear' h lo bound (by rw [H.active h hh,hy]; rfl) ((bits hh hj hy dj).mpr same)
  · rintro ⟨t,q,z,i,dj,read,lt,si,same,accept,clear'⟩
    have hi : i < s.length := by omega
    obtain ⟨source,dest⟩ := Bool.and_eq_true_iff.mp accept
    refine ⟨by rw [H.dest j hj,dj]; simp [read,dest],i,lt,by rw [H.source i hi,si]; exact source,
      (bits hi hj si dj).mpr same,?_⟩
    intro h lo bound active eq
    have hh : h < s.length := by omega
    cases hy : s.getD h none with
    | none => rw [H.active h hh,hy] at active; contradiction
    | some y => exact clear' h lo bound y hy ((bits hh hj hy dj).mp eq)

/-- Counting the compiled predicate over offset features recovers the
mission edge count for every product of source and destination tests. -/
theorem detector_count {a : ℕ} (tr : Trace a) (src dst : ℕ → Bool) (v : List Bool)
    (H : FeatureSpec (layout 0 (flatTrace tr)) src dst v) :
    ((List.range (layout 0 (flatTrace tr)).length).map (fun j => (latestReadExpr a j).eval v)).count true =
    (edgeFlags tr.2 (fun uv => src uv.1 && dst uv.2)).count true := by
  rw [← sparse_flag_count]
  congr 1
  apply List.map_congr_left
  exact fun j hj => detector_matches_sparse H j (List.mem_range.mp hj)

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingPayloadDetector -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit

/-- Test a request-index predicate using only the encoded payload. -/
def marked (a : ℕ) (v : List Bool) (j : ℕ) (tag : ℕ → Bool) : Bool :=
  v.getD j false && (List.range j).any (fun k => tag k && aligned a (v.take j) (k+1))

private theorem marks_le {a : ℕ} (s : List (Option (Probe a))) :
    (s.filter Option.isNone).length ≤ (s.flatMap encSym).length := by
  induction s with
  | nil => simp
  | cons x s ih => cases x <;> simp [List.flatMap_cons,encSym] at ih ⊢ <;> omega

theorem marked_spec {a : ℕ} (s : List (Option (Probe a))) (j : ℕ) (tag : ℕ → Bool)
    (hj : j ≤ (s.flatMap encSym).length) :
    marked a (s.flatMap encSym) j tag = ((layout 0 s).getD j none).any (fun z => tag z.1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [marked,Bool.and_eq_true,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨bit,k,_,accept,al⟩
    obtain ⟨p,q,t,split,offset,index⟩ := (probe_offset_iff s j (k+1) hj).mp ⟨al,bit⟩
    rw [(layout_some_iff s j k q).mpr ⟨p,t,split,offset,index⟩]; exact accept
  · intro flag
    cases eq : (layout 0 s).getD j none with
    | none => rw [eq] at flag; contradiction
    | some z =>
      obtain ⟨k,q⟩ := z
      obtain ⟨p,t,_,offset,index⟩ := (layout_some_iff ..).mp eq
      have bound := marks_le p
      have info := (layout_slot_decode s j k q hj).mp eq
      exact ⟨info.2.1,k,by omega,by rw [eq] at flag; exact flag,info.1⟩

private def field (a : ℕ) (v : List Bool) (src dst : ℕ → Bool) (j d : ℕ) : Bool :=
  match d with
  | 0 => marked a v j (fun _ => true)
  | 1 => marked a v j src
  | 2 => !v.getD (j+1) false && marked a v j dst
  | b+3 => v.getD (j+2+b) false

def payloadFeatures (a : ℕ) (v : List Bool) (src dst : ℕ → Bool) : List Bool :=
  List.ofFn (n:=v.length*(a+3)) (fun i => field a v src dst (i.val/(a+3)) (i.val%(a+3)))

private theorem read_field (a : ℕ) (v : List Bool) (src dst : ℕ → Bool) (j d : ℕ)
    (hj : j < v.length) (hd : d < a+3) :
    (payloadFeatures a v src dst).getD (j*(a+3)+d) false=field a v src dst j d := by
  have bound := Nat.mul_le_mul_right (a+3) (show j+1 ≤ v.length from hj)
  rw [Nat.succ_mul] at bound
  have lt : j*(a+3)+d < v.length*(a+3) := by omega
  rw [Nat.mul_comm j (a+3)] at lt
  simp [payloadFeatures,List.getD_eq_getElem?_getD,lt,Nat.mul_comm j (a+3),
    Nat.mul_add_div (by omega : 0<a+3), Nat.div_eq_of_lt hd,Nat.mod_eq_of_lt hd]

theorem payload_features_spec {a : ℕ} (s : List (Option (Probe a))) (src dst : ℕ → Bool) :
    FeatureSpec (layout 0 s) src dst (payloadFeatures a (s.flatMap encSym) src dst) := by
  constructor
  · intro j hj
    rw [layout_len] at hj
    rw [← Nat.add_zero (j*(a+3)),read_field _ _ _ _ _ 0 hj (by omega)]
    unfold field
    rw [marked_spec _ _ _ hj.le]
    cases (layout 0 s).getD j none <;> rfl
  · intro j hj
    rw [layout_len] at hj
    rw [read_field _ _ _ _ _ 1 hj (by omega)]
    exact marked_spec _ _ _ hj.le
  · intro j hj
    rw [layout_len] at hj
    rw [read_field _ _ _ _ _ 2 hj (by omega)]
    simp only [field,marked_spec _ _ _ hj.le]
    cases eq : (layout 0 s).getD j none with
    | none => exact Bool.and_false _
    | some z =>
      obtain ⟨k,q⟩ := z
      rw [((layout_slot_decode _ _ _ _ hj.le).mp eq).2.2.1]; rfl
  · intro j hj z eq b
    rw [layout_len] at hj
    rw [read_field _ _ _ _ _ _ hj (by omega)]
    obtain ⟨k,q⟩ := z
    simpa [Nat.add_comm 3 b.val,field] using ((layout_slot_decode _ _ _ _ hj.le).mp eq).2.2.2 b

/-- Exact count from encoded symbols for arbitrary source and destination classes. -/
theorem payload_detector_count {a : ℕ} (tr : Trace a) (src dst : ℕ → Bool) :
    let v := (flatTrace tr).flatMap encSym
    ((List.range v.length).map (fun j => (latestReadExpr a j).eval (payloadFeatures a v src dst))).count true =
      (edgeFlags tr.2 (fun uv => src uv.1 && dst uv.2)).count true := by
  simpa only [layout_len] using detector_count tr src dst _ (payload_features_spec _ _ _)

/-- Both mission counts computed by the offset detector on the actual symbol payload. -/
theorem payload_crossing_counts {a : ℕ} (tr : Trace a) (e s ℓ : ℕ) :
    let v := (flatTrace tr).flatMap encSym
    let count := fun dst => ((List.range v.length).map (fun j => (latestReadExpr a j).eval
      (payloadFeatures a v (fun x => decide (inEpoch e s ℓ x)) dst))).count true
    count (fun y => decide (inYounger e s y))=edgesE e s ℓ tr.2 ∧
    count (fun y => decide (e≤y))=edgesD e s ℓ tr.2 := by
  dsimp only
  rw [payload_detector_count, payload_detector_count]
  simpa only [Bool.decide_and] using crossing_flag_counts tr.2 e s ℓ

end MixedORAM.PublicRead.CrossingCircuit
end

/- EpochExact -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead
private def edgeAt {a : ℕ} (L : List (ℕ × Probe a)) (j : ℕ) : Option (ℕ × ℕ) :=
  match L[j]? with
  | some (t,q) => if q.isWrite then none else
      ((L.take j).reverse.find? fun x => decide (x.2.addr = q.addr)).map (fun x => (x.1,t))
  | none => none

private theorem read_count {a : ℕ} (L : List (ℕ × Probe a)) (e : ℕ) (n : ℕ) (h : n ≤ L.length) :
    (((List.range n).filterMap (edgeAt L)).filter (fun uv => decide (e ≤ uv.2))).length ≤
      ((L.take n).filter (fun x => decide (e ≤ x.1))).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    have lt : n < L.length := by omega
    have prev := ih lt.le
    rw [List.range_succ,List.filterMap_append,List.filter_append,List.length_append,
      List.take_succ_eq_append_getElem lt,List.filter_append,List.length_append]
    apply Nat.add_le_add prev
    simp only [List.filterMap_cons,List.filterMap_nil,edgeAt,List.getElem?_eq_getElem lt]
    split <;> simp_all
    rename_i b hb
    obtain ⟨_,i,_,rfl⟩ := hb
    by_cases h : e ≤ L[n].1 <;> simp [h]

private def tagged {a : ℕ} (start : ℕ) (tr : ReqTrace a) :=
  (tr.zipIdx start).flatMap fun pt => pt.1.map (fun q => (pt.2,q))
private theorem suffix_count {a : ℕ} (e start : ℕ) (tr : ReqTrace a) :
    ((tagged start tr).filter (fun x => decide (e ≤ x.1))).length =
      ((tr.drop (e-start)).map List.length).sum := by
  induction tr generalizing start with
  | nil => simp [tagged]
  | cons p ps ih =>
    change (((p.map (fun q => (start,q))) ++ tagged (start+1) ps).filter _).length = _
    rw [List.filter_append,List.length_append,ih,List.filter_map]
    by_cases h : e ≤ start
    · simp [h,Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le (by omega : e ≤ start+1)]
    · have hd : e-start = (e-(start+1))+1 := by omega
      simp [h,hd]

private theorem terminal_reads {a w : ℕ} (e : ℕ) (xs : List (StepRecord a w)) :
    ((depEdges (traceOf xs)).filter (fun uv => decide (e ≤ uv.2))).length ≤ terminalProbes e xs := by
  let L := indexedProbes (traceOf xs)
  have h := read_count L e L.length le_rfl
  rw [List.take_length] at h
  change _ ≤ ((xs.drop e).map (·.probes.length)).sum
  refine h.trans_eq ?_
  change ((tagged 0 (traceOf xs)).filter _).length = _
  rw [suffix_count]; simp [traceOf,← List.map_drop,List.map_map,Function.comp_def]

private theorem partition_count {ι : Type} [Fintype ι] (p : ι → ℕ → Prop)
    [∀ i, DecidablePred (p i)] (unique : ∀ t i j, p i t → p j t → i=j)
    (L : List (ℕ × ℕ)) (e : ℕ) :
    ∑ i, (L.filter fun uv => decide (p i uv.1 ∧ e ≤ uv.2)).length ≤
      (L.filter fun uv => decide (e ≤ uv.2)).length := by
  classical
  induction L with
  | nil => simp
  | cons uv L ih =>
    have cons {α : Type} (f : α → Bool) (x : α) (l : List α) :
        ((x::l).filter f).length = (if f x then 1 else 0) + (l.filter f).length := by
      cases h : f x <;> simp [List.filter_cons,h,Nat.add_comm]
    simp only [cons,Finset.sum_add_distrib,decide_eq_true_eq]
    by_cases existsI : ∃ i, p i uv.1 ∧ e ≤ uv.2
    · obtain ⟨i,hi,hend⟩ := existsI
      have eq (j : ι) : (p j uv.1 ∧ e ≤ uv.2) ↔ j=i :=
        ⟨fun hj => unique _ _ _ hj.1 hi,fun h => h ▸ ⟨hi,hend⟩⟩
      simp only [eq,if_pos hend,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      omega
    · simp only [not_exists] at existsI
      simp only [if_neg (existsI _),Finset.sum_const_zero,zero_add]; split <;> omega

/-- A terminal probe can pay for at most one source epoch in a disjoint family. -/
theorem terminal_epoch_packing {a w : ℕ} {ι : Type} [Fintype ι] (e : ℕ) (s len : ι → ℕ)
    (disj : ∀ t i j, inEpoch e (s i) (len i) t → inEpoch e (s j) (len j) t → i=j)
    (xs : List (StepRecord a w)) :
    ∑ i, edgesD e (s i) (len i) (traceOf xs) ≤ terminalProbes e xs :=
  (partition_count _ disj _ e).trans (terminal_reads e xs)
/-- The possible endpoints for one fixed edge form the intersection of two
integer intervals, one for its source and one for its destination. -/
theorem endpoint_incidence (V : Finset ℕ) (s ℓ t v : ℕ) :
    (V.filter (fun e => inEpoch e s ℓ t ∧ inYounger e s v)).card ≤
      min (t+s+ℓ) (v+s) - max (t+s) v := by
  calc
    _ ≤ (Finset.Ioc (max (t+s) v) (min (t+s+ℓ) (v+s))).card := by
      apply Finset.card_le_card; intro e he
      simp only [Finset.mem_filter,inEpoch,inYounger,Finset.mem_Ioc,max_lt_iff,le_min_iff] at he ⊢
      tauto
    _ = _ := Nat.card_Ioc _ _

private def incidence (s ℓ : ℕ) (uv : ℕ × ℕ) :=
  min (uv.1+s+ℓ) (uv.2+s) - max (uv.1+s) uv.2

theorem incidence_bound (s ℓ : ℕ) (uv : ℕ × ℕ) :
    incidence s ℓ uv ≤ min (min s ℓ) (min (uv.2-uv.1) (s+ℓ-(uv.2-uv.1))) := by
  unfold incidence; omega

/-- The incidence of one edge, normalized by the younger span, has bounded
sum along geometrically growing epochs. The gap-sensitive second bound
supports the induction after the first scale where the edge can cross. -/
private theorem geometric_incidence (uv : ℕ × ℕ) (r : ℕ) (hr : 0<r) (J : ℕ) (b : ℕ) (hb : 0<b) :
    let charge (s : ℕ) := (incidence s (r*s) uv : ℝ) / s
    let S := ∑ j ∈ Finset.range J, charge (b*(r+1)^j)
    S ≤ 3 ∧ S ≤ 2*((uv.2-uv.1:ℕ):ℝ)/b := by
  let charge (s : ℕ) := (incidence s (r*s) uv : ℝ) / s
  change (∑ j ∈ Finset.range J, charge (b*(r+1)^j)) ≤ 3 ∧ _
  induction J generalizing b with
  | zero => simp; positivity
  | succ J ih =>
    let B := b*(r+1)
    have bpos : (0:ℝ) < b := by exact_mod_cast hb
    have Bpos : 0<B := Nat.mul_pos hb (Nat.succ_pos _)
    have Bpos' : (0:ℝ)<B := by exact_mod_cast Bpos
    have twice : 2*b ≤ B := by dsimp [B]; nlinarith
    have twice' : 2*(b:ℝ) ≤ B := by exact_mod_cast twice
    have shift (j : ℕ) : b*(r+1)^(j+1) = B*(r+1)^j := by dsimp [B]; rw [pow_succ]; ring
    change (∑ j ∈ Finset.range (J+1), charge (b*(r+1)^j)) ≤ 3 ∧
      (∑ j ∈ Finset.range (J+1), charge (b*(r+1)^j)) ≤ _
    simp only [Finset.sum_range_succ',shift,pow_zero,mul_one]
    obtain ⟨h3,hgap⟩ := ih B Bpos
    change (∑ j ∈ Finset.range J, charge (B*(r+1)^j)) ≤ 2*((uv.2-uv.1:ℕ):ℝ)/B at hgap
    have inc := incidence_bound b (r*b) uv
    have a : charge b ≤ 1 := (div_le_one bpos).mpr (by exact_mod_cast (inc.trans (by omega : _ ≤ b)))
    have v : charge b ≤ ((uv.2-uv.1:ℕ):ℝ)/b := by
      apply div_le_div_of_nonneg_right _ bpos.le
      exact_mod_cast (inc.trans (by omega : _ ≤ uv.2-uv.1))
    constructor
    · by_cases far : B ≤ uv.2-uv.1
      · have eq : b+r*b=B := by dsimp [B]; ring
        have z : incidence b (r*b) uv=0 := by omega
        simpa [charge,z] using h3
      · have hnear : ((uv.2-uv.1:ℕ):ℝ) ≤ B := by exact_mod_cast (Nat.le_of_not_ge far)
        have bound : 2*((uv.2-uv.1:ℕ):ℝ)/B ≤ 2 := (div_le_iff₀ Bpos').mpr (by linarith)
        linarith
    · have bound : 2*((uv.2-uv.1:ℕ):ℝ)/B ≤ ((uv.2-uv.1:ℕ):ℝ)/b := by
        rw [div_le_div_iff₀ Bpos' bpos]; nlinarith [mul_le_mul_of_nonneg_left twice' (Nat.cast_nonneg (uv.2-uv.1) : (0:ℝ) ≤ _)]
      rw [mul_div_assoc,two_mul]; exact add_le_add (hgap.trans bound) v

theorem geometric_endpoint_charge (V : Finset ℕ) (t v r J b : ℕ) (hr : 0<r) (hb : 0<b) :
    ∑ j ∈ Finset.range J, (let s := b*(r+1)^j
      (((V.filter (fun e => inEpoch e s (r*s) t ∧ inYounger e s v)).card : ℝ) / (r*s : ℕ))) ≤
      3/(r:ℝ) := by
  have h := (geometric_incidence (t,v) r hr J b hb).1
  calc
    _ ≤ ∑ j ∈ Finset.range J, ((incidence (b*(r+1)^j) (r*(b*(r+1)^j)) (t,v) : ℝ) / (b*(r+1)^j:ℕ)) / r := by
      apply Finset.sum_le_sum; intro j _
      dsimp only
      rw [← div_mul_eq_div_div, Nat.cast_mul r, mul_comm (r:ℝ)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast endpoint_incidence V _ _ t v
    _ ≤ _ := by rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right h (by positivity)

private theorem crossing_sum (V : Finset ℕ) (s ℓ : ℕ) (L : List (ℕ × ℕ)) :
    ∑ e ∈ V, (L.filter (fun uv => decide (inEpoch e s ℓ uv.1 ∧ inYounger e s uv.2))).length ≤
      (L.map (incidence s ℓ)).sum := by
  induction L with
  | nil => simp
  | cons uv L ih =>
    have h (e : ℕ) :
        ((uv::L).filter (fun z => decide (inEpoch e s ℓ z.1 ∧ inYounger e s z.2))).length =
        (if inEpoch e s ℓ uv.1 ∧ inYounger e s uv.2 then 1 else 0) +
          (L.filter (fun z => decide (inEpoch e s ℓ z.1 ∧ inYounger e s z.2))).length := by
      rw [List.filter_cons]; simp only [decide_eq_true_eq]
      split <;> simp_all [Nat.add_comm]
    simp_rw [h]; rw [Finset.sum_add_distrib]
    simp only [Finset.sum_boole,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (endpoint_incidence V s ℓ uv.1 uv.2) ih

theorem younger_edge_budget {a w : ℕ} (V : Finset ℕ) (s ℓ : ℕ) (xs : List (StepRecord a w)) :
    ∑ e ∈ V, edgesE e s ℓ (traceOf xs) ≤ min s ℓ * totalProbes xs := by
  let L := depEdges (traceOf xs)
  have upper (l : List (ℕ × ℕ)) : (l.map (incidence s ℓ)).sum ≤ min s ℓ * l.length := by
    induction l with
    | nil => simp
    | cons uv l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      have := (incidence_bound s ℓ uv).trans (min_le_left _ _)
      omega
  have count : L.length ≤ totalProbes xs := by
    change (List.filterMap _ _).length ≤ _
    apply (List.length_filterMap_le _ _).trans
    rw [List.length_range]
    have H := suffix_count 0 0 (traceOf xs)
    simpa [tagged,indexedProbes,traceOf,totalProbes,List.map_map,Function.comp_def] using H.le
  exact (crossing_sum V s ℓ L).trans ((upper L).trans (Nat.mul_le_mul_left _ count))

private theorem early_edges {a : ℕ} (L R : List (ℕ × Probe a)) (e : ℕ)
    (late : ∀ x ∈ R, e ≤ x.1) (keep : ℕ × ℕ → Bool) (early : ∀ z, keep z = true → z.2 < e) :
    (((List.range (L++R).length).filterMap (edgeAt (L++R))).filter keep) =
      (((List.range L.length).filterMap (edgeAt L)).filter keep) := by
  rw [List.length_append,List.range_add,List.filterMap_append,List.filter_append]
  have prefEq : (List.range L.length).filterMap (edgeAt (L++R)) =
      (List.range L.length).filterMap (edgeAt L) := by
    apply List.filterMap_congr; intro i hi
    have h := List.mem_range.mp hi
    simp only [edgeAt,List.getElem?_append_left h,List.take_append_of_le_length h.le]
  rw [prefEq]; refine (congrArg (List.append _) (show _ = [] from ?_)).trans (List.append_nil _)
  rw [List.filter_eq_nil_iff]
  intro z hz
  obtain ⟨j,hj,hz⟩ := List.mem_filterMap.mp hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  have lt := List.mem_range.mp hi
  simp only [edgeAt,List.getElem?_append_right (by omega : L.length ≤ L.length+i),
    Nat.add_sub_cancel_left,List.getElem?_eq_getElem lt] at hz
  by_contra! hk
  have he := early z (by simpa using hk)
  have hlate := late R[i] (List.getElem_mem _)
  split at hz <;> simp_all
  obtain ⟨_,_,rfl⟩ := hz
  omega

/-- Appending requests after the endpoint preserves every epoch-to-younger edge. -/
theorem younger_prefix_invariant {a : ℕ} (pref tail : ReqTrace a) (s ℓ : ℕ) :
    edgesE pref.length s ℓ (pref++tail) = edgesE pref.length s ℓ pref := by
  have tags : indexedProbes (pref++tail) = indexedProbes pref ++ tagged pref.length tail := by
    simp [indexedProbes,tagged,List.zipIdx_append]
  unfold edgesE depEdges
  rw [tags]
  apply congrArg List.length
  apply early_edges _ _ pref.length
  · intro x hx
    obtain ⟨⟨ps,j⟩,h,hm⟩ := List.mem_flatMap.mp hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    exact (List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp h).1
  · intro z hz; exact (of_decide_eq_true hz).2.2

section
variable {n w m a : ℕ} (I : Impl n w m a) (A₀ : Fin n → BitVec w) (δ : PMF (Request n w))
    (V : Finset ℕ) (G : ℕ → List (Request n w) → Prop)
    (term : ℕ → List (Request n w) → PMF (List (Request n w)))
private abbrev Obs (n w a : ℕ) := ℕ → List (Request n w) → List (StepRecord a w) → ENNReal
local notation "T" => termExp I A₀ δ V G term
private theorem exp_mono {f g : Obs n w a} (h : ∀ e u r, f e u r ≤ g e u r) : T f ≤ T g := by
  unfold termExp; apply ENNReal.div_le_div_right; unfold termMass
  apply Finset.sum_le_sum; intro e he; gcongr with u
  split
  · gcongr with t r
    exact h _ _ _
  · exact le_rfl
private theorem exp_zero : T (fun _ _ _ => 0) = 0 := by
  simp [termExp,termMass]
private theorem exp_add (f g : Obs n w a) :
    T (fun e u r => f e u r + g e u r) = T f + T g := by
  unfold termExp termMass
  have branch (P : Prop) [Decidable P] (x y : ENNReal) :
      (if P then x+y else 0) = (if P then x else 0)+(if P then y else 0) := by split <;> simp_all
  simp only [mul_add,ENNReal.tsum_add,branch,Finset.sum_add_distrib,ENNReal.add_div]
private theorem exp_sum {ι : Type} (s : Finset ι) (f : ι → Obs n w a) :
    T (fun e u r => ∑ i ∈ s, f i e u r) = ∑ i ∈ s, T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exp_zero I A₀ δ V G term
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [exp_add,ih]

theorem expected_epoch_packing {ι : Type} [Fintype ι] (s len : ι → ℕ)
    (disj : ∀ e t i j, inEpoch e (s i) (len i) t → inEpoch e (s j) (len j) t → i=j) :
    ∑ i, T (fun e _ r => (edgesD e (s i) (len i) (traceOf r) : ENNReal)) ≤
      T (fun e _ r => (terminalProbes e r : ENNReal)) := by
  rw [← exp_sum]; apply exp_mono
  intro e u r
  exact_mod_cast terminal_epoch_packing e s len (disj e) r

theorem terminal_lower_of_epoch {c η d : ℝ} {ω base : ℕ} (fits : base ≤ ω)
    (epochs : ∀ s ℓ : ℕ, base ≤ ℓ → s+ℓ ≤ ω → ENNReal.ofReal c ≤
      T (fun e _ r => (edgesD e s ℓ (traceOf r) : ENNReal)) +
      T (fun e _ r => (edgesE e s ℓ (traceOf r) : ENNReal)) / ENNReal.ofReal (η*d*ℓ)) :
    ENNReal.ofReal c ≤ T (fun e _ r => (terminalProbes e r : ENNReal)) := by
  have z (e : ℕ) (r : List (StepRecord a w)) : edgesE e 0 base (traceOf r) = 0 := by
    simp [edgesE,inYounger]
  have h := epochs 0 base le_rfl (by simpa using fits)
  simp only [z,Nat.cast_zero,exp_zero,ENNReal.zero_div,add_zero] at h
  apply h.trans
  simpa using expected_epoch_packing I A₀ δ V G term (fun _ : Unit => 0) (fun _ => base)
    (fun _ _ _ _ _ _ => Subsingleton.elim _ _)

theorem epoch_family_tradeoff {ι : Type} [Fintype ι] (s len : ι → ℕ) (cost : ι → ENNReal) (C : ENNReal)
    (disj : ∀ e t i j, inEpoch e (s i) (len i) t → inEpoch e (s j) (len j) t → i=j)
    (localBound : ∀ i, C ≤ T (fun e _ r => (edgesD e (s i) (len i) (traceOf r) : ENNReal)) +
      T (fun e _ r => (edgesE e (s i) (len i) (traceOf r) : ENNReal)) / cost i) :
    Fintype.card ι * C ≤ T (fun e _ r => (terminalProbes e r : ENNReal)) +
      ∑ i, T (fun e _ r => (edgesE e (s i) (len i) (traceOf r) : ENNReal)) / cost i := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => localBound i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_add_distrib] at h
  exact h.trans (add_le_add_left (expected_epoch_packing I A₀ δ V G term s len disj) _)
end
end MixedORAM.PublicRead
end

set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead
theorem runFrom_take {n w m a : ℕ} (I : Impl n w m a) (u v : List (Request n w))
    (s : Memory a w × ClientState m w) :
    (I.runFrom (u++v) s).map (List.take u.length) = I.runFrom u s := by
  induction u generalizing s with
  | nil => exact PMF.map_const _ _
  | cons r rs ih =>
    rcases s with ⟨M,st⟩
    simp only [List.cons_append,Impl.runFrom,PMF.map_bind,List.length_cons]
    congr 1; funext P
    rw [← ih (s:=((P.run M).2.2.2,(P.run M).2.2.1))]
    rw [PMF.map_comp,PMF.map_comp]; rfl

theorem exec_take_prefix {n w m a : ℕ} (I : Impl n w m a) (A₀ : Fin n → BitVec w)
    (u v : List (Request n w)) :
    (I.exec A₀ (u++v)).map (List.take u.length) = I.exec A₀ u := by
  unfold Impl.exec Impl.run
  simp only [PMF.map_bind,PMF.map_comp]
  congr 1; funext x
  change ((I.runFrom (u++v) _).map (List.take u.length)) = (I.runFrom u _).map id
  rw [runFrom_take,PMF.map_id]

theorem iid_length {α : Type} (δ : PMF α) (e : ℕ) (u : List α)
    (h : u ∈ (iidList δ e).support) : u.length = e := by
  induction e generalizing u with
  | zero => have : u = [] := by simpa [iidList] using h
            simp [this]
  | succ e ih =>
    simp only [iidList,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at h
    obtain ⟨x,_,t,ht,rfl⟩ := h
    simp [ih t ht]

theorem iid_take_prefix {α : Type} (δ : PMF α) (e t : ℕ) :
    (iidList δ (e+t)).map (List.take e) = iidList δ e := by
  induction e with
  | zero => exact PMF.map_const _ _
  | succ e ih =>
    simp only [Nat.succ_add,iidList,PMF.map_bind]; congr 1; funext x
    rw [← ih,PMF.map_comp,PMF.map_comp]; rfl

private theorem bind_congr_support {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  ext y; simp only [PMF.bind_apply]; apply tsum_congr; intro x
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · simp [(p.apply_eq_zero_iff x).mpr hx]

theorem workload_take_prefix {n w m a : ℕ} (I : Impl n w m a) (A₀ : Fin n → BitVec w)
    (δ : PMF (Request n w)) (e t : ℕ) :
    (workExec I A₀ δ (e+t)).map (fun q => (q.1.take e,q.2.take e)) = workExec I A₀ δ e := by
  unfold workExec
  rw [PMF.map_bind,← iid_take_prefix δ e t,PMF.bind_map]
  apply bind_congr_support; intro u hu
  have hlen := iid_length _ _ _ hu
  have he : (u.take e).length = e := by simp [hlen]
  have h := exec_take_prefix I A₀ (u.take e) (u.drop e)
  rw [List.take_append_drop,he] at h
  change ((I.exec A₀ u).map _).map _ = (I.exec A₀ (u.take e)).map _
  rw [← h,PMF.map_comp,PMF.map_comp]; rfl
end MixedORAM.PublicRead
end
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead
private theorem EpochExact_expBind {α β : Type} (p : PMF α) (q : α → PMF β) (f : β → ENNReal) :
    pexp (p.bind q) f = pexp p (fun x => pexp (q x) f) := by
  unfold pexp
  simp_rw [PMF.bind_apply,← ENNReal.tsum_mul_right,mul_assoc]
  rw [ENNReal.tsum_comm]; simp_rw [ENNReal.tsum_mul_left]
private theorem EpochExact_expMap {α β : Type} (p : PMF α) (g : α → β) (f : β → ENNReal) :
    pexp (p.map g) f = pexp p (fun x => f (g x)) := by
  classical
  unfold PMF.map
  rw [EpochExact_expBind]
  unfold pexp; congr 1; funext x
  simp [PMF.pure_apply,ite_mul]
private theorem expFinSum {α ι : Type} (p : PMF α) (J : Finset ι) (f : ι → α → ENNReal) :
    (∑ i ∈ J, pexp p (f i)) = pexp p (fun x => ∑ i ∈ J, f i x) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [pexp]
  | insert i J hi ih =>
    simp only [Finset.sum_insert hi]; rw [ih]; simp only [pexp,mul_add,ENNReal.tsum_add]
private def ecost {a w : ℕ} (e s ℓ : ℕ) (res : List (StepRecord a w)) : ENNReal :=
  edgesE e s ℓ (traceOf res)

private theorem ecost_take {a w : ℕ} (e s ℓ : ℕ) (res : List (StepRecord a w)) :
    ecost e s ℓ (res.take e) = ecost e s ℓ res := by
  by_cases h : res.length ≤ e
  · simp [List.take_of_length_le h]
  have le : e ≤ res.length := by omega
  have H := younger_prefix_invariant (traceOf (res.take e)) (traceOf (res.drop e)) s ℓ
  have len : (traceOf (res.take e)).length = e := by simp [traceOf,Nat.min_eq_left le]
  rw [len] at H
  simp only [traceOf,← List.map_append,List.take_append_drop] at H
  unfold ecost traceOf; exact_mod_cast H.symm

section
variable {n w m a : ℕ} (I : Impl n w m a) (A₀ : Fin n → BitVec w) (δ : PMF (Request n w))
    (V : Finset ℕ) (G : ℕ → List (Request n w) → Prop)
    (term : ℕ → List (Request n w) → PMF (List (Request n w)))
private theorem ecost_suffix (e s ℓ : ℕ) (u v : List (Request n w)) (hu : u.length=e) :
    pexp (I.exec A₀ (u++v)) (ecost e s ℓ) = pexp (I.exec A₀ u) (ecost e s ℓ) := by
  have H := congrArg (fun p => pexp p (ecost e s ℓ)) (exec_take_prefix I A₀ u v)
  simpa only [hu,EpochExact_expMap,ecost_take] using H

private theorem same_work (N e s ℓ : ℕ) (he : e ≤ N) :
    pexp (workExec I A₀ δ e) (fun q => ecost e s ℓ q.2) =
      pexp (workExec I A₀ δ N) (fun q => ecost e s ℓ q.2) := by
  have H := workload_take_prefix I A₀ δ e (N-e)
  rw [Nat.add_sub_of_le he] at H
  rw [← H,EpochExact_expMap]; simp only [ecost_take]

theorem younger_mass_budget (N s ℓ : ℕ) (ends : ∀ e ∈ V, e ≤ N) :
    termMass I A₀ δ V G term (fun e _ r => (edgesE e s ℓ (traceOf r) : ENNReal)) ≤
      (V.card : ENNReal)⁻¹ * ((min s ℓ : ℕ) : ENNReal) *
        pexp (workExec I A₀ δ N) (fun q => (totalProbes q.2 : ENNReal)) := by
  classical
  let P := workExec I A₀ δ N
  have one (e : ℕ) (he : e ∈ V) :
      (∑' u, iidList δ e u *
        (if G e u then ∑' τ, term e u τ * pexp (I.exec A₀ (u++τ)) (ecost e s ℓ) else 0)) ≤
      pexp P (fun q => ecost e s ℓ q.2) := by
    rw [← same_work I A₀ δ N e s ℓ (ends e he)]
    unfold workExec; rw [EpochExact_expBind]; simp_rw [EpochExact_expMap]
    apply ENNReal.tsum_le_tsum; intro u
    by_cases hu : u ∈ (iidList δ e).support
    · apply mul_le_mul_of_nonneg_left _ bot_le
      split
      · simp_rw [ecost_suffix I A₀ e s ℓ u _ (iid_length δ e u hu),ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
        exact le_rfl
      · exact bot_le
    · simp [((iidList δ e).apply_eq_zero_iff u).mpr hu]
  calc
    _ ≤ ∑ e ∈ V, (V.card : ENNReal)⁻¹ * pexp P (fun q => ecost e s ℓ q.2) := by
      apply Finset.sum_le_sum; intro e he; exact mul_le_mul_of_nonneg_left (one e he) bot_le
    _ = (V.card : ENNReal)⁻¹ * pexp P (fun q => ∑ e ∈ V, ecost e s ℓ q.2) := by
      rw [← Finset.mul_sum,expFinSum]
    _ ≤ (V.card : ENNReal)⁻¹ * pexp P (fun q => ((min s ℓ : ℕ) : ENNReal) * (totalProbes q.2 : ENNReal)) := by
      gcongr with q
      apply ENNReal.tsum_le_tsum; intro q
      apply mul_le_mul_of_nonneg_left _ bot_le
      dsimp only [ecost]
      exact_mod_cast younger_edge_budget V s ℓ q.2
    _ = _ := by
      unfold pexp
      simp_rw [mul_left_comm (P _) ((min s ℓ : ℕ) : ENNReal),ENNReal.tsum_mul_left]
      rw [mul_assoc]

/-- Endpoint averaging and conditioning expressed in the normalization of Lemma A.6. -/
theorem younger_conditioned_budget (N s ℓ : ℕ) (g : ℝ) (hN : 0 < N)
    (ends : ∀ e ∈ V, e ≤ N) (dense : (N : ℝ) ≤ 4 * V.card)
    (good : ENNReal.ofReal g ≤ termProbG I A₀ δ V G term) :
    termExp I A₀ δ V G term (fun e _ r => (edgesE e s ℓ (traceOf r) : ENNReal)) ≤
      (4 * ((min s ℓ : ℕ) : ENNReal) * TN I A₀ δ N) / ENNReal.ofReal g := by
  have den : N ≤ 4*V.card := by exact_mod_cast dense
  have hv : V.card ≠ 0 := by omega
  have hratio : (V.card : ENNReal)⁻¹ * N ≤ 4 := by
    rw [mul_comm,← div_eq_mul_inv]
    apply (ENNReal.div_le_iff_le_mul (Or.inl (by exact_mod_cast hv)) (Or.inl (ENNReal.natCast_ne_top _))).mpr
    exact_mod_cast den
  have norm : TN I A₀ δ N * N =
      pexp (workExec I A₀ δ N) (fun q => (totalProbes q.2 : ENNReal)) :=
    ENNReal.div_mul_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top _)
  unfold termExp
  apply ENNReal.div_le_div _ good
  refine (younger_mass_budget I A₀ δ V G term N s ℓ ends).trans ?_
  rw [← norm]
  calc
    _ = ((V.card : ENNReal)⁻¹ * N) * ((min s ℓ : ℕ) : ENNReal) * TN I A₀ δ N := by ac_rfl
    _ ≤ _ := by gcongr
end
end MixedORAM.PublicRead
end
noncomputable section
namespace MixedORAM.PublicRead
private def span (b r j : ℕ) := b*(r+1)^j
private def width (b r j : ℕ) := r*span b r j
private theorem edgeCount {a w : ℕ} (xs : List (StepRecord a w)) :
    (depEdges (traceOf xs)).length ≤ totalProbes xs := by
  change (List.filterMap _ _).length ≤ _
  apply (List.length_filterMap_le _ _).trans
  rw [List.length_range]
  have H := suffix_count 0 0 (traceOf xs)
  simpa [tagged,indexedProbes,traceOf,totalProbes,List.map_map,Function.comp_def] using H.le

private theorem list_budget {ι : Type} (J : Finset ι) (V : Finset ℕ) (s ℓ : ι → ℕ)
    (C : ℝ) (bound : ∀ t v : ℕ, ∑ j ∈ J,
      (((V.filter (fun e => inEpoch e (s j) (ℓ j) t ∧ inYounger e (s j) v)).card : ℝ) / (ℓ j)) ≤ C)
    (L : List (ℕ × ℕ)) :
    ∑ j ∈ J, (∑ e ∈ V, (((L.filter fun z => decide (inEpoch e (s j) (ℓ j) z.1 ∧
      inYounger e (s j) z.2)).length : ℝ))) / ℓ j ≤ C * L.length := by
  induction L with
  | nil => simp
  | cons z L ih =>
    have one (j : ι) (e : ℕ) :
        (((z::L).filter (fun uv => decide (inEpoch e (s j) (ℓ j) uv.1 ∧ inYounger e (s j) uv.2))).length : ℝ) =
        (if inEpoch e (s j) (ℓ j) z.1 ∧ inYounger e (s j) z.2 then (1:ℝ) else 0) +
        ((L.filter (fun uv => decide (inEpoch e (s j) (ℓ j) uv.1 ∧ inYounger e (s j) uv.2))).length : ℝ) := by
      rw [List.filter_cons]; simp only [decide_eq_true_eq]; split <;> simp_all [add_comm]
    simp_rw [one,Finset.sum_add_distrib,Finset.sum_boole,add_div,Finset.sum_add_distrib]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    linarith [bound z.1 z.2]

theorem geometric_trace_budget {a w : ℕ} (xs : List (StepRecord a w)) (V : Finset ℕ)
    (r J b : ℕ) (hr : 0<r) (hb : 0<b) :
    ∑ j ∈ Finset.range J, (∑ e ∈ V, (edgesE e (span b r j) (width b r j) (traceOf xs) : ℝ)) /
      width b r j ≤ 3 / (r:ℝ) * totalProbes xs := by
  have H := list_budget (Finset.range J) V (span b r) (width b r) (3/(r:ℝ))
    (fun t v => geometric_endpoint_charge V t v r J b hr hb) (depEdges (traceOf xs))
  exact H.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast edgeCount xs) (by positivity))

section
variable {n w m a : ℕ} (I : Impl n w m a) (A₀ : Fin n → BitVec w) (δ : PMF (Request n w))
    (V : Finset ℕ) (G : ℕ → List (Request n w) → Prop)
    (term : ℕ → List (Request n w) → PMF (List (Request n w)))
private theorem single_to_full (N s ℓ : ℕ) (ends : ∀ e ∈ V, e ≤ N) :
    termMass I A₀ δ V G term (fun e _ r => (edgesE e s ℓ (traceOf r) : ENNReal)) ≤
      (V.card : ENNReal)⁻¹ * pexp (workExec I A₀ δ N) (fun q => ∑ e ∈ V, ecost e s ℓ q.2) := by
  classical
  let P := workExec I A₀ δ N
  have one (e : ℕ) (he : e ∈ V) :
      (∑' u, iidList δ e u *
        (if G e u then ∑' τ, term e u τ * pexp (I.exec A₀ (u++τ)) (ecost e s ℓ) else 0)) ≤
      pexp P (fun q => ecost e s ℓ q.2) := by
    rw [← same_work I A₀ δ N e s ℓ (ends e he)]
    unfold workExec; rw [EpochExact_expBind]; simp_rw [EpochExact_expMap]
    apply ENNReal.tsum_le_tsum; intro u
    by_cases hu : u ∈ (iidList δ e).support
    · apply mul_le_mul_of_nonneg_left _ bot_le
      split
      · simp_rw [ecost_suffix I A₀ e s ℓ u _ (iid_length δ e u hu),ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
        exact le_rfl
      · exact bot_le
    · simp [((iidList δ e).apply_eq_zero_iff u).mpr hu]
  calc
    _ ≤ ∑ e ∈ V, (V.card : ENNReal)⁻¹ * pexp P (fun q => ecost e s ℓ q.2) := by
      apply Finset.sum_le_sum; intro e he; exact mul_le_mul_of_nonneg_left (one e he) bot_le
    _ = (V.card : ENNReal)⁻¹ * pexp P (fun q => ∑ e ∈ V, ecost e s ℓ q.2) := by
      rw [← Finset.mul_sum,expFinSum]

private theorem expScale {α : Type} (P : PMF α) (f : α → ENNReal) (x : ENNReal) :
    pexp P f * x = pexp P (fun q => f q * x) := by
  unfold pexp; rw [← ENNReal.tsum_mul_right]; simp only [mul_assoc]

theorem geometric_workload_budget (N r J b : ℕ) (hr : 0<r) (hb : 0<b)
    (ends : ∀ e ∈ V, e ≤ N) :
    ∑ j ∈ Finset.range J, termMass I A₀ δ V G term
      (fun e _ xs => ecost e (span b r j) (width b r j) xs) / width b r j ≤
      (V.card : ENNReal)⁻¹ * (3/r) * pexp (workExec I A₀ δ N) (fun q => (totalProbes q.2 : ENNReal)) := by
  let P := workExec I A₀ δ N
  let f (j : ℕ) (q : List (Request n w) × List (StepRecord a w)) :=
    ∑ e ∈ V, ecost e (span b r j) (width b r j) q.2
  have sample (q : List (Request n w) × List (StepRecord a w)) :
      ∑ j ∈ Finset.range J, f j q / width b r j ≤ (3 / (r:ENNReal)) * totalProbes q.2 := by
    have hw (j : ℕ) : 0 < ((width b r j):ℝ) := by dsimp [width,span]; positivity
    have H := ENNReal.ofReal_le_ofReal (geometric_trace_budget q.2 V r J b hr hb)
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity),ENNReal.ofReal_mul (by positivity)] at H
    have castSum (j : ℕ) := ENNReal.ofReal_sum_of_nonneg (s:=V) (fun e _ =>
      (Nat.cast_nonneg (edgesE e (span b r j) (width b r j) (traceOf q.2)) : (0:ℝ) ≤ _))
    simp only [ENNReal.ofReal_div_of_pos (hw _),castSum] at H
    simpa only [ENNReal.ofReal_div_of_pos (by exact_mod_cast hr : (0:ℝ)<r),ENNReal.ofReal_ofNat,
      ENNReal.ofReal_natCast,f,ecost] using H
  calc
    _ ≤ ∑ j ∈ Finset.range J, ((V.card : ENNReal)⁻¹ * pexp P (f j)) / width b r j := by
      apply Finset.sum_le_sum; intro j _; apply ENNReal.div_le_div_right
      exact single_to_full I A₀ δ V G term N _ _ ends
    _ = (V.card : ENNReal)⁻¹ * pexp P (fun q => ∑ j ∈ Finset.range J, f j q / width b r j) := by
      simp only [div_eq_mul_inv,mul_assoc,expScale,← Finset.mul_sum,expFinSum]
    _ ≤ (V.card : ENNReal)⁻¹ * pexp P (fun q => (3 / (r:ENNReal)) * totalProbes q.2) := by
      apply mul_le_mul_of_nonneg_left _ bot_le; unfold pexp
      exact ENNReal.tsum_le_tsum fun q => mul_le_mul_of_nonneg_left (sample q) bot_le
    _ = _ := by
      simp_rw [mul_comm (3/(r:ENNReal)) (totalProbes _ : ENNReal),← expScale]; dsimp [P]; ac_rfl
end
end MixedORAM.PublicRead
end
noncomputable section
namespace MixedORAM.PublicRead
private theorem strip_incidence (uv : ℕ × ℕ) (r : ℕ) (hr : 0<r) (k : ℕ) (hk : k≤r) (J : ℕ) (b : ℕ) (hb : 0<b) :
    let charge (s : ℕ) := (incidence (k*s) s uv : ℝ) / s
    let S := ∑ j ∈ Finset.range J, charge (b*(r+1)^j)
    S ≤ 3 ∧ S ≤ 2*((uv.2-uv.1:ℕ):ℝ)/b := by
  let charge (s : ℕ) := (incidence (k*s) s uv : ℝ) / s
  change (∑ j ∈ Finset.range J, charge (b*(r+1)^j)) ≤ 3 ∧ _
  induction J generalizing b with
  | zero => simp; positivity
  | succ J ih =>
    let B := b*(r+1)
    have bpos : (0:ℝ) < b := by exact_mod_cast hb
    have Bpos : 0<B := Nat.mul_pos hb (Nat.succ_pos _)
    have Bpos' : (0:ℝ)<B := by exact_mod_cast Bpos
    have twice : 2*b ≤ B := by dsimp [B]; nlinarith
    have twice' : 2*(b:ℝ) ≤ B := by exact_mod_cast twice
    have shift (j : ℕ) : b*(r+1)^(j+1) = B*(r+1)^j := by dsimp [B]; rw [pow_succ]; ring
    change (∑ j ∈ Finset.range (J+1), charge (b*(r+1)^j)) ≤ 3 ∧
      (∑ j ∈ Finset.range (J+1), charge (b*(r+1)^j)) ≤ _
    simp only [Finset.sum_range_succ',shift,pow_zero,mul_one]
    obtain ⟨h3,hgap⟩ := ih B Bpos
    change (∑ j ∈ Finset.range J, charge (B*(r+1)^j)) ≤ 2*((uv.2-uv.1:ℕ):ℝ)/B at hgap
    have inc := incidence_bound (k*b) b uv
    have a : charge b ≤ 1 := (div_le_one bpos).mpr (by exact_mod_cast (inc.trans (by omega : _ ≤ b)))
    have v : charge b ≤ ((uv.2-uv.1:ℕ):ℝ)/b := by
      apply div_le_div_of_nonneg_right _ bpos.le
      exact_mod_cast (inc.trans (by omega : _ ≤ uv.2-uv.1))
    constructor
    · by_cases far : B ≤ uv.2-uv.1
      · have eq : k*b+b≤B := by dsimp [B]; nlinarith [Nat.mul_le_mul_right b hk]
        have z : incidence (k*b) b uv=0 := by omega
        simpa [charge,z] using h3
      · have hnear : ((uv.2-uv.1:ℕ):ℝ) ≤ B := by exact_mod_cast (Nat.le_of_not_ge far)
        have bound : 2*((uv.2-uv.1:ℕ):ℝ)/B ≤ 2 := (div_le_iff₀ Bpos').mpr (by linarith)
        linarith
    · have bound : 2*((uv.2-uv.1:ℕ):ℝ)/B ≤ ((uv.2-uv.1:ℕ):ℝ)/b := by
        rw [div_le_div_iff₀ Bpos' bpos]; nlinarith [mul_le_mul_of_nonneg_left twice' (Nat.cast_nonneg (uv.2-uv.1) : (0:ℝ) ≤ _)]
      rw [mul_div_assoc,two_mul]; exact add_le_add (hgap.trans bound) v


theorem strip_endpoint_charge (V : Finset ℕ) (t v r k J b : ℕ) (hr : 0<r) (hb : 0<b) (hk : k≤r) :
    ∑ j ∈ Finset.range J, (let s := span b r j
      (((V.filter (fun e => inEpoch e (k*s) s t ∧ inYounger e (k*s) v)).card : ℝ) / s)) ≤ 3 := by
  apply le_trans _ (strip_incidence (t,v) r hr k hk J b hb).1
  apply Finset.sum_le_sum; intro j _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast endpoint_incidence V _ _ t v
theorem strip_trace_budget {a w : ℕ} (xs : List (StepRecord a w)) (V : Finset ℕ)
    (r k J b : ℕ) (hr : 0<r) (hb : 0<b) (hk : k≤r) :
    ∑ j ∈ Finset.range J, (∑ e ∈ V, (edgesE e (k*span b r j) (span b r j) (traceOf xs) : ℝ)) /
      span b r j ≤ 3 * totalProbes xs := by
  have H := list_budget (Finset.range J) V (fun j => k*span b r j) (span b r) 3
    (fun t v => strip_endpoint_charge V t v r k J b hr hb hk) (depEdges (traceOf xs))
  exact H.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast edgeCount xs) (by positivity))

section
variable {n w m a : ℕ} (I : Impl n w m a) (A₀ : Fin n → BitVec w) (δ : PMF (Request n w))
    (V : Finset ℕ) (G : ℕ → List (Request n w) → Prop)
    (term : ℕ → List (Request n w) → PMF (List (Request n w)))
theorem strip_workload_budget (N r k J b : ℕ) (hr : 0<r) (hb : 0<b) (hk : k≤r)
    (ends : ∀ e ∈ V, e ≤ N) :
    ∑ j ∈ Finset.range J, termMass I A₀ δ V G term
      (fun e _ xs => ecost e (k*span b r j) (span b r j) xs) / span b r j ≤
      (V.card : ENNReal)⁻¹ * 3 * pexp (workExec I A₀ δ N) (fun q => (totalProbes q.2 : ENNReal)) := by
  let P := workExec I A₀ δ N
  let f (j : ℕ) (q : List (Request n w) × List (StepRecord a w)) :=
    ∑ e ∈ V, ecost e (k*span b r j) (span b r j) q.2
  have sample (q : List (Request n w) × List (StepRecord a w)) :
      ∑ j ∈ Finset.range J, f j q / span b r j ≤ (3:ENNReal) * totalProbes q.2 := by
    have hw (j : ℕ) : 0 < ((span b r j):ℝ) := by dsimp [width,span]; positivity
    have H := ENNReal.ofReal_le_ofReal (strip_trace_budget q.2 V r k J b hr hb hk)
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)] at H
    have castSum (j : ℕ) := ENNReal.ofReal_sum_of_nonneg (s:=V) (fun e _ =>
      (Nat.cast_nonneg (edgesE e (k*span b r j) (span b r j) (traceOf q.2)) : (0:ℝ) ≤ _))
    simp only [ENNReal.ofReal_div_of_pos (hw _),castSum] at H
    simpa only [ENNReal.ofReal_div_of_pos (by exact_mod_cast hr : (0:ℝ)<r),ENNReal.ofReal_ofNat,
      ENNReal.ofReal_natCast,f,ecost] using H
  calc
    _ ≤ ∑ j ∈ Finset.range J, ((V.card : ENNReal)⁻¹ * pexp P (f j)) / span b r j := by
      apply Finset.sum_le_sum; intro j _; apply ENNReal.div_le_div_right
      exact single_to_full I A₀ δ V G term N _ _ ends
    _ = (V.card : ENNReal)⁻¹ * pexp P (fun q => ∑ j ∈ Finset.range J, f j q / span b r j) := by
      simp only [div_eq_mul_inv,mul_assoc,expScale,← Finset.mul_sum,expFinSum]
    _ ≤ (V.card : ENNReal)⁻¹ * pexp P (fun q => (3:ENNReal) * totalProbes q.2) := by
      apply mul_le_mul_of_nonneg_left _ bot_le; unfold pexp
      exact ENNReal.tsum_le_tsum fun q => mul_le_mul_of_nonneg_left (sample q) bot_le
    _ = _ := by
      simp_rw [mul_comm (3:ENNReal) (totalProbes _ : ENNReal),← expScale]; dsimp [P]; ac_rfl
end
end MixedORAM.PublicRead
end

set_option autoImplicit false
namespace MixedORAM.PublicRead
/-- Optimizing the integer branching factor and the number of complete scales. -/
theorem branching_log_tradeoff {c K : ℝ} (hc : 0<c) (hK : 0<K) :
    ∃ c₁ : ℝ, 0<c₁ ∧ ∀ (b ω : ℕ) (x y : ℝ), 0<b → 2*b≤ω → 0≤x → c≤y →
      (∀ r J : ℕ, 0<r → b*(r+1)^J ≤ ω → J*c ≤ y+K*x/r) →
      c₁*Real.logb 2 (2+(ω:ℝ)/b) ≤ y*Real.logb 2 (2+x/y) := by
  let F := 1+Real.logb 2 (K+2)
  have hF : 0<F := by dsimp [F]; have := Real.logb_nonneg (by norm_num : (1:ℝ)<2) (by linarith : 1≤K+2); linarith
  refine ⟨c/(6*F),by positivity,?_⟩
  intro b ω x y hb hω hx hy grid
  have hy' : 0<y := hc.trans_le hy
  let r := ⌊K*x/y⌋₊ + 1
  have hr : 0<r := Nat.succ_pos _
  have rlow : K*x/y ≤ (r:ℝ) := (Nat.lt_floor_add_one _).le.trans_eq (by simp [r])
  have rup : (r:ℝ)+1 ≤ K*(x/y)+2 := by
    have h := Nat.floor_le (by positivity : 0≤K*x/y)
    simp only [r,Nat.cast_add,Nat.cast_one]; linarith [show K*x/y=K*(x/y) by ring]
  let J := Nat.log (r+1) (ω/b)
  have hdiv : 0 < ω/b := Nat.div_pos (by omega) hb
  have fits : b*(r+1)^J ≤ ω :=
    (Nat.mul_le_mul_left b (Nat.pow_log_le_self _ hdiv.ne')).trans (Nat.mul_div_le ω b)
  have next : ω < b*(r+1)^(J+1) := by
    have h := Nat.lt_pow_succ_log_self (by omega : 1<r+1) (ω/b)
    simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hb).mp h
  have est := grid r J hr fits
  have rr : (0:ℝ)<r := by exact_mod_cast hr
  have jcost : (J:ℝ)*c ≤ 2*y := by
    have h1 := (div_le_iff₀ hy').mp rlow
    have h2 : K*x/r ≤ y := (div_le_iff₀ rr).mpr (by linarith)
    linarith
  let L := Real.logb 2 (2+x/y)
  have hL : 1 ≤ L := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by have := div_nonneg hx hy'.le; linarith)
  have baseBound : Real.logb 2 ((r:ℝ)+1) ≤ F*L := by
    have h : (r:ℝ)+1 ≤ (K+2)*(2+x/y) := by nlinarith [div_nonneg hx hy'.le]
    have H := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h
    rw [Real.logb_mul (by positivity) (by positivity)] at H
    have hlog := Real.logb_nonneg (by norm_num : (1:ℝ)<2) (by linarith : 1≤K+2)
    change _ ≤ (1+Real.logb 2 (K+2))*L
    change _ ≤ Real.logb 2 (K+2)+L at H
    nlinarith [mul_nonneg hlog (sub_nonneg.mpr hL)]
  have bx : (0:ℝ)<b := by exact_mod_cast hb
  have ratio : (ω:ℝ)/b ≤ ((r:ℝ)+1)^(J+1) := by
    apply (div_le_iff₀ bx).mpr
    rw [mul_comm]; exact_mod_cast next.le
  have big : 1 ≤ ((r:ℝ)+1)^(J+1) := one_le_pow₀ (by linarith)
  have top : Real.logb 2 (2+(ω:ℝ)/b) ≤ 2+((J:ℝ)+1)*(F*L) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity : 0<2+(ω:ℝ)/b)
      (by linarith : 2+(ω:ℝ)/b ≤ 4*((r:ℝ)+1)^(J+1))
    rw [Real.logb_mul (by norm_num) (by positivity),Real.logb_pow] at h
    have four : Real.logb 2 4=2 := by
      rw [show (4:ℝ)=2^2 by norm_num,Real.logb_pow,Real.logb_self_eq_one (by norm_num)]; norm_num
    rw [four,Nat.cast_add,Nat.cast_one] at h
    exact h.trans (by gcongr)
  have Fone : 1≤F := by dsimp [F]; have := Real.logb_nonneg (by norm_num : (1:ℝ)<2) (by linarith : 1≤K+2); linarith
  have FL : 1≤F*L := one_le_mul_of_one_le_of_one_le Fone hL
  have good : ((J:ℝ)+3)*c ≤ 5*y := by linarith
  have top' : Real.logb 2 (2+(ω:ℝ)/b) ≤ ((J:ℝ)+3)*(F*L) := by nlinarith
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ c*(((J:ℝ)+3)*(F*L)) := mul_le_mul_of_nonneg_left top' hc.le
    _ = (((J:ℝ)+3)*c)*(F*L) := by ring
    _ ≤ (5*y)*(F*L) := mul_le_mul_of_nonneg_right good (by positivity)
    _ ≤ _ := by change _ ≤ y*L*(6*F); nlinarith [mul_pos hy' (by positivity : 0<F*L)]
end MixedORAM.PublicRead
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead
section
variable {n w m a : ℕ} (I : Impl n w m a) (A₀ : Fin n → BitVec w) (δ : PMF (Request n w))
    (V : Finset ℕ) (G : ℕ → List (Request n w) → Prop)
    (term : ℕ → List (Request n w) → PMF (List (Request n w)))
local notation "T" => termExp I A₀ δ V G term
local notation "Y" => T (fun e _ xs => (terminalProbes e xs : ENNReal))

private theorem strip_normalized {N b r k J : ℕ} {η d g : ℝ} (hb : 0<b) (hr : 0<r) (hk : k≤r)
    (hN : 0<N) (ends : ∀ e ∈ V, e≤N) (dense : (N:ℝ) ≤ 4*V.card)
    (hg : 0<g) (hη : 0<η) (hd : 0<d) (good : ENNReal.ofReal g ≤ termProbG I A₀ δ V G term) :
    ∑ j : Fin J, (let l := b*(r+1)^(j:ℕ)
      T (fun e _ xs => (edgesE e (k*l) l (traceOf xs) : ENNReal)) / ENNReal.ofReal (η*d*l)) ≤
      ENNReal.ofReal (12/(g*η))*(TN I A₀ δ N/ENNReal.ofReal d) := by
  let l (i : ℕ) := b*(r+1)^i
  let s (i : ℕ) := k*l i
  change ∑ i : Fin J, T (fun e _ xs => (edgesE e (s i) (l i) (traceOf xs) : ENNReal)) /
      ENNReal.ofReal (η*d*l i) ≤ _
  let mass (j : ℕ) := termMass I A₀ δ V G term (fun e _ xs => (edgesE e (s j) (l j) (traceOf xs) : ENNReal))
  let p := termProbG I A₀ δ V G term
  let P := pexp (workExec I A₀ δ N) (fun q => (totalProbes q.2 : ENNReal))
  have geom : ∑ j ∈ Finset.range J, mass j / l j ≤ (V.card:ENNReal)⁻¹ * 3 * P :=
    strip_workload_budget I A₀ δ V G term N r k J b hr hb hk ends
  have invmul {a b : ENNReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : (a*b)⁻¹ = a⁻¹*b⁻¹ := ENNReal.mul_inv (Or.inr hb) (Or.inl ha)
  have prob (i : ℕ) : T (fun e _ xs => (edgesE e (s i) (l i) (traceOf xs) : ENNReal)) /
      ENNReal.ofReal (η*d*l i) = mass i / l i * (p⁻¹*(ENNReal.ofReal η)⁻¹*(ENNReal.ofReal d)⁻¹) := by
    simp only [termExp,ENNReal.ofReal_mul (mul_pos hη hd).le,ENNReal.ofReal_mul hη.le,ENNReal.ofReal_natCast,
      div_eq_mul_inv, mass,p]
    rw [invmul (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (ENNReal.natCast_ne_top _),
      invmul ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    ring
  simp_rw [prob]; rw [← Finset.sum_mul,Fin.sum_univ_eq_sum_range (fun i => mass i / l i)]
  have hv : V.card ≠ 0 := by
    have h : N≤4*V.card := by exact_mod_cast dense
    omega
  have hratio : (V.card:ENNReal)⁻¹*N ≤ 4 := by
    rw [mul_comm,← div_eq_mul_inv]
    apply (ENNReal.div_le_iff_le_mul (Or.inl (by exact_mod_cast hv)) (Or.inl (ENNReal.natCast_ne_top _))).mpr
    exact_mod_cast dense
  have norm : TN I A₀ δ N * N=P := ENNReal.div_mul_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top _)
  have massBound := mul_le_mul_of_nonneg_right geom (show 0≤p⁻¹*(ENNReal.ofReal η)⁻¹*(ENNReal.ofReal d)⁻¹ from bot_le)
  refine massBound.trans ?_
  rw [← norm,ENNReal.ofReal_div_of_pos (mul_pos hg hη),ENNReal.ofReal_mul hg.le,ENNReal.ofReal_ofNat]
  simp only [div_eq_mul_inv,invmul ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  calc
    _ = ((V.card:ENNReal)⁻¹*N)*3*p⁻¹*((ENNReal.ofReal η)⁻¹*(ENNReal.ofReal d)⁻¹*TN I A₀ δ N) := by ring
    _ ≤ 4*3*(ENNReal.ofReal g)⁻¹*((ENNReal.ofReal η)⁻¹*(ENNReal.ofReal d)⁻¹*TN I A₀ δ N) := by
      gcongr
    _ = _ := by ring
set_option maxHeartbeats 350000 in
theorem strip_grid_bound {N ω b r J : ℕ} {c η d g : ℝ} (hb : 0<b) (hr : 0<r) (hN : 0<N)
    (fit : b*(r+1)^J ≤ ω) (ends : ∀ e ∈ V, e≤N) (dense : (N:ℝ) ≤ 4*V.card)
    (hg : 0<g) (hη : 0<η) (hd : 0<d) (good : ENNReal.ofReal g ≤ termProbG I A₀ δ V G term)
    (epochs : ∀ s ℓ : ℕ, b ≤ ℓ → s+ℓ ≤ ω → ENNReal.ofReal c ≤
      T (fun e _ xs => (edgesD e s ℓ (traceOf xs) : ENNReal)) +
      T (fun e _ xs => (edgesE e s ℓ (traceOf xs) : ENNReal)) / ENNReal.ofReal (η*d*ℓ)) :
    r*J*ENNReal.ofReal c ≤ Y + r*(ENNReal.ofReal (12/(g*η))*(TN I A₀ δ N/ENNReal.ofReal d)) := by
  let B (i : ℕ) := b*(r+1)^i
  let s (i : Fin r × Fin J) := (i.1.val+1)*B i.2
  let l (i : Fin r × Fin J) := B i.2
  have mono : Monotone B := fun i j h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
  have low (i : Fin r × Fin J) : B i.2 ≤ s i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have endBound (i : Fin r × Fin J) : s i+l i ≤ B (i.2.val+1) := by
    have h : i.1.val+2 ≤ r+1 := by have := i.1.isLt; omega
    calc
      _ = (i.1.val+2)*B i.2 := by dsimp [s,l]; ring
      _ ≤ (r+1)*B i.2 := Nat.mul_le_mul_right _ h
      _ = _ := by dsimp [B]; rw [pow_succ]; ring
  have sep (i j : Fin r × Fin J) (lt : i.2<j.2) : s i+l i ≤ s j :=
    (endBound i).trans ((mono (Nat.succ_le_of_lt lt)).trans (low j))
  have same (i j : Fin r × Fin J) (eq : i.2=j.2) (lt : i.1<j.1) : s i+l i ≤ s j := by
    have h : i.1.val+2 ≤ j.1.val+1 := by change i.1.val<j.1.val at lt; omega
    calc
      _ = (i.1.val+2)*B j.2 := by dsimp [s,l]; rw [eq]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ h
  have disj (e t : ℕ) (i j : Fin r × Fin J) (hi : inEpoch e (s i) (l i) t)
      (hj : inEpoch e (s j) (l j) t) : i=j := by
    have ov1 : s i+l i > s j := by unfold inEpoch at *; omega
    have ov2 : s j+l j > s i := by unfold inEpoch at *; omega
    rcases lt_trichotomy i.2 j.2 with lt|eq|gt
    · exact False.elim ((not_lt_of_ge (sep i j lt)) ov1)
    · rcases lt_trichotomy i.1 j.1 with lt|eq'|gt
      · exact False.elim ((not_lt_of_ge (same i j eq lt)) ov1)
      · exact Prod.ext eq' eq
      · exact False.elim ((not_lt_of_ge (same j i eq.symm gt)) ov2)
    · exact False.elim ((not_lt_of_ge (sep j i gt)) ov2)
  have per (i : Fin r × Fin J) := epochs (s i) (l i)
    (show b ≤ l i by simpa [B,l] using (mono (Nat.zero_le i.2.val)))
    ((endBound i).trans ((mono (Nat.succ_le_of_lt i.2.isLt)).trans fit))
  have H := epoch_family_tradeoff (ι:=Fin r × Fin J) I A₀ δ V G term s l
    (fun i => ENNReal.ofReal (η*d*l i)) (ENNReal.ofReal c) disj per
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at H
  apply H.trans; apply add_le_add_right
  let f (i : Fin r × Fin J) := T (fun e _ xs => (edgesE e (s i) (l i) (traceOf xs) : ENNReal)) / ENNReal.ofReal (η*d*l i)
  change ∑ i, f i ≤ _
  rw [Fintype.sum_prod_type f]
  calc
    _ ≤ ∑ _ : Fin r, ENNReal.ofReal (12/(g*η))*(TN I A₀ δ N/ENNReal.ofReal d) := by
      apply Finset.sum_le_sum; intro k _
      exact strip_normalized I A₀ δ V G term (N:=N) (b:=b) (r:=r) (k:=k.val+1) (J:=J)
        (η:=η) (d:=d) (g:=g) hb hr (Nat.succ_le_of_lt k.isLt) hN ends dense hg hη hd good
    _ = _ := by simp
end
end MixedORAM.PublicRead
end
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead
section
variable {n w m a : ℕ} (I : Impl n w m a) (A₀ : Fin n → BitVec w) (δ : PMF (Request n w))
    (V : Finset ℕ) (G : ℕ → List (Request n w) → Prop)
    (term : ℕ → List (Request n w) → PMF (List (Request n w)))
local notation "T" => termExp I A₀ δ V G term
local notation "Y" => T (fun e _ xs => (terminalProbes e xs : ENNReal))

theorem scale_grid_bound {N ω b r J : ℕ} {c η d g : ℝ} (hb : 0<b) (hr : 0<r) (hN : 0<N)
    (fit : b*(r+1)^J ≤ ω) (ends : ∀ e ∈ V, e≤N) (dense : (N:ℝ) ≤ 4*V.card)
    (hg : 0<g) (hη : 0<η) (hd : 0<d) (good : ENNReal.ofReal g ≤ termProbG I A₀ δ V G term)
    (epochs : ∀ s ℓ : ℕ, b ≤ ℓ → s+ℓ ≤ ω → ENNReal.ofReal c ≤
      T (fun e _ xs => (edgesD e s ℓ (traceOf xs) : ENNReal)) +
      T (fun e _ xs => (edgesE e s ℓ (traceOf xs) : ENNReal)) / ENNReal.ofReal (η*d*ℓ)) :
    J*ENNReal.ofReal c ≤ Y + ENNReal.ofReal (12/(g*η))*(TN I A₀ δ N/ENNReal.ofReal d)/r := by
  let s (i : ℕ) := b*(r+1)^i
  let l (i : ℕ) := r*s i
  have adjacent (i : ℕ) : s i+l i=s (i+1) := by dsimp [l,s]; rw [pow_succ]; ring
  have mono : Monotone s := fun i j h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
  have disj (e t : ℕ) (i j : Fin J) (hi : inEpoch e (s i) (l i) t) (hj : inEpoch e (s j) (l j) t) : i=j := by
    apply Fin.ext; by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · have H := mono (Nat.succ_le_of_lt h)
      have H' : s i+l i ≤ s j := (adjacent i).le.trans H
      unfold inEpoch at *; omega
    · have H := mono (Nat.succ_le_of_lt h)
      have H' : s j+l j ≤ s i := (adjacent j).le.trans H
      unfold inEpoch at *; omega
  have low (i : Fin J) : b ≤ l i := by
    have h : s 0 ≤ s i := mono (Nat.zero_le _)
    simp only [s,pow_zero,mul_one] at h
    exact h.trans (Nat.le_mul_of_pos_left _ hr)
  have per (i : Fin J) := epochs (s i) (l i)
    (low i)
    ((adjacent i).le.trans ((mono (Nat.succ_le_of_lt i.isLt)).trans fit))
  have H := epoch_family_tradeoff I A₀ δ V G term (fun i : Fin J => s i) (fun i => l i)
    (fun i => ENNReal.ofReal (η*d*l i)) (ENNReal.ofReal c) disj per
  simp only [Fintype.card_fin] at H
  apply H.trans; apply add_le_add_right
  let mass (j : ℕ) := termMass I A₀ δ V G term (fun e _ xs => (edgesE e (s j) (l j) (traceOf xs) : ENNReal))
  let p := termProbG I A₀ δ V G term
  let P := pexp (workExec I A₀ δ N) (fun q => (totalProbes q.2 : ENNReal))
  have geom : ∑ j ∈ Finset.range J, mass j / l j ≤ (V.card:ENNReal)⁻¹ * (3/r) * P :=
    geometric_workload_budget I A₀ δ V G term N r J b hr hb ends
  have invmul {a b : ENNReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : (a*b)⁻¹ = a⁻¹*b⁻¹ := ENNReal.mul_inv (Or.inr hb) (Or.inl ha)
  have prob (i : ℕ) : T (fun e _ xs => (edgesE e (s i) (l i) (traceOf xs) : ENNReal)) /
      ENNReal.ofReal (η*d*l i) = mass i / l i * (p⁻¹*(ENNReal.ofReal η)⁻¹*(ENNReal.ofReal d)⁻¹) := by
    simp only [termExp,ENNReal.ofReal_mul (mul_pos hη hd).le,ENNReal.ofReal_mul hη.le,ENNReal.ofReal_natCast,
      div_eq_mul_inv, mass,p]
    rw [invmul (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (ENNReal.natCast_ne_top _),
      invmul ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    ring
  simp_rw [prob]; rw [← Finset.sum_mul,Fin.sum_univ_eq_sum_range (fun i => mass i / l i)]
  have hv : V.card ≠ 0 := by
    have h : N≤4*V.card := by exact_mod_cast dense
    omega
  have hratio : (V.card:ENNReal)⁻¹*N ≤ 4 := by
    rw [mul_comm,← div_eq_mul_inv]
    apply (ENNReal.div_le_iff_le_mul (Or.inl (by exact_mod_cast hv)) (Or.inl (ENNReal.natCast_ne_top _))).mpr
    exact_mod_cast dense
  have norm : TN I A₀ δ N * N=P := ENNReal.div_mul_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top _)
  have massBound := mul_le_mul_of_nonneg_right geom (show 0≤p⁻¹*(ENNReal.ofReal η)⁻¹*(ENNReal.ofReal d)⁻¹ from bot_le)
  refine massBound.trans ?_
  rw [← norm,ENNReal.ofReal_div_of_pos (mul_pos hg hη),ENNReal.ofReal_mul hg.le,ENNReal.ofReal_ofNat]
  simp only [div_eq_mul_inv,invmul ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  calc
    _ = ((V.card:ENNReal)⁻¹*N)*3*p⁻¹*((ENNReal.ofReal η)⁻¹*(ENNReal.ofReal d)⁻¹*(r:ENNReal)⁻¹*TN I A₀ δ N) := by ring
    _ ≤ 4*3*(ENNReal.ofReal g)⁻¹*((ENNReal.ofReal η)⁻¹*(ENNReal.ofReal d)⁻¹*(r:ENNReal)⁻¹*TN I A₀ δ N) := by
      gcongr
    _ = _ := by ring
end
end MixedORAM.PublicRead
end
set_option autoImplicit false
namespace MixedORAM.PublicRead

theorem lemma_A_6_first_tradeoff (c η g : ℝ) (hc : 0 < c) (hη : 0 < η) (hg : 0 < g) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ 
      ∀ (n w m a : ℕ) (I : Impl n w m a) (A₀ : Fin n → BitVec w) (δ : PMF (Request n w))
        (N ω ℓ₀ : ℕ) (V : Finset ℕ) (G₀ : ℕ → List (Request n w) → Prop)
        (term : ℕ → List (Request n w) → PMF (List (Request n w))) (d : ℝ),
        1 ≤ ℓ₀ → 2 * ℓ₀ ≤ ω → (∀ e ∈ V, ω ≤ e ∧ e ≤ N) → (N : ℝ) ≤ 4 * V.card →
        ENNReal.ofReal g ≤ termProbG I A₀ δ V G₀ term →
        (∀ (e : ℕ) (u : List (Request n w)), ∀ τ ∈ (term e u).support, τ.length ≤ 2) →
        0 < d →
        (∀ s ℓ : ℕ, ℓ₀ ≤ ℓ → s + ℓ ≤ ω →
          ENNReal.ofReal c ≤
            termExp I A₀ δ V G₀ term (fun e _ res => (edgesD e s ℓ (traceOf res) : ENNReal)) +
              termExp I A₀ δ V G₀ term (fun e _ res => (edgesE e s ℓ (traceOf res) : ENNReal)) /
                ENNReal.ofReal (η * d * ℓ)) →
        let Y : ENNReal :=
          termExp I A₀ δ V G₀ term (fun e _ res => (terminalProbes e res : ENNReal))
        let X : ENNReal := TN I A₀ δ N / ENNReal.ofReal d
        let hstar : ℝ := Real.logb 2 (2 + (ω : ℝ) / ℓ₀)
        ENNReal.ofReal c ≤ Y ∧
          (Y = ⊤ ∨ X = ⊤ ∨ c₁ * hstar ≤ Y.toReal * Real.logb 2 (2 + X.toReal / Y.toReal)) := by
  let K := 12/(g*η)
  obtain ⟨c₁,hc₁,opt⟩ := branching_log_tradeoff hc (show 0<K by dsimp [K]; positivity)
  refine ⟨c₁,hc₁,?_⟩
  intro n w m a I A₀ δ N ω b V G term d hb hω ends dense good _ hd epochs
  let Y := termExp I A₀ δ V G term (fun e _ res => (terminalProbes e res : ENNReal))
  let X := TN I A₀ δ N / ENNReal.ofReal d
  have lower := terminal_lower_of_epoch I A₀ δ V G term (by omega : b≤ω) epochs
  refine ⟨lower,?_⟩
  by_cases hy : Y=⊤
  · exact Or.inl hy
  by_cases hx : X=⊤
  · exact Or.inr (Or.inl hx)
  refine Or.inr (Or.inr ?_)
  have den : N≤4*V.card := by exact_mod_cast dense
  have hN : 0<N := by
    by_contra! h
    have hempty : V = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr; intro e he
      have := ends e he; omega
    have bad : termProbG I A₀ δ V G term = 0 := by simp [hempty,termProbG,termMass]
    rw [bad] at good
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hg)) good
  have ylb := ENNReal.toReal_mono hy lower
  rw [ENNReal.toReal_ofReal hc.le] at ylb
  apply opt b ω X.toReal Y.toReal hb hω ENNReal.toReal_nonneg ylb
  intro r J hr fits
  have grid := scale_grid_bound I A₀ δ V G term hb hr hN fits (fun e he => (ends e he).2) dense hg hη hd good epochs
  change (J:ENNReal)*ENNReal.ofReal c ≤ Y+ENNReal.ofReal K*X/r at grid
  have finite : Y+ENNReal.ofReal K*X/r ≠ ⊤ := by finiteness
  have h := ENNReal.toReal_mono finite grid
  rw [ENNReal.toReal_add hy (by finiteness)] at h
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_ofReal (show 0 ≤ K by dsimp [K]; positivity),ENNReal.toReal_natCast] using h
end MixedORAM.PublicRead
namespace MixedORAM.PublicRead

theorem lemma_A_6 (c η g : ℝ) (hc : 0 < c) (hη : 0 < η) (hg : 0 < g) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c₀ : ℝ, 0 < c₀ → ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (n w m a : ℕ) (I : Impl n w m a) (A₀ : Fin n → BitVec w) (δ : PMF (Request n w))
        (N ω ℓ₀ : ℕ) (V : Finset ℕ) (G₀ : ℕ → List (Request n w) → Prop)
        (term : ℕ → List (Request n w) → PMF (List (Request n w))) (d : ℝ),
        1 ≤ ℓ₀ → 2 * ℓ₀ ≤ ω → (∀ e ∈ V, ω ≤ e ∧ e ≤ N) → (N : ℝ) ≤ 4 * V.card →
        ENNReal.ofReal g ≤ termProbG I A₀ δ V G₀ term →
        (∀ (e : ℕ) (u : List (Request n w)), ∀ τ ∈ (term e u).support, τ.length ≤ 2) →
        0 < d →
        (∀ s ℓ : ℕ, ℓ₀ ≤ ℓ → s + ℓ ≤ ω →
          ENNReal.ofReal c ≤
            termExp I A₀ δ V G₀ term (fun e _ res => (edgesD e s ℓ (traceOf res) : ENNReal)) +
              termExp I A₀ δ V G₀ term (fun e _ res => (edgesE e s ℓ (traceOf res) : ENNReal)) /
                ENNReal.ofReal (η * d * ℓ)) →
        let Y : ENNReal :=
          termExp I A₀ δ V G₀ term (fun e _ res => (terminalProbes e res : ENNReal))
        let X : ENNReal := TN I A₀ δ N / ENNReal.ofReal d
        let hstar : ℝ := Real.logb 2 (2 + (ω : ℝ) / ℓ₀)
        ENNReal.ofReal c ≤ Y ∧
          (Y = ⊤ ∨ X = ⊤ ∨ c₁ * hstar ≤ Y.toReal * Real.logb 2 (2 + X.toReal / Y.toReal)) ∧
          (ENNReal.ofReal c₀ ≤ X → X = ⊤ ∨ Y = ⊤ ∨ c₂ * hstar ≤ Phi X.toReal Y.toReal) := by
  obtain ⟨c₁,hc₁,first⟩ := lemma_A_6_first_tradeoff c η g hc hη hg
  refine ⟨c₁,hc₁,?_⟩
  intro c₀ hc₀
  let K := 12/(g*η)
  have hK : 0<K := by dsimp [K]; positivity
  let A := K+c/c₀
  have hA : 0<A := by dsimp [A]; positivity
  have hAK : K ≤ A := by dsimp [A]; linarith [div_pos hc hc₀]
  have hAc : c/A ≤ c₀ := by
    apply (div_le_iff₀ hA).mpr
    have eq := div_mul_cancel₀ c hc₀.ne'
    dsimp [A]; nlinarith [mul_pos hc₀ hK]
  obtain ⟨c',hc',opt⟩ := branching_log_tradeoff (div_pos hc hA) (one_div_pos.mpr hA)
  refine ⟨min c₁ c',lt_min hc₁ hc',?_⟩
  intro n w m a I A₀ δ N ω b V G term d hb hω ends dense good short hd epochs
  obtain ⟨lower,one⟩ := first n w m a I A₀ δ N ω b V G term d hb hω ends dense good short hd epochs
  refine ⟨lower,one,?_⟩
  let Y := termExp I A₀ δ V G term (fun e _ res => (terminalProbes e res : ENNReal))
  let X := TN I A₀ δ N / ENNReal.ofReal d
  intro hstart
  by_cases hx : X=⊤
  · exact Or.inl hx
  by_cases hy : Y=⊤
  · exact Or.inr (Or.inl hy)
  refine Or.inr (Or.inr ?_)
  have xlb := ENNReal.toReal_mono hx hstart
  rw [ENNReal.toReal_ofReal hc₀.le] at xlb
  have ylb := ENNReal.toReal_mono hy lower
  rw [ENNReal.toReal_ofReal hc.le] at ylb
  change c ≤ Y.toReal at ylb
  change c₀ ≤ X.toReal at xlb
  have xpos := hc₀.trans_le xlb
  have ypos := hc.trans_le ylb
  let H := Real.logb 2 (2+(ω:ℝ)/b)
  change min c₁ c' * H ≤ Phi X.toReal Y.toReal
  have hH : 0≤H := Real.logb_nonneg (by norm_num) (by have := div_nonneg (Nat.cast_nonneg ω : (0:ℝ)≤_) (Nat.cast_nonneg b); linarith)
  by_cases order : Y.toReal ≤ X.toReal
  · rw [Phi,if_neg (not_or.mpr ⟨xpos.ne',ypos.ne'⟩),min_eq_right order,max_eq_left order]
    have bound := (one.resolve_left hy).resolve_left hx
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hH).trans bound
  have rev := le_of_not_ge order
  rw [Phi,if_neg (not_or.mpr ⟨xpos.ne',ypos.ne'⟩),min_eq_left rev,max_eq_right rev]
  apply (mul_le_mul_of_nonneg_right (min_le_right _ _) hH).trans
  apply opt b ω Y.toReal X.toReal hb hω ENNReal.toReal_nonneg (hAc.trans xlb)
  intro r J hr fits
  have hN : 0<N := by
    by_contra! h
    have hempty : V = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr; intro e he
      have := ends e he; omega
    have bad : termProbG I A₀ δ V G term = 0 := by simp [hempty,termProbG,termMass]
    rw [bad] at good
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hg)) good
  have grid := strip_grid_bound I A₀ δ V G term hb hr hN fits (fun e he => (ends e he).2) dense hg hη hd good epochs
  change (r:ENNReal)*J*ENNReal.ofReal c ≤ Y+r*(ENNReal.ofReal K*X) at grid
  have finite : Y+r*(ENNReal.ofReal K*X) ≠ ⊤ := by finiteness
  have h := ENNReal.toReal_mono finite grid
  rw [ENNReal.toReal_add hy (by finiteness)] at h
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hc.le,ENNReal.toReal_ofReal hK.le] at h
  have rr : (0:ℝ)<r := by exact_mod_cast hr
  have hkx := mul_le_mul_of_nonneg_right hAK xpos.le
  field_simp [hA.ne',rr.ne']
  nlinarith [mul_le_mul_of_nonneg_left hkx rr.le]

end MixedORAM.PublicRead
end

/- ReferenceEpochBounds -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead
private theorem ReferenceEpochBounds_expBind {α β : Type} (p : PMF α) (q : α → PMF β) (f : β → ENNReal) :
    pexp (p.bind q) f = pexp p (fun x => pexp (q x) f) := by
  unfold pexp
  simp_rw [PMF.bind_apply,← ENNReal.tsum_mul_right,mul_assoc]
  rw [ENNReal.tsum_comm]; simp_rw [ENNReal.tsum_mul_left]
private theorem ReferenceEpochBounds_expMap {α β : Type} (p : PMF α) (g : α → β) (f : β → ENNReal) :
    pexp (p.map g) f = pexp p (fun x => f (g x)) := by
  classical
  unfold PMF.map
  rw [ReferenceEpochBounds_expBind]
  unfold pexp; congr 1; funext x
  simp [PMF.pure_apply,ite_mul]
private theorem ReferenceEpochBounds_pexp_const {α : Type} (P : PMF α) (k : ENNReal) : pexp P (fun _ => k) = k := by
  simp [pexp,ENNReal.tsum_mul_right,PMF.tsum_coe]

private theorem ReferenceEpochBounds_private_count_mean {α : Type} (P : PMF α) (f : α → Bool) (N : ℕ) :
    pexp (iidList P N) (fun l => ((l.filter f).length : ENNReal)) =
    N * pexp P (fun x => if f x then 1 else 0) := by
  induction N with
  | zero => simp [iidList,pexp,PMF.pure_apply,ite_mul]
  | succ N ih =>
    rw [iidList,ReferenceEpochBounds_expBind]; simp_rw [ReferenceEpochBounds_expMap]
    have H (x : α) : pexp (iidList P N) (fun l => (((x::l).filter f).length : ENNReal)) =
        (if f x then 1 else 0) + N * pexp P (fun t => if f t then 1 else 0) := by
      cases h : f x
      · simpa [h] using ih
      · simp only [List.filter_cons,h,if_true,List.length_cons,Nat.cast_add,Nat.cast_one]
        unfold pexp at ih ⊢; simp only [mul_add,mul_one,ENNReal.tsum_add,PMF.tsum_coe]; rw [ih,add_comm]
    simp only [H]; unfold pexp; simp only [mul_add,ENNReal.tsum_add,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
    simp only [Nat.cast_succ,add_mul,one_mul]; ac_rfl

private def writes {n w : ℕ} (u : List (Request n w)) :=
  u.filter (fun r => decide (r.op.kind = .write))

private theorem safe_count {n w : ℕ} (ω : ℕ) (u : List (Request n w)) :
    n ≤ (safeSet ω u).card + (writes (u.drop (u.length-ω))).length := by
  classical
  let l := u.drop (u.length-ω)
  let used := ((writes l).map (·.op.addr)).toFinset
  have h : Finset.univ ⊆ safeSet ω u ∪ used := by
    intro i _
    by_cases hi : i ∈ used
    · exact Finset.mem_union_right _ hi
    · apply Finset.mem_union_left
      simp only [safeSet,Finset.mem_filter,Finset.mem_univ,true_and,List.all_eq_true]
      intro r hr
      by_cases hw : r.op.kind = .write
      · have hn : r.op.addr ≠ i := by
          intro eq
          apply hi; simp only [used,List.mem_toFinset,List.mem_map]
          exact ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true hw⟩,eq⟩
        simp [hn]
      · simp [hw]
  have c := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  have cu : used.card ≤ (writes l).length := by simpa [used] using (((writes l).map (·.op.addr)).toFinset_card_le)
  simpa [l] using c.trans (Nat.add_le_add_left cu _)

private theorem ReferenceEpochBounds_iid_drop {α : Type} (P : PMF α) (e k : ℕ) (h : k≤e) :
    (iidList P e).map (List.drop k) = iidList P (e-k) := by
  induction k generalizing e with
  | zero => rw [show (List.drop 0 : List α → List α) = id by funext x; simp]; simpa using PMF.map_id (iidList P e)
  | succ k ih =>
    cases e with
    | zero => omega
    | succ e =>
      rw [iidList,PMF.map_bind]; simp_rw [PMF.map_comp]
      change ((P.bind fun _ => (iidList P e).map (List.drop k))) = _
      rw [PMF.bind_const,ih e (by omega),Nat.succ_sub_succ]

private theorem write_prob (wl : Workload) (n w : ℕ) [NeZero n] {p : ℝ} (hp : 0<p) (hp1 : p≤1) :
    pexp (reqDist wl n w p) (fun r => if decide (r.op.kind = .write) then 1 else 0) ≤ ENNReal.ofReal p := by
  unfold reqDist; rw [ReferenceEpochBounds_expBind]
  cases wl <;> unfold pexp <;> simp only [tsum_fintype,Fintype.sum_bool]
  all_goals
    change (coin p true * pexp _ _ + coin p false * pexp _ _) ≤ _
    simp only [ReferenceEpochBounds_expBind,ReferenceEpochBounds_expMap,if_true,Bool.false_eq_true,if_false,Op.kind,decide_true,decide_false,
      Bool.true_eq_false,ReferenceEpochBounds_pexp_const]
    simp [ReferenceEpochBounds_pexp_const,coin,PMF.ofFintype_apply,min_eq_left hp1,max_eq_right hp.le,Op.kind]

private theorem suffix_writes {n w : ℕ} [NeZero n] (wl : Workload) {p : ℝ} (hp : 0<p) (hp1 : p≤1)
    (e ω : ℕ) : pexp (iidList (reqDist wl n w p) e) (fun u => ((writes (u.drop (e-ω))).length : ENNReal)) ≤
      ω*ENNReal.ofReal p := by
  rw [← ReferenceEpochBounds_expMap (iidList (reqDist wl n w p) e) (List.drop (e-ω)) (fun u => ((writes u).length : ENNReal)), ReferenceEpochBounds_iid_drop _ _ _ (Nat.sub_le _ _)]
  change pexp _ (fun l : List (Request n w) => ((l.filter (fun r => decide (r.op.kind = .write))).length : ENNReal)) ≤ _
  rw [ReferenceEpochBounds_private_count_mean]
  exact mul_le_mul' (by exact_mod_cast (show e-(e-ω) ≤ ω by omega)) (write_prob wl n w hp hp1)

private theorem expCongr {α : Type} (P : PMF α) {f g : α → ENNReal}
    (h : ∀ x ∈ P.support, f x ≤ g x) : pexp P f ≤ pexp P g := by
  apply ENNReal.tsum_le_tsum; intro x
  by_cases hx : x ∈ P.support
  · exact mul_le_mul_of_nonneg_left (h x hx) bot_le
  · simp [(P.apply_eq_zero_iff x).mpr hx]

open Classical in
theorem reference_safe_probability {n w : ℕ} [NeZero n] (wl : Workload) {p : ℝ}
    (hp : 0<p) (hp1 : p≤1) (e : ℕ) :
    (7/8 : ENNReal) ≤ pexp (iidList (reqDist wl n w p) e)
      (fun u => if refG0 (omegaW n p) e u then 1 else 0) := by
  classical
  let ω := omegaW n p
  let P := iidList (reqDist wl n w p) e
  let f (u : List (Request n w)) : ENNReal := if refG0 ω e u then 1 else 0
  let k := (16:ℝ)/n
  have hn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have hk : 0≤k := by dsimp [k]; positivity
  have hstep : pexp P (fun _ => 1) ≤ pexp P (fun u => f u + ENNReal.ofReal k * (writes (u.drop (e-ω))).length) := by
    apply expCongr; intro u hu
    have he : u.length=e := by
      clear * - hu
      dsimp [P] at hu
      induction e generalizing u with
      | zero => have h : u=[] := by simpa [iidList] using hu
                simp [h]
      | succ e ih =>
        simp only [iidList,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hu
        obtain ⟨_,_,xs,hxs,rfl⟩ := hu
        simp [ih xs hxs]
    by_cases h : refG0 ω e u
    · simp [f,h]
    · have hbad : ((safeSet ω u).card : ℝ) < 15*n/16 := lt_of_not_ge h
      have count := safe_count ω u; rw [he] at count
      have cnt : (n:ℝ) ≤ (safeSet ω u).card + ((writes (u.drop (e-ω))).length : ℕ) := by exact_mod_cast count
      have large : 1 ≤ k*((writes (u.drop (e-ω))).length : ℝ) := by
        dsimp [k]; rw [div_mul_eq_mul_div,le_div_iff₀ hn]; linarith
      simpa [f,h,ENNReal.ofReal_mul hk] using ENNReal.ofReal_le_ofReal large
  rw [ReferenceEpochBounds_pexp_const] at hstep
  have lin : pexp P (fun u => f u + ENNReal.ofReal k * (writes (u.drop (e-ω))).length) =
      pexp P f + ENNReal.ofReal k * pexp P (fun u => ((writes (u.drop (e-ω))).length : ENNReal)) := by
    simp only [pexp,mul_add,ENNReal.tsum_add,mul_left_comm (P _) (ENNReal.ofReal k),ENNReal.tsum_mul_left]
  have window : k*((ω:ℝ)*p) ≤ 1/8 := by
    have hfloor : (ω:ℝ) ≤ n/(128*p) := Nat.floor_le (by positivity)
    have H := (le_div_iff₀ (by positivity)).mp hfloor
    dsimp [k]; rw [div_mul_eq_mul_div,div_le_iff₀ hn]; linarith
  have tail := mul_le_mul_of_nonneg_left (suffix_writes (n:=n) (w:=w) wl hp hp1 e ω) (show 0≤ENNReal.ofReal k from bot_le)
  have ww : ENNReal.ofReal k * ((ω:ENNReal)*ENNReal.ofReal p) ≤ 1/8 := by
    simpa only [ENNReal.ofReal_mul hk,ENNReal.ofReal_mul (Nat.cast_nonneg ω),ENNReal.ofReal_natCast,
      ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<8),ENNReal.ofReal_one,ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal window
  rw [lin] at hstep
  have finalBound : 1 ≤ pexp P f + (1/8 : ENNReal) := hstep.trans (add_le_add_right (tail.trans ww) _)
  have H := tsub_le_iff_right.mpr finalBound
  have eq := ENNReal.ofReal_sub 1 (by norm_num : (0:ℝ)≤1/8)
  norm_num [ENNReal.ofReal_div_of_pos] at eq
  convert H using 1 <;> simpa [div_eq_mul_inv] using eq
end MixedORAM.PublicRead
end

set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead

theorem reference_good_mass {n w m a : ℕ} [NeZero n] (I : Impl n w m a) (A₀ : Fin n → BitVec w)
    (wl : Workload) {p : ℝ} (hp : 0<p) (hp1 : p≤1) {N : ℕ} (hN : 2≤N) :
    ENNReal.ofReal (7/8) ≤ termProbG I A₀ (reqDist wl n w p) (endpoints N)
      (refG0 (omegaW n p)) (refTerm (omegaW n p)) := by
  classical
  have hv : (endpoints N).card ≠ 0 := by
    apply Finset.card_ne_zero.mpr
    exact ⟨N-1,Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩⟩
  have bound (e : ℕ) := reference_safe_probability (n:=n) (w:=w) wl hp hp1 e
  unfold termProbG termMass
  simp only [mul_one,PMF.tsum_coe]
  change _ ≤ ∑ e ∈ endpoints N, ((endpoints N).card : ENNReal)⁻¹ *
    pexp (iidList (reqDist wl n w p) e) (fun u => if refG0 (omegaW n p) e u then 1 else 0)
  calc
    _ = ∑ _ ∈ endpoints N, ((endpoints N).card : ENNReal)⁻¹ * (7/8) := by
      simp only [Finset.sum_const,nsmul_eq_mul,← mul_assoc,
        ENNReal.mul_inv_cancel (by exact_mod_cast hv) (ENNReal.natCast_ne_top _),one_mul]
      norm_num [ENNReal.ofReal_div_of_pos]
    _ ≤ _ := Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (bound e) bot_le

/-- Specialization of the epoch lemma to the actual public-read reference law. -/
theorem reference_epoch_tradeoffs (c η : ℝ) (hc : 0<c) (hη : 0<η) :
    ∃ c₁ : ℝ, 0<c₁ ∧ ∀ c₀ : ℝ, 0<c₀ → ∃ c₂ : ℝ, 0<c₂ ∧
    ∀ (n w m a N b : ℕ) [NeZero n] (I : Impl n w m a) (A₀ : Fin n → BitVec w)
      (wl : Workload) (p : ℝ), 0<p → p≤1/2 → 4*(n:ℝ)/p ≤ N →
      0<b → 2*b ≤ omegaW n p →
      (∀ s ℓ : ℕ, b≤ℓ → s+ℓ≤omegaW n p → ENNReal.ofReal c ≤
        refExp I A₀ wl p N (fun e _ xs => (edgesD e s ℓ (traceOf xs) : ENNReal)) +
        refExp I A₀ wl p N (fun e _ xs => (edgesE e s ℓ (traceOf xs) : ENNReal)) / ENNReal.ofReal (η*p*ℓ)) →
      let Y := refExp I A₀ wl p N (fun e _ xs => (terminalProbes e xs : ENNReal))
      let X := TN I A₀ (reqDist wl n w p) N / ENNReal.ofReal p
      let h := Real.logb 2 (2+(omegaW n p : ℝ)/b)
      ENNReal.ofReal c ≤ Y ∧ (Y=⊤ ∨ X=⊤ ∨ c₁*h ≤ Y.toReal*Real.logb 2 (2+X.toReal/Y.toReal)) ∧
        (ENNReal.ofReal c₀ ≤ X → X=⊤ ∨ Y=⊤ ∨ c₂*h ≤ Phi X.toReal Y.toReal) := by
  obtain ⟨c₁,hc₁,rest⟩ := lemma_A_6 c η (7/8) hc hη (by norm_num)
  refine ⟨c₁,hc₁,?_⟩
  intro c₀ hc₀
  obtain ⟨c₂,hc₂,grid⟩ := rest c₀ hc₀
  refine ⟨c₂,hc₂,?_⟩
  intro n w m a N b _ I A₀ wl p hp half hor hb fits localBound
  have ow : (omegaW n p : ℝ) ≤ n/(128*p) := Nat.floor_le (by positivity)
  have scaled := (le_div_iff₀ (by positivity)).mp ow
  have nh := (div_le_iff₀ hp).mp hor
  have small : 2*omegaW n p ≤ N := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith [mul_nonneg (Nat.cast_nonneg (omegaW n p) : (0:ℝ)≤_) hp.le]
  have hN : 2≤N := by omega
  have ends (e : ℕ) (he : e ∈ endpoints N) : omegaW n p≤e ∧ e≤N := by
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp he
    constructor <;> omega
  have den : (N:ℝ) ≤ 4*(endpoints N).card := by
    have eq : (endpoints N).card = N-((N+1)/2) := by simp [endpoints,Nat.card_Icc]; omega
    exact_mod_cast (by rw [eq]; omega : N≤4*(endpoints N).card)
  apply grid n w m a I A₀ (reqDist wl n w p) N (omegaW n p) b (endpoints N)
    (refG0 (omegaW n p)) (refTerm (omegaW n p)) p hb fits ends den
    (reference_good_mass I A₀ wl hp (by linarith) hN) _ hp localBound
  intro e u τ hτ
  unfold refTerm at hτ; split at hτ
  · rw [PMF.mem_support_map_iff] at hτ; obtain ⟨_,_,rfl⟩ := hτ; simp
  · have eq : τ=[] := by simpa using hτ
    simp [eq]
end MixedORAM.PublicRead
end
end

/- PlantedEpoch -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead
variable {n w k : ℕ}

/-- A slot annotation is fixed before the terminal index is drawn.
An unmarked request executes as in the reference prefix. -/
def plantRequest (addr : Fin k ↪ Fin n) (X : Fin k → BitVec w)
    (r : Request n w × Option (Fin k)) : Request n w :=
  match r.2 with
  | none => r.1
  | some i => ⟨.priv,.write (addr i) (X i)⟩

/-- Only a private request can be marked. Disclosed kinds additionally require
an existing write at each marked slot. -/
def admissibleSlot (leak : LeakKind) (r : Request n w × Option (Fin k)) : Prop :=
  ∀ i, r.2 = some i → r.1.mode = .priv ∧ (leak = .dis → r.1.op.kind = .write)

theorem planted_comparable (leak : LeakKind) (pre young : List (Request n w))
    (slots : List (Request n w × Option (Fin k))) (addr : Fin k ↪ Fin n)
    (X : Fin k → BitVec w) (x : Fin n)
    (hslots : ∀ r ∈ slots, admissibleSlot leak r) :
    Comparable leak (pre ++ slots.map (plantRequest addr X) ++ young ++ [⟨.pub,.read x⟩])
      (pre ++ slots.map Prod.fst ++ young ++ [⟨.pub,.read x⟩]) := by
  have hs (r : Request n w × Option (Fin k)) (hr : r ∈ slots) :
      leakHid (plantRequest addr X r) = leakHid r.1 ∧
      (leak = .dis → leakDis (plantRequest addr X r) = leakDis r.1) := by
    rcases r with ⟨r, _|i⟩
    · exact ⟨rfl,fun _ => rfl⟩
    · obtain ⟨hm,hk⟩ := hslots _ hr i rfl
      change r.mode=.priv at hm
      change leak=.dis → r.op.kind=.write at hk
      exact ⟨by simp [plantRequest,leakHid,hm],fun h => by simp only [plantRequest,leakDis,hm,hk h]; rfl⟩
  cases leak <;> simp only [Comparable,List.map_append,List.map_map]
  · have h := List.map_congr_left (fun r hr => (hs r hr).1)
    rw [show List.map (leakHid ∘ plantRequest addr X) slots = List.map (leakHid ∘ Prod.fst) slots from h]
  · have h := List.map_congr_left (fun r hr => (hs r hr).2 rfl)
    rw [show List.map (leakDis ∘ plantRequest addr X) slots = List.map (leakDis ∘ Prod.fst) slots from h]

private def keep (x : Fin n) (a : BitVec w) (r : Request n w) : BitVec w :=
  match r.op with
  | .write y v => if y=x then v else a
  | .read _ => a

private theorem keep_safe {x : Fin n} {r : Request n w}
    (h : ¬(r.op.kind=.write ∧ r.op.addr=x)) (a : BitVec w) : keep x a r=a := by
  rcases r with ⟨md, _|⟨⟩⟩ <;> simp_all [keep,Op.kind,Op.addr]

/-- If every planted word has a marked slot, a terminal query to its address
returns that word in the logical array. The prefix before the epoch is arbitrary. -/
theorem planted_answer (A : Fin n → BitVec w) (pre young : List (Request n w))
    (slots : List (Request n w × Option (Fin k))) (addr : Fin k ↪ Fin n)
    (X : Fin k → BitVec w) (j : Fin k)
    (safe : ∀ r ∈ slots.map Prod.fst ++ young, ¬(r.op.kind=.write ∧ r.op.addr=addr j))
    (hit : some j ∈ slots.map Prod.snd) :
    correctAnswer A (pre ++ slots.map (plantRequest addr X) ++ young) (addr j) = X j := by
  have foldYoung (t : List (Request n w)) (h : ∀ r ∈ t, ¬(r.op.kind=.write ∧ r.op.addr=addr j))
      (a : BitVec w) : t.foldl (keep (addr j)) a = a := by
    induction t generalizing a with
    | nil => rfl
    | cons r rs ih => rw [List.foldl_cons,keep_safe (h r (by simp)),ih (fun s hs => h s (by simp [hs]))]
  have foldSlots (t : List (Request n w × Option (Fin k)))
      (h : ∀ r ∈ t, ¬(r.1.op.kind=.write ∧ r.1.op.addr=addr j)) (a : BitVec w) :
      (t.map (plantRequest addr X)).foldl (keep (addr j)) a =
        if some j ∈ t.map Prod.snd then X j else a := by
    induction t generalizing a with
    | nil => simp
    | cons r rs ih =>
      have tail := ih (fun s hs => h s (by simp [hs]))
      have head := h r (by simp)
      rcases r with ⟨r, _|i⟩
      · simp [List.map_cons,tail,plantRequest,keep_safe head]
        split_ifs <;> simp_all
      · by_cases eq : i=j
        · subst i; simp [List.map_cons,tail,plantRequest,keep]
        · have ne := fun ha => eq (addr.injective ha)
          simp [List.map_cons,tail,plantRequest,keep,eq,ne,Ne.symm eq]
          split_ifs <;> simp_all
  change (pre ++ slots.map (plantRequest addr X) ++ young).foldl (keep (addr j)) _ = _
  rw [List.foldl_append,List.foldl_append,foldYoung young (fun r hr => safe r (List.mem_append_right _ hr)),
    foldSlots slots (fun r hr => safe r.1 (List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩))),if_pos hit]

theorem planted_read_correct {m a : ℕ} (I : Impl n w m a) (corr : I.Correct)
    (A : Fin n → BitVec w) (pre young : List (Request n w))
    (slots : List (Request n w × Option (Fin k))) (addr : Fin k ↪ Fin n)
    (X : Fin k → BitVec w) (j : Fin k)
    (safe : ∀ r ∈ slots.map Prod.fst ++ young, ¬(r.op.kind=.write ∧ r.op.addr=addr j))
    (hit : some j ∈ slots.map Prod.snd) (mode : Mode := .pub) :
    let u := pre ++ slots.map (plantRequest addr X) ++ young
    (2/3 : ENNReal) ≤ (I.exec A (u++[⟨mode,.read (addr j)⟩])).toOuterMeasure
      {res | (res[u.length]?).map (·.answer) = some (X j)} := by
  dsimp only
  let u := pre ++ slots.map (plantRequest addr X) ++ young
  have H := corr A (u++[⟨mode,.read (addr j)⟩]) u.length (addr j) (by simp) (by simp)
  rw [List.take_append_length] at H
  rw [show correctAnswer A u (addr j) = X j from planted_answer A pre young slots addr X j safe hit] at H
  exact H

/-- Membership in the mission's safe set protects the entire epoch and
younger interval whenever their combined length fits in the recent window. -/
theorem safe_suffix {ω : ℕ} (pre tail : List (Request n w)) (x : Fin n)
    (hw : tail.length ≤ ω) (hx : x ∈ safeSet ω (pre++tail)) :
    ∀ r ∈ tail, ¬(r.op.kind=.write ∧ r.op.addr=x) := by
  simp only [safeSet,Finset.mem_filter,Finset.mem_univ,true_and,List.all_eq_true] at hx
  have d : (pre++tail).length-ω ≤ pre.length := by simp; omega
  rw [List.drop_append_of_le_length d] at hx
  intro r hr
  intro ⟨hk,ha⟩
  simpa [hk,ha] using hx r (List.mem_append_right _ hr)

/-- Pointwise trace comparison for each planted message and terminal query.
The planted prefix does not depend on which coordinate is requested. -/
theorem planted_trace_distance {m a : ℕ} (leak : LeakKind) (I : Impl n w m a)
    (A : Fin n → BitVec w) (pre young : List (Request n w))
    (slots : List (Request n w × Option (Fin k))) (addr : Fin k ↪ Fin n) (X : Fin k → BitVec w)
    (j : Fin k) (hslots : ∀ r ∈ slots, admissibleSlot leak r) (N : ℕ) (δ : ENNReal)
    (priv : StatPrivate leak I N δ) (len : pre.length+slots.length+young.length+1 ≤ N) :
    tvDist (I.traceDist A (pre ++ slots.map (plantRequest addr X) ++ young ++ [⟨.pub,.read (addr j)⟩]))
      (I.traceDist A (pre ++ slots.map Prod.fst ++ young ++ [⟨.pub,.read (addr j)⟩])) ≤ δ := by
  exact priv A _ _ (planted_comparable leak pre young slots addr X _ hslots) (by simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]; omega)

/-- One uniform cyclic shift plants k distinct addresses. For every fixed
requested coordinate the resulting terminal has exactly the reference law. -/
theorem planted_reference_marginal (ω e : ℕ) (u : List (Request n w))
    (S : Finset (Fin n)) (hS : S = safeSet ω u) (pos : S.Nonempty) (hk : k≤S.card) :
    letI : NeZero S.card := ⟨(Finset.card_pos.mpr pos).ne'⟩
    ∃ B : Fin S.card → (Fin k ↪ Fin n),
      (∀ t j, B t j ∈ S) ∧ ∀ j : Fin k,
        (PMF.uniformOfFintype (Fin S.card)).map
          (fun t => [(⟨.pub,.read (B t j)⟩ : Request n w)]) = refTerm ω e u := by
  classical
  letI : NeZero S.card := ⟨(Finset.card_pos.mpr pos).ne'⟩
  let E := (S.orderIsoOfFin rfl).toEquiv
  let shift (t : Fin S.card) : Fin k ↪ Fin n :=
    (((Fin.castLEEmb hk).trans (Equiv.addLeft t).toEmbedding).trans E.toEmbedding).trans
      (Function.Embedding.subtype _)
  refine ⟨shift, fun t j => (E (t+Fin.castLE hk j)).property, ?_⟩
  intro j
  let F : Fin S.card ≃ S := (Equiv.addRight (Fin.castLE hk j)).trans E
  have val (t : Fin S.card) : shift t j = (F t).val := rfl
  have hmap : (PMF.uniformOfFintype (Fin S.card)).map (fun t => (F t).val) =
      PMF.uniformOfFinset S pos := by
    ext x
    rw [PMF.map_apply,PMF.uniformOfFinset_apply]
    by_cases hx : x ∈ S
    · rw [if_pos hx,tsum_eq_single (F.symm ⟨x,hx⟩)]
      · simp [PMF.uniformOfFintype_apply]
      · intro t ht
        have ne : x ≠ (F t).val := by
          intro eq; apply ht; apply F.injective
          rw [F.apply_symm_apply]; exact Subtype.ext eq.symm
        simp [ne]
    · rw [if_neg hx]; apply ENNReal.tsum_eq_zero.mpr; intro t
      have ne : x ≠ (F t).val := by intro eq; exact hx (eq ▸ (F t).property)
      simp [ne]
  rw [refTerm,← hS,dif_pos pos,← hmap,PMF.map_comp]
  rfl

end MixedORAM.PublicRead
end

/- EpochSlotSupply -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead
private theorem EpochSlotSupply_expBind {α β : Type} (p : PMF α) (q : α → PMF β) (f : β → ENNReal) :
    pexp (p.bind q) f = pexp p (fun x => pexp (q x) f) := by
  unfold pexp
  simp_rw [PMF.bind_apply,← ENNReal.tsum_mul_right,mul_assoc]
  rw [ENNReal.tsum_comm]; simp_rw [ENNReal.tsum_mul_left]
theorem epoch_expect_map {α β : Type} (p : PMF α) (g : α → β) (f : β → ENNReal) :
    pexp (p.map g) f = pexp p (fun x => f (g x)) := by
  classical
  unfold PMF.map
  rw [EpochSlotSupply_expBind]
  unfold pexp; congr 1; funext x
  simp [PMF.pure_apply,ite_mul]
private theorem EpochSlotSupply_pexp_const {α : Type} (P : PMF α) (k : ENNReal) : pexp P (fun _ => k) = k := by
  simp [pexp,ENNReal.tsum_mul_right,PMF.tsum_coe]

private theorem EpochSlotSupply_iid_drop {α : Type} (P : PMF α) (e k : ℕ) (h : k≤e) :
    (iidList P e).map (List.drop k) = iidList P (e-k) := by
  induction k generalizing e with
  | zero => rw [show (List.drop 0 : List α → List α) = id by funext x; simp]; simpa using PMF.map_id (iidList P e)
  | succ k ih =>
    cases e with
    | zero => omega
    | succ e =>
      rw [iidList,PMF.map_bind]; simp_rw [PMF.map_comp]
      change ((P.bind fun _ => (iidList P e).map (List.drop k))) = _
      rw [PMF.bind_const,ih e (by omega),Nat.succ_sub_succ]

private theorem EpochSlotSupply_scaleE {α : Type} (d : PMF α) (c : ENNReal) (f : α → ENNReal) :
    pexp d (fun x => c*f x) = c*pexp d f := by
  simp only [pexp,mul_left_comm (d _) c,ENNReal.tsum_mul_left]

private theorem EpochSlotSupply_monoE {α : Type} (d : PMF α) {f g : α → ENNReal} (h : ∀ x, f x≤g x) :
    pexp d f ≤ pexp d g := ENNReal.tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (h x) bot_le

private def discount {α : Type} (f : α → Bool) (u : List α) :=
  ENNReal.ofReal (Real.exp (-((u.filter f).length:ℝ)))

private theorem discount_iid {α : Type} (d : PMF α) (f : α → Bool) (ℓ : ℕ) :
    pexp (iidList d ℓ) (discount f) =
      (pexp d (fun x => if f x then ENNReal.ofReal (Real.exp (-1)) else 1))^ℓ := by
  induction ℓ with
  | zero => simp [iidList,pexp,PMF.pure_apply,ite_mul,discount]
  | succ ℓ ih =>
    rw [iidList,EpochSlotSupply_expBind]; simp_rw [epoch_expect_map]
    have step (x : α) (u : List α) : discount f (x::u) =
        (if f x then ENNReal.ofReal (Real.exp (-1)) else 1)*discount f u := by
      cases hx : f x <;> simp [discount,List.filter_cons,hx,neg_add_rev,Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp_rw [step,EpochSlotSupply_scaleE,ih]
    simp only [pexp,← mul_assoc,ENNReal.tsum_mul_right,pow_succ']

private theorem discount_req {n w : ℕ} [NeZero n] (wl : Workload) {p : ℝ} (hp : 0<p) (hp1 : p≤1) :
    pexp (reqDist wl n w p) (fun r => if isPriv r then ENNReal.ofReal (Real.exp (-1)) else 1) ≤
      ENNReal.ofReal (Real.exp (-p/2)) := by
  let v := ENNReal.ofReal (Real.exp (-1))
  unfold reqDist; rw [EpochSlotSupply_expBind]
  have inner (x : Bool) :
      pexp ((PMF.uniformOfFintype (Fin n)).bind fun i =>
        (PMF.uniformOfFintype (BitVec w)).map fun t =>
          if x then (match wl with
            | .RW => (⟨.priv,.write i t⟩ : Request n w)
            | .RR => ⟨.priv,.read i⟩) else ⟨.pub,.read i⟩)
        (fun r => if isPriv r then v else 1) = if x then v else 1 := by
    rw [EpochSlotSupply_expBind]; simp_rw [epoch_expect_map]
    cases x <;> cases wl <;> simp [isPriv,EpochSlotSupply_pexp_const]
  apply le_of_eq_of_le (b:=pexp (coin p) (fun x => if x then v else 1))
  · apply congrArg (pexp (coin p)); funext x; cases wl <;> exact inner x
  simp only [pexp,tsum_fintype,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,mul_one]
  simp only [coin,PMF.ofFintype_apply,cond_true,cond_false,min_eq_left hp1,max_eq_right hp.le,v,
    ← ENNReal.ofReal_mul hp.le,← ENNReal.ofReal_add (mul_nonneg hp.le (Real.exp_pos _).le) (sub_nonneg.mpr hp1)]
  apply ENNReal.ofReal_le_ofReal
  have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hhalf : Real.exp (-1) ≤ 1/2 := by rw [Real.exp_neg]; exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by norm_num; linarith)
  nlinarith [mul_le_mul_of_nonneg_left hhalf hp.le,Real.add_one_le_exp (-p/2)]

/-- For either workload, an IID block of expected private count at least 16
has fewer than one quarter of that count with probability at most 1/8. -/
theorem private_slot_shortage {n w : ℕ} [NeZero n] (wl : Workload) {p : ℝ} (hp : 0<p) (hp1 : p≤1)
    (ℓ : ℕ) (large : 16 ≤ p*ℓ) :
    pexp (iidList (reqDist wl n w p) ℓ)
      (fun u => if ((u.filter isPriv).length:ℝ)<p*ℓ/4 then 1 else 0) ≤ ENNReal.ofReal (1/8) := by
  let d := reqDist wl n w p
  let c := ENNReal.ofReal (Real.exp (p*ℓ/4))
  have point (u : List (Request n w)) : (if ((u.filter isPriv).length:ℝ)<p*ℓ/4 then 1 else 0 : ENNReal) ≤
      c*discount isPriv u := by
    split_ifs with h
    · unfold c discount; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
    · exact bot_le
  have m := (EpochSlotSupply_monoE (iidList d ℓ) point)
  rw [EpochSlotSupply_scaleE,discount_iid] at m
  have ub := m.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' (discount_req (n:=n) (w:=w) wl hp hp1) ℓ) (show 0≤c from bot_le))
  change _ ≤ ENNReal.ofReal (1/8)
  apply ub.trans
  unfold c
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le,← Real.exp_nat_mul,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  have he : (8:ℝ) ≤ Real.exp 4 := by
    have ee : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) ee 4
    rw [←Real.exp_nat_mul] at hh; norm_num at hh; linarith
  calc
    _ ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 1/8 := by rw [Real.exp_neg]; apply (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr; norm_num; exact he

/-- Positions refer to the mission's zero-based epoch ending s requests before
endpoint e. The private count refers solely to the epoch, even at s = 0. -/
def slotCount {n w : ℕ} (e s ℓ : ℕ) (u : List (Request n w)) : ℕ :=
  (((u.drop (e-s-ℓ)).take ℓ).filter isPriv).length

theorem epoch_slot_shortage {n w : ℕ} [NeZero n] (wl : Workload) {p : ℝ} (hp : 0<p) (hp1 : p≤1)
    {e s ℓ : ℕ} (fit : s+ℓ≤e) (large : 16≤p*ℓ) :
    pexp (iidList (reqDist wl n w p) e) (fun u => if (slotCount e s ℓ u:ℝ)<p*ℓ/4 then 1 else 0) ≤
      ENNReal.ofReal (1/8) := by
  let δ := reqDist wl n w p
  let P := iidList δ e
  let f (v : List (Request n w)) : ENNReal := if ((v.filter isPriv).length:ℝ)<p*ℓ/4 then 1 else 0
  change pexp P (fun u => f ((u.drop (e-s-ℓ)).take ℓ)) ≤ _
  rw [← epoch_expect_map P (List.drop (e-s-ℓ)) (fun u => f (u.take ℓ))]
  unfold P; rw [EpochSlotSupply_iid_drop _ _ _ (by omega),show e-(e-s-ℓ)=ℓ+s by omega,← epoch_expect_map _ (List.take ℓ) f,iid_take_prefix]
  exact private_slot_shortage wl hp hp1 ℓ large

theorem prefix_mass {n w m a : ℕ} (I : Impl n w m a) (A : Fin n → BitVec w)
    (d : PMF (Request n w)) (V : Finset ℕ) (G : ℕ → List (Request n w) → Prop)
    (τ : ℕ → List (Request n w) → PMF (List (Request n w))) (f : ℕ → List (Request n w) → ENNReal) :
    termMass I A d V G τ (fun e u _ => f e u) =
      ∑ e ∈ V, (V.card:ENNReal)⁻¹ * pexp (iidList d e) (fun u => @ite _ (G e u) (Classical.propDecidable _) (f e u) 0) := by
  classical
  simp [termMass,pexp,ENNReal.tsum_mul_right,PMF.tsum_coe]

/-- The conditioned shortage bound on the mission's complete reference
experiment, including the random endpoint and the good-prefix filter. -/
theorem reference_slot_shortage {n w m a : ℕ} [NeZero n] (I : Impl n w m a) (A : Fin n → BitVec w)
    (wl : Workload) {p : ℝ} (hp : 0<p) (hp1 : p≤1) {s ℓ N : ℕ} (hor : 4*(n:ℝ)/p≤N)
    (fit : s+ℓ≤omegaW n p) (large : 16≤p*ℓ) :
    refExp I A wl p N (fun e u _ => if (slotCount e s ℓ u:ℝ)<p*ℓ/4 then 1 else 0) ≤
      ENNReal.ofReal (1/7) := by
  classical
  let V := endpoints N
  let G := refG0 (n:=n) (w:=w) (omegaW n p)
  let δ := reqDist wl n w p
  let τ := refTerm (n:=n) (w:=w) (omegaW n p)
  let f (e : ℕ) (u : List (Request n w)) : ENNReal := if (slotCount e s ℓ u:ℝ)<p*ℓ/4 then 1 else 0
  have ow : (omegaW n p:ℝ) ≤ n/(128*p) := Nat.floor_le (by positivity)
  have small : 2*omegaW n p ≤ N := by
    apply Nat.cast_le (α:=ℝ) |>.mp; push_cast
    apply (le_of_mul_le_mul_right · hp)
    have hh := (div_le_iff₀ hp).mp hor
    have ww := (le_div_iff₀ (by positivity)).mp ow
    nlinarith [mul_nonneg (Nat.cast_nonneg (omegaW n p) : (0:ℝ)≤_) hp.le]
  have hℓ : 0<ℓ := by
    by_contra! h
    have eq : ℓ=0 := by omega
    simp [eq] at large; linarith
  have hN : 2≤N := by omega
  have hv : V.card≠0 := Finset.card_ne_zero.mpr ⟨N-1,Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩⟩
  have bound : termMass I A δ V G τ (fun e u _ => f e u) ≤ ENNReal.ofReal (1/8) := by
    rw [prefix_mass]
    calc
      _ ≤ ∑ _e ∈ V, (V.card:ENNReal)⁻¹*ENNReal.ofReal (1/8) := by
        apply Finset.sum_le_sum; intro e he; apply mul_le_mul_of_nonneg_left _ bot_le
        have he' := (Finset.mem_Icc.mp he).1
        have tail := epoch_slot_shortage (n:=n) (w:=w) wl hp hp1 (show s+ℓ≤e by omega) large
        apply le_trans _ tail; apply EpochSlotSupply_monoE; intro u
        change (if G e u then f e u else 0) ≤ f e u
        split_ifs <;> simp
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,← mul_assoc,
                    ENNReal.mul_inv_cancel (by exact_mod_cast hv) (ENNReal.natCast_ne_top _),one_mul]
  have mass := reference_good_mass I A wl hp hp1 hN
  change termMass I A δ V G τ _ / termProbG I A δ V G τ ≤ _
  calc
    _ ≤ ENNReal.ofReal (1/8) * (ENNReal.ofReal (7/8))⁻¹ :=
      mul_le_mul' bound (ENNReal.inv_le_inv' mass)
    _ = _ := by rw [← ENNReal.ofReal_inv_of_pos (by norm_num),← ENNReal.ofReal_mul (by norm_num)]; norm_num


private theorem workload_private_kind {n w : ℕ} [NeZero n] (wl : Workload) (p : ℝ)
    (e : ℕ) (u : List (Request n w)) (hu : u∈(iidList (reqDist wl n w p) e).support) :
    ∀ r∈u, r.mode=.priv → wl.leak=.dis → r.op.kind=.write := by
  induction e generalizing u with
  | zero => have : u=[] := by simpa [iidList] using hu
            simp [this]
  | succ e ih =>
    simp only [iidList,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hu
    obtain ⟨r,hr,t,ht,rfl⟩ := hu
    intro x hx
    rcases List.mem_cons.mp hx with eq|mem
    · subst x
      simp only [reqDist,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hr
      obtain ⟨b,_,y,_,v,_,rfl⟩ := hr
      cases wl <;> cases b <;> simp [Workload.leak,Op.kind]
    · exact ih t ht x mem

private theorem mark_private {n w k : ℕ} (leak : LeakKind) (ep : List (Request n w))
    (js : List (Fin k)) (room : js.length≤(ep.filter isPriv).length)
    (kind : ∀ r∈ep, r.mode=.priv → leak=.dis → r.op.kind=.write) :
    ∃ slots : List (Request n w × Option (Fin k)),
      slots.map Prod.fst=ep ∧ (∀ r∈slots, admissibleSlot leak r) ∧
      ∀ j∈js, some j ∈ slots.map Prod.snd := by
  induction ep generalizing js with
  | nil =>
    have : js=[] := List.length_eq_zero_iff.mp (by simpa using room)
    exact ⟨[],by simp [this]⟩
  | cons r rs ih =>
    have tailKind := fun v hv => kind v (List.mem_cons_of_mem _ hv)
    cases js with
    | nil =>
      exact ⟨(r::rs).map (fun v => (v,none)),by simp [List.map_map,Function.comp_def,admissibleSlot]⟩
    | cons j js =>
      by_cases h : isPriv r
      · have hm : r.mode=.priv := by simpa [isPriv] using h
        obtain ⟨t,et,at',hit⟩ := ih js (by simpa [List.filter_cons,h] using room) tailKind
        refine ⟨(r,some j)::t,by simp [et],?_,?_⟩
        · intro v hv; rcases List.mem_cons.mp hv with eq|mem
          · subst v; exact fun _ _ => ⟨hm,kind r (by simp) hm⟩
          · exact at' v mem
        · intro i hi; rcases List.mem_cons.mp hi with eq|mem
          · subst i; simp
          · exact List.mem_cons_of_mem _ (hit _ mem)
      · obtain ⟨t,et,at',hit⟩ := ih (j::js) (by simpa [List.filter_cons,h] using room) tailKind
        refine ⟨(r,none)::t,by simp [et],?_,fun i hi => List.mem_cons_of_mem _ (hit i hi)⟩
        intro v hv; rcases List.mem_cons.mp hv with eq|mem
        · subst v; simp [admissibleSlot]
        · exact at' v mem

/-- At a good workload prefix with enough private slots, the *same* quarter-
mean number of symbols fits both the epoch and the safe terminal address set. -/
theorem eligible_epoch_planting {n w : ℕ} [NeZero n] (wl : Workload) {p : ℝ} (hp : 0<p)
    {e s ℓ : ℕ} (fit : s+ℓ≤omegaW n p) (u : List (Request n w))
    (hu : u∈(iidList (reqDist wl n w p) e).support) (good : refG0 (omegaW n p) e u)
    (enough : p*ℓ/4 ≤ slotCount e s ℓ u) :
    let k := ⌊p*ℓ/4⌋₊
    k ≤ (safeSet (omegaW n p) u).card ∧
      ∃ slots : List (Request n w × Option (Fin k)),
        slots.map Prod.fst=(u.drop (e-s-ℓ)).take ℓ ∧
        (∀ r∈slots, admissibleSlot wl.leak r) ∧ ∀ j : Fin k, some j∈slots.map Prod.snd := by
  let k := ⌊p*ℓ/4⌋₊
  have kbound : (k:ℝ)≤p*ℓ/4 := Nat.floor_le (by positivity)
  have wbound : (omegaW n p:ℝ) ≤ n/(128*p) := Nat.floor_le (by positivity)
  have span : (ℓ:ℝ)≤omegaW n p := by exact_mod_cast (show ℓ≤omegaW n p by omega)
  have size := (le_div_iff₀ (by positivity)).mp wbound
  change 15*(n:ℝ)/16 ≤ ((safeSet (omegaW n p) u).card:ℝ) at good
  constructor
  · exact_mod_cast (by nlinarith [mul_le_mul_of_nonneg_left span hp.le] : (k:ℝ) ≤ (safeSet (omegaW n p) u).card)
  · have room : k ≤ slotCount e s ℓ u := by exact_mod_cast kbound.trans enough
    obtain ⟨v,hv,ha,hj⟩ := mark_private wl.leak ((u.drop (e-s-ℓ)).take ℓ) (List.finRange k)
      (by simpa only [List.length_finRange,slotCount] using room)
      (fun r hr => workload_private_kind wl p e u hu r
        (List.mem_of_mem_drop (List.mem_of_mem_take hr)))
    exact ⟨v,hv,ha,fun j => hj j (by simp)⟩


/-- Uniform parameter choice for the planted experiment. The integer floors
in both the message length and the number of coordinates are retained. -/
theorem epoch_packet_budget {n m a w ℓ : ℕ} {p lam : ℝ} (hp : 0<p) (hlam : 0<lam)
    (hn : 16≤n) (hw : Nat.clog 2 n≤w) (ha : (a:ℝ)≤lam*w) (hℓ : ell0 256 m p ≤ ℓ) :
    let k := ⌊p*ℓ/4⌋₊
    let η := 1/(256*(lam+1))
    let cap := ⌊η*p*ℓ⌋₊
    16≤p*ℓ ∧ 0<k ∧ 4≤w ∧ ((m*w+cap*(a+w):ℕ):ℝ) ≤ (k:ℝ)*w/16 := by
  let k := ⌊p*ℓ/4⌋₊
  let η := 1/(256*(lam+1))
  let cap := ⌊η*p*ℓ⌋₊
  have μ : 256*((m:ℝ)+1) ≤ p*ℓ := by
    have hcast : ((ell0 256 m p : ℕ):ℝ) ≤ (ℓ:ℝ) := by exact_mod_cast hℓ
    have h := (Nat.le_ceil (256*((m:ℝ)+1)/p)).trans hcast
    linarith [(div_le_iff₀ hp).mp h]
  have h16 : 16≤p*ℓ := by linarith [Nat.cast_nonneg m (α:=ℝ)]
  have fl : p*ℓ/4 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have kl : p*ℓ/8 ≤ (k:ℝ) := by linarith
  have kp : 0<k := by exact_mod_cast (by linarith : (0:ℝ)<k)
  have w4 : 4≤w := (show 4≤Nat.clog 2 n by
    apply (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr
    omega).trans hw
  have ee : 0≤η*p*ℓ := by dsimp [η]; positivity
  have budget := Nat.floor_le ee
  change (cap:ℝ) ≤ η*p*ℓ at budget
  have capLim : (cap:ℝ)*(256*(lam+1))≤p*ℓ := by
    have he := mul_le_mul_of_nonneg_right budget (show 0≤256*(lam+1) by positivity)
    dsimp [η] at he
    calc
      _ ≤ _ := he
      _ = _ := by field_simp [show lam+1≠0 by positivity]
  have addr : (a:ℝ)+w ≤ (lam+1)*w := by linarith
  have i := mul_le_mul_of_nonneg_left addr (Nat.cast_nonneg cap)
  have j := mul_le_mul_of_nonneg_right capLim (Nat.cast_nonneg w : (0:ℝ)≤_)
  have l := mul_le_mul_of_nonneg_right μ (Nat.cast_nonneg w : (0:ℝ)≤_)
  have o := mul_le_mul_of_nonneg_right kl (Nat.cast_nonneg w : (0:ℝ)≤_)
  refine ⟨h16,kp,w4,?_⟩
  change ((m*w+cap*(a+w):ℕ):ℝ) ≤ (k:ℝ)*w/16
  push_cast; linarith

/-- Overflow of the integer table or a direct edge pays for the indicator
using exactly the normalization in Lemma 4.1. -/
theorem crossing_indicator_le (D E : ℕ) {r : ℝ} (hr : 0<r) :
    (if ⌊r⌋₊<E ∨ 0<D then 1 else 0 : ENNReal) ≤ (D:ENNReal) + E/ENNReal.ofReal r := by
  split_ifs with h
  · rcases h with h|h
    · have b : r ≤ (E:ℝ) := (Nat.lt_floor_add_one r).le.trans (by exact_mod_cast h)
      have bb : (1:ENNReal) ≤ (E:ENNReal)/ENNReal.ofReal r := by
        apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hr).ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
        simpa using ENNReal.ofReal_le_ofReal b
      exact bb.trans (le_add_self)
    · exact (by exact_mod_cast h : (1:ENNReal)≤D).trans (le_self_add)
  · exact bot_le

/-- At a fixed marked prefix, privacy costs δ for the entire random planting.
The cyclic address marginal eliminates the shift after comparison. The message
and requested coordinate may have arbitrary independent laws. -/
theorem planted_statistical_event_transfer {n w m a k N ω e : ℕ} {T : Type}
    (leak : LeakKind) (I : Impl n w m a) (A : Fin n → BitVec w)
    (pre young : List (Request n w)) (slots : List (Request n w × Option (Fin k)))
    (B : T → (Fin k ↪ Fin n)) (shift : PMF T) (msg : PMF (Fin k → BitVec w)) (query : PMF (Fin k))
    (admissible : ∀ r∈slots, admissibleSlot leak r) (δ : ENNReal) (priv : StatPrivate leak I N δ)
    (len : pre.length+slots.length+young.length+1≤N)
    (marginal : ∀ j, shift.map (fun t => [(⟨.pub,.read (B t j)⟩ : Request n w)]) =
      refTerm ω e (pre ++ slots.map Prod.fst ++ young)) (event : Set (Trace a)) :
    pexp msg (fun X => pexp query (fun j => pexp shift (fun t =>
      (I.traceDist A (pre ++ slots.map (plantRequest (B t) X) ++ young ++ [⟨.pub,.read (B t j)⟩])).toOuterMeasure event))) ≤
    pexp (refTerm ω e (pre ++ slots.map Prod.fst ++ young)) (fun tail =>
      (I.traceDist A (pre ++ slots.map Prod.fst ++ young ++ tail)).toOuterMeasure event) + δ := by
  let obs (tail : List (Request n w)) := (I.traceDist A (pre ++ slots.map Prod.fst ++ young ++ tail)).toOuterMeasure event
  let R := pexp (refTerm ω e (pre ++ slots.map Prod.fst ++ young)) obs
  change _ ≤ R + δ
  rw [← EpochSlotSupply_pexp_const msg (R+δ)]
  apply EpochSlotSupply_monoE
  intro X
  rw [← EpochSlotSupply_pexp_const query (R+δ)]
  apply EpochSlotSupply_monoE
  intro j
  have avg : pexp shift (fun t => obs [⟨.pub,.read (B t j)⟩]) = R := by
    dsimp only [R]; rw [← marginal j,epoch_expect_map]
  calc
    _ ≤ pexp shift (fun t => obs [⟨.pub,.read (B t j)⟩] + δ) := by
      apply EpochSlotSupply_monoE; intro t
      have dist := planted_trace_distance leak I A pre young slots (B t) X j admissible N δ priv len
      exact tsub_le_iff_left.mp ((le_iSup _ event).trans dist)
    _ = _ := by
      rw [← avg]
      simp only [pexp,mul_add,ENNReal.tsum_add,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

/-- At least six sevenths of the actual conditioned reference experiment
have enough private requests for the quarter-mean planting. -/
theorem reference_slot_supply {n w m a : ℕ} [NeZero n] (I : Impl n w m a) (A : Fin n → BitVec w)
    (wl : Workload) {p : ℝ} (hp : 0<p) (hp1 : p≤1) {s ℓ N : ℕ} (hor : 4*(n:ℝ)/p≤N)
    (fit : s+ℓ≤omegaW n p) (large : 16≤p*ℓ) :
    ENNReal.ofReal (6/7) ≤
      refExp I A wl p N (fun e u _ => if p*ℓ/4 ≤ (slotCount e s ℓ u:ℝ) then 1 else 0) := by
  classical
  let V := endpoints N
  let G := refG0 (n:=n) (w:=w) (omegaW n p)
  let d := reqDist wl n w p
  let τ := refTerm (n:=n) (w:=w) (omegaW n p)
  let M := termProbG I A d V G τ
  let f (e : ℕ) (u : List (Request n w)) : ENNReal := if (slotCount e s ℓ u:ℝ)<p*ℓ/4 then 1 else 0
  let g (e : ℕ) (u : List (Request n w)) : ENNReal := if p*ℓ/4≤(slotCount e s ℓ u:ℝ) then 1 else 0
  let mass (h : ℕ → List (Request n w) → ENNReal) := termMass I A d V G τ (fun e u _ => h e u)
  have hN : 2≤N := by
    have hn : (1:ℝ)≤n := by exact_mod_cast NeZero.one_le (n:=n)
    have h := (div_le_iff₀ hp).mp hor
    have hh := mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg N : (0:ℝ)≤_)
    exact_mod_cast (by nlinarith : (2:ℝ)≤N)
  have hv : V.card≠0 := Finset.card_ne_zero.mpr ⟨N-1,Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩⟩
  have pos : M≠0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ)<7/8))
    (reference_good_mass I A wl hp hp1 hN)).ne'
  have finite : M≠⊤ := by
    apply ne_top_of_le_ne_top (b:=1) (by simp)
    dsimp only [M,termProbG]; rw [prefix_mass]
    calc
      _ ≤ ∑ _e ∈ V, (V.card:ENNReal)⁻¹*1 := by
        apply Finset.sum_le_sum; intro e he; apply mul_le_mul_of_nonneg_left _ bot_le
        calc
          _ ≤ pexp (iidList d e) (fun _ => 1) := by
            apply EpochSlotSupply_monoE; intro u; split_ifs <;> first | exact le_rfl | exact bot_le
          _ = 1 := EpochSlotSupply_pexp_const _ _
      _ = _ := by simp [nsmul_eq_mul,ENNReal.mul_inv_cancel (by exact_mod_cast hv) (ENNReal.natCast_ne_top _)]
  have splitMass : mass g + mass f = M := by
    dsimp only [mass,M,termProbG]; rw [prefix_mass,prefix_mass,prefix_mass,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro e he; rw [← mul_add]
    congr 1
    unfold pexp; rw [← ENNReal.tsum_add]; apply tsum_congr; intro u; rw [← mul_add]
    by_cases h : G e u
    · by_cases hs : (slotCount e s ℓ u:ℝ)<p*ℓ/4
      · simp [h,f,g,hs,not_le_of_gt hs]
      · simp [h,f,g,hs,le_of_not_gt hs]
    · simp [h]
  have small : mass f/M ≤ ENNReal.ofReal (1/7) := reference_slot_shortage I A wl hp hp1 hor fit large
  have total : 1 ≤ mass g/M + ENNReal.ofReal (1/7) := by
    calc
      1 = mass g/M + mass f/M := by rw [← ENNReal.add_div,splitMass,ENNReal.div_self pos finite]
      _ ≤ _ := add_le_add le_rfl small
  change _ ≤ mass g/M
  have eq : (6/7:ℝ) = 1 - 1/7 := by norm_num
  rw [eq,ENNReal.ofReal_sub _ (by norm_num),ENNReal.ofReal_one]
  exact tsub_le_iff_right.mpr total

end MixedORAM.PublicRead
end
end

/- EpochAveraging -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead

/-- It suffices to prove the crossing probability 7/24 individually for each
supported, eligible prefix. Conditioning and averaging then give the mission's
two separate edge expectations with constant 1/4. -/
theorem terminal_edges_of_eligible_crossing {n w m a : ℕ} [NeZero n] (I : Impl n w m a)
    (A : Fin n → BitVec w) (wl : Workload) {p r : ℝ} (hp : 0<p) (hp1 : p≤1) (hr : 0<r)
    {s ℓ N : ℕ} (hor : 4*(n:ℝ)/p≤N) (fit : s+ℓ≤omegaW n p) (large : 16≤p*ℓ)
    (term : ℕ → List (Request n w) → PMF (List (Request n w)))
    (crossing : ∀ e∈endpoints N, ∀ u∈(iidList (reqDist wl n w p) e).support,
      refG0 (omegaW n p) e u → p*ℓ/4 ≤ (slotCount e s ℓ u:ℝ) →
      ENNReal.ofReal (7/24) ≤ pexp (term e u) (fun tail =>
        pexp (I.exec A (u++tail)) (fun res =>
          if ⌊r⌋₊ < edgesE e s ℓ (traceOf res) ∨ 0 < edgesD e s ℓ (traceOf res)
          then 1 else 0))) :
    ENNReal.ofReal (1/4) ≤ termExp I A (reqDist wl n w p) (endpoints N) (refG0 (omegaW n p)) term (fun e _ res => (edgesD e s ℓ (traceOf res):ENNReal)) +
      termExp I A (reqDist wl n w p) (endpoints N) (refG0 (omegaW n p)) term (fun e _ res => (edgesE e s ℓ (traceOf res):ENNReal)) / ENNReal.ofReal r := by
  classical
  let d := reqDist wl n w p
  let V := endpoints N
  let G := refG0 (n:=n) (w:=w) (omegaW n p)
  let τ := term
  let W (e : ℕ) (u : List (Request n w)) : ENNReal := if p*ℓ/4 ≤ (slotCount e s ℓ u:ℝ) then 1 else 0
  let D (e : ℕ) (res : List (StepRecord a w)) : ENNReal := edgesD e s ℓ (traceOf res)
  let E (e : ℕ) (res : List (StepRecord a w)) : ENNReal := edgesE e s ℓ (traceOf res)
  let c := ENNReal.ofReal (7/24)
  let b := (ENNReal.ofReal r)⁻¹
  let expect := termExp I A (reqDist wl n w p) (endpoints N) (refG0 (omegaW n p)) term
  have wt : expect (fun e u _ => W e u)*c ≤ expect (fun e _ res => D e res + E e res*b) := by
    dsimp only [expect,refExp,termExp]
    rw [← ENNReal.mul_div_right_comm]; apply ENNReal.div_le_div_right
    change (∑ e ∈ V, (V.card:ENNReal)⁻¹ * pexp (iidList d e) (fun u => if G e u then
      pexp (τ e u) (fun t => pexp (I.exec A (u++t)) (fun _ => W e u)) else 0))*c ≤ _
    simp only [pexp,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul] 
    rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro e he
    rw [mul_assoc,← ENNReal.tsum_mul_right]
    apply mul_le_mul_of_nonneg_left _ bot_le; apply ENNReal.tsum_le_tsum; intro u
    rw [mul_assoc]; by_cases hu : u∈(iidList d e).support
    · apply mul_le_mul_of_nonneg_left _ bot_le
      by_cases hg : G e u
      · change (if G e u then W e u else 0)*c ≤ (if G e u then _ else 0)
        rw [if_pos hg,if_pos hg]
        by_cases hw : p*ℓ/4≤(slotCount e s ℓ u:ℝ)
        · simp only [W,if_pos hw,one_mul]
          refine (crossing e he u hu hg hw).trans ?_
          apply ENNReal.tsum_le_tsum; intro t; apply mul_le_mul_of_nonneg_left _ bot_le
          apply ENNReal.tsum_le_tsum; intro res; apply mul_le_mul_of_nonneg_left _ bot_le
          exact crossing_indicator_le _ _ hr
        · simp [W,hw]
      · change (if G e u then _ else 0)*c ≤ (if G e u then _ else 0)
        simp [hg]
    · have hz := ((iidList d e).apply_eq_zero_iff u).mpr hu
      change (iidList d e) u * _ ≤ (iidList d e) u * _
      simp [hz]
  have splitE : expect (fun e _ res => D e res + E e res*b) =
      expect (fun e _ res => D e res) + expect (fun e _ res => E e res)*b := by
    dsimp only [expect,refExp,termExp,termMass]
    have plus (Q : Prop) [Decidable Q] (x y : ENNReal) :
        (if Q then x+y else 0) = (if Q then x else 0)+(if Q then y else 0) := by split <;> simp_all
    have times (Q : Prop) [Decidable Q] (x : ENNReal) :
        (if Q then x*b else 0) = (if Q then x else 0)*b := by split <;> simp_all
    simp only [mul_add,← mul_assoc,ENNReal.tsum_add,ENNReal.tsum_mul_right,plus,times,
      Finset.sum_add_distrib,← Finset.sum_mul,ENNReal.add_div,ENNReal.mul_div_right_comm]
  have enough := reference_slot_supply I A wl hp hp1 hor fit large
  have replace (f : ℕ → List (Request n w) → ENNReal) :
      refExp I A wl p N (fun e u _ => f e u) = expect (fun e u _ => f e u) := by
    simp only [expect,refExp,termExp,termProbG,prefix_mass]
  rw [replace] at enough
  calc
    ENNReal.ofReal (1/4) = ENNReal.ofReal (6/7)*c := by
      dsimp only [c]; rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ ≤ _ := (mul_le_mul_of_nonneg_right enough (bot_le : 0≤c)).trans (wt.trans_eq splitE)

theorem reference_edges_of_eligible_crossing {n w m a : ℕ} [NeZero n] (I : Impl n w m a)
    (A : Fin n → BitVec w) (wl : Workload) {p r : ℝ} (hp : 0<p) (hp1 : p≤1) (hr : 0<r)
    {s ℓ N : ℕ} (hor : 4*(n:ℝ)/p≤N) (fit : s+ℓ≤omegaW n p) (large : 16≤p*ℓ)
    (crossing : ∀ e∈endpoints N, ∀ u∈(iidList (reqDist wl n w p) e).support,
      refG0 (omegaW n p) e u → p*ℓ/4 ≤ (slotCount e s ℓ u:ℝ) →
      ENNReal.ofReal (7/24) ≤ pexp (refTerm (omegaW n p) e u) (fun tail =>
        pexp (I.exec A (u++tail)) (fun res =>
          if ⌊r⌋₊ < edgesE e s ℓ (traceOf res) ∨ 0 < edgesD e s ℓ (traceOf res)
          then 1 else 0))) :
    ENNReal.ofReal (1/4) ≤ refExp I A wl p N (fun e _ res => (edgesD e s ℓ (traceOf res):ENNReal)) +
      refExp I A wl p N (fun e _ res => (edgesE e s ℓ (traceOf res):ENNReal)) / ENNReal.ofReal r :=
  terminal_edges_of_eligible_crossing I A wl hp hp1 hr hor fit large _ crossing

/-- The crossing test reads only the request-indexed probe trace. -/
def epochCrossEvent {a : ℕ} (e s ℓ cap : ℕ) : Set (Trace a) :=
  {tr | cap < edgesE e s ℓ tr.2 ∨ 0 < edgesD e s ℓ tr.2}

theorem epoch_crossing_exec {n w m a : ℕ} (I : Impl n w m a) (A : Fin n → BitVec w)
    (u : List (Request n w)) (e s ℓ cap : ℕ) :
    (I.traceDist A u).toOuterMeasure (epochCrossEvent e s ℓ cap) =
    pexp (I.exec A u) (fun res => if cap < edgesE e s ℓ (traceOf res) ∨ 0 < edgesD e s ℓ (traceOf res)
      then 1 else 0) := by
  classical
  let S : Set (List (StepRecord a w)) := {res | cap < edgesE e s ℓ (traceOf res) ∨ 0 < edgesD e s ℓ (traceOf res)}
  have same : (I.traceDist A u).toOuterMeasure (epochCrossEvent e s ℓ cap) = (I.exec A u).toOuterMeasure S := by
    unfold Impl.traceDist Impl.exec; rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]; rfl
  rw [same,PMF.toOuterMeasure_apply]; unfold pexp
  apply tsum_congr; intro res
  by_cases h : res ∈ S
  · rw [Set.indicator_of_mem h]
    change cap < edgesE e s ℓ (traceOf res) ∨ 0 < edgesD e s ℓ (traceOf res) at h
    simp only [if_pos h,mul_one]
  · rw [Set.indicator_of_notMem h]
    change ¬(cap < edgesE e s ℓ (traceOf res) ∨ 0 < edgesD e s ℓ (traceOf res)) at h
    simp only [if_neg h,mul_zero]

/-- On a fixed eligible prefix, the planted crossing probability 17/48
suffices for exactly the 7/24 execution bound needed by the averaging lemma. -/
theorem statistical_reference_crossing {n w m a k N ω e s ℓ cap : ℕ} {T : Type}
    (leak : LeakKind) (I : Impl n w m a) (A : Fin n → BitVec w)
    (pre young : List (Request n w)) (slots : List (Request n w × Option (Fin k)))
    (B : T → (Fin k ↪ Fin n)) (shift : PMF T) (msg : PMF (Fin k → BitVec w)) (query : PMF (Fin k))
    (admissible : ∀ r∈slots, admissibleSlot leak r) (priv : StatPrivate leak I N (1/16))
    (len : pre.length+slots.length+young.length+1≤N)
    (marginal : ∀ j, shift.map (fun t => [(⟨.pub,.read (B t j)⟩ : Request n w)]) =
      refTerm ω e (pre ++ slots.map Prod.fst ++ young))
    (planted : (17/48:ENNReal) ≤ pexp msg (fun X => pexp query (fun j => pexp shift (fun t =>
      (I.traceDist A (pre ++ slots.map (plantRequest (B t) X) ++ young ++ [⟨.pub,.read (B t j)⟩])).toOuterMeasure
        (epochCrossEvent e s ℓ cap))))) :
    ENNReal.ofReal (7/24) ≤ pexp (refTerm ω e (pre ++ slots.map Prod.fst ++ young)) (fun tail =>
      pexp (I.exec A (pre ++ slots.map Prod.fst ++ young ++ tail)) (fun res =>
        if cap < edgesE e s ℓ (traceOf res) ∨ 0 < edgesD e s ℓ (traceOf res) then 1 else 0)) := by
  have h := planted.trans (planted_statistical_event_transfer leak I A pre young slots B shift msg query
    admissible (1/16) priv len marginal (epochCrossEvent e s ℓ cap))
  simp_rw [epoch_crossing_exec] at h
  have eq : (7/24:ℝ) = 17/48 - 1/16 := by norm_num
  rw [eq,ENNReal.ofReal_sub _ (by norm_num)]
  apply tsub_le_iff_right.mpr
  simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<48),ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<16),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_one] using h

end MixedORAM.PublicRead
end
end

/- MixedCutoffLength -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead
private theorem from_length {n w m a} (I : Impl n w m a) (u : List (Request n w))
    (s : Memory a w × ClientState m w) (xs : List (StepRecord a w)) (h : xs ∈ (I.runFrom u s).support) :
    xs.length = u.length := by
  induction u generalizing s xs with
  | nil =>
    have : xs = [] := by simpa [Impl.runFrom] using h
    simp [this]
  | cons r rs ih =>
    rcases s with ⟨M,s⟩
    simp only [Impl.runFrom,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at h
    obtain ⟨_,_,t,ht,rfl⟩ := h
    simp [ih _ t ht]

theorem cutoff_trace_request_count {n w m a} (I : Impl n w m a) (A₀ : Fin n → BitVec w)
    (u : List (Request n w)) (tr : Trace a) (h : tr ∈ (I.traceDist A₀ u).support) :
    tr.2.length = u.length := by
  simp only [Impl.traceDist,Impl.run,PMF.mem_support_map_iff,PMF.mem_support_bind_iff] at h
  obtain ⟨_,⟨_,_,xs,hx,rfl⟩,rfl⟩ := h
  simpa [traceOf] using from_length I u _ xs hx

private theorem encoded_prefix {a : ℕ} (s : List (Option (Probe a))) (b : ℕ) :
    ((upToProbes b s).flatMap encSym).length ≤ (a+2)*b + (s.filter Option.isNone).length := by
  induction s generalizing b with
  | nil => simp [upToProbes]
  | cons x xs ih =>
    cases b with
    | zero => simp [upToProbes]
    | succ b =>
      cases x with
      | none => have h := ih (b+1); simp [upToProbes,encSym] at h ⊢; omega
      | some q =>
        have h := ih b
        simp [upToProbes,encSym,List.filter_cons,Nat.mul_succ] at *; omega

private theorem encoded_full {a : ℕ} (s : List (Option (Probe a))) :
    (s.flatMap encSym).length = (a+2)*symProbes s + (s.filter Option.isNone).length := by
  induction s with
  | nil => simp [symProbes]
  | cons x xs ih =>
    cases x <;> simp [symProbes,List.filter_cons,encSym,Nat.mul_succ] at * <;> omega

private theorem none_count {a : ℕ} (tr : Trace a) :
    ((flatTrace tr).filter Option.isNone).length = tr.2.length+1 := by
  have zero (s : List (Probe a)) : (s.map some).filter Option.isNone = [] := by
    induction s with | nil => rfl | cons x xs ih => simp [List.filter_cons,ih]
  rcases tr with ⟨p,xs⟩
  have rest : ((xs.flatMap (fun ps => ps.map some ++ [none])).filter Option.isNone).length = xs.length := by
    induction xs with | nil => rfl | cons s xs ih => simp [List.filter_append,zero,ih]
  simp [flatTrace,List.filter_append,zero,rest]

theorem encoded_flat_length {a : ℕ} (tr : Trace a) :
    ((flatTrace tr).flatMap encSym).length=(a+2)*symProbes (flatTrace tr)+(tr.2.length+1) := by
  rw [encoded_full,none_count]

private theorem req_length {n w : ℕ} (u : List (Request n w)) : u.length ≤ (encReqs u).length := by
  have H : u.length ≤ (u.flatMap encReq).length := by
    induction u with | nil => simp | cons r rs ih => simp [encReq]; omega
  simpa only [encReqs,List.length_append] using H.trans (Nat.le_add_left _ _)

theorem cutoff_input_length {k : LeakKind} {π : ℕ → Params} (S : Sampler π) (hs : S.Valid k)
    (κ : ℕ) (ρ : Fin (S.coins κ) → Bool) (j : Bool) (I : Impl (π κ).n (π κ).w (π κ).m (π κ).a)
    (tr : Trace (π κ).a) (ht : tr ∈ (I.traceDist (S.gen κ ρ).A₀
        (if j then (S.gen κ ρ).u₁ else (S.gen κ ρ).u₀)).support) (b : ℕ) :
    (encStr (S.gen κ ρ).z ++ encTrunc (truncTrace b (flatTrace tr))).length ≤
      (S.circ κ).size + ((π κ).a+2)*b + 2 := by
  have hlen := cutoff_trace_request_count I _ _ tr ht
  have H := congrArg List.length (hs.2 κ ρ).1
  simp [InputPair.enc,LaconicBarrier.MCircuit.eval] at H
  have hbase : (encStr (S.gen κ ρ).z).length + tr.2.length ≤ (S.circ κ).size := by
    have h0 := req_length (S.gen κ ρ).u₀
    have h1 := req_length (S.gen κ ρ).u₁
    unfold LaconicBarrier.MCircuit.size
    cases j <;> simp at hlen <;> omega
  unfold truncTrace; split
  · rename_i h
    have mul := Nat.mul_le_mul_left ((π κ).a+2) h
    simp only [encTrunc,List.length_append,List.length_cons,encoded_full,none_count]; omega
  · have h := encoded_prefix (flatTrace tr) b
    rw [none_count] at h
    simp only [encTrunc,List.length_append,List.length_cons]; omega

/-- One wire budget works for every supported trace, even when its full
untruncated length has no deterministic bound. -/
theorem cutoff_input_poly {k : LeakKind} {π : ℕ → Params} {d : ℕ}
    (hπ : ∀ κ, (π κ).Within d κ) (S : Sampler π) (hs : S.Valid k) (c : ℕ) :
    ∃ e : ℕ, ∀ κ (ρ : Fin (S.coins κ) → Bool) (j : Bool)
      (I : Impl (π κ).n (π κ).w (π κ).m (π κ).a) (tr : Trace (π κ).a),
      tr ∈ (I.traceDist (S.gen κ ρ).A₀ (if j then (S.gen κ ρ).u₁ else (S.gen κ ρ).u₀)).support →
      (encStr (S.gen κ ρ).z ++ encTrunc (truncTrace (64*(κ+2)^c) (flatTrace tr))).length + 1 ≤
        (κ+2)^e := by
  obtain ⟨s,hsize⟩ := hs.1
  refine ⟨8 + max s (d+c),?_⟩
  intro κ ρ j I tr ht
  let q := κ+2
  have q2 : 2 ≤ q := by dsimp [q]; omega
  have q1 : 1 ≤ q := by omega
  have h := cutoff_input_length S hs κ ρ j I tr ht (64*q^c)
  have hp := (hπ κ).2.2.2.1
  change (π κ).a ≤ q^d at hp
  have hd : 1 ≤ q^d := Nat.one_le_pow _ _ q1
  have hu : 1 ≤ q^(max s (d+c)) := Nat.one_le_pow _ _ q1
  have hm : q^(d+c) ≤ q^(max s (d+c)) := Nat.pow_le_pow_right q1 (le_max_right _ _)
  have hz : (S.circ κ).size ≤ q^(max s (d+c)) :=
    ((hsize κ).2).trans (Nat.pow_le_pow_right q1 (le_max_left _ _))
  have p : ((π κ).a+2)*(64*q^c) ≤ 192*q^(max s (d+c)) := by
    calc
      _ ≤ (3*q^d)*(64*q^c) := Nat.mul_le_mul_right _ (by omega)
      _ = 192*q^(d+c) := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left 192 hm
  have h256 : 256 ≤ q^8 := Nat.pow_le_pow_left q2 8
  change _ ≤ q^(8+max s (d+c))
  rw [pow_add]
  exact le_trans (by change _ ≤ 256*q^(max s (d+c)); dsimp only [q] at *; omega)
    (Nat.mul_le_mul_right _ h256)
end MixedORAM.PublicRead
end

/- CrossingFixedInput -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit

/-- Fixed-width circuit inputs contain the overflow wire at 1 and the symbol
payload beginning at 2. A later one bit witnesses that j precedes the pad marker. -/
def inside (bits : List Bool) (j : ℕ) : Bool :=
  (List.range bits.length).any (fun h => decide (2+j<h) && bits.getD h false)

def rawField (a : ℕ) (src dst : ℕ → Bool) (bits : List Bool) (j d : ℕ) :=
  let v := bits.drop 2
  match d with
  | 0 => inside bits j && marked a v j (fun _ => true)
  | 1 => inside bits j && marked a v j src
  | 2 => inside bits j && (!v.getD (j+1) false && marked a v j dst)
  | b+3 => v.getD (j+2+b) false

def fixedFeatures (a : ℕ) (src dst : ℕ → Bool) (bits : List Bool) :=
  List.ofFn (n:=bits.length*(a+3)) (fun i => rawField a src dst bits (i.val/(a+3)) (i.val%(a+3)))

theorem getField (a : ℕ) (src dst : ℕ → Bool) (bits : List Bool) (j d : ℕ)
    (hj : j<bits.length) (hd : d<a+3) :
    (fixedFeatures a src dst bits).getD (j*(a+3)+d) false=rawField a src dst bits j d := by
  have h := Nat.mul_le_mul_right (a+3) (show j+1≤bits.length from hj)
  rw [Nat.succ_mul] at h
  have lt : j*(a+3)+d<bits.length*(a+3) := by omega
  rw [Nat.mul_comm j (a+3)] at lt
  simp [fixedFeatures,List.getD_eq_getElem?_getD,lt,Nat.mul_comm j (a+3),
    Nat.mul_add_div (by omega : 0<a+3),Nat.div_eq_of_lt hd,Nat.mod_eq_of_lt hd]

def fixedCount (a : ℕ) (src dst : ℕ → Bool) (bits : List Bool) :=
  ((List.range bits.length).map (fun j => (latestReadExpr a j).eval (fixedFeatures a src dst bits))).count true

theorem fixed_count_correct {a : ℕ} (tr : Trace a) (src dst : ℕ → Bool) (L : ℕ)
    (room : ((flatTrace tr).flatMap encSym).length+2<L) :
    fixedCount a src dst (LaconicBarrier.padIn L ([false,false]++(flatTrace tr).flatMap encSym)) =
      (edgeFlags tr.2 (fun uv => src uv.1 && dst uv.2)).count true := by
  let p := (flatTrace tr).flatMap encSym
  let text := [false,false]++p
  let bits := LaconicBarrier.padIn L text
  let v := bits.drop 2
  let s := layout 0 (flatTrace tr)
  have sl : s.length=p.length := layout_len .. 
  have rl : p.length+2<L := room
  have tl : text.length=2+p.length := by simp [text]; omega
  have len : bits.length=L := by simp [bits,LaconicBarrier.padIn]; omega
  have guard (j : ℕ) : inside bits j=true ↔ j<p.length := by
    simp only [inside,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,len]
    have test := later_bit_iff text L (2+j) (by omega)
    constructor
    · rintro ⟨i,hi,lo,bit⟩
      have := test.mp ⟨i,lo,hi,bit⟩; omega
    · intro hj; obtain ⟨i,lo,hi,bit⟩ := test.mpr (by omega)
      exact ⟨i,hi,lo,bit⟩
  have pref : v.take p.length=p := by
    simp only [v,bits,LaconicBarrier.padIn,text,List.append_assoc,List.drop_take]
    simp only [List.drop_append_of_le_length (by decide : 2≤[false,false].length), List.drop_succ_cons,
      List.drop_zero,List.nil_append,List.take_take,Nat.min_eq_left (by omega : p.length≤L-2)]
    simp
  have part (j : ℕ) (hj : j<p.length) : v.take j=p.take j := by
    rw [←pref,List.take_take,Nat.min_eq_left hj.le]
  have bit (j : ℕ) (hj : j<p.length) : v.getD j false=p.getD j false := by
    conv_rhs => rw [←pref]
    simp [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj]
  have mark (j : ℕ) (hj : j<p.length) (tag : ℕ → Bool) :
      marked a v j tag=(s.getD j none).any (fun z => tag z.1) := by
    calc
      _ = marked a p j tag := by simp only [marked,bit j hj,part j hj]
      _ = _ := marked_spec _ _ _ hj.le
  have fits (j k : ℕ) (q : Probe a) (eq : s.getD j none=some (k,q)) : j+2+a ≤ p.length := by
    obtain ⟨pre,t,split,offset,_⟩ := (layout_some_iff ..).mp eq
    dsimp only [p]; rw [split,List.flatMap_append,List.flatMap_cons,offset]
    simp only [List.length_append,encSym,List.length_cons,List.length_ofFn]; omega
  let feats := fixedFeatures a src dst bits
  have get (j d : ℕ) (hj : j<s.length) (hd : d<a+3) := getField a src dst bits j d (by omega) hd
  have spec : FeatureSpec s src dst feats := by
    constructor
    · intro j hj
      rw [← Nat.add_zero (j*(a+3)), get j 0 hj (by omega)]
      change (inside bits j && marked a v j _) = _
      rw [(guard j).mpr (by omega),mark j (by omega)]
      cases s.getD j none <;> rfl
    · intro j hj
      rw [get j 1 hj (by omega)]
      change (inside bits j && marked a v j src) = _
      rw [(guard j).mpr (by omega),mark j (by omega),Bool.true_and]
    · intro j hj
      rw [get j 2 hj (by omega)]
      change (inside bits j && (!v.getD (j+1) false && marked a v j dst)) = _
      rw [(guard j).mpr (by omega),Bool.true_and,mark j (by omega)]
      cases eq : s.getD j none with
      | none => exact Bool.and_false _
      | some z =>
        obtain ⟨k,q⟩ := z
        have h := fits j k q eq
        rw [bit (j+1) (by omega),((layout_slot_decode _ j k q (by change j≤p.length; omega)).mp eq).2.2.1]; rfl
    · intro j hj z eq b
      rw [get j _ hj (by omega)]
      obtain ⟨k,q⟩ := z
      have h := fits j k q eq
      rw [Nat.add_comm 3 b.val]
      change v.getD (j+2+b.val) false=_
      rw [bit _ (by omega)]
      exact ((layout_slot_decode _ j k q (by change j≤p.length; omega)).mp eq).2.2.2 b
  let f := fun j => (latestReadExpr a j).eval feats
  have zero (j : ℕ) (lo : s.length≤j) (hi : j<bits.length) : f j=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hd := ((latest_read_semantics ..).mp h).1
    rw [getField a src dst bits j 2 hi (by omega)] at hd
    exact (guard j).mp (Bool.and_eq_true_iff.mp hd).1 |> (by omega : j<p.length → False)
  change ((List.range bits.length).map f).count true=_
  have extra (k : ℕ) (hk : s.length+k≤bits.length) :
      ((List.range (s.length+k)).map f).count true=((List.range s.length).map f).count true := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.add_succ,List.range_succ,List.map_append,List.count_append,ih (by omega)]
                   simp [zero (s.length+k) (by omega) (by omega)]
  calc
    _ = ((List.range s.length).map f).count true := by
      have h := extra (bits.length-s.length) (by omega)
      rwa [Nat.add_sub_of_le (by omega : s.length≤bits.length)] at h
    _ = _ := detector_count tr src dst feats spec

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingBooleanOps -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

def Builds (n k : ℕ) (f : List Bool → Bool) : Prop :=
  ∃ C : Circuit n, C.gates.length  ≤  k ∧ ∀ x : List Bool, x.length=n → C.eval x=f x

theorem builds_mono {n k k' : ℕ} {f : List Bool → Bool} (h : Builds n k f) (le : k  ≤  k') : Builds n k' f := by
  obtain ⟨C,s,e⟩ := h; exact ⟨C,s.trans le,e⟩

theorem builds_expr (n : ℕ) (p : Expr) (ok : p.Valid n) : Builds n (p.cost+1) (fun x => p.eval x) := by
  obtain ⟨C,size,ev⟩ := compile_rows n [p] (by
    intro i hi
    obtain rfl : i=0 := by simpa using hi
    exact ok) n (by simp)
  refine ⟨C,by simp [size],?_⟩
  intro x hx; rw [ev x hx]
  change (x++[p.eval x]).getD n false=p.eval x
  rw [←hx]; simp [List.getD_eq_getElem?_getD]

theorem builds_wire (n i : ℕ) : Builds n 2 (fun x => x.getD i false) := by
  by_cases lt : i<n
  · exact builds_expr n (.wire i) lt
  · obtain ⟨C,h,e⟩ := builds_expr n (.lit false) trivial
    refine ⟨C,h,?_⟩; intro x hx; rw [e x hx]
    simp [Expr.eval,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : x.length ≤ i)]

theorem builds_guard (n j : ℕ) : Builds n (2*n+2) (fun x => inside x j) := by
  let start := min n (j+3)
  let k := n-start
  obtain ⟨C,h,e⟩ := builds_expr n (anyWire start k) (any_valid _ _ _ (by dsimp [start,k]; omega))
  rw [any_cost] at h
  refine ⟨C,by dsimp [k] at h; omega,?_⟩
  intro x hx; rw [e x hx]; apply Bool.eq_iff_iff.mpr
  simp only [any_eval,inside,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,hx]
  dsimp [k,start]
  constructor
  · rintro ⟨i,lo,hi,v⟩; exact ⟨i,by omega,by omega,v⟩
  · rintro ⟨i,hi,lo,v⟩; exact ⟨i,by omega,by omega,v⟩

def pairCost (n A B : ℕ) := 2*n+3*A+3*B+32

/-- Apply a two-input Boolean formula to the outputs of two parallel circuits. -/
theorem builds_pair {n A B : ℕ} {f g : List Bool → Bool} (hf : Builds n A f) (hg : Builds n B g)
    (p : Expr) (ok : p.Valid 2) (cost : p.cost ≤ 7) :
    Builds n (pairCost n A B) (fun x => p.eval [f x,g x]) := by
  obtain ⟨U,hu,eu⟩ := hf; obtain ⟨V,hv,ev⟩ := hg
  obtain ⟨D,hd,ed⟩ := builds_expr 2 p ok
  obtain ⟨C,sc,comp⟩ := parallel_compose [U,V] D
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at sc
  refine ⟨C,by dsimp [pairCost]; omega,?_⟩
  intro x hx; rw [comp x hx]; simp only [List.map_cons,List.map_nil,eu x hx,ev x hx]
  exact ed [f x,g x] rfl

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingParserCircuit -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

/-- Cell (len,k) tests the len-bit suffix of the prefix ending at stop. -/
def parseCell (a : ℕ) (v : List Bool) (stop len k : ℕ) : Bool :=
  match len with
  | 0 => decide (k=0)
  | h+1 =>
    if v.getD (stop-(h+1)) false then
      if a+2 ≤ h+1 then parseCell a v stop (h+1-(a+2)) k else false
    else if k=0 then false else parseCell a v stop h (k-1)
termination_by len
decreasing_by all_goals omega

private theorem segment_cons (v : List Bool) {stop h : ℕ} (le : h+1 ≤ stop) (bound : stop ≤ v.length) :
    (v.drop (stop-(h+1))).take (h+1) =
      v.getD (stop-(h+1)) false :: (v.drop (stop-h)).take h := by
  have hi : stop-(h+1) < v.length := by omega
  rw [show v.drop (stop-(h+1)) = v[stop-(h+1)]::v.drop (stop-h) by
    rw [← List.getElem_cons_drop hi]; congr 2 <;> omega]
  simp [List.getD_eq_getElem?_getD,hi]

theorem parseCell_spec (a : ℕ) (v : List Bool) (stop len k : ℕ) (hs : stop ≤ v.length) (hl : len ≤ stop) :
    parseCell a v stop len k = aligned a ((v.drop (stop-len)).take len) k := by
  induction len using Nat.strong_induction_on generalizing k with
  | h len ih =>
    cases len with
    | zero => simp [parseCell,aligned]
    | succ h =>
      rw [parseCell,segment_cons v hl hs]
      cases bit : v.getD (stop-(h+1)) false with
      | false =>
        cases k with
        | zero => simp [aligned]
        | succ k => simpa [aligned] using ih h (by omega) k (by omega)
      | true =>
        have length : ((v.drop (stop-h)).take h).length=h := by simp; omega
        simp only [if_true,aligned,length]
        by_cases fit : a+2 ≤ h+1
        · rw [if_pos fit,if_pos (by omega)]
          rw [ih _ (by omega) _ (by omega),List.drop_take,List.drop_drop]
          rw [show h+1-(a+2)=h-(a+1) by omega,show stop-(h-(a+1))=stop-h+(a+1) by omega]
        · rw [if_neg fit,if_neg (by omega)]

private def mux (p q r : Expr) := Expr.disj (.conj p q) (.conj (.neg p) r)

/-- A polynomial-size circuit recognizes any one bit offset and boundary
number in a length-n input. Its table has (stop+1)(K+1) rows, each costing
at most eight gates, and can be shared between subsequent tests. -/
theorem compile_alignment (a n start stop K : ℕ) (hs : start+stop ≤ n) :
    ∃ C : Circuit n, C.gates.length ≤ (stop+1)*(K+1)*8+1 ∧
      ∀ v : List Bool, v.length=n → C.eval v=aligned a ((v.drop start).take stop) K := by
  let W := K+1
  let count := (stop+1)*W
  let loc (h k : ℕ) := n+h*W+k
  let value (v : List Bool) (i : ℕ) :=
    if i < n then v.getD i false else parseCell a (v.drop start) stop ((i-n)/W) ((i-n)%W)
  let row (i : ℕ) : Expr :=
    let h := i/W
    let k := i%W
    if h=0 then .lit (decide (k=0)) else
      mux (.wire (start+(stop-h)))
        (if a+2 ≤ h then .wire (loc (h-(a+2)) k) else .lit false)
        (if k=0 then .lit false else .wire (loc (h-1) (k-1)))
  have wpos : 0 < W := Nat.succ_pos _
  have decomp (i : ℕ) : i/W*W + i%W=i := by rw [Nat.mul_comm,Nat.div_add_mod]
  have decode (v : List Bool) (h k : ℕ) (hk : k < W) : value v (loc h k)=parseCell a (v.drop start) stop h k := by
    dsimp [loc,value]
    rw [if_neg (by omega),show n+h*W+k-n=h*W+k by omega]
    rw [Nat.mul_comm h W]; simp [Nat.mul_add_div wpos,Nat.div_eq_of_lt hk,Nat.mod_eq_of_lt hk]
  have limits (i : ℕ) (hi : i < count) : i/W ≤ stop :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul wpos).mpr hi)
  have prev {i h k : ℕ} (hh : h < i/W) (hk : k < W) : loc h k < n+i := by
    have mul := Nat.mul_le_mul_right W (show h+1 ≤ i/W from hh)
    rw [Nat.succ_mul] at mul
    have := decomp i; dsimp [loc]; omega
  have ok (i : ℕ) (hi : i < count) : (row i).Valid (n+i) := by
    have hs' := limits i hi
    have hk := Nat.mod_lt i wpos
    by_cases zero : i/W=0
    · simp only [row,zero,if_pos,Expr.Valid]
    · have pos : 0 < i/W := Nat.pos_of_ne_zero zero
      simp only [row,if_neg zero,mux,Expr.Valid]
      have bit : start+(stop-i/W) < n+i := by omega
      split_ifs <;> simp only [Expr.Valid] <;> refine ⟨⟨bit,?_⟩,bit,?_⟩ <;>
        first | trivial | apply prev <;> omega
  have cost (i : ℕ) (_ : i < count) : (row i).cost ≤ 8 := by
    dsimp [row]; split_ifs <;> simp [mux,Expr.cost]
  have sem (v : List Bool) (hv : v.length=n) (i : ℕ) (hi : i < count) (w : List Bool)
      (hw : w.length=n+i) (agree : ∀ j < n+i, w.getD j false=value v j) :
      (row i).eval w=value v (n+i) := by
    have hk := Nat.mod_lt i wpos
    have dst := decode v (i/W) (i%W) hk
    rw [show loc (i/W) (i%W)=n+i by dsimp [loc]; have := decomp i; omega] at dst
    rw [dst]; dsimp [row]
    cases hq : i/W with
    | zero => simp [Expr.eval,parseCell]
    | succ h =>
      have := limits i hi
      have less : start+(stop-(h+1)) < n := by omega
      have inbit := agree (start+(stop-(h+1))) (by omega)
      rw [show value v (start+(stop-(h+1))) = v.getD (start+(stop-(h+1))) false by simp [value,less]] at inbit
      have shifted : (v.drop start).getD (stop-(h+1)) false = v.getD (start+(stop-(h+1))) false := by
        simp [List.getD_eq_getElem?_getD,List.getElem?_drop]
      simp only [Nat.succ_ne_zero,if_false]
      rw [parseCell]
      rw [shifted]
      have read (l k : ℕ) (hl : l < i/W) (hk : k < W) :
          w.getD (loc l k) false=parseCell a (v.drop start) stop l k :=
        (agree _ (prev hl hk)).trans (decode _ _ _ hk)
      have hr := read (h+1-(a+2)) (i%W) (by omega) hk
      have hb := read h (i%W-1) (by omega) (by omega)
      have tval : (if a+2 ≤ h+1 then Expr.wire (loc (h+1-(a+2)) (i%W)) else .lit false).eval w =
          if a+2 ≤ h+1 then parseCell a (v.drop start) stop (h+1-(a+2)) (i%W) else false := by
        by_cases h' : a+2 ≤ h+1 <;> simp only [h',ite_true,ite_false,Expr.eval,hr]
      have fval : (if i%W=0 then Expr.lit false else .wire (loc (h+1-1) (i%W-1))).eval w =
          if i%W=0 then false else parseCell a (v.drop start) stop h (i%W-1) := by
        by_cases h' : i%W=0 <;> simp only [h',ite_true,ite_false,Expr.eval,Nat.add_sub_cancel,hb]
      simp only [mux,Expr.eval,tval,fval,inbit]
      cases v.getD (start+(stop-(h+1))) false <;> simp
  have out : loc stop K < n+count := by
    dsimp [loc,count]; rw [Nat.succ_mul]; dsimp [W]; omega
  obtain ⟨C,size,eval⟩ := compile_table n count 8 row value ok cost
    (fun v _ i h => by simp [value,h]) sem _ out
  refine ⟨C,size,?_⟩
  intro v hv; rw [eval v hv,decode v stop K (by dsimp [W]; omega),parseCell_spec _ _ _ _ _ (by simp [hv]; omega) le_rfl]
  simp

/-- On the actual padded, non-overflow mission input the alignment circuit
recognizes precisely a symbol boundary with k delimiters among its predecessors.
Offsets are measured from the first encoded trace symbol. -/
theorem padded_alignment_circuit (a n j k : ℕ) (h : 2+j ≤ n) :
    ∃ C : Circuit n, C.gates.length ≤ (j+1)*(k+1)*8+1 ∧
      ∀ (tr : Trace a) (b : ℕ), symProbes (flatTrace tr) ≤ b → j ≤ ((flatTrace tr).flatMap encSym).length →
        (C.eval (LaconicBarrier.padIn n (encStr [] ++ encTrunc (truncTrace b (flatTrace tr))))=true ↔
          ∃ pre tail, flatTrace tr=pre++tail ∧ j=(pre.flatMap encSym).length ∧
            k=(pre.filter Option.isNone).length) := by
  obtain ⟨C,bound,ok⟩ := compile_alignment a n 2 j k h
  refine ⟨C,bound,?_⟩
  intro tr b fits hj
  let payload := (flatTrace tr).flatMap encSym
  let bits := LaconicBarrier.padIn n (encStr [] ++ encTrunc (truncTrace b (flatTrace tr)))
  have form : bits = ([false,false] ++ payload ++ true :: List.replicate n false).take n := by
    simp [bits,payload,LaconicBarrier.padIn,encStr,encTrunc,truncTrace,if_pos fits]
  have length : bits.length=n := by rw [form]; simp; omega
  have part : (bits.drop 2).take j=payload.take j := by
    rw [form,List.drop_take]
    simp only [List.append_assoc,List.drop_append_of_le_length (by decide : 2≤[false,false].length),
      List.drop_succ_cons,List.drop_zero,List.nil_append,List.take_take]
    rw [Nat.min_eq_left (by omega),List.take_append_of_le_length hj]
  rw [ok bits length,part]; exact aligned_prefix_iff _ _ _ hj

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingThreshold -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

private def threshold (v : List Bool) (h k : ℕ) := decide (k ≤ (v.take h).count true)

private theorem threshold_step (v : List Bool) (h k : ℕ) (hr : h < v.length) :
    threshold v (h+1) (k+1) =
      (threshold v h (k+1) || (v.getD h false && threshold v h k)) := by
  unfold threshold; rw [List.take_succ_eq_append_getElem hr,List.count_append]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hr,Option.getD_some]
  cases b : v[h] <;> simp <;> omega

/-- Count a collection of Boolean edge flags and accept iff more than cap
are set. The size bound is independent of the numerical size of cap. -/
theorem edge_threshold_circuit (n cap : ℕ) :
    ∃ C : Circuit n, C.gates.length ≤ 5*(n+1)^2+1 ∧
      ∀ v : List Bool, v.length=n → C.eval v=decide (cap < v.count true) := by
  by_cases relevant : cap < n
  · let W := cap+2
    let count := (n+1)*W
    let loc (h k : ℕ) := n+h*W+k
    let value (v : List Bool) (i : ℕ) :=
      if i < n then v.getD i false else threshold v ((i-n)/W) ((i-n)%W)
    let row (i : ℕ) : Expr :=
      let h := i/W
      let k := i%W
      if k=0 then .lit true else if h=0 then .lit false else
        .disj (.wire (loc (h-1) k)) (.conj (.wire (h-1)) (.wire (loc (h-1) (k-1))))
    have wp : 0 < W := by dsimp [W]; omega
    have dec (i : ℕ) : i/W*W+i%W=i := by rw [Nat.mul_comm,Nat.div_add_mod]
    have decode (v : List Bool) (h k : ℕ) (hk : k < W) : value v (loc h k)=threshold v h k := by
      dsimp [value,loc]
      rw [if_neg (by omega),show n+h*W+k-n=h*W+k by omega,Nat.mul_comm h W]
      simp [Nat.mul_add_div wp,Nat.div_eq_of_lt hk,Nat.mod_eq_of_lt hk]
    have limits (i : ℕ) (hi : i < count) : i/W ≤ n := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul wp).mpr hi)
    have prev {i h k : ℕ} (hh : h < i/W) (hk : k < W) : loc h k < n+i := by
      have mul := Nat.mul_le_mul_right W (show h+1 ≤ i/W from hh)
      rw [Nat.succ_mul] at mul; have := dec i; dsimp [loc]; omega
    have valid (i : ℕ) (hi : i < count) : (row i).Valid (n+i) := by
      have hn := limits i hi
      have hk := Nat.mod_lt i wp
      dsimp [row]; split_ifs with zeroK zeroH
      · trivial
      · trivial
      · have pos := Nat.pos_of_ne_zero zeroH
        exact ⟨prev (by omega) hk,by change i/W-1 < n+i; omega,prev (by omega) (by omega)⟩
    have sem (v : List Bool) (hv : v.length=n) (i : ℕ) (hi : i < count) (w : List Bool)
        (_ : w.length=n+i) (agree : ∀ j < n+i, w.getD j false=value v j) :
        (row i).eval w=value v (n+i) := by
      have hk := Nat.mod_lt i wp
      have hn := limits i hi
      have dst := decode v (i/W) (i%W) hk
      rw [show loc (i/W) (i%W)=n+i by dsimp [loc]; have := dec i; omega] at dst
      rw [dst]; dsimp [row]
      cases eqK : i%W with
      | zero => simp [Expr.eval,threshold]
      | succ k =>
        cases eqH : i/W with
        | zero => simp [Expr.eval,threshold]
        | succ h =>
          have H := agree h (by omega)
          rw [show value v h=v.getD h false by simp [value,show h < n by omega]] at H
          have p := (agree _ (prev (i:=i) (show h < i/W by omega) (show k+1 < W by omega))).trans
            (decode v h (k+1) (by omega))
          have q := (agree _ (prev (i:=i) (show h < i/W by omega) (show k < W by omega))).trans
            (decode v h k (by omega))
          simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,Expr.eval,H,p,q,threshold_step _ _ _ (by omega : h < v.length)]
    have out : loc n (cap+1) < n+count := by dsimp [loc,count]; rw [Nat.succ_mul]; dsimp [W]; omega
    obtain ⟨C,size,H⟩ := compile_table n count 5 row value valid (fun i _ => by dsimp [row]; split_ifs <;> simp [Expr.cost])
      (fun v _ i hi => by simp [value,hi]) sem _ out
    refine ⟨C,size.trans ?_,?_⟩
    · have := Nat.mul_le_mul_left (n+1) (show W ≤ n+1 by dsimp [W]; omega)
      dsimp [count]; rw [pow_two]; omega
    · intro v hv; rw [H _ hv,decode v n (cap+1) (by dsimp [W]; omega)]
      simp [threshold,← hv]
  · let p : Expr := .lit false
    obtain ⟨C,size,H⟩ := compile_rows n [p] (by
      intro i hi
      have eq : i=0 := by simpa using hi
      subst i; trivial) n (by simp)
    refine ⟨C,by rw [size]; change 2 ≤ 5*(n+1)^2+1; nlinarith [Nat.zero_le n],?_⟩
    intro v hv
    have hc := List.count_le_length (a:=true) (l:=v)
    rw [H v hv,decide_eq_false (by omega)]
    change (v++[false]).getD n false=false
    simp [← hv,List.getD_eq_getElem?_getD]

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingClassCircuit -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

/-- Classify a symbol boundary by any hardwired set of request indices.
At most j parsers are needed, independently of the epoch parameter values. -/
theorem class_circuit (a n j : ℕ) (tag : ℕ → Bool) (room : 2+j≤n) :
    ∃ C : Circuit n, C.gates.length ≤
        j*(n+3*((j+1)*(j+2)*8+1)+1)+(j+3*(5*(j+1)^2+1)+1)+1 ∧
      ∀ v : List Bool, v.length=n →
        (C.eval v=true ↔ ∃ k<j, tag k=true ∧ aligned a ((v.drop 2).take j) (k+1)=true) := by
  classical
  choose B size val using fun k => compile_alignment a n 2 j (k+1) room
  let inds := (List.range j).filter tag
  let cs := inds.map B
  have len : cs.length≤j := by simpa [cs,inds] using List.length_filter_le tag (List.range j)
  have bound (k : ℕ) (hk : k∈inds) : (B k).gates.length≤(j+1)*(j+2)*8+1 := by
    obtain ⟨lt,_⟩ := List.mem_filter.mp hk
    have := List.mem_range.mp lt
    exact (size k).trans (by gcongr <;> omega)
  let P := n+3*((j+1)*(j+2)*8+1)+1
  have cost : (cs.map (fun b => n+3*b.gates.length+1)).sum ≤ j*P := by
    have aux (xs : List ℕ) (hs : ∀ k∈xs, k∈inds) :
        ((xs.map B).map (fun b => n+3*b.gates.length+1)).sum≤xs.length*P := by
      induction xs with
      | nil => simp
      | cons k xs ih =>
        have hc := bound k (hs k (by simp))
        have ht := ih (fun i hi => hs i (by simp [hi]))
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        rw [Nat.succ_mul xs.length P]; dsimp only [P] at *; omega
    exact (aux inds (by simp)).trans (Nat.mul_le_mul_right _ (by simpa [cs] using len))
  obtain ⟨D,ds,de⟩ := edge_threshold_circuit cs.length 0
  obtain ⟨C,csz,cv⟩ := parallel_compose cs D
  have dsize : D.gates.length≤5*(j+1)^2+1 := ds.trans (by gcongr)
  refine ⟨C,csz.trans ?_,?_⟩
  · dsimp only [P] at cost; omega
  · intro v hv
    rw [cv v hv,de _ (by simp)]
    simp only [decide_eq_true_eq,List.count_pos_iff,List.mem_map,cs,inds,List.mem_filter,List.mem_range]
    constructor
    · rintro ⟨_,⟨k,⟨hk,tagged⟩,rfl⟩,on⟩
      exact ⟨k,hk,tagged,(val k v hv).symm.trans on⟩
    · rintro ⟨k,hk,tagged,on⟩
      exact ⟨B k,⟨k,⟨hk,tagged⟩,rfl⟩,(val k v hv).trans on⟩

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingFeatureCircuit -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

private theorem drop_wire (n i : ℕ) : Builds n 2 (fun x => (x.drop 2).getD i false) := by
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_drop] using builds_wire n (2+i)

theorem builds_and {n A B : ℕ} {f g : List Bool → Bool} (hf : Builds n A f) (hg : Builds n B g) :
    Builds n (pairCost n A B) (fun x => f x && g x) :=
  builds_pair hf hg (.conj (.wire 0) (.wire 1)) (by simp [Expr.Valid]) (by decide)

theorem builds_or {n A B : ℕ} {f g : List Bool → Bool} (hf : Builds n A f) (hg : Builds n B g) :
    Builds n (pairCost n A B) (fun x => f x || g x) :=
  builds_pair hf hg (.disj (.wire 0) (.wire 1)) (by simp [Expr.Valid]) (by decide)

def classCost (n : ℕ) := n*(n+3*((n+1)*(n+2)*8+1)+1)+(n+3*(5*(n+1)^2+1)+1)+1
def markCost (n : ℕ) := pairCost n 2 (classCost n)
def featureCost (n : ℕ) := pairCost n (2*n+2) (pairCost n 2 (markCost n))

private theorem build_mark (a n j : ℕ) (hj : j<n) (tag : ℕ → Bool) :
    Builds n (markCost n) (fun x => marked a (x.drop 2) j tag) := by
  by_cases room : 2+j ≤ n
  · obtain ⟨C,size,ev⟩ := class_circuit a n j tag room
    have test : Builds n (classCost n) (fun x => (List.range j).any (fun k => tag k && aligned a ((x.drop 2).take j) (k+1))) := by
      refine ⟨C,size.trans ?_,?_⟩
      · unfold classCost; gcongr <;> omega
      · intro x hx; apply Bool.eq_iff_iff.mpr
        simpa only [List.any_eq_true,List.mem_range,Bool.and_eq_true,and_assoc] using ev x hx
    exact builds_and (drop_wire n j) test
  · obtain ⟨C,size,ev⟩ := builds_expr n (.lit false) trivial
    refine ⟨C,by change C.gates.length ≤ 2 at size; unfold markCost pairCost; omega,?_⟩
    intro x hx; rw [ev x hx]
    simp [marked,List.getD_eq_getElem?_getD,List.getElem?_drop,List.getElem?_eq_none (by omega : x.length ≤ 2+j),Expr.eval]

theorem feature_bit_circuit (a n : ℕ) (src dst : ℕ → Bool) (i : Fin (n*(a+3))) :
    Builds n (featureCost n) (fun x => (fixedFeatures a src dst x).getD i.val false) := by
  let j := i.val/(a+3)
  let d := i.val%(a+3)
  have hj : j<n := (Nat.div_lt_iff_lt_mul (by omega)).mpr i.isLt
  have hd : d<a+3 := Nat.mod_lt _ (by omega)
  have id' : j*(a+3)+d=i.val := by dsimp [j,d]; rw [Nat.mul_comm,Nat.div_add_mod]
  have small (tag : ℕ → Bool) := builds_and (builds_guard n j) (build_mark a n j hj tag)
  have raw : Builds n (featureCost n) (fun x => rawField a src dst x j d) := by
    match d with
    | 0 => exact builds_mono (small (fun _ => true)) (by unfold featureCost pairCost; omega)
    | 1 => exact builds_mono (small src) (by unfold featureCost pairCost; omega)
    | 2 =>
      have read : Builds n (pairCost n 2 (markCost n)) (fun x => !(x.drop 2).getD (j+1) false && marked a (x.drop 2) j dst) :=
        builds_pair (drop_wire n (j+1)) (build_mark a n j hj dst) (.conj (.neg (.wire 0)) (.wire 1)) (by simp [Expr.Valid]) (by decide)
      exact builds_and (builds_guard n j) read
    | b+3 => exact builds_mono (drop_wire n (j+2+b)) (by unfold featureCost pairCost; omega)
  obtain ⟨C,size,ev⟩ := raw
  refine ⟨C,size,?_⟩
  intro x hx; rw [ev x hx]
  change rawField a src dst x j d = (fixedFeatures a src dst x).getD i.val false
  rw [←id']; exact (getField a src dst x j d (by omega) hd).symm

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingPolynomial -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit

/-- One exponent, independent of all three mission parameters. -/
def Poly (f : ℕ → ℕ → ℕ → ℕ) := ∃ t : ℕ, ∀ a N b, f a N b  ≤  (a+N+b+4)^t

theorem poly_const (k : ℕ) : Poly (fun _ _ _ => k) := by
  refine ⟨k,?_⟩; intro a N b
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; nlinarith [Nat.one_le_pow k (a+N+b+4) (by omega)]

theorem poly_a : Poly (fun a _ _ => a) := ⟨1,by intros; simp; omega⟩
theorem poly_N : Poly (fun _ N _ => N) := ⟨1,by intros; simp; omega⟩
theorem poly_b : Poly (fun _ _ b => b) := ⟨1,by intros; simp; omega⟩

theorem poly_plus {f g : ℕ → ℕ → ℕ → ℕ} (p : Poly f) (q : Poly g) :
    Poly (fun a N b => f a N b+g a N b) := by
  obtain ⟨i,h⟩ := p; obtain ⟨j,k⟩ := q; refine ⟨max i j+1,?_⟩
  intro a N b; let x := a+N+b+4
  have hx : 1 ≤ x := by dsimp [x]; omega
  have u := (h a N b).trans (Nat.pow_le_pow_right hx (Nat.le_max_left i j))
  have v := (k a N b).trans (Nat.pow_le_pow_right hx (Nat.le_max_right i j))
  change f a N b+g a N b  ≤  x^(max i j+1); rw [pow_succ]
  change f a N b  ≤  x^max i j at u; change g a N b  ≤  x^max i j at v
  have := Nat.mul_le_mul_left (x^max i j) (show 2 ≤ x by dsimp [x]; omega)
  omega

theorem poly_times {f g : ℕ → ℕ → ℕ → ℕ} (p : Poly f) (q : Poly g) :
    Poly (fun a N b => f a N b*g a N b) := by
  obtain ⟨i,h⟩ := p; obtain ⟨j,k⟩ := q; refine ⟨i+j,?_⟩
  intro a N b; rw [pow_add]; exact Nat.mul_le_mul (h ..) (k ..)

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingFixedEvent -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit

def eventWidth (a N b : ℕ) := (a+2)*b+N+6

def fixedEvent (a e s ℓ cap : ℕ) (bits : List Bool) : Bool :=
  let source := fun x => decide (inEpoch e s ℓ x)
  bits.getD 1 false ||
    (decide (cap < fixedCount a source (fun y => decide (inYounger e s y)) bits) ||
     decide (0 < fixedCount a source (fun y => decide (e≤y)) bits))

/-- A fixed-input Boolean evaluator for precisely the event in the computational
reduction, including overflow. The gate-count obligation is separate. -/
theorem fixed_event_correct (a N b e s ℓ cap : ℕ) (tr : Trace a) (bound : tr.2.length≤N+2) :
    let L := eventWidth a N b
    let bits := LaconicBarrier.padIn L (encStr [] ++ encTrunc (truncTrace b (flatTrace tr)))
    fixedEvent a e s ℓ cap bits=true ↔ tr∈epochCrossEvent e s ℓ cap ∨ b<symProbes (flatTrace tr) := by
  let L := eventWidth a N b
  have two : 1<L := by dsimp [L,eventWidth]; omega
  have flag (x : Bool) (suffix : List Bool) :
      (LaconicBarrier.padIn L (false::x::suffix)).getD 1 false=x := by
    simp [LaconicBarrier.padIn,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt two]
  by_cases fits : symProbes (flatTrace tr)≤b
  · let p := (flatTrace tr).flatMap encSym
    have room : p.length+2<L := by
      dsimp [p,L,eventWidth]; rw [encoded_flat_length]
      have := Nat.mul_le_mul_left (a+2) fits; omega
    have counts := crossing_flag_counts tr.2 e s ℓ
    simp only [Bool.decide_and] at counts
    dsimp only
    rw [truncTrace,if_pos fits]
    change ((LaconicBarrier.padIn L (false::false::p)).getD 1 false ||
      (decide (cap < fixedCount _ _ _ (LaconicBarrier.padIn L ([false,false]++p))) ||
      decide (0 < fixedCount _ _ _ (LaconicBarrier.padIn L ([false,false]++p)))))=true ↔ _
    rw [flag false]
    rw [fixed_count_correct tr _ _ L room,fixed_count_correct tr _ _ L room]
    simp only [Bool.decide_and]
    rw [counts.1,counts.2]
    simp [epochCrossEvent,Nat.not_lt_of_ge fits]
  · have excess : b<symProbes (flatTrace tr) := by omega
    dsimp only
    rw [truncTrace,if_neg fits]
    constructor
    · intro _; exact Or.inr excess
    · intro _; unfold fixedEvent; dsimp only; rw [Bool.or_eq_true]; exact Or.inl (flag true _)

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingUniformBank -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

/-- Uniform cost bound for a bank of m feature circuits followed by a
single aggregator. Each feature can be specified independently. -/
theorem uniform_bank (n m B : ℕ) (f : Fin m → List Bool → Bool)
    (inner : ∀ i, ∃ C : Circuit n, C.gates.length ≤ B ∧ ∀ x : List Bool, x.length=n → C.eval x=f i x)
    (D : Circuit m) :
    ∃ C : Circuit n, C.gates.length ≤ m*(n+3*B+1)+(m+3*D.gates.length+1)+1 ∧
      ∀ x : List Bool, x.length=n → C.eval x=D.eval (List.ofFn (fun i => f i x)) := by
  classical
  choose I size sem using inner
  let cs := List.ofFn I
  have len : cs.length=m := by simp [cs]
  let D' : Circuit cs.length := ⟨D.gates,by rw [len]; exact D.wf⟩
  have same (v : List Bool) : D'.eval v=D.eval v := rfl
  have cap : D'.gates.length=D.gates.length := rfl
  obtain ⟨C,sizeC,evalC⟩ := parallel_compose cs D'
  have bound (xs : List (Circuit n)) (hb : ∀ A∈xs, A.gates.length ≤ B) :
      (xs.map (fun A => n+3*A.gates.length+1)).sum ≤ xs.length*(n+3*B+1) := by
    induction xs with
    | nil => simp
    | cons A xs ih =>
      have := hb A (by simp)
      have := ih (fun A h => hb A (by simp [h]))
      simp only [List.map_cons,List.sum_cons,List.length_cons]; rw [Nat.succ_mul xs.length]; omega
  have hs := bound cs (by intro A h; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h; exact size i)
  rw [len] at hs; rw [cap,len] at sizeC
  refine ⟨C,by omega,?_⟩
  intro x hx; rw [evalC x hx,same]
  congr 1
  apply List.ext_getElem
  · simp [cs]
  · intro j h₁ h₂; simpa [cs] using sem ⟨j,by simpa using h₂⟩ x hx

end MixedORAM.PublicRead.CrossingCircuit
end

/- CrossingCountCircuit -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

/-- Assemble a threshold test on the fixed-input predecessor count once
each input feature has a circuit of size at most B. -/
theorem fixed_count_circuit (a n cap B : ℕ) (src dst : ℕ → Bool)
    (hf : ∀ i : Fin (n*(a+3)), ∃ C : Circuit n, C.gates.length ≤ B ∧
      ∀ x : List Bool, x.length=n → C.eval x=(fixedFeatures a src dst x).getD i.val false) :
    let m := n*(a+3)
    let d := 5+n*(6+10*a+n*(5+10*a))
    let k := m*(n+3*B+1)+(m+3*d+1)+1
    ∃ C : Circuit n, C.gates.length ≤ n*(n+3*k+1)+(n+3*(5*(n+1)^2+1)+1)+1 ∧
      ∀ x : List Bool, x.length=n → C.eval x=decide (cap<fixedCount a src dst x) := by
  dsimp only
  let m := n*(a+3)
  let d := 5+n*(6+10*a+n*(5+10*a))
  let k := m*(n+3*B+1)+(m+3*d+1)+1
  have exactVec (x : List Bool) (hx : x.length=n) :
      List.ofFn (n:=m) (fun i => (fixedFeatures a src dst x).getD i.val false)=fixedFeatures a src dst x := by
    have len : (fixedFeatures a src dst x).length=m := by simp [fixedFeatures,m,hx]
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using len.symm
    · intro i hi h'; simp [List.getD_eq_getElem?_getD,h']
  let flag (j : Fin n) (x : List Bool) := (latestReadExpr a j.val).eval (fixedFeatures a src dst x)
  have each (j : Fin n) : ∃ C : Circuit n, C.gates.length ≤ k ∧
      ∀ x : List Bool, x.length=n → C.eval x=flag j x := by
    obtain ⟨D,size,ev⟩ := latest_read_circuit a n j j.isLt
    obtain ⟨C,total,sem⟩ := uniform_bank n m B _ hf D
    have h : D.gates.length ≤ d := size.trans (by dsimp [d]; gcongr <;> exact j.isLt.le)
    refine ⟨C,by dsimp [k]; dsimp only [m] at *; omega,?_⟩
    intro x hx; rw [sem x hx,exactVec x hx,ev _ (by simp [fixedFeatures,hx])]
  obtain ⟨D,size,ev⟩ := edge_threshold_circuit n cap
  obtain ⟨C,total,sem⟩ := uniform_bank n n k flag each D
  refine ⟨C,?_,?_⟩
  · change C.gates.length ≤ n*(n+3*k+1)+(n+3*(5*(n+1)^2+1)+1)+1; omega
  · intro x hx; rw [sem x hx,ev _ (by simp)]
    have flags : List.ofFn (fun i => flag i x)=(List.range x.length).map
        (fun j => (latestReadExpr a j).eval (fixedFeatures a src dst x)) := by
      apply List.ext_getElem
      · simp [hx]
      · intro j h h'; simp [flag]
    rw [flags]; rfl

end MixedORAM.PublicRead.CrossingCircuit
end

/- ComputationalTraceBound -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead

private def literal (v : List Bool) : LaconicBarrier.MCircuit 0 where
  base := ⟨[.const false,.const true],by
    intro i hi; simp only [List.length_cons,List.length_nil] at hi
    interval_cases i <;> simp [KarpLiptonOM.Gate.refs]⟩
  outs := v.map (fun x => if x then 1 else 0)
  outs_wf := by
    intro i h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    cases x <;> decide

private theorem literal_eval (v : List Bool) : (literal v).eval []=v := by
  induction v with
  | nil => rfl
  | cons x v ih => cases x <;> exact congrArg (List.cons _) ih

private def pointSampler {π : ℕ → Params} (x : (κ : ℕ) → InputPair (π κ).n (π κ).w) : Sampler π where
  coins := fun _ => 0
  circ := fun κ => literal (x κ).enc
  gen := fun κ _ => x κ

/-- The advantage measured directly on a single encoded, truncated trace pair. -/
def fixedTraceAdvantage {P : Params} (I : Impl P.n P.w P.m P.a) (x : InputPair P.n P.w)
    (cut L : ℕ) (C : KarpLiptonOM.Circuit L) : ℝ :=
  let prob (u : List (Request P.n P.w)) := ((I.traceDist x.A₀ u).toOuterMeasure
    {tr | C.eval (LaconicBarrier.padIn L (encStr x.z ++ encTrunc (truncTrace cut (flatTrace tr)))) = true}).toReal
  |prob x.u₁ - prob x.u₀|

private theorem point_advantage {A : Family} {π : ℕ → Params} (x : (κ : ℕ) → InputPair (π κ).n (π κ).w)
    (D : NoisyOWMPC.Distinguisher) (cut : ℕ → ℕ) (κ : ℕ) :
    |accProb A (pointSampler x) D cut κ true - accProb A (pointSampler x) D cut κ false| =
    fixedTraceAdvantage (A κ (π κ)) (x κ) (cut κ) (D.inLen κ) (D.circ κ) := by
  have card : (Finset.univ : Finset (Fin 0 → Bool)).card=1 := by decide
  unfold accProb
  change |(∑ ρ : Fin 0 → Bool, _) - (∑ ρ : Fin 0 → Bool, _)| = _
  simp [card,accProb,pointSampler,fixedTraceAdvantage,NoisyOWMPC.Distinguisher.acc]

private structure Trial (k : LeakKind) (d κ : ℕ) where
  P : Params
  within : P.Within d κ
  x : InputPair P.n P.w
  comp : Comparable k x.u₀ x.u₁
  enc : x.enc.length ≤ (κ+2)^d+10
  cut : ℕ
  cutB : cut ≤ (κ+2)^d
  L : ℕ
  LB : L ≤ (κ+2)^d
  C : KarpLiptonOM.Circuit L
  CB : C.gates.length ≤ (κ+2)^d

private def emptyTrial (k : LeakKind) (d κ : ℕ) : Trial k d κ where
  P := ⟨0,0,0,0,0,1,0⟩
  within := by simp [Params.Within]; constructor <;> first | positivity | exact one_le_pow₀ (by linarith [Nat.cast_nonneg κ (α:=ℝ)] : (1:ℝ)≤(κ:ℝ)+2)
  x := ⟨fun _ => 0,[],[],[]⟩
  comp := by cases k <;> rfl
  enc := by
    apply le_trans (b:=10) (by decide)
    omega
  cut := 0
  cutB := Nat.zero_le _
  L := 0
  LB := Nat.zero_le _
  C := ⟨[],by simp⟩
  CB := Nat.zero_le _

private def gap {k : LeakKind} {d κ : ℕ} (A : Family) (t : Trial k d κ) :=
  fixedTraceAdvantage (A κ t.P) t.x t.cut t.L t.C

/-- One threshold works for every parameter choice, comparable pair, cutoff
and test circuit of the stated polynomial size. The inputs and circuits may
be chosen nonuniformly after κ is fixed. -/
theorem uniform_cutoff_privacy {k : LeakKind} {A : Family} (priv : CompPrivate k A) (d : ℕ)
    (q : ℝ) (hq : 0<q) : ∃ K : ℕ, ∀ κ≥K, ∀ P : Params, P.Within d κ →
      ∀ x : InputPair P.n P.w, Comparable k x.u₀ x.u₁ → x.enc.length ≤ (κ+2)^d →
      ∀ cut L : ℕ, cut≤(κ+2)^d → L≤(κ+2)^d → ∀ C : KarpLiptonOM.Circuit L,
      C.gates.length≤(κ+2)^d → fixedTraceAdvantage (A κ P) x cut L C ≤ q := by
  classical
  let test (κ : ℕ) : Trial k d κ :=
    if h : ∃ t : Trial k d κ, q < gap A t then h.choose else emptyTrial k d κ
  let π := fun κ => (test κ).P
  let x := fun κ => (test κ).x
  let D : NoisyOWMPC.Distinguisher := ⟨fun κ => (test κ).L, fun κ => (test κ).C⟩
  have valid : (pointSampler x).Valid k := by
    refine ⟨⟨d+4,?_⟩,?_⟩
    · intro κ; refine ⟨Nat.zero_le _,?_⟩
      change 2 + ((x κ).enc.map _).length ≤ _
      rw [List.length_map,pow_add]
      have h := (test κ).enc
      have hp : 16≤(κ+2)^4 := Nat.pow_le_pow_left (by omega : 2≤κ+2) 4
      have hmul := Nat.mul_le_mul_left ((κ+2)^d) hp
      have h1 : 0<(κ+2)^d := by positivity
      dsimp only [x]; omega
    · intro κ ρ
      change Fin 0 → Bool at ρ
      change (literal _).eval (List.ofFn (n:=0) ρ) = _ ∧ _
      rw [List.ofFn_zero]
      exact ⟨by simpa [pointSampler] using literal_eval (x κ).enc,(test κ).comp⟩
  have neg := priv d π (fun κ => (test κ).within) (pointSampler x) valid _ ⟨d,fun κ => (test κ).cutB⟩
    D ⟨d,fun κ => ⟨(test κ).LB,(test κ).CB⟩⟩
  obtain ⟨K,hK⟩ := neg.2 1 zero_lt_one
  obtain ⟨J,hJ⟩ := exists_nat_gt q⁻¹
  refine ⟨max K J,?_⟩
  intro κ hκ P win y comp enc cut L hc hl C gates
  by_contra! bad
  let t : Trial k d κ := ⟨P,win,y,comp,by omega,cut,hc,L,hl,C,gates⟩
  have ex : ∃ v : Trial k d κ, q < gap A v := ⟨t,bad⟩
  have ht : q < gap A (test κ) := by simpa only [test,dif_pos ex] using ex.choose_spec
  have h := hK κ (by omega)
  dsimp only at h
  rw [point_advantage,Real.rpow_neg_one] at h
  have hj : q⁻¹ < (κ:ℝ) := hJ.trans_le (by exact_mod_cast (show J≤κ by omega))
  have hi : (κ:ℝ)⁻¹ < q := by simpa using (inv_lt_inv₀ ((inv_pos.mpr hq).trans hj) (inv_pos.mpr hq)).mpr hj
  exact (not_lt_of_ge (h.trans hi.le)) ht

private theorem string_length (v : List Bool) : (encStr v).length=2*v.length+1 := by
  unfold encStr
  induction v with
  | nil => simp
  | cons b v ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ih ⊢
    omega

private theorem num_length (i : ℕ) : (encNat i).length≤2*i+1 := by
  unfold encNat; rw [string_length,Nat.size_eq_bits_len]
  have h : i < 2^i := by
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ]; omega
  have := Nat.size_le.mpr h; omega

private theorem reqs_length {n w : ℕ} (u : List (Request n w)) :
    (encReqs u).length ≤ 2*u.length+1 + u.length*(3+2*n+w) := by
  have one (r : Request n w) : (encReq r).length≤3+2*n+w := by
    have h := num_length r.op.addr.val
    have lim := r.op.addr.isLt
    unfold encReq
    cases eq : r.op <;> simp [eq,encWord] at h lim ⊢ <;> omega
  have flat : (u.flatMap encReq).length ≤ u.length*(3+2*n+w) := by
    induction u with
    | nil => simp
    | cons r u ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      exact (Nat.add_le_add (one r) ih).trans_eq (by ring)
  unfold encReqs; rw [List.length_append]; exact Nat.add_le_add (num_length _) flat

/-- The actual mission encoding of an array, two horizon-bounded request lists,
and polynomial advice has polynomial length uniformly over the parameters. -/
theorem input_pair_code_bound {d κ : ℕ} (P : Params) (win : P.Within d κ) (x : InputPair P.n P.w)
    (h₀ : x.u₀.length≤P.N+2) (h₁ : x.u₁.length≤P.N+2) (hz : x.z.length≤(κ+2)^d) :
    x.enc.length ≤ (κ+2)^(2*d+7) := by
  let H := (κ+2)^d
  have hH : 1≤H := by exact Nat.one_le_pow _ _ (by omega)
  have arr : (encArray x.A₀).length=P.n*P.w := by
    have words (v : List (BitVec P.w)) : (v.flatMap encWord).length=v.length*P.w := by
      induction v with
      | nil => simp
      | cons a v ih => simp [ih,encWord,Nat.succ_mul,Nat.add_comm]
    simp [encArray,words]
  have ha : P.n*P.w≤H*H := Nat.mul_le_mul win.1 win.2.1
  have l₀ : x.u₀.length≤H+2 := by have := win.2.2.2.2.1; dsimp [H]; omega
  have l₁ : x.u₁.length≤H+2 := by have := win.2.2.2.2.1; dsimp [H]; omega
  have width : 3+2*P.n+P.w≤3+3*H := by have := win.1; have := win.2.1; dsimp [H]; omega
  have a₀ := Nat.mul_le_mul l₀ width
  have a₁ := Nat.mul_le_mul l₁ width
  have b₀ := reqs_length x.u₀
  have b₁ := reqs_length x.u₁
  have z : x.z.length≤H := hz
  have hpoly : 128≤(κ+2)^7 := Nat.pow_le_pow_left (by omega : 2≤κ+2) 7
  have factor := Nat.mul_le_mul_left (H*H) hpoly
  unfold InputPair.enc
  simp only [List.length_append,arr,string_length]
  calc
    _ ≤ H*H*128 := by nlinarith [Nat.mul_le_mul hH hH, Nat.mul_le_mul_left H hH]
    _ ≤ _ := by simpa only [H,pow_add,two_mul d] using factor

end MixedORAM.PublicRead
end
end

/- MixedPrivacyTransfer -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead

private theorem pexp_shift {α : Type} (p : PMF α) (f g : α → ENNReal) (δ : ENNReal)
    (h : ∀ x ∈ p.support, f x ≤ g x + δ) : pexp p f ≤ pexp p g + δ := by
  unfold pexp
  calc
    _ ≤ ∑' x, p x * (g x + δ) := by
      apply ENNReal.tsum_le_tsum; intro x
      by_cases hx : x ∈ p.support
      · exact mul_le_mul_of_nonneg_left (h x hx) bot_le
      · simp [(p.apply_eq_zero_iff x).mpr hx]
    _ = _ := by simp_rw [mul_add]; rw [ENNReal.tsum_add,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

theorem stat_event_transfer (n w m a : ℕ) (k : LeakKind) (I : Impl n w m a) (Nbar : ℕ)
    (δ : ENNReal) (priv : StatPrivate k I Nbar δ) {ζ : Type}
    (σ : PMF ((Fin n → BitVec w) × List (Request n w) × List (Request n w) × ζ))
    (hs : ∀ x ∈ σ.support, Comparable k x.2.1 x.2.2.1 ∧ x.2.1.length ≤ Nbar)
    (E : ζ → Trace a → Prop) :
    pexp σ (fun x => (I.traceDist x.1 x.2.1).toOuterMeasure {tr | E x.2.2.2 tr}) ≤
      pexp σ (fun x => (I.traceDist x.1 x.2.2.1).toOuterMeasure {tr | E x.2.2.2 tr}) + δ := by
  apply pexp_shift; intro x hx
  have h := priv x.1 _ _ (hs x hx).1 (hs x hx).2
  exact tsub_le_iff_left.mp ((le_iSup _ {tr | E x.2.2.2 tr}).trans h)

private theorem count_flat {a w : ℕ} (p : List (Probe a)) (xs : List (StepRecord a w)) :
    symProbes (flatTrace (p,traceOf xs)) = p.length + totalProbes xs := by
  have one (l : List (Probe a)) : ((l.map some).filter Option.isSome).length = l.length := by
    induction l with | nil => rfl | cons x xs ih => simp [List.filter_cons,ih]
  have rest : (((traceOf xs).flatMap (fun ps => ps.map some ++ [none])).filter Option.isSome).length =
      totalProbes xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [traceOf,List.map_cons,List.flatMap_cons,List.filter_append,List.length_append] at *
      simp [totalProbes,one,ih]
  simp [symProbes,flatTrace,List.filter_append,one,rest]

private theorem finite_mass {α : Type} (p : PMF α) (s : Set α) : p.toOuterMeasure s ≠ ⊤ := by
  have h : p.toOuterMeasure s ≤ p.toOuterMeasure Set.univ := p.toOuterMeasure.mono (Set.subset_univ s)
  rw [(p.toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _)] at h
  exact ne_top_of_le_ne_top ENNReal.one_ne_top h

private def avg {ι α : Type} [Fintype ι] (v : ENNReal) (p : ι → PMF α) (s : ι → Set α) :=
  ∑ i, v * (p i).toOuterMeasure (s i)

private theorem avg_real {ι α : Type} [Fintype ι] (v : ENNReal) (hv : v ≠ ⊤)
    (p : ι → PMF α) (s : ι → Set α) :
    (avg v p s).toReal = ∑ i, v.toReal * ((p i).toOuterMeasure (s i)).toReal := by
  unfold avg
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top hv (finite_mass _ _))]
  simp only [ENNReal.toReal_mul]

private theorem mono_real {α : Type} (p : PMF α) {s t : Set α} (h : s ⊆ t) :
    (p.toOuterMeasure s).toReal ≤ (p.toOuterMeasure t).toReal :=
  ENNReal.toReal_mono (finite_mass _ _) (p.toOuterMeasure.mono h)

theorem full_trace_overflow_bound {n w m a : ℕ} (I : Impl n w m a) (A₀ : Fin n → BitVec w)
    (u : List (Request n w)) (b : ℕ) :
    (I.traceDist A₀ u).toOuterMeasure {tr | b < symProbes (flatTrace tr)} * b ≤
    pexp (I.run A₀ u) (fun x => ((x.1.length + totalProbes x.2 : ℕ) : ENNReal)) := by
  unfold Impl.traceDist pexp
  rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_apply,← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum; intro x
  by_cases h : b < x.1.length + totalProbes x.2
  · rw [Set.indicator_of_mem (show x ∈ _ from by simpa [count_flat] using h)]
    exact mul_le_mul_of_nonneg_left (show (b:ENNReal) ≤ ((x.1.length+totalProbes x.2 : ℕ):ENNReal) by exact_mod_cast h.le) bot_le
  · rw [Set.indicator_of_notMem (show x ∉ _ from by simpa [count_flat] using h),zero_mul]
    exact bot_le

/-- Probability of overflow, averaged over the sampler's coins. -/
private def tail (A : Family) {π : ℕ → Params} (S : Sampler π) (κ b : ℕ) :=
  avg (1 / 2 ^ S.coins κ) (fun ρ => (A κ (π κ)).traceDist (S.gen κ ρ).A₀ (S.gen κ ρ).u₁)
    (fun _ => {tr | b < symProbes (flatTrace tr)})

theorem sampler_overflow_bound (A : Family) {π : ℕ → Params} (S : Sampler π) (κ b : ℕ) :
    tail A S κ b * b ≤ samplerExpProbes A S κ true := by
  unfold tail avg samplerExpProbes
  rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro ρ _
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (full_trace_overflow_bound _ _ _ _) bot_le

/-- On traces with positive probability the circuit computes the event on complete
inputs and accepts every overflow. No behavior on other bit strings is prescribed. -/
def ImplementsCutoff (A : Family) {π : ℕ → Params} (S : Sampler π)
    (E : (κ : ℕ) → List Bool → Trace (π κ).a → Bool) (b : ℕ → ℕ)
    (D : NoisyOWMPC.Distinguisher) : Prop :=
  ∀ κ (ρ : Fin (S.coins κ) → Bool) (j : Bool) tr,
    tr ∈ ((A κ (π κ)).traceDist (S.gen κ ρ).A₀
      (if j then (S.gen κ ρ).u₁ else (S.gen κ ρ).u₀)).support →
    D.acc κ (encStr (S.gen κ ρ).z ++ encTrunc (truncTrace (b κ) (flatTrace tr))) =
      (if symProbes (flatTrace tr) ≤ b κ then E κ (S.gen κ ρ).z tr else true)

private theorem compare_events {A : Family} {π : ℕ → Params} {S : Sampler π}
    {E : (κ : ℕ) → List Bool → Trace (π κ).a → Bool} {b : ℕ → ℕ} {D : NoisyOWMPC.Distinguisher}
    (ok : ImplementsCutoff A S E b D) (κ : ℕ) :
    samplerEventProb A S E κ false ≤ accProb A S D b κ false ∧
    accProb A S D b κ true ≤ samplerEventProb A S E κ true + (tail A S κ (b κ)).toReal := by
  constructor
  · apply Finset.sum_le_sum; intro ρ _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply ENNReal.toReal_mono (finite_mass _ _)
    apply PMF.toOuterMeasure_mono; rintro tr ⟨he,hs⟩
    change _ = true at he ⊢
    rw [ok κ ρ false tr hs,he]; simp
  · unfold samplerEventProb accProb tail
    rw [avg_real _ (by finiteness)]
    simp only [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_pow,ENNReal.toReal_ofNat,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro ρ _
    rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← ENNReal.toReal_add (finite_mass _ _) (finite_mass _ _)]
    apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite_mass _ _,finite_mass _ _⟩)
    refine (PMF.toOuterMeasure_mono _ ?_).trans (MeasureTheory.measure_union_le _ _)
    rintro tr ⟨he,hs⟩
    change _ = true at he
    rw [ok κ ρ true tr hs] at he
    split at he
    · exact Or.inl he
    · exact Or.inr (Nat.lt_of_not_ge ‹¬ _›)

/-- Computational transfer with the circuit construction isolated. The cutoff
uses only the expected cost of the second input. -/
theorem comp_event_transfer_of_circuit {k : LeakKind} {A : Family} (priv : CompPrivate k A)
    {d : ℕ} {π : ℕ → Params} (hπ : ∀ κ, (π κ).Within d κ) {S : Sampler π} (valid : S.Valid k)
    {E : (κ : ℕ) → List Bool → Trace (π κ).a → Bool} (c : ℕ)
    (cost : ∀ κ, samplerExpProbes A S κ true ≤ ((κ+2 : ℕ) : ENNReal)^c)
    (circuit : ∃ D : NoisyOWMPC.Distinguisher, D.IsPoly ∧
      ImplementsCutoff A S E (fun κ => 64 * (κ+2)^c) D) :
    ∃ ν : ℕ → ℝ, NoisyOWMPC.Negligible ν ∧ ∀ κ,
      samplerEventProb A S E κ false - 1/64 - ν κ ≤ samplerEventProb A S E κ true := by
  obtain ⟨D,hD,ok⟩ := circuit
  let b (κ : ℕ) := 64*(κ+2)^c
  have poly : ∃ e : ℕ, ∀ κ, b κ ≤ (κ+2)^e := by
    refine ⟨6+c, fun κ => ?_⟩
    rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ κ+2) 6)
  refine ⟨_,priv d π hπ S valid b poly D hD,?_⟩
  intro κ
  have bounds := compare_events ok κ
  have hm := (sampler_overflow_bound A S κ (b κ)).trans (cost κ)
  have hr := ENNReal.toReal_mono (by finiteness) hm
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow] at hr
  have hpos : 0 < ((κ+2:ℕ):ℝ)^c := by positivity
  have tailBound : (tail A S κ (b κ)).toReal ≤ 1/64 := by
    have eq : ((b κ : ℕ) : ℝ) = 64*((κ+2:ℕ):ℝ)^c := by simp [b]
    rw [eq,← mul_assoc] at hr
    have := (mul_le_mul_iff_left₀ hpos).mp (hr.trans_eq (one_mul _).symm)
    linarith
  have adv := neg_le_abs (accProb A S D b κ true - accProb A S D b κ false)
  change samplerEventProb A S E κ false ≤ accProb A S D b κ false ∧ accProb A S D b κ true ≤ samplerEventProb A S E κ true + (tail A S κ (b κ)).toReal at bounds
  linarith [bounds.1,bounds.2]
end MixedORAM.PublicRead
end

noncomputable section
namespace MixedORAM.PublicRead

/-- The remaining obligation is a compiler for the mission's tuple-encoded
polynomial-time event machine into a padded-input Boolean circuit. -/
def CutoffCircuitCompilation : Prop :=
  ∀ (k : LeakKind) (A : Family) (d : ℕ) (π : ℕ → Params), (∀ κ, (π κ).Within d κ) →
    ∀ S : Sampler π, S.Valid k →
    ∀ E : (κ : ℕ) → List Bool → Trace (π κ).a → Bool,
      LaconicBarrier.PolyTimeOn (ι := (κ : ℕ) × List Bool × Trace (π κ).a)
        (fun i => [LaconicBarrier.unary i.1, encStr i.2.1, encTrunc (flatTrace i.2.2, false)])
        (fun i => [E i.1 i.2.1 i.2.2]) →
      ∀ c : ℕ, ∃ D : NoisyOWMPC.Distinguisher, D.IsPoly ∧
        ImplementsCutoff A S E (fun κ => 64 * (κ+2)^c) D

theorem lemma_A_3_of_circuit_compilation (compile : CutoffCircuitCompilation) :
    (∀ (n w m a : ℕ) (k : LeakKind) (I : Impl n w m a) (Nbar : ℕ) (δ : ENNReal),
      StatPrivate k I Nbar δ →
      ∀ {ζ : Type}
        (σ : PMF ((Fin n → BitVec w) × List (Request n w) × List (Request n w) × ζ)),
        (∀ x ∈ σ.support, Comparable k x.2.1 x.2.2.1 ∧ x.2.1.length ≤ Nbar) →
        ∀ E : ζ → Trace a → Prop,
          pexp σ (fun x => (I.traceDist x.1 x.2.1).toOuterMeasure {tr | E x.2.2.2 tr}) ≤
            pexp σ (fun x => (I.traceDist x.1 x.2.2.1).toOuterMeasure {tr | E x.2.2.2 tr}) + δ) ∧
    (∀ (k : LeakKind) (A : Family), CompPrivate k A →
      ∀ (d : ℕ) (π : ℕ → Params), (∀ κ, (π κ).Within d κ) →
        ∀ S : Sampler π, S.Valid k →
          ∀ E : (κ : ℕ) → List Bool → Trace (π κ).a → Bool,
            LaconicBarrier.PolyTimeOn (ι := (κ : ℕ) × List Bool × Trace (π κ).a)
              (fun i => [LaconicBarrier.unary i.1, encStr i.2.1,
                encTrunc (flatTrace i.2.2, false)])
              (fun i => [E i.1 i.2.1 i.2.2]) →
            (∃ c : ℕ, ∀ κ, samplerExpProbes A S κ true ≤ ((κ + 2 : ℕ) : ENNReal) ^ c) →
            ∃ ν : ℕ → ℝ, NoisyOWMPC.Negligible ν ∧ ∀ κ,
              samplerEventProb A S E κ false - 1 / 64 - ν κ ≤
                samplerEventProb A S E κ true) := by
  refine ⟨fun n w m a k I Nbar δ h => @stat_event_transfer n w m a k I Nbar δ h,?_⟩
  intro k A priv d π hπ S valid E machine hcost
  obtain ⟨c,cost⟩ := hcost
  exact comp_event_transfer_of_circuit priv hπ valid c cost (compile k A d π hπ S valid E machine c)

end MixedORAM.PublicRead

end
end

/- TerminalComparison -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead

private theorem bindE {α β : Type} (P : PMF α) (Q : α → PMF β) (f : β → ENNReal) :
    pexp (P.bind Q) f = pexp P (fun x => pexp (Q x) f) := by
  unfold pexp
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [ENNReal.tsum_comm]; simp_rw [ENNReal.tsum_mul_left]

private theorem mapE {α β : Type} (P : PMF α) (g : α → β) (f : β → ENNReal) :
    pexp (P.map g) f = pexp P (fun x => f (g x)) := by
  classical
  unfold PMF.map; rw [bindE]
  unfold pexp; congr 1; funext x
  simp [PMF.pure_apply,ite_mul]

private theorem TerminalComparison_scaleE {α : Type} (P : PMF α) (k : ENNReal) (f : α → ENNReal) :
    pexp P (fun x => k*f x) = k*pexp P f := by
  simp only [pexp,mul_left_comm (P _) k,ENNReal.tsum_mul_left]

private theorem TerminalComparison_monoE {α : Type} (P : PMF α) {f g : α → ENNReal}
    (h : ∀ x, f x ≤ g x) : pexp P f ≤ pexp P g :=
  ENNReal.tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (h x) bot_le

/-- Uniform sampling of a safe address on a good prefix costs at most 16/15
times uniform sampling of an unrestricted address, even for unbounded payoffs. -/
theorem safe_address_domination {n w : ℕ} [NeZero n] {ω e : ℕ} {u : List (Request n w)}
    (good : refG0 ω e u) (F : List (Request n w) → ENNReal) :
    pexp (refTerm ω e u) F ≤ ENNReal.ofReal (16/15) *
      pexp (PMF.uniformOfFintype (Fin n)) (fun x => F [⟨.pub,.read x⟩]) := by
  classical
  let S := safeSet ω u
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  change 15*(n:ℝ)/16 ≤ (S.card:ℝ) at good
  have hs : 0 < (S.card:ℝ) := by linarith
  have hS : (safeSet ω u).Nonempty := Finset.card_pos.mp (by exact_mod_cast hs : 0<S.card)
  rw [refTerm,dif_pos hS,mapE,← TerminalComparison_scaleE]
  unfold pexp
  apply ENNReal.tsum_le_tsum; intro x
  rw [PMF.uniformOfFinset_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, ← mul_assoc]
  split_ifs
  · apply mul_le_mul_of_nonneg_right _ bot_le
    have cmp : (S.card:ℝ)⁻¹ ≤ (16/15)*(n:ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hn, inv_mul_eq_div, div_le_iff₀ hs]; linarith
    simpa [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤16/15), ENNReal.ofReal_inv_of_pos hs,
      ENNReal.ofReal_inv_of_pos hn,mul_comm] using ENNReal.ofReal_le_ofReal cmp
  · simp

/-- Cost at endpoint e with an ordinary uniform public read following the IID prefix. -/
def ordinaryTerminal {n w m a : ℕ} [NeZero n] (I : Impl n w m a) (A₀ : Fin n → BitVec w)
    (wl : Workload) (p : ℝ) (e : ℕ) : ENNReal :=
  pexp (iidList (reqDist wl n w p) e) fun u => pexp (PMF.uniformOfFintype (Fin n)) fun x =>
    pexp (I.exec A₀ (u ++ [⟨.pub,.read x⟩])) fun xs => (terminalProbes e xs : ENNReal)

theorem reference_terminal_domination {n w m a : ℕ} [NeZero n] (I : Impl n w m a)
    (A₀ : Fin n → BitVec w) (wl : Workload) {p : ℝ} (hp : 0<p) (hp1 : p≤1)
    {N : ℕ} (hN : 2≤N) :
    refExp I A₀ wl p N (fun e _ xs => (terminalProbes e xs : ENNReal)) ≤
      ENNReal.ofReal (128/105) * (∑ e ∈ endpoints N, ((endpoints N).card : ENNReal)⁻¹ *
        ordinaryTerminal I A₀ wl p e) := by
  classical
  let δ := reqDist wl n w p
  let ω := omegaW n p
  let V := endpoints N
  let Y := fun (e : ℕ) (_ : List (Request n w)) (xs : List (StepRecord a w)) => (terminalProbes e xs : ENNReal)
  let M := termMass I A₀ δ V (refG0 ω) (refTerm ω) Y
  let G := termProbG I A₀ δ V (refG0 ω) (refTerm ω)
  let U := ∑ e ∈ V, (V.card : ENNReal)⁻¹ * ordinaryTerminal I A₀ wl p e
  change M/G ≤ ENNReal.ofReal (128/105)*U
  have hg : ENNReal.ofReal (7/8) ≤ G := reference_good_mass I A₀ wl hp hp1 hN
  have hm : M ≤ ENNReal.ofReal (16/15)*U := by
    dsimp only [M,termMass,U]; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro e _
    rw [mul_left_comm,ordinaryTerminal,← TerminalComparison_scaleE]
    apply mul_le_mul_of_nonneg_left _ bot_le
    apply TerminalComparison_monoE; intro u
    split_ifs with h
    · exact safe_address_domination h (fun t => pexp (I.exec A₀ (u++t)) (Y e u))
    · exact bot_le
  have hc : ENNReal.ofReal (16/15) * (ENNReal.ofReal (7/8))⁻¹ = ENNReal.ofReal (128/105) := by
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  calc
    M/G ≤ (ENNReal.ofReal (16/15)*U)*(ENNReal.ofReal (7/8))⁻¹ :=
      mul_le_mul' hm (ENNReal.inv_le_inv' hg)
    _ = _ := by rw [mul_right_comm,hc]

private theorem sumE {α : Type} (P : PMF α) (f g : α → ENNReal) :
    pexp P (fun x => f x + g x) = pexp P f + pexp P g := by
  simp only [pexp,mul_add,ENNReal.tsum_add]

private theorem constE {α : Type} (P : PMF α) (c : ENNReal) : pexp P (fun _ => c) = c := by
  simp [pexp,ENNReal.tsum_mul_right,PMF.tsum_coe]

private theorem iid_snoc {α : Type} (δ : PMF α) (e : ℕ) :
    iidList δ (e+1) = (iidList δ e).bind fun u => δ.map (fun r => u ++ [r]) := by
  induction e with
  | zero => simp [iidList,PMF.map]; rfl
  | succ e ih =>
    conv_lhs => rw [iidList, ih]
    conv_rhs => rw [iidList]
    simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp]
    rfl

private theorem from_len {n w m a : ℕ} (I : Impl n w m a) (u : List (Request n w))
    (s : Memory a w × ClientState m w) (xs : List (StepRecord a w)) (h : xs ∈ (I.runFrom u s).support) :
    xs.length = u.length := by
  induction u generalizing s xs with
  | nil => have : xs=[] := by simpa [Impl.runFrom] using h
           simp [this]
  | cons r u ih =>
    rcases s with ⟨M,t⟩
    simp only [Impl.runFrom,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at h
    obtain ⟨_,_,ys,hy,rfl⟩ := h
    simp [ih _ _ hy]

private theorem exec_len {n w m a : ℕ} (I : Impl n w m a) (A : Fin n → BitVec w)
    (u : List (Request n w)) (xs : List (StepRecord a w)) (h : xs ∈ (I.exec A u).support) :
    xs.length = u.length := by
  simp only [Impl.exec,Impl.run,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at h
  obtain ⟨_,⟨_,_,ys,hy,rfl⟩,rfl⟩ := h
  exact from_len _ _ _ _ hy

private theorem snoc_probes {n w a : ℕ} (cls : Request n w → Bool) (u : List (Request n w)) (r : Request n w)
    (xs : List (StepRecord a w)) (h : xs.length=u.length+1) :
    classProbes cls (u++[r]) xs =
      classProbes cls u (xs.take u.length) +
        (if cls r then terminalProbes u.length xs else 0) := by
  induction u generalizing xs with
  | nil =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      have : xs=[] := List.length_eq_zero_iff.mp (by simpa using h)
      subst xs
      cases hh : cls r <;> simp [classProbes,terminalProbes,hh]
  | cons t u ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      have H := ih xs (by simpa using h)
      change classProbes cls (t::(u++[r])) (x::xs) = _
      cases ht : cls t
      · simpa [classProbes,ht,terminalProbes] using H
      · simpa [classProbes,ht,terminalProbes,Nat.add_assoc] using congrArg (x.probes.length + ·) H

private theorem congE {α : Type} (P : PMF α) {f g : α → ENNReal}
    (h : ∀ x ∈ P.support, f x = g x) : pexp P f = pexp P g := by
  unfold pexp; apply tsum_congr; intro x
  by_cases hx : x∈P.support
  · rw [h x hx]
  · simp [(P.apply_eq_zero_iff x).mpr hx]

private def spent {n w m a : ℕ} (I : Impl n w m a) (A : Fin n → BitVec w)
    (δ : PMF (Request n w)) (e : ℕ) : ENNReal :=
  pexp (iidList δ e) fun u => pexp (I.exec A u) fun xs => (classProbes isPubRead u xs : ENNReal)

private theorem snocCost {n w m a : ℕ} (cls : Request n w → Bool) (I : Impl n w m a) (A : Fin n → BitVec w)
    (u : List (Request n w)) (r : Request n w) :
    pexp (I.exec A (u++[r])) (fun xs => (classProbes cls (u++[r]) xs : ENNReal)) =
      pexp (I.exec A u) (fun xs => (classProbes cls u xs : ENNReal)) +
      if cls r then pexp (I.exec A (u++[r])) (fun xs => (terminalProbes u.length xs : ENNReal)) else 0 := by
  let P := I.exec A (u++[r])
  have H := congrArg (fun q => pexp q (fun xs => (classProbes cls u xs : ENNReal))) (exec_take_prefix I A u [r])
  rw [mapE] at H
  rw [← H]
  cases hr : cls r
  · simp only [Bool.false_eq_true,if_false,add_zero]
    apply congE; intro xs hx
    simp [snoc_probes cls u r xs (by simpa using exec_len I A _ xs hx),hr]
  · simp only [if_true]; rw [← sumE]
    apply congE; intro xs hx
    simp [snoc_probes cls u r xs (by simpa using exec_len I A _ xs hx),hr]

private theorem publicPart {n w : ℕ} [NeZero n] (wl : Workload) {p : ℝ}
    (hp : 0<p) (hp1 : p≤1) (F : Request n w → ENNReal) :
    pexp (reqDist wl n w p) (fun r => if isPubRead r then F r else 0) =
      ENNReal.ofReal (1-p)*pexp (PMF.uniformOfFintype (Fin n)) (fun x => F ⟨.pub,.read x⟩) := by
  unfold reqDist; rw [bindE]; simp_rw [bindE,mapE]
  unfold pexp
  rw [tsum_fintype,Fintype.sum_bool]
  have hc : ((Fintype.card (BitVec w):ℕ):ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  cases wl <;> simp [coin,PMF.ofFintype_apply,isPubRead,Op.kind,min_eq_left hp1,max_eq_right hp.le,← mul_assoc,ENNReal.mul_inv_cancel hc (ENNReal.natCast_ne_top _)]

private theorem stepCost {n w m a : ℕ} [NeZero n] (I : Impl n w m a) (A : Fin n → BitVec w)
    (wl : Workload) {p : ℝ} (hp : 0<p) (hp1 : p≤1) (e : ℕ) :
    spent I A (reqDist wl n w p) (e+1) = spent I A (reqDist wl n w p) e +
      ENNReal.ofReal (1-p)*ordinaryTerminal I A wl p e := by
  let δ := reqDist wl n w p
  unfold spent; rw [iid_snoc,bindE]; simp_rw [mapE,snocCost isPubRead,sumE,constE]
  unfold ordinaryTerminal; rw [← TerminalComparison_scaleE]
  apply congrArg (_ + ·)
  apply congE; intro u hu
  rw [iid_length _ _ _ hu,publicPart wl hp hp1]

theorem public_read_accounting {n w m a : ℕ} [NeZero n] (I : Impl n w m a)
    (A : Fin n → BitVec w) (wl : Workload) {p : ℝ} (hp : 0<p) (hp1 : p<1)
    (N : ℕ) :
    RN I A wl p N = (∑ e ∈ Finset.range N, ordinaryTerminal I A wl p e) / N := by
  let δ := reqDist wl n w p
  have total (j : ℕ) : spent I A δ j =
      ENNReal.ofReal (1-p)*(∑ e ∈ Finset.range j, ordinaryTerminal I A wl p e) := by
    induction j with
    | zero => simp [spent,iidList,pexp,PMF.pure_apply,ite_mul,classProbes]
    | succ j ih => rw [stepCost I A wl hp hp1.le,ih,Finset.sum_range_succ,mul_add]
  unfold RN workExec; rw [bindE]; simp_rw [mapE]
  change spent I A δ N / _ = _
  rw [total,ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top]


/-- The terminal request has the ordinary conditional private law in the
selected workload, including a fresh independent word for a write. -/
def privateRequest (wl : Workload) (n w : ℕ) [NeZero n] : PMF (Request n w) :=
  (PMF.uniformOfFintype (Fin n)).bind fun x =>
    (PMF.uniformOfFintype (BitVec w)).map fun v =>
      ⟨.priv,match wl with | .RW => .write x v | .RR => .read x⟩

def privateTerminal {n w m a : ℕ} [NeZero n] (I : Impl n w m a) (A : Fin n → BitVec w)
    (wl : Workload) (p : ℝ) (e : ℕ) : ENNReal :=
  pexp (iidList (reqDist wl n w p) e) fun u => pexp (privateRequest wl n w) fun r =>
    pexp (I.exec A (u++[r])) fun xs => (terminalProbes e xs : ENNReal)

private theorem privatePart {n w : ℕ} [NeZero n] (wl : Workload) {p : ℝ}
    (hp : 0<p) (hp1 : p≤1) (F : Request n w → ENNReal) :
    pexp (reqDist wl n w p) (fun r => if isPriv r then F r else 0) =
      ENNReal.ofReal p*pexp (privateRequest wl n w) F := by
  unfold reqDist privateRequest
  rw [bindE]; simp_rw [bindE,mapE]
  unfold pexp
  rw [tsum_fintype,Fintype.sum_bool]
  cases wl <;> simp [coin,PMF.ofFintype_apply,isPriv,min_eq_left hp1,max_eq_right hp.le]

theorem private_probe_accounting {n w m a : ℕ} [NeZero n] (I : Impl n w m a)
    (A : Fin n → BitVec w) (wl : Workload) {p : ℝ} (hp : 0<p) (hp1 : p≤1) (N : ℕ) :
    PiN I A wl p N = (∑ e ∈ Finset.range N, privateTerminal I A wl p e) / N := by
  let δ := reqDist wl n w p
  let cost (e : ℕ) := pexp (iidList δ e) fun u => pexp (I.exec A u) fun xs => (classProbes isPriv u xs : ENNReal)
  have step (e : ℕ) : cost (e+1)=cost e+ENNReal.ofReal p*privateTerminal I A wl p e := by
    dsimp only [cost]; rw [iid_snoc,bindE]; simp_rw [mapE,snocCost isPriv,sumE,constE]
    unfold privateTerminal; rw [← TerminalComparison_scaleE]
    apply congrArg (_ + ·); apply congE; intro u hu
    rw [iid_length _ _ _ hu,privatePart wl hp hp1]
  have total (j : ℕ) : cost j=ENNReal.ofReal p*(∑ e ∈ Finset.range j, privateTerminal I A wl p e) := by
    induction j with
    | zero => simp [cost,iidList,pexp,PMF.pure_apply,ite_mul,classProbes]
    | succ j ih => rw [step,ih,Finset.sum_range_succ,mul_add]
  unfold PiN workExec; rw [bindE]; simp_rw [mapE]
  change cost N / _ = _
  rw [total,ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]

/-- Transfer the cost of the conditioned terminal experiment to the mission's
ordinary public-read cost. Costs may be infinite. -/
theorem reference_terminal_le_RN {n w m a : ℕ} [NeZero n] (I : Impl n w m a)
    (A : Fin n → BitVec w) (wl : Workload) {p : ℝ} (hp : 0<p) (hp1 : p<1)
    {N : ℕ} (hN : 2≤N) :
    refExp I A wl p N (fun e _ xs => (terminalProbes e xs : ENNReal)) ≤
      ENNReal.ofReal (128/105) * ((N:ENNReal)/(endpoints N).card) * RN I A wl p N := by
  let f := ordinaryTerminal I A wl p
  have sub : endpoints N ⊆ Finset.range N := by
    intro e he; obtain ⟨_,hh⟩ := Finset.mem_Icc.mp he
    exact Finset.mem_range.mpr (by omega)
  have allE : ∑ e ∈ endpoints N, f e ≤ ∑ e ∈ Finset.range N, f e :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => bot_le)
  apply (reference_terminal_domination I A wl hp hp1.le hN).trans
  rw [← Finset.mul_sum,public_read_accounting I A wl hp hp1 N]
  let d : ENNReal := ((endpoints N).card:ENNReal)⁻¹
  let k := ENNReal.ofReal (128/105)
  change k*(d*_) ≤ k*((N:ENNReal)*d)*_
  calc
    k*(d*_) ≤ k*(d*∑ e ∈ Finset.range N, f e) := by gcongr
    _ = _ := by
      conv_lhs => rw [← ENNReal.mul_div_cancel (by exact_mod_cast (show N≠0 by omega)) (ENNReal.natCast_ne_top N) (b:=∑ e ∈ Finset.range N, f e)]
      ac_rfl


theorem reference_terminal_le_public_cost {n w m a : ℕ} [NeZero n] (I : Impl n w m a)
    (A : Fin n → BitVec w) (wl : Workload) {p : ℝ} (hp : 0<p) (half : p≤1/2)
    {N : ℕ} (hor : 4*(n:ℝ)/p ≤ N) :
    refExp I A wl p N (fun e _ xs => (terminalProbes e xs : ENNReal)) ≤
      ENNReal.ofReal (96/35) * RN I A wl p N := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt (NeZero.pos n))
  have hN : 8 ≤ N := by
    exact_mod_cast (show (8:ℝ) ≤ N from
      (le_div_iff₀ hp).mpr (by linarith : (8:ℝ)*p ≤ 4*n) |>.trans hor)
  have sz : (endpoints N).card = N-((N+1)/2) := by simp [endpoints,Nat.card_Icc]; omega
  have pos : (0:ℝ) < (endpoints N).card := by exact_mod_cast (show 0<(endpoints N).card by rw [sz]; omega)
  have ratio : 4*(N:ℝ) ≤ 9*(endpoints N).card := by
    exact_mod_cast (show 4*N≤9*(endpoints N).card by rw [sz]; omega)
  have bound : (128/105:ℝ) * ((N:ℝ)/(endpoints N).card) ≤ 96/35 := by
    rw [← mul_div_assoc, div_le_iff₀ pos]; linarith
  apply (reference_terminal_le_RN I A wl hp (by linarith) (by omega : 2≤N)).trans
  apply mul_le_mul_of_nonneg_right _ bot_le
  simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 128/105),
    ENNReal.ofReal_div_of_pos pos, ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal bound


private theorem class_exhaustive {n w : ℕ} [NeZero n] (wl : Workload) (p : ℝ)
    (e : ℕ) (u : List (Request n w)) (hu : u ∈ (iidList (reqDist wl n w p) e).support) :
    ∀ r ∈ u, isPubRead r = !isPriv r := by
  induction e generalizing u with
  | zero => have : u=[] := by simpa [iidList] using hu
            simp [this]
  | succ e ih =>
    simp only [iidList,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hu
    obtain ⟨r,hr,t,ht,rfl⟩ := hu
    intro x hx
    rcases List.mem_cons.mp hx with h|h
    · subst x
      simp only [reqDist,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hr
      obtain ⟨b,_,y,_,v,_,rfl⟩ := hr
      cases b <;> cases wl <;> rfl
    · exact ih _ ht _ h

private theorem partition_probes {n w a : ℕ} (u : List (Request n w)) (xs : List (StepRecord a w))
    (hl : xs.length=u.length) (hu : ∀ r ∈ u, isPubRead r = !isPriv r) :
    totalProbes xs = classProbes isPriv u xs + classProbes isPubRead u xs := by
  induction u generalizing xs with
  | nil =>
    have : xs=[] := List.length_eq_zero_iff.mp hl
    simp [this,totalProbes,classProbes]
  | cons r u ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      have h := ih xs (by simpa using hl) (fun t ht => hu t (List.mem_cons_of_mem _ ht))
      have hr := hu r (by simp)
      cases hb : isPriv r <;> simpa [classProbes,totalProbes,hr,hb,Nat.add_left_comm,Nat.add_comm,Nat.add_assoc] using congrArg (x.probes.length + ·) h

theorem total_cost_decomposition {n w m a : ℕ} [NeZero n] (I : Impl n w m a)
    (A : Fin n → BitVec w) (wl : Workload) {p : ℝ} (hp : 0<p) (hp1 : p<1) (N : ℕ) :
    TN I A (reqDist wl n w p) N = ENNReal.ofReal p * PiN I A wl p N +
      ENNReal.ofReal (1-p) * RN I A wl p N := by
  let δ := reqDist wl n w p
  let P := workExec I A δ N
  have split : pexp P (fun q => (totalProbes q.2 : ENNReal)) =
      pexp P (fun q => (classProbes isPriv q.1 q.2 : ENNReal)) +
      pexp P (fun q => (classProbes isPubRead q.1 q.2 : ENNReal)) := by
    rw [← sumE]; apply congE; intro q h
    simp only [P,workExec,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at h
    obtain ⟨u,hu,xs,hxs,rfl⟩ := h
    exact_mod_cast partition_probes u xs (exec_len _ _ _ _ hxs) (class_exhaustive _ _ _ _ hu)
  unfold TN PiN RN
  change pexp P _ / _ = _ * (pexp P _ / _) + _ * (pexp P _ / _)
  rw [split,ENNReal.add_div]
  have cancel (k x : ENNReal) (h0 : k≠0) (ht : k≠⊤) : x/N = k*(x/(k*N)) := by
    simp only [div_eq_mul_inv,ENNReal.mul_inv (Or.inl h0) (Or.inl ht)]
    calc
      _ = (k*k⁻¹)*(x*(N:ENNReal)⁻¹) := by rw [ENNReal.mul_inv_cancel h0 ht,one_mul]
      _ = _ := by ac_rfl
  congr 1 <;> apply cancel _ _ (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top

/-- Expected probes in the full execution on one input, including preprocessing. -/
def fullInputCost {n w m a : ℕ} (I : Impl n w m a) (A : Fin n → BitVec w) (u : List (Request n w)) :=
  pexp (I.run A u) (fun x => ((x.1.length + totalProbes x.2 : ℕ):ENNReal))

private theorem full_cost_append {n w m a : ℕ} (I : Impl n w m a) (A : Fin n → BitVec w)
    (u v : List (Request n w)) : fullInputCost I A u ≤ fullInputCost I A (u++v) := by
  have project : (I.run A (u++v)).map (fun x => (x.1,x.2.take u.length)) = I.run A u := by
    unfold Impl.run; rw [PMF.map_bind]; congr 1; funext init; rw [PMF.map_comp]
    have eq := congrArg (fun d : PMF (List (StepRecord a w)) => d.map (fun xs => (init.1,xs)))
      (runFrom_take I u v (init.2.1,init.2.2))
    rw [PMF.map_comp] at eq; exact eq
  unfold fullInputCost; rw [← project,mapE]; apply TerminalComparison_monoE; intro x
  have add : totalProbes (x.2.take u.length) + totalProbes (x.2.drop u.length) = totalProbes x.2 := by
    simp [totalProbes,← List.sum_append,← List.map_append]
  exact_mod_cast (show x.1.length+totalProbes (x.2.take u.length) ≤ x.1.length+totalProbes x.2 by omega)

theorem expProbes_mono_horizon {n w m a : ℕ} [NeZero n] (I : Impl n w m a) (A : Fin n → BitVec w)
    (wl : Workload) (p : ℝ) {i N : ℕ} (hi : i≤N) : expProbes I A wl p i ≤ expProbes I A wl p N := by
  let d := reqDist wl n w p
  have project := iid_take_prefix d i (N-i)
  rw [Nat.add_sub_of_le hi] at project
  change pexp (iidList d i) (fullInputCost I A) ≤ pexp (iidList d N) (fullInputCost I A)
  rw [← project,mapE]; apply TerminalComparison_monoE; intro u
  simpa only [List.take_append_drop] using full_cost_append I A (u.take i) (u.drop i)

/-- Conditioning the last workload request to be private costs a factor
1/p, including when its probes or preprocessing have infinite mean. -/
theorem private_endpoint_full_cost {n w m a : ℕ} [NeZero n] (I : Impl n w m a)
    (A : Fin n → BitVec w) (wl : Workload) {p : ℝ} (hp : 0<p) (hp1 : p≤1) {e N : ℕ} (he : e<N) :
    pexp (iidList (reqDist wl n w p) e) (fun u => pexp (privateRequest wl n w)
      (fun r => fullInputCost I A (u++[r]))) ≤ (ENNReal.ofReal p)⁻¹*expProbes I A wl p N := by
  let f (u : List (Request n w)) := pexp (privateRequest wl n w) (fun r => fullInputCost I A (u++[r]))
  have h : ENNReal.ofReal p*pexp (iidList (reqDist wl n w p) e) f ≤ expProbes I A wl p (e+1) := by
    unfold expProbes; rw [iid_snoc,bindE]; simp_rw [mapE]; rw [←TerminalComparison_scaleE]
    apply TerminalComparison_monoE; intro u; dsimp only [f]; rw [←privatePart wl hp hp1]
    apply TerminalComparison_monoE; intro r; split
    · exact le_rfl
    · exact bot_le
  have full := h.trans (expProbes_mono_horizon I A wl p he)
  have hh := mul_le_mul_of_nonneg_left full (a:=(ENNReal.ofReal p)⁻¹) bot_le
  simpa only [←mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,one_mul] using hh

open Classical in
/-- The expected cost of a reference prefix and its safe terminal read,
before conditioning but restricted to good prefixes at a fixed endpoint. -/
def goodEndpointCost {n w m a : ℕ} [NeZero n] (I : Impl n w m a) (A : Fin n → BitVec w)
    (wl : Workload) (p : ℝ) (e : ℕ) :=
  pexp (iidList (reqDist wl n w p) e) (fun u => if refG0 (omegaW n p) e u then
    pexp (refTerm (omegaW n p) e u) (fun t => fullInputCost I A (u++t)) else 0)

theorem good_endpoint_cost_bound {n w m a : ℕ} [NeZero n] (I : Impl n w m a) (A : Fin n → BitVec w)
    (wl : Workload) {p : ℝ} (hp : 0<p) (half : p≤1/2) {e N : ℕ} (he : e<N) :
    goodEndpointCost I A wl p e ≤ ENNReal.ofReal (32/15)*expProbes I A wl p N := by
  classical
  let d := reqDist wl n w p
  have step : goodEndpointCost I A wl p e ≤ ENNReal.ofReal (32/15)*expProbes I A wl p (e+1) := by
    unfold goodEndpointCost expProbes
    rw [iid_snoc,bindE]; simp_rw [mapE]; rw [← TerminalComparison_scaleE]
    apply TerminalComparison_monoE; intro u
    split_ifs with hg
    · let F (r : Request n w) := fullInputCost I A (u++[r])
      let V := pexp (PMF.uniformOfFintype (Fin n)) (fun x => F ⟨.pub,.read x⟩)
      have h₁ := publicPart wl hp (by linarith) F
      have h₂ : ENNReal.ofReal (1/2)*V ≤ pexp d F := calc
        _ ≤ ENNReal.ofReal (1-p)*V := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) bot_le
        _ = _ := h₁.symm
        _ ≤ _ := by apply TerminalComparison_monoE; intro r; split_ifs <;> simp
      refine (safe_address_domination hg (fun t => fullInputCost I A (u++t))).trans ?_
      have fact : ENNReal.ofReal (16/15) = ENNReal.ofReal (32/15)*ENNReal.ofReal (1/2) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
      change ENNReal.ofReal (16/15)*V ≤ ENNReal.ofReal (32/15)*pexp d F
      rw [fact,mul_assoc]; exact mul_le_mul_of_nonneg_left h₂ bot_le
    · exact bot_le
  exact step.trans (mul_le_mul_of_nonneg_left (expProbes_mono_horizon I A wl p he) bot_le)

open Classical in
/-- Integrate an input payoff in the conditioned reference experiment. The
payoff may already average over the run, including preprocessing probes. -/
def referenceInputMean {n w m a : ℕ} [NeZero n] (I : Impl n w m a) (A : Fin n → BitVec w)
    (wl : Workload) (p : ℝ) (N : ℕ) (F : List (Request n w) → ENNReal) :=
  let V := endpoints N
  let d := reqDist wl n w p
  let G := refG0 (n:=n) (w:=w) (omegaW n p)
  let τ := refTerm (n:=n) (w:=w) (omegaW n p)
  (∑ e ∈ V, (V.card:ENNReal)⁻¹ * pexp (iidList d e) (fun u =>
    if G e u then pexp (τ e u) (fun t => F (u++t)) else 0)) / termProbG I A d V G τ

theorem reference_full_cost_bound {n w m a : ℕ} [NeZero n] (I : Impl n w m a) (A : Fin n → BitVec w)
    (wl : Workload) {p : ℝ} (hp : 0<p) (half : p≤1/2) {N : ℕ} (hN : 2≤N) :
    referenceInputMean I A wl p N (fullInputCost I A) ≤ ENNReal.ofReal (256/105)*expProbes I A wl p N := by
  classical
  let V := endpoints N
  let G := termProbG I A (reqDist wl n w p) V (refG0 (omegaW n p)) (refTerm (omegaW n p))
  let cost := expProbes I A wl p N
  have hg : ENNReal.ofReal (7/8)≤G := reference_good_mass I A wl hp (by linarith) hN
  have hv : V.card≠0 := Finset.card_ne_zero.mpr ⟨N-1,Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩⟩
  have hm : (∑ e∈V, (V.card:ENNReal)⁻¹ * goodEndpointCost I A wl p e) ≤ ENNReal.ofReal (32/15)*cost := by
    calc
      _ ≤ ∑ _e∈V, (V.card:ENNReal)⁻¹ * (ENNReal.ofReal (32/15)*cost) := by
        apply Finset.sum_le_sum; intro e he
        have endpt := (Finset.mem_Icc.mp he).2
        exact mul_le_mul_of_nonneg_left (good_endpoint_cost_bound I A wl hp half (by omega)) bot_le
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,← mul_assoc,
        ENNReal.mul_inv_cancel (by exact_mod_cast hv) (ENNReal.natCast_ne_top _),one_mul]
  change _ / G ≤ _
  refine (mul_le_mul' hm (ENNReal.inv_le_inv' hg)).trans_eq ?_
  rw [mul_right_comm,← ENNReal.ofReal_inv_of_pos (by norm_num),← ENNReal.ofReal_mul (by norm_num)]
  norm_num [cost]

end MixedORAM.PublicRead
end
end

/- ReferenceCutoff -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead

private theorem massFinite {α : Type} (P : PMF α) (E : Set α) : P.toOuterMeasure E ≠ ⊤ := by
  apply ne_top_of_le_ne_top ENNReal.one_ne_top
  exact (P.toOuterMeasure.mono (Set.subset_univ E)).trans_eq
    ((P.toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _))

/-- Uniform transfer for an arbitrary fixed comparable pair and a circuit
that recognizes the event and accepts overflow. Only the second input pays
for overflow; the threshold is uniform over the event and the pair. -/
theorem uniform_reference_event_transfer {k : LeakKind} {A : Family} (priv : CompPrivate k A) (d : ℕ)
    (q : ℝ) (hq : 0<q) : ∃ K : ℕ, ∀ κ≥K, ∀ P : Params, P.Within d κ →
    ∀ x : InputPair P.n P.w, Comparable k x.u₀ x.u₁ → x.u₀.length≤P.N+2 → x.u₁.length≤P.N+2 →
    x.z.length≤(κ+2)^d → ∀ b L : ℕ, b≤(κ+2)^d → L≤(κ+2)^d → ∀ C : KarpLiptonOM.Circuit L,
    C.gates.length≤(κ+2)^d → ∀ E : Set (Trace P.a),
    (∀ tr, (tr ∈ ((A κ P).traceDist x.A₀ x.u₀).support ∨ tr ∈ ((A κ P).traceDist x.A₀ x.u₁).support) → (C.eval (LaconicBarrier.padIn L (encStr x.z ++ encTrunc (truncTrace b (flatTrace tr)))) = true ↔
      tr∈E ∨ b<symProbes (flatTrace tr))) →
    ((A κ P).traceDist x.A₀ x.u₀).toOuterMeasure E ≤
      ((A κ P).traceDist x.A₀ x.u₁).toOuterMeasure E + ENNReal.ofReal q +
        ((A κ P).traceDist x.A₀ x.u₁).toOuterMeasure {tr | b<symProbes (flatTrace tr)} := by
  obtain ⟨K,uniform⟩ := uniform_cutoff_privacy priv (2*d+7) q hq
  refine ⟨K,?_⟩
  intro κ hκ P win x comp h₀ h₁ hz b L hb hL C hc E test
  have bigger : (κ+2)^d≤(κ+2)^(2*d+7) := Nat.pow_le_pow_right (by omega) (by omega)
  have biggerR : ((κ+2:ℕ):ℝ)^d≤((κ+2:ℕ):ℝ)^(2*d+7) := by exact_mod_cast bigger
  obtain ⟨wn,ww,wm,wa,wN,wp,wQ⟩ := win
  have bigwin : P.Within (2*d+7) κ := ⟨wn.trans bigger,ww.trans bigger,wm.trans bigger,wa.trans bigger,
    wN.trans bigger,wp.trans biggerR,wQ.trans biggerR⟩
  have gap := uniform κ hκ P bigwin x comp (input_pair_code_bound P ⟨wn,ww,wm,wa,wN,wp,wQ⟩ x h₀ h₁ hz)
    b L (hb.trans bigger) (hL.trans bigger) C (hc.trans bigger)
  let O : Set (Trace P.a) := {tr | b<symProbes (flatTrace tr)}
  let P₀ := (A κ P).traceDist x.A₀ x.u₀
  let P₁ := (A κ P).traceDist x.A₀ x.u₁
  let accept : Set (Trace P.a) := {tr | C.eval (LaconicBarrier.padIn L (encStr x.z ++ encTrunc (truncTrace b (flatTrace tr))))=true}
  have same (P' : PMF (Trace P.a)) (inc : ∀ tr ∈ P'.support, tr ∈ P₀.support ∨ tr ∈ P₁.support) :
      P'.toOuterMeasure accept = P'.toOuterMeasure (E∪O) := by
    apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
    ext tr
    exact ⟨fun ⟨h,hs⟩ => ⟨(test tr (inc tr hs)).mp h,hs⟩,
      fun ⟨h,hs⟩ => ⟨(test tr (inc tr hs)).mpr h,hs⟩⟩
  change |(P₁.toOuterMeasure accept).toReal - (P₀.toOuterMeasure accept).toReal| ≤ q at gap
  rw [same P₀ (fun _ h => Or.inl h),same P₁ (fun _ h => Or.inr h)] at gap
  have h : (P₀.toOuterMeasure (E∪O)).toReal ≤ (P₁.toOuterMeasure (E∪O)).toReal + q := by
    have := (abs_le.mp gap).1
    change -q ≤ (P₁.toOuterMeasure (E∪O)).toReal - (P₀.toOuterMeasure (E∪O)).toReal at this
    linarith
  have realBound := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hq.le,ENNReal.ofReal_toReal (massFinite _ _),
    ENNReal.ofReal_toReal (massFinite _ _)] at realBound
  calc
    P₀.toOuterMeasure E ≤ P₀.toOuterMeasure (E∪O) := P₀.toOuterMeasure.mono Set.subset_union_left
    _ ≤ _ := realBound
    _ ≤ P₁.toOuterMeasure E + P₁.toOuterMeasure O + ENNReal.ofReal q :=
      add_le_add (MeasureTheory.measure_union_le _ _) le_rfl
    _ = _ := by ac_rfl

/-- Averaged reference overflow has the mission's ordinary polynomial
expected probe cost as its only resource premise. -/
theorem reference_overflow_budget {n w m a : ℕ} [NeZero n] (I : Impl n w m a) (A : Fin n → BitVec w)
    (wl : Workload) {p : ℝ} (hp : 0<p) (half : p≤1/2) {N : ℕ} (hN : 2≤N) (b : ℕ) :
    referenceInputMean I A wl p N (fun u => (I.traceDist A u).toOuterMeasure
      {tr | b<symProbes (flatTrace tr)}) * b ≤ ENNReal.ofReal (256/105)*expProbes I A wl p N := by
  refine le_trans ?_ (reference_full_cost_bound I A wl hp half hN)
  unfold referenceInputMean
  rw [← ENNReal.mul_div_right_comm]; apply ENNReal.div_le_div_right
  rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro e he
  rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ bot_le
  unfold pexp; rw [← ENNReal.tsum_mul_right]; apply ENNReal.tsum_le_tsum; intro u
  rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ bot_le
  dsimp only
  split_ifs
  · rw [← ENNReal.tsum_mul_right]; apply ENNReal.tsum_le_tsum; intro t
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (full_trace_overflow_bound I A _ b) bot_le
  · simp

/-- At cutoff 192 times a polynomial bound on the ordinary expected cost,
the full conditioned reference overflow has probability at most 1/64. -/
theorem reference_overflow_probability {n w m a : ℕ} [NeZero n] (I : Impl n w m a) (A : Fin n → BitVec w)
    (wl : Workload) {p : ℝ} (hp : 0<p) (half : p≤1/2) {N : ℕ} (hN : 2≤N) (κ c : ℕ)
    (budget : expProbes I A wl p N ≤ ((κ+2:ℕ):ENNReal)^c) :
    referenceInputMean I A wl p N (fun u => (I.traceDist A u).toOuterMeasure
      {tr | 192*(κ+2)^c < symProbes (flatTrace tr)}) ≤ ENNReal.ofReal (1/64) := by
  let H := (κ+2)^c
  have hH : H≠0 := by dsimp [H]; positivity
  have h := (reference_overflow_budget I A wl hp half hN (192*H)).trans
    (mul_le_mul_of_nonneg_left budget bot_le)
  have num : ENNReal.ofReal (256/105) ≤ ENNReal.ofReal (1/64)*192 := by
    rw [show (192:ENNReal)=ENNReal.ofReal 192 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal; norm_num
  have bound := mul_le_mul_of_nonneg_right num (bot_le : (0:ENNReal)≤H)
  change _ ≤ ENNReal.ofReal (1/64)
  apply (ENNReal.mul_le_mul_iff_left (c:=(192*H:ℕ)) (by exact_mod_cast (Nat.mul_ne_zero (by decide) hH))
    (ENNReal.natCast_ne_top _)).mp
  refine h.trans ?_
  rw [Nat.cast_mul,← mul_assoc]
  simpa only [H,Nat.cast_pow,Nat.cast_ofNat] using bound

end MixedORAM.PublicRead
end
end

/- EpochCutoffAveraging -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead

/- The endpoint crossing estimate may lose an input-dependent amount, charged once under the conditioned reference law. -/
open Classical in
def terminalInputMean {n w m a : ℕ} [NeZero n] (I : Impl n w m a) (A : Fin n → BitVec w)
    (wl : Workload) (p : ℝ) (N : ℕ) (τ : ℕ → List (Request n w) → PMF (List (Request n w))) (F : List (Request n w) → ENNReal) :=
  let V := endpoints N
  let d := reqDist wl n w p
  let G := refG0 (n:=n) (w:=w) (omegaW n p)
  (∑ e ∈ V, (V.card:ENNReal)⁻¹ * pexp (iidList d e) (fun u =>
    if G e u then pexp (τ e u) (fun t => F (u++t)) else 0)) / termProbG I A d V G τ

theorem terminal_edges_with_input_loss {n w m a : ℕ} [NeZero n] (I : Impl n w m a)
    (A : Fin n → BitVec w) (wl : Workload) {p r : ℝ} (hp : 0<p) (hp1 : p≤1) (hr : 0<r)
    {s ℓ N : ℕ} (hor : 4*(n:ℝ)/p≤N) (fit : s+ℓ≤omegaW n p) (large : 16≤p*ℓ)
    (term : ℕ → List (Request n w) → PMF (List (Request n w)))
    (loss : List (Request n w) → ENNReal)
    (crossing : ∀ e∈endpoints N, ∀ u∈(iidList (reqDist wl n w p) e).support,
      refG0 (omegaW n p) e u → p*ℓ/4 ≤ (slotCount e s ℓ u:ℝ) →
      ENNReal.ofReal (7/24) ≤ pexp (term e u) (fun tail =>
        pexp (I.exec A (u++tail)) (fun res =>
          if ⌊r⌋₊ < edgesE e s ℓ (traceOf res) ∨ 0 < edgesD e s ℓ (traceOf res)
          then 1 else 0)) + pexp (term e u) (fun t => loss (u++t))) :
    ENNReal.ofReal (1/4) ≤ termExp I A (reqDist wl n w p) (endpoints N) (refG0 (omegaW n p)) term (fun e _ res => (edgesD e s ℓ (traceOf res):ENNReal)) +
      termExp I A (reqDist wl n w p) (endpoints N) (refG0 (omegaW n p)) term (fun e _ res => (edgesE e s ℓ (traceOf res):ENNReal)) / ENNReal.ofReal r + terminalInputMean I A wl p N term loss := by
  classical
  let d := reqDist wl n w p
  let V := endpoints N
  let G := refG0 (n:=n) (w:=w) (omegaW n p)
  let τ := term
  let W (e : ℕ) (u : List (Request n w)) : ENNReal := if p*ℓ/4 ≤ (slotCount e s ℓ u:ℝ) then 1 else 0
  let D (e : ℕ) (res : List (StepRecord a w)) : ENNReal := edgesD e s ℓ (traceOf res)
  let E (e : ℕ) (res : List (StepRecord a w)) : ENNReal := edgesE e s ℓ (traceOf res)
  let c := ENNReal.ofReal (7/24)
  let b := (ENNReal.ofReal r)⁻¹
  let expect := termExp I A (reqDist wl n w p) (endpoints N) (refG0 (omegaW n p)) term
  let F (e : ℕ) (u : List (Request n w)) := pexp (τ e u) (fun t => loss (u++t))
  have wt : expect (fun e u _ => W e u)*c ≤ expect (fun e u res => D e res + E e res*b + F e u) := by
    dsimp only [expect,refExp,termExp]
    rw [← ENNReal.mul_div_right_comm]; apply ENNReal.div_le_div_right
    change (∑ e ∈ V, (V.card:ENNReal)⁻¹ * pexp (iidList d e) (fun u => if G e u then
      pexp (τ e u) (fun t => pexp (I.exec A (u++t)) (fun _ => W e u)) else 0))*c ≤ _
    simp only [pexp,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul] 
    rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro e he
    rw [mul_assoc,← ENNReal.tsum_mul_right]
    apply mul_le_mul_of_nonneg_left _ bot_le; apply ENNReal.tsum_le_tsum; intro u
    rw [mul_assoc]; by_cases hu : u∈(iidList d e).support
    · apply mul_le_mul_of_nonneg_left _ bot_le
      by_cases hg : G e u
      · change (if G e u then W e u else 0)*c ≤ (if G e u then _ else 0)
        rw [if_pos hg,if_pos hg]
        by_cases hw : p*ℓ/4≤(slotCount e s ℓ u:ℝ)
        · simp only [W,if_pos hw,one_mul]
          refine (crossing e he u hu hg hw).trans ?_
          change _ + F e u ≤ pexp (τ e u) (fun t => pexp (I.exec A (u++t)) (fun res => D e res + E e res*b + F e u))
          have linear (P : PMF (List (StepRecord a w))) : pexp P (fun res => D e res + E e res*b + F e u) =
              pexp P (fun res => D e res + E e res*b) + F e u := by
            simp only [pexp,mul_add,ENNReal.tsum_add,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
          simp_rw [linear]
          have addc (f : List (Request n w) → ENNReal) : pexp (τ e u) (fun t => f t + F e u) = pexp (τ e u) f + F e u := by
            simp only [pexp,mul_add,ENNReal.tsum_add,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
          rw [addc]
          apply add_le_add _ le_rfl
          apply ENNReal.tsum_le_tsum; intro t; apply mul_le_mul_of_nonneg_left _ bot_le
          apply ENNReal.tsum_le_tsum; intro res; apply mul_le_mul_of_nonneg_left _ bot_le
          exact crossing_indicator_le _ _ hr
        · simp [W,hw]
      · change (if G e u then _ else 0)*c ≤ (if G e u then _ else 0)
        simp [hg]
    · have hz := ((iidList d e).apply_eq_zero_iff u).mpr hu
      change (iidList d e) u * _ ≤ (iidList d e) u * _
      simp [hz]
  have splitE : expect (fun e u res => D e res + E e res*b + F e u) =
      expect (fun e _ res => D e res) + expect (fun e _ res => E e res)*b + terminalInputMean I A wl p N term loss := by
    dsimp only [expect,refExp,termExp,termMass,terminalInputMean,F,τ,pexp]
    have plus (Q : Prop) [Decidable Q] (x y : ENNReal) :
        (if Q then x+y else 0) = (if Q then x else 0)+(if Q then y else 0) := by split <;> simp_all
    have times (Q : Prop) [Decidable Q] (x : ENNReal) :
        (if Q then x*b else 0) = (if Q then x else 0)*b := by split <;> simp_all
    simp only [mul_add,← mul_assoc,ENNReal.tsum_add,ENNReal.tsum_mul_right,plus,times,
      PMF.tsum_coe,one_mul,Finset.sum_add_distrib,← Finset.sum_mul,ENNReal.add_div,ENNReal.mul_div_right_comm]
  have enough := reference_slot_supply I A wl hp hp1 hor fit large
  have replace (f : ℕ → List (Request n w) → ENNReal) :
      refExp I A wl p N (fun e u _ => f e u) = expect (fun e u _ => f e u) := by
    simp only [expect,refExp,termExp,termProbG,prefix_mass]
  rw [replace] at enough
  calc
    ENNReal.ofReal (1/4) = ENNReal.ofReal (6/7)*c := by
      dsimp only [c]; rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ ≤ _ := (mul_le_mul_of_nonneg_right enough (bot_le : 0≤c)).trans (wt.trans_eq splitE)

theorem reference_edges_with_input_loss {n w m a : ℕ} [NeZero n] (I : Impl n w m a)
    (A : Fin n → BitVec w) (wl : Workload) {p r : ℝ} (hp : 0<p) (hp1 : p≤1) (hr : 0<r)
    {s ℓ N : ℕ} (hor : 4*(n:ℝ)/p≤N) (fit : s+ℓ≤omegaW n p) (large : 16≤p*ℓ)
    (loss : List (Request n w) → ENNReal)
    (crossing : ∀ e∈endpoints N, ∀ u∈(iidList (reqDist wl n w p) e).support,
      refG0 (omegaW n p) e u → p*ℓ/4 ≤ (slotCount e s ℓ u:ℝ) →
      ENNReal.ofReal (7/24) ≤ pexp (refTerm (omegaW n p) e u) (fun tail =>
        pexp (I.exec A (u++tail)) (fun res =>
          if ⌊r⌋₊ < edgesE e s ℓ (traceOf res) ∨ 0 < edgesD e s ℓ (traceOf res)
          then 1 else 0)) + pexp (refTerm (omegaW n p) e u) (fun t => loss (u++t))) :
    ENNReal.ofReal (1/4) ≤ refExp I A wl p N (fun e _ res => (edgesD e s ℓ (traceOf res):ENNReal)) +
      refExp I A wl p N (fun e _ res => (edgesE e s ℓ (traceOf res):ENNReal)) / ENNReal.ofReal r + referenceInputMean I A wl p N loss :=
  terminal_edges_with_input_loss I A wl hp hp1 hr hor fit large _ loss crossing

end MixedORAM.PublicRead
end
end

/- EpochReplay -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead

/-- Addresses whose initial value is read before the first overwrite. -/
def initialReads {a : ℕ} : List (Probe a) → Finset (BitVec a)
  | [] => ∅
  | q :: qs => if q.isWrite then (initialReads qs).erase q.addr else insert q.addr (initialReads qs)

/-- Addresses overwritten at least once. -/
def writeSet {a : ℕ} : List (Probe a) → Finset (BitVec a)
  | [] => ∅
  | q :: qs => if q.isWrite then insert q.addr (writeSet qs) else writeSet qs

theorem initialReads_append {a : ℕ} (s t : List (Probe a)) :
    initialReads (s++t) = initialReads s ∪ (initialReads t \ writeSet s) := by
  induction s with
  | nil => simp [initialReads,writeSet]
  | cons q qs ih =>
    ext x
    cases h : q.isWrite <;> simp [initialReads,writeSet,h,ih] <;> tauto

/-- Replaying an adaptive program preserves its trace, answer and retained
state. Final memories agree on each cell that agreed initially or was written. -/
theorem replay_program {a w : ℕ} {σ : Type} (P : Prog a w σ) (M B : Memory a w)
    (h : ∀ x ∈ initialReads (P.run M).1, M x=B x) :
    let r := P.run M
    let s := P.run B
    r.1=s.1 ∧ r.2.1=s.2.1 ∧ r.2.2.1=s.2.2.1 ∧
      ∀ x, M x=B x ∨ x ∈ writeSet r.1 → r.2.2.2 x=s.2.2.2 x := by
  induction P generalizing M B with
  | ret v s => exact ⟨rfl,rfl,rfl,fun x hx => by simpa [Prog.run,writeSet] using hx⟩
  | read x next ih =>
    simp only [Prog.run,initialReads,Bool.false_eq_true,if_false] at h
    have eq := h x (Finset.mem_insert_self _ _)
    obtain ⟨ht,ha,hs,hm⟩ := ih (M x) M B (fun y hy => h y (Finset.mem_insert_of_mem hy))
    simp only [Prog.run,← eq,writeSet,if_false,Bool.false_eq_true]
    exact ⟨congrArg (_ :: ·) ht,ha,hs,hm⟩
  | write x v next ih =>
    let M' := Function.update M x v
    let B' := Function.update B x v
    have eq (y : BitVec a) (hy : y ∈ initialReads (next.run M').1) : M' y = B' y := by
      by_cases hx : y=x
      · simp [M',B',hx]
      · simp [M',B',hx]; exact h y (by simpa [Prog.run,initialReads,hx,M'] using hy)
    obtain ⟨ht,ha,hs,hm⟩ := ih M' B' eq
    refine ⟨congrArg (_ :: ·) ht,ha,hs,?_⟩
    intro y hy
    apply hm
    by_cases hx : y=x
    · left; simp [M',B',hx]
    · simpa [M',B',Prog.run,writeSet,hx] using hy

/-- Patch only the discrepant initial values that the younger replay will read. -/
def patchCells {a w : ℕ} (cells : Finset (BitVec a)) (M B : Memory a w) : Memory a w :=
  fun x => if x ∈ cells then M x else B x

theorem replay_from_patch {a w : ℕ} {σ : Type} (P : Prog a w σ) (M B : Memory a w)
    (cells : Finset (BitVec a)) (cover : ∀ x ∈ initialReads (P.run M).1, M x ≠ B x → x ∈ cells) :
    let r := P.run M
    let s := P.run (patchCells cells M B)
    r.1=s.1 ∧ r.2.1=s.2.1 ∧ r.2.2.1=s.2.2.1 ∧
      ∀ x, M x=B x ∨ x ∈ cells ∨ x ∈ writeSet r.1 → r.2.2.2 x=s.2.2.2 x := by
  have same (x : BitVec a) (hx : M x=B x ∨ x∈cells) : M x=patchCells cells M B x := by
    by_cases hc : x∈cells
    · simp [patchCells,hc]
    · simpa [patchCells,hc] using hx.resolve_right hc
  obtain ⟨ht,ha,hs,hm⟩ := replay_program P M (patchCells cells M B) (fun x hx =>
    same x (or_iff_not_imp_left.mpr (cover x hx)))
  exact ⟨ht,ha,hs,fun x hx => hm x (by
    rcases hx with h|h|h
    · exact Or.inl (same x (Or.inl h))
    · exact Or.inl (same x (Or.inr h))
    · exact Or.inr h)⟩
end MixedORAM.PublicRead
end

/- EpochCrossing -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead
variable {a : ℕ}
private abbrev Tagged (a : ℕ) := ℕ × Probe a

private def tags (s : ℕ) (tr : ReqTrace a) : List (Tagged a) :=
  (tr.zipIdx s).flatMap fun pt => pt.1.map (fun q => (pt.2,q))

private def touched (xs : List (Probe a)) : Finset (BitVec a) := (xs.map Probe.addr).toFinset

private def lastFrom (P : ℕ → Bool) (h : List (Tagged a)) (x : BitVec a) : Bool :=
  (h.find? (fun q => decide (q.2.addr=x))).any (fun q => P q.1)

private def countCut (P Q : ℕ → Bool) (h : List (Tagged a)) : List (Tagged a) → ℕ
  | [] => 0
  | (i,q)::t =>
    (if !q.isWrite && Q i && lastFrom P h q.addr then 1 else 0) + countCut P Q ((i,q)::h) t

private theorem count_append (P Q : ℕ → Bool) (h s t : List (Tagged a)) :
    countCut P Q h (s++t) = countCut P Q h s + countCut P Q (s.reverse++h) t := by
  induction s generalizing h with
  | nil => simp [countCut]
  | cons q s ih => rcases q with ⟨i,q⟩; simp [countCut,ih,Nat.add_assoc]

private def atEdge (L : List (Tagged a)) (j : ℕ) : Option (ℕ × ℕ) :=
  match L[j]? with
  | some (i,q) => if q.isWrite then none else
      ((L.take j).reverse.find? (fun r => decide (r.2.addr=q.addr))).map (fun r => (r.1,i))
  | none => none

private theorem prefix_count (P Q : ℕ → Bool) (L : List (Tagged a)) (k : ℕ) (hk : k≤L.length) :
    (((List.range k).filterMap (atEdge L)).filter (fun r => P r.1 && Q r.2)).length =
      countCut P Q [] (L.take k) := by
  induction k with
  | zero => simp [countCut]
  | succ k ih =>
    have h : k<L.length := hk
    rw [List.range_succ,List.filterMap_append,List.filter_append,List.length_append,ih h.le,
      List.take_succ_eq_append_getElem h,count_append]
    congr 1
    obtain ⟨i,q,hq⟩ : ∃ i q, L[k]=(i,q) := ⟨_,_,rfl⟩
    simp only [atEdge,List.getElem?_eq_getElem h,hq,List.filterMap_cons,List.filterMap_nil,
      List.append_nil,countCut,lastFrom]
    cases hw : q.isWrite <;> cases hq' : Q i <;>
      cases hf : (L.take k).reverse.find? (fun r => decide (r.2.addr=q.addr)) with
      | none => simp [hw,hq',hf]
      | some r => cases hp : P r.1 <;> simp [hw,hq',hf,hp]

private theorem count_trace (P Q : ℕ → Bool) (tr : ReqTrace a) :
    ((depEdges tr).filter (fun r => P r.1 && Q r.2)).length = countCut P Q [] (tags 0 tr) := by
  let L := indexedProbes tr
  have eq : depEdges tr = (List.range L.length).filterMap (atEdge L) := by
    unfold depEdges
    apply congrArg (fun f => (List.range L.length).filterMap f)
    funext j
    cases hx : L[j]? with
    | none => simp only [atEdge,hx]
    | some z => rcases z with ⟨t,q⟩; simp only [atEdge,hx]; rfl
  have hl : tags 0 tr = L := by simp [tags,L,indexedProbes]
  rw [eq,hl]
  simpa only [List.take_length] using prefix_count P Q L L.length le_rfl

private theorem count_off (P Q : ℕ → Bool) (h t : List (Tagged a))
    (off : ∀ r∈t, Q r.1=false) : countCut P Q h t=0 := by
  induction t generalizing h with
  | nil => rfl
  | cons r t ih =>
    rcases r with ⟨i,q⟩
    have hi : Q i=false := off (i,q) (by simp)
    simp [countCut,hi,ih _ (fun z hz => off z (by simp [hz]))]

private theorem last_cons (P : ℕ → Bool) (h : List (Tagged a)) (i : ℕ) (q : Probe a) (x : BitVec a) :
    lastFrom P ((i,q)::h) x = if q.addr=x then P i else lastFrom P h x := by
  by_cases eq : q.addr=x <;> simp [lastFrom,List.find?_cons,eq]

private theorem count_on (P Q : ℕ → Bool) (h t : List (Tagged a)) (S : Finset (BitVec a))
    (live : ∀ x, lastFrom P h x = decide (x ∈ S))
    (on : ∀ r∈t, P r.1=false ∧ Q r.1=true) :
    countCut P Q h t = (S ∩ initialReads (t.map Prod.snd)).card := by
  induction t generalizing h S with
  | nil => simp [countCut,initialReads]
  | cons r t ih =>
    rcases r with ⟨i,q⟩
    obtain ⟨pi,qi⟩ := on (i,q) (by simp)
    have next (x : BitVec a) : lastFrom P ((i,q)::h) x = decide (x∈S.erase q.addr) := by
      rw [last_cons,live,pi]; by_cases eq : q.addr=x <;> simp_all [Finset.mem_erase,ne_comm]
    have step := ih ((i,q)::h) (S.erase q.addr) next (fun z hz => on z (by simp [hz]))
    simp only [countCut,qi,Bool.and_true,live,step,List.map_cons,initialReads]
    let T := initialReads (t.map Prod.snd)
    change (if (!q.isWrite && decide (q.addr ∈ S)) then 1 else 0) + (S.erase q.addr ∩ T).card = (S ∩ (if q.isWrite then T.erase q.addr else insert q.addr T)).card
    cases hw : q.isWrite
    · by_cases hx : q.addr∈S
      · have eq : S ∩ insert q.addr T = insert q.addr (S.erase q.addr ∩ T) := by
          ext y; by_cases e : y=q.addr <;> simp_all
        simp [hx,eq,Nat.add_comm]
      · have eq : S ∩ insert q.addr T = S.erase q.addr ∩ T := by
          ext y; by_cases e : y=q.addr <;> simp_all
        simp [hw,hx,← eq]
    · have eq : S ∩ T.erase q.addr = S.erase q.addr ∩ T := by ext y; simp; tauto
      simp [hw,← eq]

private theorem last_block (P : ℕ → Bool) (b : Bool) (t h : List (Tagged a)) (x : BitVec a)
    (allP : ∀ r∈t, P r.1=b) :
    lastFrom P (t.reverse++h) x =
      if x ∈ touched (t.map Prod.snd) then b else lastFrom P h x := by
  induction t generalizing h with
  | nil => simp [touched]
  | cons r t ih =>
    rcases r with ⟨i,q⟩
    have pi := allP (i,q) (by simp)
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
    rw [ih _ (fun z hz => allP z (List.mem_cons_of_mem _ hz)),last_cons,pi]
    have ins : touched (((i,q)::t).map Prod.snd) = insert q.addr (touched (t.map Prod.snd)) := by simp [touched]
    rw [ins]; simp only [Finset.mem_insert]
    by_cases E : q.addr=x
    · subst x; simp
    · simp [E,Ne.symm E]

private theorem segment_count (P Q : ℕ → Bool) (u v z y t : List (Tagged a))
    (hu : ∀ r∈u, P r.1=false ∧ Q r.1=false)
    (hv : ∀ r∈v, P r.1=true ∧ Q r.1=false)
    (hz : ∀ r∈z, P r.1=false ∧ Q r.1=false)
    (hy : ∀ r∈y, P r.1=false ∧ Q r.1=true)
    (ht : ∀ r∈t, Q r.1=false) :
    countCut P Q [] (u++v++z++y++t) =
      ((touched (v.map Prod.snd) \ touched (z.map Prod.snd)) ∩ initialReads (y.map Prod.snd)).card := by
  simp only [List.append_assoc]
  rw [count_append,count_off _ _ _ _ (fun r hr => (hu r hr).2),Nat.zero_add,
    count_append,count_off _ _ _ _ (fun r hr => (hv r hr).2),Nat.zero_add,
    count_append,count_off _ _ _ _ (fun r hr => (hz r hr).2),Nat.zero_add,
    count_append,count_off _ _ _ _ ht,Nat.add_zero]
  apply count_on _ _ _ _ _ _ hy
  intro x
  rw [last_block _ false z _ _ (fun r hr => (hz r hr).1),
      last_block _ true v _ _ (fun r hr => (hv r hr).1),
      last_block _ false u _ _ (fun r hr => (hu r hr).1)]
  by_cases a1 : x∈touched (v.map Prod.snd) <;> by_cases a2 : x∈touched (z.map Prod.snd) <;>
    simp [a1,a2,lastFrom]

private theorem tags_append (s : ℕ) (t u : ReqTrace a) :
    tags s (t++u) = tags s t ++ tags (s+t.length) u := by
  simp [tags,List.zipIdx_append,Nat.add_comm]

private theorem tags_range (s : ℕ) (tr : ReqTrace a) (r : Tagged a) (hr : r∈tags s tr) :
    s ≤ r.1 ∧ r.1 < s+tr.length := by
  induction tr generalizing s with
  | nil => simp [tags] at hr
  | cons q qs ih =>
    change r∈(q.map (fun p => (s,p)))++tags (s+1) qs at hr
    rcases List.mem_append.mp hr with h|h
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; simp
    · obtain ⟨_,_⟩ := ih _ h; simp; omega

private theorem tags_values (s : ℕ) (tr : ReqTrace a) : (tags s tr).map Prod.snd = tr.flatten := by
  induction tr generalizing s with
  | nil => rfl
  | cons q qs ih =>
    change ((q.map (fun p => (s,p))) ++ tags (s+1) qs).map Prod.snd = _
    simp [ih,List.map_map,Function.comp_def]

/-- Exact distinct-address descriptions of the two epoch edge counts. The
four blocks are consecutive lists of *requests*, each with its probe trace. -/
theorem epoch_edge_cells (pre ep young terminal : ReqTrace a) :
    let e := pre.length+ep.length+young.length
    let tr := pre++ep++young++terminal
    let S := (ep.flatten.map Probe.addr).toFinset
    let U := (young.flatten.map Probe.addr).toFinset
    edgesE e young.length ep.length tr = (S ∩ initialReads young.flatten).card ∧
    edgesD e young.length ep.length tr = ((S \ U) ∩ initialReads terminal.flatten).card := by
  dsimp only
  let b := pre.length
  let c := b+ep.length
  let e := c+young.length
  let P (i : ℕ) := decide (inEpoch e young.length ep.length i)
  let Q (i : ℕ) := decide (inYounger e young.length i)
  let D (i : ℕ) := decide (e ≤ i)
  let u := tags 0 pre
  let v := tags b ep
  let y := tags c young
  let t := tags e terminal
  have lab : tags 0 (pre++ep++young++terminal) = u++v++y++t := by
    simp only [tags_append,List.length_append,Nat.zero_add,u,v,y,t,b,c,e]
  have uh (r : Tagged a) (h : r∈u) := tags_range 0 pre r h
  have vh (r : Tagged a) (h : r∈v) := tags_range b ep r h
  have yh (r : Tagged a) (h : r∈y) := tags_range c young r h
  have th (r : Tagged a) (h : r∈t) := tags_range e terminal r h
  have eCount := segment_count P Q u v [] y t
  have dCount := segment_count P D u v y t []
  have su (r) (h : r∈u) : P r.1=false ∧ Q r.1=false ∧ D r.1=false := by
    have H := uh r h; simp [P,Q,D,inEpoch,inYounger,e,c,b] at H ⊢ <;> omega
  have sv (r) (h : r∈v) : P r.1=true ∧ Q r.1=false ∧ D r.1=false := by
    have H := vh r h; simp [P,Q,D,inEpoch,inYounger,e,c,b] at H ⊢ <;> omega
  have sy (r) (h : r∈y) : P r.1=false ∧ Q r.1=true ∧ D r.1=false := by
    have H := yh r h; simp [P,Q,D,inEpoch,inYounger,e,c,b] at H ⊢ <;> omega
  have st (r) (h : r∈t) : P r.1=false ∧ Q r.1=false ∧ D r.1=true := by
    have H := th r h; simp [P,Q,D,inEpoch,inYounger,e,c,b] at H ⊢ <;> omega
  specialize eCount (fun r h => ⟨(su r h).1,(su r h).2.1⟩) (fun r h => ⟨(sv r h).1,(sv r h).2.1⟩)
    (by simp) (fun r h => ⟨(sy r h).1,(sy r h).2.1⟩) (fun r h => (st r h).2.1)
  specialize dCount (fun r h => ⟨(su r h).1,(su r h).2.2⟩) (fun r h => ⟨(sv r h).1,(sv r h).2.2⟩)
    (fun r h => ⟨(sy r h).1,(sy r h).2.2⟩) (fun r h => ⟨(st r h).1,(st r h).2.2⟩) (by simp)
  have ce := count_trace P Q (pre++ep++young++terminal)
  have cd := count_trace P D (pre++ep++young++terminal)
  rw [lab] at ce cd
  simp only [List.append_nil,List.map_nil,touched,List.map_nil,List.toFinset_nil,Finset.sdiff_empty,u,v,y,t,tags_values] at eCount dCount
  constructor
  · unfold edgesE
    simpa [P,Q,e,c,b,Bool.decide_and,touched,u,v,y,t,tags_values] using ce.trans eCount
  · unfold edgesD
    simpa [P,D,e,c,b,Bool.decide_and,touched,u,v,y,t,tags_values] using cd.trans dCount

end MixedORAM.PublicRead
end

/- EpochPatchCode -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead

private abbrev Table (a w cap : ℕ) := Fin cap → BitVec a × BitVec w

private def enumerate {a : ℕ} (C : Finset (BitVec a)) : Fin C.card ≃ C :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- Fill unused slots with address zero and its intended patched value. This
keeps the representation fixed-width without reserving an address or tag. -/
private def makeTable {a w cap : ℕ} (C : Finset (BitVec a)) (M B : Memory a w) : Table a w cap :=
  fun i =>
    let x := if h : i.val<C.card then ((enumerate C ⟨i.val,h⟩).val) else 0
    (x,patchCells C M B x)

private def applyTable {a w cap : ℕ} (tb : Table a w cap) (B : Memory a w) : Memory a w :=
  fun x => if h : ∃ i, (tb i).1=x then (tb h.choose).2 else B x

private theorem apply_make {a w cap : ℕ} (C : Finset (BitVec a)) (M B : Memory a w)
    (fit : C.card≤cap) : applyTable (makeTable (cap:=cap) C M B) B = patchCells C M B := by
  funext x
  unfold applyTable; split_ifs with h
  · have eq := h.choose_spec
    change patchCells C M B ((makeTable C M B h.choose).1) = _
    rw [eq]
  · have hx : x∉C := by
      intro hc
      let i := (enumerate C).symm ⟨x,hc⟩
      let j : Fin cap := ⟨i.val,lt_of_lt_of_le i.isLt fit⟩
      apply h; refine ⟨j,?_⟩
      simp [makeTable,j,i.isLt,i]
    simp [patchCells,hx]

private noncomputable def messageEquiv (m a w cap : ℕ) :
    (ClientState m w × Table a w cap) ≃ BitVec (m*w+cap*(a+w)) := by
  apply Fintype.equivOfCardEq
  have word (s : ℕ) : Fintype.card (BitVec s) = 2^s := by simpa using Fintype.card_congr BitVec.equivFin.toEquiv
  simp only [ClientState,Table,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,word,pow_add]
  rw [Nat.mul_comm cap (a+w),← pow_add]; simp only [pow_mul]

/-- A single pair of functions encodes the epoch-end client state and
the cell patch in exactly mw + cap(a+w) bits. The decoder also receives
the shared pre-epoch memory, and works for every patch within capacity. -/
theorem fixed_width_patch_code (m a w cap : ℕ) :
    ∃ (enc : ClientState m w → Finset (BitVec a) → Memory a w → Memory a w →
        BitVec (m*w+cap*(a+w)))
      (dec : BitVec (m*w+cap*(a+w)) → Memory a w → ClientState m w × Memory a w),
      ∀ s C M B, C.card≤cap → dec (enc s C M B) B = (s,patchCells C M B) := by
  let E := messageEquiv m a w cap
  refine ⟨fun s C M B => E (s,makeTable C M B),fun bits B =>
    ((E.symm bits).1, applyTable (E.symm bits).2 B),?_⟩
  intro s C M B h
  simp [apply_make C M B h]
end MixedORAM.PublicRead
end
end

/- EpochTape -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead
variable {a w : ℕ} {σ : Type}

/-- A fixed choice of a program for each possible incoming client state at
each request. This is the deterministic object used by a shared-tape decoder. -/
abbrev ProgramTape (a w : ℕ) (σ : Type) := List (σ → Prog a w σ)

def runTape : ProgramTape a w σ → σ → Memory a w → List (StepRecord a w) × σ × Memory a w
  | [],s,M => ([],s,M)
  | f::fs,s,M =>
    let p := (f s).run M
    let r := runTape fs p.2.2.1 p.2.2.2
    (⟨p.1,p.2.1⟩::r.1,r.2)

theorem runTape_append (u v : ProgramTape a w σ) (s : σ) (M : Memory a w) :
    runTape (u++v) s M =
      let r := runTape u s M
      let t := runTape v r.2.1 r.2.2
      (r.1++t.1,t.2) := by
  induction u generalizing s M with
  | nil => rfl
  | cons f fs ih => simp [runTape,ih]

private theorem prog_unchanged (P : Prog a w σ) (M : Memory a w) (x : BitVec a)
    (h : x ∉ writeSet (P.run M).1) : (P.run M).2.2.2 x = M x := by
  induction P generalizing M with
  | ret => rfl
  | read q k ih => exact ih _ _ h
  | write q v k ih =>
    simp [Prog.run,writeSet] at h
    exact (ih _ h.2).trans (Function.update_of_ne h.1 ..)

private theorem writes_append (l t : List (Probe a)) :
    writeSet (l++t) = writeSet l ∪ writeSet t := by
  induction l with
  | nil => simp [writeSet]
  | cons q l ih => cases hw : q.isWrite <;> simp [writeSet,hw,ih]

theorem tape_unchanged (fs : ProgramTape a w σ) (s : σ) (M : Memory a w) (x : BitVec a)
    (h : x∉writeSet (traceOf (runTape fs s M).1).flatten) : (runTape fs s M).2.2 x=M x := by
  induction fs generalizing s M with
  | nil => rfl
  | cons f fs ih =>
    simp [runTape,traceOf,writes_append] at h
    exact (ih _ _ h.2).trans (prog_unchanged _ _ _ h.1)

/-- Replay of a whole tape, with one ordered list of responses for all the
requests. Equality of the incoming memory is needed only on its initial reads. -/
theorem tape_replay (fs : ProgramTape a w σ) (s : σ) (M B : Memory a w)
    (h : ∀ x ∈ initialReads (traceOf (runTape fs s M).1).flatten, M x=B x) :
    let r := runTape fs s M
    let t := runTape fs s B
    r.1=t.1 ∧ r.2.1=t.2.1 := by
  induction fs generalizing s M B with
  | nil => exact ⟨rfl,rfl⟩
  | cons f fs ih =>
    let p := (f s).run M
    let q := (f s).run B
    let tail := (traceOf (runTape fs p.2.2.1 p.2.2.2).1).flatten
    change ∀ x∈initialReads (p.1++tail), M x=B x at h
    rw [initialReads_append] at h
    obtain ⟨ht,ha,hs,hm⟩ := replay_program (f s) M B
      (fun x hx => h x (Finset.mem_union_left _ hx))
    change p.1=q.1 at ht
    change p.2.1=q.2.1 at ha
    change p.2.2.1=q.2.2.1 at hs
    have H (x) (hx : x∈initialReads tail) : p.2.2.2 x=q.2.2.2 x := by
      apply hm
      by_cases hw : x∈writeSet p.1
      · exact Or.inr hw
      · exact Or.inl (h x (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,hw⟩)))
    obtain ⟨rt,st⟩ := ih p.2.2.1 p.2.2.2 q.2.2.2 H
    change ((⟨p.1,p.2.1⟩ : StepRecord a w) :: (runTape fs p.2.2.1 p.2.2.2).1) =
      (⟨q.1,q.2.1⟩ :: (runTape fs q.2.2.1 q.2.2.2).1) ∧
      (runTape fs p.2.2.1 p.2.2.2).2.1 = (runTape fs q.2.2.1 q.2.2.2).2.1
    rw [← hs]
    exact ⟨List.cons_eq_cons.mpr ⟨by rw [ht,ha],rt⟩,st⟩
end MixedORAM.PublicRead
end

/- EpochEncodedReplay -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead
variable {a w : ℕ}

private theorem reads_or_writes (xs : List (Probe a)) (x : BitVec a)
    (h : x ∈ xs.map Probe.addr) : x ∈ initialReads xs ∨ x ∈ writeSet xs := by
  induction xs with
  | nil => simp at h
  | cons q xs ih =>
    simp only [List.map_cons,List.mem_cons] at h
    cases hw : q.isWrite
    · simp only [initialReads,writeSet,hw,if_false,Bool.false_eq_true,Finset.mem_insert]
      exact h.elim (fun he => Or.inl (Or.inl he)) (fun hx => (ih hx).imp Or.inr id)
    · simp only [initialReads,writeSet,hw,if_true,Finset.mem_insert,Finset.mem_erase]
      by_cases eq : x=q.addr
      · exact Or.inr (Or.inl eq)
      · exact ((ih (h.resolve_left eq)).imp (fun hx => ⟨eq,hx⟩) Or.inr)

private theorem writes_touched (xs : List (Probe a)) (x : BitVec a) (hw : x∈writeSet xs) :
    x∈xs.map Probe.addr := by
  induction xs with
  | nil => simp [writeSet] at hw
  | cons q xs ih =>
    cases h : q.isWrite <;> simp [writeSet,h] at hw
    · exact List.mem_cons_of_mem _ (ih hw)
    · exact List.mem_cons.mpr (hw.imp id ih)

/-- The patch is chosen before the terminal tape. With no direct dependency
edge from the epoch to that tape, it covers every discrepant initial read of
the combined younger and terminal execution. -/
theorem crossing_patch_covers (pre ep young terminal : ReqTrace a)
    (M B : Memory a w) (support : ∀ x, M x≠B x → x∈writeSet ep.flatten)
    (noDirect : edgesD (pre.length+ep.length+young.length) young.length ep.length
      (pre++ep++young++terminal)=0) :
    let C := (ep.flatten.map Probe.addr).toFinset ∩ initialReads young.flatten
    ∀ x ∈ initialReads (young.flatten++terminal.flatten), M x = patchCells C M B x := by
  intro C x hx
  by_cases same : M x=B x
  · simp [patchCells,same]
  have he := writes_touched _ _ (support x same)
  rw [initialReads_append,Finset.mem_union] at hx
  have hy : x∈initialReads young.flatten := by
    rcases hx with hy|ht
    · exact hy
    · obtain ⟨hrt,hnw⟩ := Finset.mem_sdiff.mp ht
      by_cases touched : x∈young.flatten.map Probe.addr
      · exact (reads_or_writes _ _ touched).resolve_right hnw
      · have eqs := (epoch_edge_cells pre ep young terminal).2
        rw [noDirect] at eqs
        have mem : x∈(((ep.flatten.map Probe.addr).toFinset \ (young.flatten.map Probe.addr).toFinset) ∩
            initialReads terminal.flatten) := by simp only [Finset.mem_inter,Finset.mem_sdiff,List.mem_toFinset]; exact ⟨⟨he,touched⟩,hrt⟩
        exact False.elim ((Finset.card_ne_zero_of_mem mem) eqs.symm)
  have hxC : x∈C := by exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr he,hy⟩
  simp [patchCells,hxC]

/-- A fixed-width message, independent of the terminal tape, replays every
terminal continuation with zero direct edges whenever the younger edge count
fits the table. Read answers and request boundaries are preserved. -/
theorem epoch_encoded_replay (m a w cap : ℕ) :
    ∃ (enc : ClientState m w → Finset (BitVec a) → Memory a w → Memory a w →
        BitVec (m*w+cap*(a+w)))
      (dec : BitVec (m*w+cap*(a+w)) → Memory a w → ClientState m w × Memory a w),
    ∀ (pre : ReqTrace a) (epoch young : ProgramTape a w (ClientState m w))
      (s : ClientState m w) (B : Memory a w),
      let r := runTape epoch s B
      let ep := traceOf r.1
      let y := runTape young r.2.1 r.2.2
      let yt := traceOf y.1
      let e := pre.length+ep.length+yt.length
      let C := (ep.flatten.map Probe.addr).toFinset ∩ initialReads yt.flatten
      let msg := enc r.2.1 C r.2.2 B
      let decoded := dec msg B
      edgesE e yt.length ep.length (pre++ep++yt) ≤ cap →
      ∀ term : ProgramTape a w (ClientState m w),
        let tt := traceOf (runTape term y.2.1 y.2.2).1
        edgesD e yt.length ep.length (pre++ep++yt++tt) = 0 →
        (runTape (young++term) decoded.1 decoded.2).1 = (runTape (young++term) r.2.1 r.2.2).1 := by
  obtain ⟨enc,dec,roundtrip⟩ := fixed_width_patch_code m a w cap
  refine ⟨enc,dec,?_⟩
  intro pre epoch young s B r ep y yt e C msg decoded fit term tt noDirect
  have ce : edgesE e yt.length ep.length (pre++ep++yt) = C.card := by
    simpa only [List.append_nil] using (epoch_edge_cells pre ep yt []).1
  rw [ce] at fit
  have eq : decoded = (r.2.1,patchCells C r.2.2 B) := roundtrip _ _ _ _ fit
  rw [eq]
  have cover := crossing_patch_covers pre ep yt tt r.2.2 B
    (fun x h => by by_contra nh; exact h (tape_unchanged epoch s B x nh)) noDirect
  apply Eq.symm
  apply (tape_replay (young++term) r.2.1 r.2.2 (patchCells C r.2.2 B) _).1
  simpa only [runTape_append,traceOf,List.map_append,List.flatten_append,C,yt,tt,y] using cover
end MixedORAM.PublicRead
end

/- RandomAccessBound -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead
open Finset
private abbrev DB (k w : ℕ) := Fin k → BitVec w
private def score {k w : ℕ} (X guess : DB k w) : ℝ :=
  ∑ i, if guess i = X i then 1 else 0

private theorem fixed {k w β : ℕ} [NeZero k] (hw : 0 < w)
    (E : DB k w → BitVec β) (D : BitVec β → DB k w) :
    (∑ X, score X (D (E X))) / (Fintype.card (DB k w) : ℝ) / k ≤
      (β : ℝ) / (k * w) + 1 / w := by
  classical
  -- Exponentiating the agreement count makes each coordinate contribute independently.
  let L := (w : ℝ) * Real.log 2
  let q := (2 : ℝ)^w
  let wt (_i : Fin k) (y x : BitVec w) : ℝ := if y=x then q else 1
  have cardW : Fintype.card (BitVec w) = 2^w := by simpa using Fintype.card_congr BitVec.equivFin.toEquiv
  have cardM : Fintype.card (BitVec β) = 2^β := by simpa using Fintype.card_congr BitVec.equivFin.toEquiv
  have cardX : (Fintype.card (DB k w) : ℝ) = q^k := by simp [DB,Fintype.card_pi,cardW,q]
  have hq : 0<q := by dsimp [q]; positivity
  have weight (i : Fin k) (y : BitVec w) : ∑ x, wt i y x ≤ 2*q := by
    calc
      _ ≤ ∑ x : BitVec w, (1 + if y=x then q else 0) := by
        apply sum_le_sum; intro x _; dsimp [wt]; split <;> simp_all
      _ = 2*q := by simp [sum_add_distrib,cardW,q]; ring
  have moment (y : DB k w) : ∑ X : DB k w, Real.exp (L * score X y) ≤ (2*q)^k := by
    calc
      _ = ∑ X : DB k w, ∏ i, wt i (y i) (X i) := by
        apply sum_congr rfl; intro X _; unfold score
        rw [mul_sum,Real.exp_sum]; apply prod_congr rfl; intro i _
        dsimp [wt]; split <;> simp [L,q,Real.exp_nat_mul,Real.exp_log]
      _ = ∏ i, ∑ x, wt i (y i) x := (Fintype.prod_sum _).symm
      _ ≤ ∏ _ : Fin k, 2*q := by
        apply prod_le_prod (fun i _ => sum_nonneg fun x _ => by dsimp [wt]; split <;> positivity)
        exact fun i _ => weight i _
      _ = _ := by simp
  -- The contribution of the selected message is bounded by the sum over all messages.
  have bound : ∑ X, Real.exp (L * score X (D (E X))) ≤ (2:ℝ)^β * (2*q)^k := by
    calc
      _ ≤ ∑ X, ∑ m : BitVec β, Real.exp (L * score X (D m)) := by
        apply sum_le_sum; intro X _; exact single_le_sum (fun m _ => (Real.exp_pos (L * score X (D m))).le) (mem_univ (E X))
      _ = _ := sum_comm
      _ ≤ ∑ _ : BitVec β, (2*q)^k := sum_le_sum fun m _ => moment (D m)
      _ = _ := by simp [cardM]
  let v := (Fintype.card (DB k w) : ℝ)⁻¹
  have hc : 0 < (Fintype.card (DB k w) : ℝ) := by rw [cardX]; positivity
  have hv : 0 ≤ v := inv_nonneg.mpr hc.le
  have norm : ∑ _ : DB k w, v = 1 := by simp [v]
  have j := convexOn_exp.map_sum_le (t:=univ) (w:=fun _ : DB k w => v)
    (p:=fun X => L * score X (D (E X))) (fun _ _ => hv) norm (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul,← mul_sum] at j
  have rhs : v * ((2:ℝ)^β * (2*q)^k) = Real.exp (((β:ℝ)+k)*Real.log 2) := by
    rw [add_mul,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
    dsimp [v]; rw [cardX,mul_pow]; field_simp
  have h := Real.exp_le_exp.mp (j.trans ((mul_le_mul_of_nonneg_left bound hv).trans_eq rhs))
  have logpos := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  dsimp [L,v] at h
  rw [show (Fintype.card (DB k w):ℝ)⁻¹ * ((w*Real.log 2) * ∑ X, score X (D (E X))) =
    ((∑ X, score X (D (E X))) / Fintype.card (DB k w) * w) * Real.log 2 by ring] at h
  have key := (mul_le_mul_iff_left₀ logpos).mp h
  field_simp [hk.ne',hw'.ne',hc.ne'] at key ⊢; nlinarith
private theorem uniform_mean {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (∑' x, PMF.uniformOfFintype α x * ENNReal.ofReal (f x)) =
      ENNReal.ofReal ((∑ x, f x) / Fintype.card α) := by
  have hc : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [tsum_fintype,div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
      ENNReal.ofReal_inv_of_pos hc,ENNReal.ofReal_natCast,ENNReal.ofReal_sum_of_nonneg (fun x _ => hf x),mul_sum]
  simp only [PMF.uniformOfFintype_apply]

private theorem exact_mean {k w β : ℕ} [NeZero k]
    (E : DB k w → BitVec β) (D : BitVec β → DB k w) :
    ((PMF.uniformOfFintype (DB k w)).bind fun X =>
      (PMF.uniformOfFintype (Fin k)).map fun i => decide (D (E X) i = X i)) true =
    ENNReal.ofReal ((∑ X, score X (D (E X))) / Fintype.card (DB k w) / k) := by
  have inner (X : DB k w) :
      ((PMF.uniformOfFintype (Fin k)).map fun i => decide (D (E X) i = X i)) true =
      ENNReal.ofReal (score X (D (E X)) / k) := by
    rw [PMF.map_apply]
    convert uniform_mean (fun i => if D (E X) i = X i then (1:ℝ) else 0)
      (fun i => by split <;> norm_num) using 1
    · apply tsum_congr; intro i; by_cases h : D (E X) i = X i <;> simp [h]
    · simp [score]
  rw [PMF.bind_apply]; simp_rw [inner]
  rw [uniform_mean (fun X => score X (D (E X)) / k) (fun X => div_nonneg
    (sum_nonneg fun i _ => by split <;> norm_num) (Nat.cast_nonneg _))]
  rw [← sum_div]; congr 1; ring

end MixedORAM.PublicRead

namespace MixedORAM.PublicRead

theorem lemma_A_2 {ζ : Type} (k w β : ℕ) [NeZero k] (hw : 0 < w) (μ : PMF ζ)
    (enc : (Fin k → BitVec w) → ζ → BitVec β) (dec : BitVec β → ζ → Fin k → BitVec w) :
    raeSuccess k w β μ enc dec ≤ ENNReal.ofReal ((β : ℝ) / ((k : ℝ) * w) + 1 / (w : ℝ)) ∧
      ((β : ℝ) ≤ (k : ℝ) * w / 16 → 4 ≤ w →
        raeSuccess k w β μ enc dec ≤ ENNReal.ofReal (5 / 16)) := by
  have h : raeSuccess k w β μ enc dec ≤ ENNReal.ofReal ((β : ℝ) / (k * w) + 1 / w) := by
    unfold raeSuccess
    rw [PMF.bind_apply]
    calc
      _ ≤ ∑' z, μ z * ENNReal.ofReal ((β : ℝ) / (k * w) + 1 / w) := by
        apply ENNReal.tsum_le_tsum; intro z
        apply mul_le_mul_of_nonneg_left _ (show 0 ≤ μ z from bot_le)
        rw [exact_mean (fun X => enc X z) (fun m => dec m z)]
        exact ENNReal.ofReal_le_ofReal (fixed (k:=k) (w:=w) (β:=β) hw (fun X => enc X z) (fun m => dec m z))
      _ = _ := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
  refine ⟨h,fun hb hw4 => h.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hk : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  have hp : (0:ℝ) < w := by exact_mod_cast hw
  have h4 : (4:ℝ) ≤ w := by exact_mod_cast hw4
  have a : (β:ℝ) / (k*w) ≤ 1/16 := (div_le_iff₀ (mul_pos hk hp)).mpr (by linarith)
  have b : 1/(w:ℝ) ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith)
  linarith

end MixedORAM.PublicRead
end

/- EpochRecovery -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead

/-- Independent side information fixes the baseline state, the workload before
the epoch, and the coin tapes. The younger requests do not depend on the
message. Only the terminal requests may depend on the query index. -/
structure RecoveryExperiment (ζ : Type) (k m a w : ℕ) where
  pre : ζ → ReqTrace a
  state : ζ → ClientState m w
  base : ζ → Memory a w
  epoch : ζ → (Fin k → BitVec w) → ProgramTape a w (ClientState m w)
  young : ζ → ProgramTape a w (ClientState m w)
  term : ζ → Fin k → ProgramTape a w (ClientState m w)
  readout : ζ → Fin k → List (StepRecord a w) → BitVec w

namespace RecoveryExperiment
variable {ζ : Type} {k m a w : ℕ} (F : RecoveryExperiment ζ k m a w)

private def afterEpoch (z : ζ) (X : Fin k → BitVec w) :=
  runTape (F.epoch z X) (F.state z) (F.base z)
private def afterYoung (z : ζ) (X : Fin k → BitVec w) :=
  let r := F.afterEpoch z X
  runTape (F.young z) r.2.1 r.2.2

def youngerEdges (z : ζ) (X : Fin k → BitVec w) :=
  let ep := traceOf (F.afterEpoch z X).1
  let yt := traceOf (F.afterYoung z X).1
  edgesE ((F.pre z).length+ep.length+yt.length) yt.length ep.length (F.pre z++ep++yt)

def directEdges (z : ζ) (X : Fin k → BitVec w) (j : Fin k) :=
  let ep := traceOf (F.afterEpoch z X).1
  let y := F.afterYoung z X
  let yt := traceOf y.1
  let tt := traceOf (runTape (F.term z j) y.2.1 y.2.2).1
  edgesD ((F.pre z).length+ep.length+yt.length) yt.length ep.length (F.pre z++ep++yt++tt)

def answer (z : ζ) (X : Fin k → BitVec w) (j : Fin k) :=
  let r := F.afterEpoch z X
  F.readout z j (runTape (F.young z++F.term z j) r.2.1 r.2.2).1

theorem code_for_recovery (cap : ℕ) :
    ∃ (enc : (Fin k → BitVec w) → ζ → BitVec (m*w+cap*(a+w)))
      (dec : BitVec (m*w+cap*(a+w)) → ζ → Fin k → BitVec w),
      ∀ X z j, F.youngerEdges z X ≤ cap → F.directEdges z X j=0 →
        dec (enc X z) z j = F.answer z X j := by
  obtain ⟨E,D,replay⟩ := epoch_encoded_replay m a w cap
  refine ⟨fun X z =>
    let r := F.afterEpoch z X
    let C := ((traceOf r.1).flatten.map Probe.addr).toFinset ∩
      initialReads (traceOf (F.afterYoung z X).1).flatten
    E r.2.1 C r.2.2 (F.base z),fun bits z j =>
      let u := D bits (F.base z)
      F.readout z j (runTape (F.young z++F.term z j) u.1 u.2).1,?_⟩
  intro X z j hE hD
  exact congrArg (F.readout z j) (replay (F.pre z) (F.epoch z X) (F.young z)
    (F.state z) (F.base z) hE (F.term z j) hD)
end RecoveryExperiment

/-- Probability of a test under the exact independent seed, uniform message
and uniform index distributions used by the random-access bound. -/
def recoveryMass {ζ : Type} {k w : ℕ} [NeZero k] (μ : PMF ζ)
    (b : ζ → (Fin k → BitVec w) → Fin k → Bool) : ENNReal :=
  (μ.bind fun z => (PMF.uniformOfFintype (Fin k → BitVec w)).bind fun X =>
    (PMF.uniformOfFintype (Fin k)).map (b z X)) true

private theorem mass_formula {ζ : Type} {k w : ℕ} [NeZero k] (μ : PMF ζ)
    (b : ζ → (Fin k → BitVec w) → Fin k → Bool) :
    recoveryMass μ b = ∑' z, μ z * ∑' X, PMF.uniformOfFintype (Fin k → BitVec w) X *
      ∑' j, if b z X j then PMF.uniformOfFintype (Fin k) j else 0 := by
  unfold recoveryMass
  simp only [PMF.bind_apply,PMF.map_apply,eq_comm (a:=true)]

private theorem mass_mono {ζ : Type} {k w : ℕ} [NeZero k] (μ : PMF ζ)
    (b c : ζ → (Fin k → BitVec w) → Fin k → Bool)
    (h : ∀ z X j, b z X j=true → c z X j=true) :
    recoveryMass μ b ≤ recoveryMass μ c := by
  rw [mass_formula,mass_formula]
  apply ENNReal.tsum_le_tsum; intro z; gcongr with X j
  cases hb : b z X j
  · simp
  · simp [h z X j hb]

private theorem mass_union {ζ : Type} {k w : ℕ} [NeZero k] (μ : PMF ζ)
    (b c : ζ → (Fin k → BitVec w) → Fin k → Bool) :
    recoveryMass μ (fun z X j => b z X j || c z X j) ≤ recoveryMass μ b + recoveryMass μ c := by
  simp only [mass_formula,← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum; intro z; rw [← mul_add,← ENNReal.tsum_add]
  apply mul_le_mul_of_nonneg_left _ bot_le; apply ENNReal.tsum_le_tsum; intro X
  rw [← mul_add,← ENNReal.tsum_add]
  apply mul_le_mul_of_nonneg_left _ bot_le; apply ENNReal.tsum_le_tsum; intro j
  cases b z X j <;> cases c z X j <;> simp

/-- An implementation that recovers a uniform planted word with probability
2/3 must incur a direct edge or exceed the younger-patch capacity with
probability at least 17/48. The capacity and word size are the A.2 hypotheses. -/
theorem planted_crossing_probability {ζ : Type} {k m a w cap : ℕ} [NeZero k]
    (F : RecoveryExperiment ζ k m a w) (μ : PMF ζ) (hw : 4≤w)
    (budget : ((m*w+cap*(a+w):ℕ):ℝ) ≤ (k:ℝ)*w/16)
    (correct : (2/3:ENNReal) ≤ recoveryMass μ (fun z X j => decide (F.answer z X j=X j))) :
    (17/48:ENNReal) ≤ recoveryMass μ (fun z X j =>
      decide (cap < F.youngerEdges z X ∨ 0 < F.directEdges z X j)) := by
  obtain ⟨enc,dec,h⟩ := F.code_for_recovery cap
  let ok z X j := decide (dec (enc X z) z j = X j)
  let bad z X j := decide (cap < F.youngerEdges z X ∨ 0 < F.directEdges z X j)
  have bound := (lemma_A_2 k w _ (by omega) μ enc dec).2 budget hw
  change recoveryMass μ ok ≤ ENNReal.ofReal (5/16) at bound
  have cover := mass_mono μ (fun z X j => decide (F.answer z X j=X j)) (fun z X j => ok z X j || bad z X j) (by
    intro z X j eq
    by_cases b : cap < F.youngerEdges z X ∨ 0 < F.directEdges z X j
    · simp [bad,b]
    · have E : F.youngerEdges z X≤cap := by omega
      have D : F.directEdges z X j=0 := by omega
      simp [ok,h X z j E D,of_decide_eq_true eq])
  have total : (2/3:ENNReal) ≤ ENNReal.ofReal (5/16) + recoveryMass μ bad := calc
    _ ≤ recoveryMass μ (fun z X j => decide (F.answer z X j=X j)) := correct
    _ ≤ recoveryMass μ (fun z X j => ok z X j || bad z X j) := cover
    _ ≤ recoveryMass μ ok + recoveryMass μ bad := mass_union μ ok bad
    _ ≤ _ := by gcongr
  change (17/48:ENNReal) ≤ recoveryMass μ bad
  have sub := tsub_le_iff_right.mpr (by rw [add_comm]; exact total :
    (2/3:ENNReal) ≤ recoveryMass μ bad + ENNReal.ofReal (5/16))
  calc
    (17/48:ENNReal) = ENNReal.ofReal ((2:ℝ)/3-5/16) := by norm_num [ENNReal.ofReal_div_of_pos]
    _ = (2/3:ENNReal) - ENNReal.ofReal (5/16) := by
      rw [ENNReal.ofReal_sub _ (by norm_num),ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    _ ≤ _ := sub
end MixedORAM.PublicRead
end
end

/- EpochSharedCoins -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead

/-- Sample a random lookup table for a finite family of arbitrary discrete
laws. Looking up a fixed key has exactly its specified law. -/
private theorem finite_lookup {K V : Type} [Fintype K] [Nonempty V] (p : K → PMF V) :
    ∃ law : PMF (K → V), ∀ k, law.map (fun f => f k) = p k := by
  classical
  have build (ks : List K) : ∃ law : PMF (K → V), ∀ k ∈ ks, law.map (fun f => f k)=p k := by
    induction ks with
    | nil => exact ⟨PMF.pure (fun _ => Classical.choice ‹Nonempty V›),by simp⟩
    | cons x xs ih =>
      obtain ⟨q,hq⟩ := ih
      refine ⟨(p x).bind (fun v => q.map fun f => Function.update f x v),?_⟩
      intro k hk
      rw [PMF.map_bind]; simp_rw [PMF.map_comp]
      by_cases e : k=x
      · subst k
        change ((p x).bind fun v => q.map (fun f => Function.update f x v x)) = _
        simp only [Function.update_self,show ∀ v : V, q.map (fun _ => v)=PMF.pure v from
          fun v => PMF.map_const q v, PMF.bind_pure]
      · have h := hq k ((List.mem_cons.mp hk).resolve_left e)
        change ((p x).bind fun v => q.map (fun f => Function.update f x v k)) = _
        simp [Function.update_of_ne e,h]
  obtain ⟨law,h⟩ := build (Finset.univ : Finset K).toList
  exact ⟨law,fun k => h k (by simp)⟩

abbrev StepTable (n w m a : ℕ) := ClientState m w × Request n w → Prog a w (ClientState m w)

def specializeTape {n w m a : ℕ} (cs : List (StepTable n w m a)) (u : List (Request n w)) :
    ProgramTape a w (ClientState m w) :=
  List.zipWith (fun f r s => f (s,r)) cs u

/-- All inputs of a fixed length may use the same distribution of coin
tables. Selecting by the current request and client state exactly reproduces
the implementation's run law for each fixed input. -/
theorem fixed_input_coin_representation {n w m a : ℕ} (I : Impl n w m a) :
    ∃ μ : PMF (StepTable n w m a), ∀ (u : List (Request n w))
        (s : ClientState m w) (B : Memory a w),
      (iidList μ u.length).map (fun cs => (runTape (specializeTape cs u) s B).1) =
        I.runFrom u (B,s) := by
  classical
  let keyReq (z : Bool × Bool × Fin n × BitVec w) : Request n w :=
    ⟨if z.1 then .pub else .priv, if z.2.1 then .read z.2.2.1 else .write z.2.2.1 z.2.2.2⟩
  have onto : Function.Surjective keyReq := by
    rintro ⟨md,op⟩
    cases md <;> cases op with
    | read x => first | exact ⟨(true,true,x,0),rfl⟩ | exact ⟨(false,true,x,0),rfl⟩
    | write x v => first | exact ⟨(true,false,x,v),rfl⟩ | exact ⟨(false,false,x,v),rfl⟩
  letI : Finite (Request n w) := Finite.of_surjective _ onto
  letI : Fintype (Request n w) := Fintype.ofFinite _
  letI : Nonempty (Prog a w (ClientState m w)) := ⟨.ret 0 0⟩
  obtain ⟨μ,hμ⟩ := finite_lookup (fun z : ClientState m w × Request n w => I.step z.1 z.2)
  refine ⟨μ,?_⟩
  intro u s B
  induction u generalizing s B with
  | nil =>
    simp [iidList,specializeTape,runTape,Impl.runFrom]
    exact PMF.map_const _ _
  | cons r rs ih =>
    simp only [List.length_cons,iidList,PMF.map_bind,PMF.map_comp,Impl.runFrom]
    rw [← hμ (s,r),PMF.bind_map]
    congr 1; funext f
    let o := (f (s,r)).run B
    have eq := congrArg (fun p : PMF (List (StepRecord a w)) => p.map (fun t =>
      (⟨o.1,o.2.1⟩ : StepRecord a w)::t)) (ih o.2.2.1 o.2.2.2)
    rw [PMF.map_comp] at eq
    exact eq

theorem specializeTape_append {n w m a : ℕ} (cs : List (StepTable n w m a)) (u v : List (Request n w)) :
    specializeTape cs (u++v) =
      specializeTape (cs.take u.length) u ++ specializeTape (cs.drop u.length) v := by
  induction u generalizing cs with
  | nil => simp [specializeTape]
  | cons r rs ih =>
    cases cs with
    | nil => simp [specializeTape]
    | cons f fs => simpa [specializeTape] using congrArg ((fun s => f (s,r)) :: ·) (ih fs)

theorem tape_records_length {a w : ℕ} {σ : Type} (t : ProgramTape a w σ) (s : σ) (B : Memory a w) :
    (runTape t s B).1.length = t.length := by
  induction t generalizing s B with
  | nil => rfl
  | cons _ _ ih => simp [runTape,ih]

abbrev FullSeed (n w m a : ℕ) :=
  (List (Probe a) × Memory a w × ClientState m w) × List (StepTable n w m a)

/-- At any fixed horizon a common law independent of the input realizes the
entire run, including preprocessing probes. The same seed therefore suffices
for a message-dependent epoch and a query-dependent terminal. -/
theorem common_seed_run_length {n w m a : ℕ} (I : Impl n w m a) (A : Fin n → BitVec w) (N : ℕ) :
    ∃ μ : PMF (FullSeed n w m a), (∀ z ∈ μ.support, z.2.length = N) ∧ ∀ u : List (Request n w), u.length=N →
      μ.map (fun z => (z.1.1,(runTape (specializeTape z.2 u) z.1.2.2 z.1.2.1).1)) = I.run A u := by
  obtain ⟨law,h⟩ := fixed_input_coin_representation I
  refine ⟨(I.init A).bind (fun init => (iidList law N).map (fun cs => (init,cs))),?_,?_⟩
  · intro z hz
    simp only [PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hz
    obtain ⟨init,_,cs,hcs,rfl⟩ := hz
    change cs.length=N
    induction N generalizing cs with
    | zero => have eq : cs=[] := by simpa [iidList] using hcs
              simp [eq]
    | succ N ih =>
      simp only [iidList,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hcs
      obtain ⟨f,_,t,ht,rfl⟩ := hcs
      simp [ih t ht]
  intro u hu
  rw [PMF.map_bind,Impl.run]
  congr 1; funext init
  have eq := congrArg (fun p : PMF (List (StepRecord a w)) => p.map (fun xs => (init.1,xs)))
    (h u init.2.2 init.2.1)
  rw [PMF.map_comp,hu] at eq
  rw [PMF.map_comp]
  exact eq

theorem common_seed_run {n w m a : ℕ} (I : Impl n w m a) (A : Fin n → BitVec w) (N : ℕ) :
    ∃ μ : PMF (FullSeed n w m a), ∀ u : List (Request n w), u.length=N →
      μ.map (fun z => (z.1.1,(runTape (specializeTape z.2 u) z.1.2.2 z.1.2.1).1)) = I.run A u := by
  obtain ⟨μ,_,h⟩ := common_seed_run_length I A N
  exact ⟨μ,h⟩

end MixedORAM.PublicRead
end
end

/- SeededEpoch -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead
variable {n k w m a : ℕ} {T : Type}
abbrev PlantSeed (T : Type) (n w m a : ℕ) := T × FullSeed n w m a

private def block (z : FullSeed n w m a) (offset : ℕ) (u : List (Request n w)) :=
  specializeTape ((z.2.drop offset).take u.length) u

private def before (z : FullSeed n w m a) (pre : List (Request n w)) :=
  runTape (block z 0 pre) z.1.2.2 z.1.2.1

def seededRecovery (pre young : List (Request n w)) (slots : List (Request n w × Option (Fin k)))
    (B : T → (Fin k ↪ Fin n)) (mode : Mode := .pub) : RecoveryExperiment (PlantSeed T n w m a) k m a w where
  pre z := traceOf (before z.2 pre).1
  state z := (before z.2 pre).2.1
  base z := (before z.2 pre).2.2
  epoch z X := block z.2 pre.length (slots.map (plantRequest (B z.1) X))
  young z := block z.2 (pre.length+slots.length) young
  term z j := block z.2 (pre.length+slots.length+young.length) [⟨mode,.read (B z.1 j)⟩]
  readout _ _ res := ((res[young.length]?).map (·.answer)).getD 0

private theorem block_length (z : FullSeed n w m a) (i : ℕ) (u : List (Request n w))
    (h : i+u.length≤z.2.length) : (block z i u).length=u.length := by
  simp [block,specializeTape,List.length_zipWith]; omega

private theorem slice_eq {α β γ : Type} (f : α → β → γ) (cs : List α) (u : List β) :
    List.zipWith f (cs.take u.length) u = List.zipWith f cs u := by
  induction u generalizing cs with
  | nil => simp
  | cons h t ih => cases cs <;> simp [ih]

private theorem block_append (z : FullSeed n w m a) (i : ℕ) (u v : List (Request n w)) :
    block z i (u++v) = block z i u ++ block z (i+u.length) v := by
  unfold block
  simp only [specializeTape,slice_eq]
  simpa only [specializeTape,slice_eq,List.drop_drop,Nat.add_comm] using
    specializeTape_append (z.2.drop i) u v

/-- A deterministic seed yields the same queried answer and both indexed
edge counts in the recovery experiment and the complete planted execution. -/
theorem seeded_epoch_observables (pre young : List (Request n w))
    (slots : List (Request n w × Option (Fin k))) (B : T → (Fin k ↪ Fin n))
    (z : PlantSeed T n w m a) (X : Fin k → BitVec w) (j : Fin k)
    (hlen : pre.length+slots.length+young.length+1 ≤ z.2.2.length) (mode : Mode := .pub) :
    let F := seededRecovery (m:=m) (a:=a) pre young slots B mode
    let e := pre.length+slots.length+young.length
    let ep := slots.map (plantRequest (B z.1) X)
    let u := pre++ep++young++[⟨mode,.read (B z.1 j)⟩]
    let records := (runTape (specializeTape z.2.2 u) z.2.1.2.2 z.2.1.2.1).1
    F.answer z X j = ((records[e]?).map (·.answer)).getD 0 ∧
      F.youngerEdges z X = edgesE e young.length slots.length (traceOf records) ∧
      F.directEdges z X j = edgesD e young.length slots.length (traceOf records) := by
  let ep := slots.map (plantRequest (B z.1) X)
  let term : List (Request n w) := [⟨mode,.read (B z.1 j)⟩]
  let p := before z.2 pre
  let q := runTape (block z.2 pre.length ep) p.2.1 p.2.2
  let y := runTape (block z.2 (pre.length+slots.length) young) q.2.1 q.2.2
  let t := runTape (block z.2 (pre.length+slots.length+young.length) term) y.2.1 y.2.2
  have hpre : p.1.length=pre.length := (tape_records_length ..).trans (block_length _ 0 _ (by omega))
  have hep : q.1.length=slots.length := by
    rw [show q.1.length=(block z.2 pre.length ep).length from tape_records_length ..,
      block_length _ _ _ (by simp [ep]; omega)]; simp [ep]
  have hy : y.1.length=young.length := (tape_records_length ..).trans (block_length _ _ _ (by omega))
  have run : (runTape (specializeTape z.2.2 (pre++ep++young++term)) z.2.1.2.2 z.2.1.2.1).1 =
      p.1++q.1++y.1++t.1 := by
    rw [show specializeTape z.2.2 (pre++ep++young++term) = block z.2 0 (pre++ep++young++term) by
      simp only [block,List.drop_zero,specializeTape,slice_eq]]
    simp only [block_append,List.length_append,List.length_map,ep,Nat.zero_add,runTape_append]
    rfl
  dsimp only
  rw [run]
  constructor
  · change (((runTape (_++_) q.2.1 q.2.2).1[young.length]?).map _).getD 0 = _
    rw [runTape_append]
    change (((y.1++t.1)[young.length]?).map _).getD 0 = _
    simp only [List.append_assoc]
    simp only [List.getElem?_append_right (by omega : p.1.length ≤ pre.length+slots.length+young.length)]
    have idx : pre.length+slots.length+young.length-p.1.length=slots.length+young.length := by omega
    rw [idx,List.getElem?_append_right (by omega : q.1.length ≤ slots.length+young.length)]
    rw [show slots.length+young.length-q.1.length=young.length by omega]
  · let tr := traceOf p.1 ++ traceOf q.1 ++ traceOf y.1
    have l : tr.length=pre.length+slots.length+young.length := by simp [tr,traceOf,hpre,hep,hy,Nat.add_assoc]
    have eq := younger_prefix_invariant tr (traceOf t.1) young.length slots.length
    rw [l] at eq
    let b := (traceOf p.1).length+(traceOf q.1).length+(traceOf y.1).length
    change edgesE b (traceOf y.1).length (traceOf q.1).length tr = _ ∧
      edgesD b (traceOf y.1).length (traceOf q.1).length (tr++traceOf t.1) = _
    simpa only [b,tr,traceOf,List.map_append,List.length_map,hpre,hep,hy] using And.intro eq.symm
      (rfl : edgesD (pre.length+slots.length+young.length) young.length slots.length (tr++traceOf t.1) = _)

private theorem map_on_support {α β : Type} (P : PMF α) (f g : α → β)
    (h : ∀ x∈P.support, f x=g x) : P.map f = P.map g := by
  classical
  ext y; simp only [PMF.map_apply]; apply tsum_congr; intro x
  by_cases hx : x∈P.support
  · rw [h x hx]
  · simp [(P.apply_eq_zero_iff _).mpr hx]

/-- One common seed law simultaneously matches the joint law of the word
answer, younger edges and direct edges for every shift, message and index. -/
theorem seeded_epoch_law (I : Impl n w m a) (A : Fin n → BitVec w)
    (pre young : List (Request n w)) (slots : List (Request n w × Option (Fin k)))
    (B : T → (Fin k ↪ Fin n)) (mode : Mode := .pub) :
    let e := pre.length+slots.length+young.length
    let F := seededRecovery (m:=m) (a:=a) pre young slots B mode
    ∃ μ : PMF (FullSeed n w m a), ∀ t X j,
      μ.map (fun z => (F.answer (t,z) X j,F.youngerEdges (t,z) X,F.directEdges (t,z) X j)) =
      (I.exec A (pre++slots.map (plantRequest (B t) X)++young++[⟨mode,.read (B t j)⟩])).map
        (fun res => (((res[e]?).map (·.answer)).getD 0,edgesE e young.length slots.length (traceOf res),
          edgesD e young.length slots.length (traceOf res))) := by
  dsimp only
  let e := pre.length+slots.length+young.length
  obtain ⟨μ,hz,run⟩ := common_seed_run_length I A (e+1)
  refine ⟨μ,?_⟩
  intro t X j
  let u := pre++slots.map (plantRequest (B t) X)++young++[⟨mode,.read (B t j)⟩]
  have law := run u (by simp [u,e,Nat.add_assoc])
  unfold Impl.exec
  rw [← law,PMF.map_comp,PMF.map_comp]
  apply map_on_support
  intro z h
  obtain ⟨ha,he,hd⟩ := seeded_epoch_observables (m:=m) (a:=a) pre young slots B (t,z) X j (hz z h).ge mode
  exact Prod.ext ha (Prod.ext he hd)

end MixedORAM.PublicRead
end
end

/- PlantedCrossing -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead

private theorem PlantedCrossing_swapMean {α β : Type} (p : PMF α) (q : PMF β) (f : α → β → ENNReal) :
    pexp p (fun x => pexp q (f x)) = pexp q (fun y => pexp p (fun x => f x y)) := by
  unfold pexp
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_left_comm]

private theorem indicatorMean {α : Type} (p : PMF α) (b : α → Bool) :
    p.toOuterMeasure {x | b x=true} = pexp p (fun x => if b x then 1 else 0) := by
  rw [PMF.toOuterMeasure_apply]; unfold pexp; apply tsum_congr; intro x
  by_cases h : b x=true <;> simp [Set.indicator_apply,h]

private theorem recovery_mean {ζ : Type} {k w : ℕ} [NeZero k] (μ : PMF ζ)
    (b : ζ → (Fin k → BitVec w) → Fin k → Bool) :
    recoveryMass μ b = pexp (PMF.uniformOfFintype (Fin k → BitVec w)) (fun X =>
      pexp (PMF.uniformOfFintype (Fin k)) (fun j => μ.toOuterMeasure {z | b z X j=true})) := by
  simp_rw [indicatorMean]
  rw [PlantedCrossing_swapMean (PMF.uniformOfFintype (Fin k → BitVec w)) (PMF.uniformOfFintype (Fin k))]
  simp_rw [PlantedCrossing_swapMean (PMF.uniformOfFintype (Fin k → BitVec w)) μ]
  rw [PlantedCrossing_swapMean (PMF.uniformOfFintype (Fin k)) μ]
  simp_rw [PlantedCrossing_swapMean (PMF.uniformOfFintype (Fin k)) (PMF.uniformOfFintype (Fin k → BitVec w))]
  unfold recoveryMass pexp
  simp only [PMF.bind_apply,PMF.map_apply]
  congr 1; funext z; congr 1; congr 1; funext X; congr 1; congr 1; funext j
  cases b z X j <;> simp

private theorem PlantedCrossing_mean_lower {α : Type} (p : PMF α) (f : α → ENNReal) (c : ENNReal)
    (h : ∀ x, c≤f x) : c≤pexp p f := by
  calc
    c = ∑' x, p x * c := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
    _ ≤ _ := ENNReal.tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (h x) bot_le

/-- Correctness of the actual implementation forces a crossing on a planted
epoch, for every fixed safe injective address assignment. -/
theorem implementation_planted_crossing {n w m a k cap : ℕ} [NeZero k] (I : Impl n w m a)
    (corr : I.Correct) (A : Fin n → BitVec w) (pre young : List (Request n w))
    (slots : List (Request n w × Option (Fin k))) (addr : Fin k ↪ Fin n)
    (safe : ∀ j, ∀ r∈slots.map Prod.fst++young, ¬(r.op.kind=.write ∧ r.op.addr=addr j))
    (hit : ∀ j : Fin k, some j∈slots.map Prod.snd) (hw : 4≤w)
    (budget : ((m*w+cap*(a+w):ℕ):ℝ) ≤ (k:ℝ)*w/16) (mode : Mode := .pub) :
    let e := pre.length+slots.length+young.length
    (17/48:ENNReal) ≤ pexp (PMF.uniformOfFintype (Fin k → BitVec w)) (fun X =>
      pexp (PMF.uniformOfFintype (Fin k)) (fun j =>
        (I.traceDist A (pre++slots.map (plantRequest addr X)++young++[⟨mode,.read (addr j)⟩])).toOuterMeasure
          (epochCrossEvent e young.length slots.length cap))) := by
  classical
  let e := pre.length+slots.length+young.length
  let B : Unit → (Fin k ↪ Fin n) := fun _ => addr
  let F := seededRecovery (m:=m) (a:=a) pre young slots B mode
  obtain ⟨μ,law⟩ := seeded_epoch_law I A pre young slots B mode
  let seed := μ.map (fun z => ((),z))
  have eq (X : Fin k → BitVec w) (j : Fin k) (S : Set (BitVec w × ℕ × ℕ)) :
      seed.toOuterMeasure {z | (F.answer z X j,F.youngerEdges z X,F.directEdges z X j) ∈ S} =
      (I.exec A (pre++slots.map (plantRequest addr X)++young++[⟨mode,.read (addr j)⟩])).toOuterMeasure
        {r | (((r[e]?).map (·.answer)).getD 0,edgesE e young.length slots.length (traceOf r),
          edgesD e young.length slots.length (traceOf r)) ∈ S} := by
    have h := congrArg (fun d : PMF (BitVec w × ℕ × ℕ) => d.toOuterMeasure S) (law () X j)
    simp only [PMF.toOuterMeasure_map_apply] at h
    exact (PMF.toOuterMeasure_map_apply ..).trans h
  have ok : (2/3:ENNReal) ≤ recoveryMass seed (fun z X j => decide (F.answer z X j=X j)) := by
    rw [recovery_mean]; apply PlantedCrossing_mean_lower; intro X; apply PlantedCrossing_mean_lower; intro j
    simp only [decide_eq_true_eq]
    rw [show {z | F.answer z X j = X j} = {z | (F.answer z X j,F.youngerEdges z X,F.directEdges z X j) ∈ {o : BitVec w × ℕ × ℕ | o.1=X j}} from rfl,eq]
    refine (planted_read_correct I corr A pre young slots addr X j (safe j) (hit j) mode).trans ?_
    apply MeasureTheory.OuterMeasure.mono; intro r h
    change ((r[e]?).map (·.answer)).getD 0 = X j
    change (r[(pre++slots.map (plantRequest addr X)++young).length]?).map (·.answer)=some (X j) at h
    simp only [List.length_append,List.length_map] at h
    rw [show (r[e]?).map (·.answer)=some (X j) from h]; rfl
  have crossing := planted_crossing_probability F seed hw budget ok
  rw [recovery_mean] at crossing
  refine crossing.trans_eq ?_
  congr 1; funext X; congr 1; funext j
  simp only [decide_eq_true_eq]
  let S : Set (BitVec w × ℕ × ℕ) := {o | cap<o.2.1 ∨ 0<o.2.2}
  refine (eq X j S).trans ?_
  unfold Impl.exec Impl.traceDist
  rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]
  rfl

/-- Statistical clause of mission Lemma 4.1, with C=256, c=1/4 and
η=1/(256(lam+1)). No upper bound on client memory is needed here. -/
theorem lemma_4_1_statistical {n w m a N : ℕ} [NeZero n] (wl : Workload)
    {lam p : ℝ} (hlam : 0<lam) (hn : 16≤n) (hw : Nat.clog 2 n≤w)
    (ha : (a:ℝ)≤lam*w) (hp : 0<p) (hp1 : p≤1/2) (hor : 4*(n:ℝ)/p≤N)
    (I : Impl n w m a) (corr : I.Correct) (priv : StatPrivate wl.leak I (N+2) (1/16))
    (A : Fin n → BitVec w) (s ℓ : ℕ) (low : ell0 256 m p ≤ ℓ) (fit : s+ℓ≤omegaW n p) :
    ENNReal.ofReal (1/4) ≤ refExp I A wl p N (fun e _ res => (edgesD e s ℓ (traceOf res):ENNReal)) +
      refExp I A wl p N (fun e _ res => (edgesE e s ℓ (traceOf res):ENNReal)) /
        ENNReal.ofReal ((1/(256*(lam+1)))*p*ℓ) := by
  classical
  let ω := omegaW n p
  let r := (1/(256*(lam+1)))*p*ℓ
  let k := ⌊p*ℓ/4⌋₊
  obtain ⟨large,kpos,w4,budget⟩ := epoch_packet_budget hp hlam hn hw ha low
  letI : NeZero k := ⟨kpos.ne'⟩
  have lpos : (0:ℝ)<ℓ := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le h]
  apply reference_edges_of_eligible_crossing I A wl hp (by linarith) (by positivity) hor fit large
  intro e he u hu good enough
  have ue := iid_length _ _ _ hu
  have ee := Finset.mem_Icc.mp he
  have floorW : (ω:ℝ)≤n/(128*p) := Nat.floor_le (by positivity)
  have half : 2*ω≤N := by
    apply Nat.cast_le (α:=ℝ) |>.mp; push_cast; apply (le_of_mul_le_mul_right · hp)
    have h := (div_le_iff₀ hp).mp hor
    have g := (le_div_iff₀ (by positivity)).mp floorW
    nlinarith [mul_nonneg (Nat.cast_nonneg ω : (0:ℝ)≤_) hp.le]
  change (N+1)/2 ≤ e ∧ e≤N-1 at ee
  have span : s+ℓ≤e := by change s+ℓ≤ω at fit; omega
  obtain ⟨hk,slots,layout,allow,hit⟩ := eligible_epoch_planting wl hp fit u hu good enough
  let S := safeSet ω u
  have pos : S.Nonempty := Finset.card_pos.mp (kpos.trans_le hk)
  letI : NeZero S.card := ⟨(Finset.card_pos.mpr pos).ne'⟩
  obtain ⟨B,mem,marginal⟩ := planted_reference_marginal (k:=k) ω e u S rfl pos hk
  let pre := u.take (e-s-ℓ)
  let young := (u.drop (e-s-ℓ)).drop ℓ
  have splitU : pre++slots.map Prod.fst++young=u := by
    rw [layout,List.append_assoc,List.take_append_drop,List.take_append_drop]
  have yp : young.length=s := by simp only [young,List.length_drop,ue]; omega
  have sp : slots.length=ℓ := by
    have eq := congrArg List.length layout
    simp only [List.length_map,List.length_take,List.length_drop,ue] at eq; omega
  have ep : pre.length+slots.length+young.length=e := by
    simpa only [List.length_append,List.length_map,ue] using congrArg List.length splitU
  let sh := PMF.uniformOfFintype (Fin S.card)
  let msg := PMF.uniformOfFintype (Fin k → BitVec w)
  let query := PMF.uniformOfFintype (Fin k)
  have planted (t : Fin S.card) := implementation_planted_crossing I corr A pre young slots (B t)
    (fun j => safe_suffix (ω:=ω) pre (slots.map Prod.fst++young) (B t j) (by simp only [List.length_append,List.length_map,sp,yp]; omega)
      (by rw [← List.append_assoc,splitU]; exact mem t j)) hit w4 budget
  have H := statistical_reference_crossing (ω:=ω) (e:=e) (s:=s) (ℓ:=ℓ) (cap:=⌊r⌋₊) wl.leak I A pre young slots B sh msg query
    allow priv (by omega) (fun j => by rw [splitU]; exact marginal j) (by
      let f (X : Fin k → BitVec w) (j : Fin k) (t : Fin S.card) :=
        (I.traceDist A (pre++slots.map (plantRequest (B t) X)++young++[⟨.pub,.read (B t j)⟩])).toOuterMeasure
          (epochCrossEvent e s ℓ ⌊r⌋₊)
      change _ ≤ pexp msg (fun X => pexp query (fun j => pexp sh (f X j)))
      have comm (X : Fin k → BitVec w) := PlantedCrossing_swapMean query sh (f X)
      simp_rw [comm]
      rw [PlantedCrossing_swapMean msg sh (fun X t => pexp query (fun j => f X j t))]
      apply PlantedCrossing_mean_lower; intro t
      simpa only [f,show pre.length+ℓ+s=e by omega,yp,sp] using planted t)
  simpa only [splitU] using H

end MixedORAM.PublicRead
end
end

/- ComputationalEpoch -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead
private theorem ComputationalEpoch_expBind {α β : Type} (p : PMF α) (q : α → PMF β) (f : β → ENNReal) :
    pexp (p.bind q) f = pexp p (fun x => pexp (q x) f) := by
  unfold pexp
  simp_rw [PMF.bind_apply,← ENNReal.tsum_mul_right,mul_assoc]
  rw [ENNReal.tsum_comm]; simp_rw [ENNReal.tsum_mul_left]
private theorem ComputationalEpoch_expMap {α β : Type} (p : PMF α) (g : α → β) (f : β → ENNReal) :
    pexp (p.map g) f = pexp p (fun x => f (g x)) := by
  classical
  unfold PMF.map
  rw [ComputationalEpoch_expBind]
  unfold pexp; congr 1; funext x
  simp [PMF.pure_apply,ite_mul]
private theorem ComputationalEpoch_pexp_const {α : Type} (P : PMF α) (k : ENNReal) : pexp P (fun _ => k) = k := by
  simp [pexp,ENNReal.tsum_mul_right,PMF.tsum_coe]

private theorem ComputationalEpoch_monoE {α : Type} (d : PMF α) {f g : α → ENNReal} (h : ∀ x, f x≤g x) :
    pexp d f ≤ pexp d g := ENNReal.tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (h x) bot_le

/-- A fixed epoch test transferred with additive loss 1/16 plus the
overflow probability on the reference input. -/
def CrossingTransfer {n w m a : ℕ} (leak : LeakKind) (I : Impl n w m a) (A : Fin n → BitVec w)
    (N s ℓ cap cut : ℕ) : Prop :=
  ∀ e∈endpoints N, ∀ u v : List (Request n w), Comparable leak u v → u.length≤N+2 → v.length≤N+2 →
    (I.traceDist A u).toOuterMeasure (epochCrossEvent e s ℓ cap) ≤
      (I.traceDist A v).toOuterMeasure (epochCrossEvent e s ℓ cap) + (1/16:ENNReal) +
        (I.traceDist A v).toOuterMeasure {tr | cut<symProbes (flatTrace tr)}

private theorem crossing_exec {n w m a : ℕ} (I : Impl n w m a) (A : Fin n → BitVec w)
    (u : List (Request n w)) (e s ℓ cap : ℕ) :
    (I.traceDist A u).toOuterMeasure (epochCrossEvent e s ℓ cap) =
    pexp (I.exec A u) (fun res => if cap < edgesE e s ℓ (traceOf res) ∨ 0 < edgesD e s ℓ (traceOf res)
      then 1 else 0) := by
  classical
  let S : Set (List (StepRecord a w)) := {res | cap < edgesE e s ℓ (traceOf res) ∨ 0 < edgesD e s ℓ (traceOf res)}
  have same : (I.traceDist A u).toOuterMeasure (epochCrossEvent e s ℓ cap) = (I.exec A u).toOuterMeasure S := by
    unfold Impl.traceDist Impl.exec; rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]; rfl
  rw [same,PMF.toOuterMeasure_apply]; unfold pexp
  apply tsum_congr; intro res
  by_cases h : res ∈ S
  · rw [Set.indicator_of_mem h]
    change cap < edgesE e s ℓ (traceOf res) ∨ 0 < edgesD e s ℓ (traceOf res) at h
    simp only [if_pos h,mul_one]
  · rw [Set.indicator_of_notMem h]
    change ¬(cap < edgesE e s ℓ (traceOf res) ∨ 0 < edgesD e s ℓ (traceOf res)) at h
    simp only [if_neg h,mul_zero]

theorem private_reference_crossing_with_loss {n w m a k N ω e s ℓ cap cut : ℕ} {T : Type}
    (leak : LeakKind) (I : Impl n w m a) (A : Fin n → BitVec w)
    (pre young : List (Request n w)) (slots : List (Request n w × Option (Fin k)))
    (B : T → (Fin k ↪ Fin n)) (shift : PMF T) (msg : PMF (Fin k → BitVec w)) (query : PMF (Fin k))
    (admissible : ∀ r∈slots, admissibleSlot leak r) (priv : CrossingTransfer leak I A N s ℓ cap cut) (he : e∈endpoints N)
    (len : pre.length+slots.length+young.length+1≤N+2)
    (marginal : ∀ j, shift.map (fun t => [(⟨.pub,.read (B t j)⟩ : Request n w)]) =
      refTerm ω e (pre ++ slots.map Prod.fst ++ young))
    (planted : (17/48:ENNReal) ≤ pexp msg (fun X => pexp query (fun j => pexp shift (fun t =>
      (I.traceDist A (pre ++ slots.map (plantRequest (B t) X) ++ young ++ [⟨.pub,.read (B t j)⟩])).toOuterMeasure
        (epochCrossEvent e s ℓ cap))))) :
    ENNReal.ofReal (7/24) ≤ pexp (refTerm ω e (pre ++ slots.map Prod.fst ++ young)) (fun tail =>
      pexp (I.exec A (pre ++ slots.map Prod.fst ++ young ++ tail)) (fun res =>
        if cap < edgesE e s ℓ (traceOf res) ∨ 0 < edgesD e s ℓ (traceOf res) then 1 else 0)) + pexp (refTerm ω e (pre++slots.map Prod.fst++young)) (fun tail =>
        (I.traceDist A (pre++slots.map Prod.fst++young++tail)).toOuterMeasure {tr | cut<symProbes (flatTrace tr)}) := by
  let u := pre++slots.map Prod.fst++young
  let E := epochCrossEvent (a:=a) e s ℓ cap
  let O : Set (Trace a) := {tr | cut<symProbes (flatTrace tr)}
  let F (tail : List (Request n w)) := (I.traceDist A (u++tail)).toOuterMeasure E
  let G (tail : List (Request n w)) := (I.traceDist A (u++tail)).toOuterMeasure O
  let R := pexp (refTerm ω e u) F + pexp (refTerm ω e u) G + (1/16:ENNReal)
  have h : (17/48:ENNReal)≤R := by
    refine planted.trans ?_
    rw [← ComputationalEpoch_pexp_const msg R]; apply ComputationalEpoch_monoE; intro X
    rw [← ComputationalEpoch_pexp_const query R]; apply ComputationalEpoch_monoE; intro j
    let term (t : T) : List (Request n w) := [⟨.pub,.read (B t j)⟩]
    calc
      _ ≤ pexp shift (fun t => F (term t) + G (term t) + (1/16:ENNReal)) := by
        apply ComputationalEpoch_monoE; intro t
        have cmp := planted_comparable leak pre young slots (B t) X (B t j) admissible
        have h' := priv e he _ _ cmp (by simpa only [List.length_append,List.length_map,List.length_cons,List.length_nil] using len)
          (by simpa only [List.length_append,List.length_map,List.length_cons,List.length_nil] using len)
        exact h'.trans_eq (by dsimp [F,G,term,u,E,O]; ac_rfl)
      _ = R := by
        dsimp only [R]; rw [← marginal j,ComputationalEpoch_expMap,ComputationalEpoch_expMap]
        simp only [pexp,mul_add,ENNReal.tsum_add,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul,term]
  dsimp only [R,F,G,E,O,u] at h
  simp_rw [crossing_exec] at h
  have eq : (7/24:ℝ) = 17/48 - 1/16 := by norm_num
  rw [eq,ENNReal.ofReal_sub _ (by norm_num)]
  apply tsub_le_iff_right.mpr
  simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<48),ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<16),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_one] using h

private theorem ComputationalEpoch_swapMean {α β : Type} (p : PMF α) (q : PMF β) (f : α → β → ENNReal) :
    pexp p (fun x => pexp q (f x)) = pexp q (fun y => pexp p (fun x => f x y)) := by
  unfold pexp
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_left_comm]

private theorem ComputationalEpoch_mean_lower {α : Type} (p : PMF α) (f : α → ENNReal) (c : ENNReal)
    (h : ∀ x, c≤f x) : c≤pexp p f := by
  calc
    c = ∑' x, p x * c := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
    _ ≤ _ := ENNReal.tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (h x) bot_le

theorem epoch_bound_of_crossing_transfer {n w m a N : ℕ} [NeZero n] (wl : Workload)
    {lam p : ℝ} (hlam : 0<lam) (hn : 16≤n) (hw : Nat.clog 2 n≤w)
    (ha : (a:ℝ)≤lam*w) (hp : 0<p) (hp1 : p≤1/2) (hor : 4*(n:ℝ)/p≤N)
    (I : Impl n w m a) (corr : I.Correct) 
    (A : Fin n → BitVec w) (s ℓ : ℕ) (low : ell0 256 m p ≤ ℓ) (fit : s+ℓ≤omegaW n p) (cut : ℕ)
    (priv : CrossingTransfer wl.leak I A N s ℓ ⌊1/(256*(lam+1))*p*ℓ⌋₊ cut) :
    ENNReal.ofReal (1/4) ≤ refExp I A wl p N (fun e _ res => (edgesD e s ℓ (traceOf res):ENNReal)) +
      refExp I A wl p N (fun e _ res => (edgesE e s ℓ (traceOf res):ENNReal)) /
        ENNReal.ofReal ((1/(256*(lam+1)))*p*ℓ) + referenceInputMean I A wl p N (fun v =>
        (I.traceDist A v).toOuterMeasure {tr | cut<symProbes (flatTrace tr)}) := by
  classical
  let ω := omegaW n p
  let r := (1/(256*(lam+1)))*p*ℓ
  let k := ⌊p*ℓ/4⌋₊
  obtain ⟨large,kpos,w4,budget⟩ := epoch_packet_budget hp hlam hn hw ha low
  letI : NeZero k := ⟨kpos.ne'⟩
  have lpos : (0:ℝ)<ℓ := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le h]
  apply reference_edges_with_input_loss I A wl hp (by linarith) (by positivity) hor fit large _
  intro e he u hu good enough
  have ue := iid_length _ _ _ hu
  have ee := Finset.mem_Icc.mp he
  have floorW : (ω:ℝ)≤n/(128*p) := Nat.floor_le (by positivity)
  have half : 2*ω≤N := by
    apply Nat.cast_le (α:=ℝ) |>.mp; push_cast; apply (le_of_mul_le_mul_right · hp)
    have h := (div_le_iff₀ hp).mp hor
    have g := (le_div_iff₀ (by positivity)).mp floorW
    nlinarith [mul_nonneg (Nat.cast_nonneg ω : (0:ℝ)≤_) hp.le]
  change (N+1)/2 ≤ e ∧ e≤N-1 at ee
  have span : s+ℓ≤e := by change s+ℓ≤ω at fit; omega
  obtain ⟨hk,slots,layout,allow,hit⟩ := eligible_epoch_planting wl hp fit u hu good enough
  let S := safeSet ω u
  have pos : S.Nonempty := Finset.card_pos.mp (kpos.trans_le hk)
  letI : NeZero S.card := ⟨(Finset.card_pos.mpr pos).ne'⟩
  obtain ⟨B,mem,marginal⟩ := planted_reference_marginal (k:=k) ω e u S rfl pos hk
  let pre := u.take (e-s-ℓ)
  let young := (u.drop (e-s-ℓ)).drop ℓ
  have splitU : pre++slots.map Prod.fst++young=u := by
    rw [layout,List.append_assoc,List.take_append_drop,List.take_append_drop]
  have yp : young.length=s := by simp only [young,List.length_drop,ue]; omega
  have sp : slots.length=ℓ := by
    have eq := congrArg List.length layout
    simp only [List.length_map,List.length_take,List.length_drop,ue] at eq; omega
  have ep : pre.length+slots.length+young.length=e := by
    simpa only [List.length_append,List.length_map,ue] using congrArg List.length splitU
  let sh := PMF.uniformOfFintype (Fin S.card)
  let msg := PMF.uniformOfFintype (Fin k → BitVec w)
  let query := PMF.uniformOfFintype (Fin k)
  have planted (t : Fin S.card) := implementation_planted_crossing I corr A pre young slots (B t)
    (fun j => safe_suffix (ω:=ω) pre (slots.map Prod.fst++young) (B t j) (by simp only [List.length_append,List.length_map,sp,yp]; omega)
      (by rw [← List.append_assoc,splitU]; exact mem t j)) hit w4 budget
  have H := private_reference_crossing_with_loss (ω:=ω) (e:=e) (s:=s) (ℓ:=ℓ) (cap:=⌊r⌋₊) wl.leak I A pre young slots B sh msg query
    allow priv he (by omega) (fun j => by rw [splitU]; exact marginal j) (by
      let f (X : Fin k → BitVec w) (j : Fin k) (t : Fin S.card) :=
        (I.traceDist A (pre++slots.map (plantRequest (B t) X)++young++[⟨.pub,.read (B t j)⟩])).toOuterMeasure
          (epochCrossEvent e s ℓ ⌊r⌋₊)
      change _ ≤ pexp msg (fun X => pexp query (fun j => pexp sh (f X j)))
      have comm (X : Fin k → BitVec w) := ComputationalEpoch_swapMean query sh (f X)
      simp_rw [comm]
      rw [ComputationalEpoch_swapMean msg sh (fun X t => pexp query (fun j => f X j t))]
      apply ComputationalEpoch_mean_lower; intro t
      simpa only [f,show pre.length+ℓ+s=e by omega,yp,sp] using planted t)
  simpa only [splitU] using H

end MixedORAM.PublicRead
end
end

/- PublicReadMainReduction -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead
private theorem PublicReadMainReduction_expBind {α β : Type} (p : PMF α) (q : α → PMF β) (f : β → ENNReal) :
    pexp (p.bind q) f = pexp p (fun x => pexp (q x) f) := by
  unfold pexp
  simp_rw [PMF.bind_apply,← ENNReal.tsum_mul_right,mul_assoc]
  rw [ENNReal.tsum_comm]; simp_rw [ENNReal.tsum_mul_left]
private theorem PublicReadMainReduction_expMap {α β : Type} (p : PMF α) (g : α → β) (f : β → ENNReal) :
    pexp (p.map g) f = pexp p (fun x => f (g x)) := by
  classical
  unfold PMF.map
  rw [PublicReadMainReduction_expBind]
  unfold pexp; congr 1; funext x
  simp [PMF.pure_apply,ite_mul]
private theorem PublicReadMainReduction_pexp_const {α : Type} (P : PMF α) (k : ENNReal) : pexp P (fun _ => k) = k := by
  simp [pexp,ENNReal.tsum_mul_right,PMF.tsum_coe]

private theorem PublicReadMainReduction_private_count_mean {α : Type} (P : PMF α) (f : α → Bool) (N : ℕ) :
    pexp (iidList P N) (fun l => ((l.filter f).length : ENNReal)) =
    N * pexp P (fun x => if f x then 1 else 0) := by
  induction N with
  | zero => simp [iidList,pexp,PMF.pure_apply,ite_mul]
  | succ N ih =>
    rw [iidList,PublicReadMainReduction_expBind]; simp_rw [PublicReadMainReduction_expMap]
    have H (x : α) : pexp (iidList P N) (fun l => (((x::l).filter f).length : ENNReal)) =
        (if f x then 1 else 0) + N * pexp P (fun t => if f t then 1 else 0) := by
      cases h : f x
      · simpa [h] using ih
      · simp only [List.filter_cons,h,if_true,List.length_cons,Nat.cast_add,Nat.cast_one]
        unfold pexp at ih ⊢; simp only [mul_add,mul_one,ENNReal.tsum_add,PMF.tsum_coe]; rw [ih,add_comm]
    simp only [H]; unfold pexp; simp only [mul_add,ENNReal.tsum_add,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
    simp only [Nat.cast_succ,add_mul,one_mul]; ac_rfl

theorem worst_case_implies_average {n w m a : ℕ} [NeZero n] {I : Impl n w m a} {Q : ℝ}
    (budget : WorstCaseBudget I Q) (A₀ : Fin n → BitVec w) (wl : Workload) {p : ℝ}
    (hp : 0<p) (hp1 : p≤1) {N : ℕ} (hN : 0<N) :
    PiN I A₀ wl p N ≤ ENNReal.ofReal Q := by
  have pr : pexp (reqDist wl n w p) (fun x => if isPriv x then 1 else 0) = ENNReal.ofReal p := by
    unfold reqDist; rw [PublicReadMainReduction_expBind]
    have coinCase (x : Bool) :
        pexp ((PMF.uniformOfFintype (Fin n)).bind fun i =>
          (PMF.uniformOfFintype (BitVec w)).map fun v =>
          if x then (match wl with
            | .RW => (⟨.priv,.write i v⟩ : Request n w)
            | .RR => ⟨.priv,.read i⟩) else ⟨.pub,.read i⟩)
          (fun x => if isPriv x then 1 else 0) = if x then 1 else 0 := by
      rw [PublicReadMainReduction_expBind]; simp_rw [PublicReadMainReduction_expMap]
      cases x <;> cases wl <;> simp [isPriv,PublicReadMainReduction_pexp_const]
    calc
      _ = pexp (coin p) (fun x => if x then 1 else 0) := by
        apply congrArg (pexp (coin p)); funext x; cases wl <;> exact coinCase x
      _ = _ := by simp [pexp,coin,PMF.ofFintype_apply,min_eq_left hp1,max_eq_right hp.le,tsum_fintype,Fintype.sum_bool]
  unfold PiN workExec; rw [PublicReadMainReduction_expBind]; simp_rw [PublicReadMainReduction_expMap]
  apply (ENNReal.div_le_iff_le_mul (Or.inl (mul_ne_zero (ENNReal.ofReal_pos.mpr hp).ne' (by exact_mod_cast hN.ne'))) (Or.inl (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)))).mpr
  calc
    _ ≤ pexp (iidList (reqDist wl n w p) N) (fun u => ENNReal.ofReal Q * ((u.filter isPriv).length : ENNReal)) := by
      apply ENNReal.tsum_le_tsum; intro u; exact mul_le_mul_of_nonneg_left (budget _ u) bot_le
    _ = _ := by
      have actual := PublicReadMainReduction_private_count_mean (reqDist wl n w p) isPriv N
      rw [pr] at actual
      unfold pexp at actual ⊢
      simp_rw [mul_left_comm _ (ENNReal.ofReal Q),ENNReal.tsum_mul_left,actual]; ac_rfl
end MixedORAM.PublicRead
end
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead
def idle (n w m a : ℕ) : Impl n w m a where
  init _ := PMF.pure ([], fun _ => 0, 0)
  step _ _ := PMF.pure (.ret 0 0)

private theorem idle_from {n w m a : ℕ} (u : List (Request n w)) (s : Memory a w × ClientState m w) :
    (idle n w m a).runFrom u s = PMF.pure (List.replicate u.length (⟨[],0⟩ : StepRecord a w)) := by
  induction u generalizing s with
  | nil => rfl
  | cons r rs ih =>
    rcases s with ⟨M,s⟩
    change (PMF.pure _).bind _ = _
    rw [PMF.pure_bind]
    change ((idle n w m a).runFrom rs (M,0)).map (fun t => (⟨[],0⟩ : StepRecord a w)::t) = _
    rw [ih,PMF.pure_map]; simp [List.replicate_succ]
private theorem idle_run {n w m a : ℕ} (u : List (Request n w)) (A₀ : Fin n → BitVec w) :
    (idle n w m a).run A₀ u = PMF.pure ([], List.replicate u.length (⟨[],0⟩ : StepRecord a w)) := by
  unfold Impl.run
  change (PMF.pure _).bind _ = _
  rw [PMF.pure_bind,idle_from,PMF.pure_map]

theorem idle_probes {n w m a : ℕ} [NeZero n] (A₀ : Fin n → BitVec w) (wl : Workload)
    (p : ℝ) (N : ℕ) : expProbes (idle n w m a) A₀ wl p N=0 := by
  classical
  unfold expProbes pexp; simp_rw [idle_run]; simp [PMF.pure_apply,ite_mul,totalProbes]

open Classical in
def mask (A : Family) (valid : Params → Prop) : Family :=
  fun κ P => if valid P then A κ P else idle P.n P.w P.m P.a

theorem mask_privacy {k : LeakKind} {A : Family} (priv : CompPrivate k A)
    (valid : Params → Prop) : CompPrivate k (mask A valid) := by
  classical
  intro d π hπ S hS b hb D hD
  obtain ⟨_,cert⟩ := priv d π hπ S hS b hb D hD
  refine ⟨fun _ => abs_nonneg _,?_⟩
  intro c hc
  obtain ⟨κ₀,h⟩ := cert c hc
  refine ⟨κ₀,fun κ hκ => ?_⟩
  by_cases v : valid (π κ)
  · simpa only [accProb,mask,if_pos v] using h κ hκ
  · have len (ρ : Fin (S.coins κ) → Bool) :
        (S.gen κ ρ).u₁.length = (S.gen κ ρ).u₀.length := by
      have comp := (hS.2 κ ρ).2
      cases k <;> exact (by simpa [Comparable] using congrArg List.length comp.symm)
    have same : accProb (mask A valid) S D b κ true = accProb (mask A valid) S D b κ false := by
      unfold accProb; apply Finset.sum_congr rfl; intro ρ _
      simp only [mask,if_neg v,if_true,Bool.false_eq_true,if_false,Impl.traceDist,idle_run,len]
    dsimp only; rw [same,sub_self,abs_zero]; positivity
end MixedORAM.PublicRead
end
set_option autoImplicit false
namespace MixedORAM.PublicRead
/-- Invert the implicit public-read cost inequality with a constant uniform
in the probability, budget and array parameters. -/
theorem invert_public_budget {a : ℝ} (ha : 0<a) :
    ∃ c : ℝ, 0<c ∧ ∀ (n m : ℕ) (p Q R : ℝ), 0<p → p≤1/2 → 0≤Q → a≤R →
      a*Hn n m ≤ R*Real.logb 2 (2+Q/R+(1-p)/p) → c*Gp n m p Q ≤ R := by
  let t := 2/(a*Real.log 2)
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0<t := by dsimp [t]; positivity
  let B := 1 + |Real.logb 2 t| + a/2
  have hB : 1≤B := by dsimp [B]; linarith [abs_nonneg (Real.logb 2 t)]
  let c := a/(2*B)
  have hc : 0<c := by dsimp [c]; apply div_pos ha; linarith
  have ca : c≤a := (div_le_iff₀ (by linarith : 0<2*B)).mpr (by nlinarith)
  refine ⟨c,hc,?_⟩
  intro n m p Q R hp hhalf hQ hR bound
  let H := Hn n m
  have hH : 0<H := Real.logb_pos (by norm_num) (by have := div_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ _) (by positivity : 0≤(m:ℝ)+1); linarith)
  let u := H/R
  have rpos := ha.trans_le hR
  have hu : 0<u := div_pos hH rpos
  let D := 2+1/p+Q/H
  have hD : 2≤D := by dsimp [D]; linarith [div_nonneg hQ hH.le,one_div_pos.mpr hp]
  have logD : 1 ≤ Real.logb 2 D := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]; exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hD
  have frac : Q/R = Q/H*u := by dsimp [u]; field_simp
  have inner : 2+Q/R+(1-p)/p ≤ D*(1+u) := by
    rw [frac,sub_div,div_self hp.ne']; dsimp [D]; nlinarith [mul_nonneg hu.le (one_div_pos.mpr hp).le,div_nonneg hQ hH.le]
  have bu : a*u ≤ Real.logb 2 (2+Q/R+(1-p)/p) := by
    dsimp [u,H]; rw [← mul_div_assoc,div_le_iff₀ rpos]; linarith
  have lb := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by have := div_nonneg (by linarith : 0≤1-p) hp.le; have := div_nonneg hQ rpos.le; linarith : 0<2+Q/R+(1-p)/p) inner
  rw [Real.logb_mul (by linarith) (by linarith)] at lb
  have tangent : Real.logb 2 (1+u) ≤ |Real.logb 2 t| + a/2*(1+u) := by
    have pos := div_pos (by linarith : 0<1+u) ht
    have h := Real.log_le_sub_one_of_pos pos
    have eq : Real.logb 2 (1+u) = Real.logb 2 t + Real.log ((1+u)/t)/Real.log 2 := by
      rw [Real.log_div (by linarith) ht.ne',Real.logb,Real.logb]; ring
    rw [eq]
    have slope : ((1+u)/t)/Real.log 2 = a/2*(1+u) := by dsimp [t]; field_simp
    have := div_le_div_of_nonneg_right (h.trans (sub_le_self _ zero_le_one)) hl.le
    linarith [le_abs_self (Real.logb 2 t)]
  have key : a*u ≤ 2*B*Real.logb 2 D := by
    have extra : (|Real.logb 2 t|+a/2) ≤ (B-1)*Real.logb 2 D := by
      dsimp [B]; nlinarith [mul_nonneg (by positivity : 0 ≤ |Real.logb 2 t|+a/2) (sub_nonneg.mpr logD)]
    dsimp [B] at extra ⊢; nlinarith
  change c*max 1 (H/Real.logb 2 D) ≤ R
  rw [mul_max_of_nonneg _ _ hc.le]; apply max_le
  · simpa using ca.trans hR
  · rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
    change a/(2*B)*H ≤ _
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    have key' : a*H ≤ 2*B*Real.logb 2 D*R := by
      apply (div_le_iff₀ rpos).mp
      simpa only [mul_div_assoc] using key
    linarith
end MixedORAM.PublicRead
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead

theorem public_read_memory_slack {ε : ℝ} (n m : ℕ) [NeZero n] (h : (m:ℝ) ≤ (n:ℝ)^(1-ε)) :
    (m:ℝ)+1 ≤ 2*(n:ℝ)^(1-min ε 1) := by
  have hn : (1:ℝ)≤n := by exact_mod_cast (NeZero.pos n : 0<n)
  have h1 := Real.rpow_le_rpow_of_exponent_le hn (show 1-ε ≤ 1-min ε 1 by linarith [min_le_left ε 1])
  have h2 := Real.one_le_rpow hn (sub_nonneg.mpr (min_le_right ε 1))
  linarith

theorem public_read_budget_finish {n w m a N : ℕ} [NeZero n] {p Q c c' : ℝ}
    (hc : 0<c) (hp : 0<p) (half : p≤1/2) (size : 4*(n:ℝ)/p ≤ N) (hQ : 0<Q)
    (I : Impl n w m a) (A₀ : Fin n → BitVec w) (wl : Workload)
    (inv : ∀ (n m : ℕ) (p Q R : ℝ), 0<p → p≤1/2 → 0≤Q → c≤R →
      c*Hn n m ≤ R*Real.logb 2 (2+Q/R+(1-p)/p) → c'*Gp n m p Q ≤ R)
    (base : ENNReal.ofReal c ≤ RN I A₀ wl p N ∧
      (RN I A₀ wl p N = ⊤ ∨ PiN I A₀ wl p N = ⊤ ∨
      c*Hn n m ≤ (RN I A₀ wl p N).toReal * Real.logb 2
        (2+(PiN I A₀ wl p N).toReal/(RN I A₀ wl p N).toReal+(1-p)/p)))
    (budget : PiN I A₀ wl p N ≤ ENNReal.ofReal Q ∨ WorstCaseBudget I Q) :
    ENNReal.ofReal (c'*Gp n m p Q) ≤ RN I A₀ wl p N := by
  have hN : 0<N := by
    have hn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
    exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ)<4*(n:ℝ)/p) size)
  have bud := budget.elim id (fun h => worst_case_implies_average h A₀ wl hp (by linarith) hN)
  rcases base with ⟨lower,top|top|bound⟩
  · simp [top]
  · rw [top] at bud; exact (ENNReal.ofReal_ne_top (top_unique bud)).elim
  · by_cases htop : RN I A₀ wl p N = ⊤
    · simp [htop]
    have y := ENNReal.toReal_mono htop lower
    rw [ENNReal.toReal_ofReal hc.le] at y
    have q := ENNReal.toReal_le_of_le_ofReal hQ.le bud
    rw [← ENNReal.ofReal_toReal htop]
    apply ENNReal.ofReal_le_ofReal
    apply inv _ _ _ _ _ hp half hQ.le y
    refine bound.trans (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    apply Real.logb_le_logb_of_le (by norm_num)
    · have h := div_nonneg (by linarith : 0≤1-p) hp.le
      have h' := div_nonneg (ENNReal.toReal_nonneg (a:=PiN I A₀ wl p N)) (ENNReal.toReal_nonneg (a:=RN I A₀ wl p N))
      linarith
    · gcongr
theorem theorem_3_1_of_theorem_A_1 (appendix : ∀  (ε Cmem lam : ℝ) (hε : 0 < ε) (hC : 0 < Cmem) (hlam : 0 < lam) ,
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      (∀ (n w m a N : ℕ) [NeZero n] (p : ℝ),
        n₀ ≤ n → (m : ℝ) + 1 ≤ Cmem * (n : ℝ) ^ (1 - ε) → Nat.clog 2 n ≤ w →
        (a : ℝ) ≤ lam * w → 0 < p → p ≤ 1 / 2 → 4 * (n : ℝ) / p ≤ N →
        ∀ I : Impl n w m a, I.Correct →
          (∀ wl : Workload, StatPrivate wl.leak I (N + 2) (1 / 16) →
            ∀ A₀ : Fin n → BitVec w,
              ENNReal.ofReal c ≤ RN I A₀ wl p N ∧
                (RN I A₀ wl p N = ⊤ ∨ PiN I A₀ wl p N = ⊤ ∨
                  c * Hn n m ≤ (RN I A₀ wl p N).toReal * Real.logb 2
                    (2 + (PiN I A₀ wl p N).toReal / (RN I A₀ wl p N).toReal + (1 - p) / p))) ∧
          (∀ wl : Workload, StatPrivate .hid I (N + 2) (1 / 16) →
            ∀ A₀ : Fin n → BitVec w,
              ENNReal.ofReal c ≤ PiN I A₀ wl p N ∧
                (PiN I A₀ wl p N = ⊤ ∨ RN I A₀ wl p N = ⊤ ∨
                  c * Hn n m ≤ (PiN I A₀ wl p N).toReal * Real.logb 2
                    (3 + (1 - p) * (RN I A₀ wl p N).toReal / (p * (PiN I A₀ wl p N).toReal))))) ∧
      (∀ (wl : Workload) (k : LeakKind), (k = wl.leak ∨ k = .hid) → ∀ A : Family, CompPrivate k A →
        ∀ (d : ℕ) (Arr : (κ : ℕ) → (P : Params) → Fin P.n → BitVec P.w),
          (∃ e : ℕ, ∀ (κ : ℕ) (P : Params) [NeZero P.n], P.Within d κ → n₀ ≤ P.n →
            (P.m : ℝ) + 1 ≤ Cmem * (P.n : ℝ) ^ (1 - ε) → Nat.clog 2 P.n ≤ P.w →
            (P.a : ℝ) ≤ lam * P.w → 0 < P.p → P.p ≤ 1 / 2 → 4 * (P.n : ℝ) / P.p ≤ P.N →
              expProbes (A κ P) (Arr κ P) wl P.p P.N ≤ ((κ + 2 : ℕ) : ENNReal) ^ e) →
          ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ (P : Params) [NeZero P.n], P.Within d κ → n₀ ≤ P.n →
            (P.m : ℝ) + 1 ≤ Cmem * (P.n : ℝ) ^ (1 - ε) → Nat.clog 2 P.n ≤ P.w →
            (P.a : ℝ) ≤ lam * P.w → 0 < P.p → P.p ≤ 1 / 2 → 4 * (P.n : ℝ) / P.p ≤ P.N →
            (A κ P).Correct →
              let A₀ := Arr κ P;
                (ENNReal.ofReal c ≤ RN (A κ P) A₀ wl P.p P.N ∧
                  (RN (A κ P) A₀ wl P.p P.N = ⊤ ∨ PiN (A κ P) A₀ wl P.p P.N = ⊤ ∨
                    c * Hn P.n P.m ≤ (RN (A κ P) A₀ wl P.p P.N).toReal * Real.logb 2
                      (2 + (PiN (A κ P) A₀ wl P.p P.N).toReal / (RN (A κ P) A₀ wl P.p P.N).toReal +
                        (1 - P.p) / P.p))) ∧
                (k = .hid →
                  ENNReal.ofReal c ≤ PiN (A κ P) A₀ wl P.p P.N ∧
                    (PiN (A κ P) A₀ wl P.p P.N = ⊤ ∨ RN (A κ P) A₀ wl P.p P.N = ⊤ ∨
                      c * Hn P.n P.m ≤ (PiN (A κ P) A₀ wl P.p P.N).toReal * Real.logb 2
                        (3 + (1 - P.p) * (RN (A κ P) A₀ wl P.p P.N).toReal /
                          (P.p * (PiN (A κ P) A₀ wl P.p P.N).toReal)))))) (ε lam : ℝ) (hε : 0 < ε) (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      (∀ (wl : Workload) (n w m a N : ℕ) [NeZero n] (p Q : ℝ),
        n₀ ≤ n → (m : ℝ) ≤ (n : ℝ) ^ (1 - ε) → Nat.clog 2 n ≤ w → (a : ℝ) ≤ lam * w →
        0 < p → p ≤ 1 / 2 → 4 * (n : ℝ) / p ≤ N → 0 < Q →
        ∀ I : Impl n w m a, I.Correct → StatPrivate wl.leak I (N + 2) (1 / 16) →
          ∀ A₀ : Fin n → BitVec w,
            (PiN I A₀ wl p N ≤ ENNReal.ofReal Q ∨ WorstCaseBudget I Q) →
              ENNReal.ofReal (c * Gp n m p Q) ≤ RN I A₀ wl p N) ∧
      (∀ (wl : Workload) (A : Family), CompPrivate wl.leak A →
        ∀ (d : ℕ) (Arr : (κ : ℕ) → (P : Params) → Fin P.n → BitVec P.w),
          (∃ e : ℕ, ∀ (κ : ℕ) (P : Params) [NeZero P.n], P.Within d κ → n₀ ≤ P.n →
            (P.m : ℝ) ≤ (P.n : ℝ) ^ (1 - ε) → Nat.clog 2 P.n ≤ P.w → (P.a : ℝ) ≤ lam * P.w →
            0 < P.p → P.p ≤ 1 / 2 → 4 * (P.n : ℝ) / P.p ≤ P.N → 0 < P.Q →
              expProbes (A κ P) (Arr κ P) wl P.p P.N ≤ ((κ + 2 : ℕ) : ENNReal) ^ e) →
          ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ (P : Params) [NeZero P.n], P.Within d κ → n₀ ≤ P.n →
            (P.m : ℝ) ≤ (P.n : ℝ) ^ (1 - ε) → Nat.clog 2 P.n ≤ P.w → (P.a : ℝ) ≤ lam * P.w →
            0 < P.p → P.p ≤ 1 / 2 → 4 * (P.n : ℝ) / P.p ≤ P.N → 0 < P.Q →
            (A κ P).Correct →
              (PiN (A κ P) (Arr κ P) wl P.p P.N ≤ ENNReal.ofReal P.Q ∨
                  WorstCaseBudget (A κ P) P.Q) →
                ENNReal.ofReal (c * Gp P.n P.m P.p P.Q) ≤ RN (A κ P) (Arr κ P) wl P.p P.N) := by
  obtain ⟨a,ha,n₀,stat,comp⟩ := appendix (min ε 1) 2 lam (lt_min hε zero_lt_one) (by norm_num) hlam
  obtain ⟨c,hc,inv⟩ := invert_public_budget ha
  refine ⟨c,hc,n₀,?_,?_⟩
  · intro wl n w m addr N _ p Q nlarge mem word addrsize hp half horiz hQ I correct privacy A₀ budget
    have law := (stat n w m addr N p nlarge (public_read_memory_slack n m mem) word addrsize hp half horiz I correct).1 wl privacy A₀
    exact public_read_budget_finish ha hp half horiz hQ I A₀ wl inv law budget
  · classical
    intro wl A priv d Arr polynomial
    let ok (P : Params) := (P.m:ℝ) ≤ (P.n:ℝ)^(1-ε) ∧ 0<P.Q
    let A' := mask A ok
    obtain ⟨e,he⟩ := polynomial
    have small (κ : ℕ) (P : Params) [NeZero P.n] (win : P.Within d κ) (hn : n₀≤P.n)
        (_mem : (P.m:ℝ)+1≤2*(P.n:ℝ)^(1-min ε 1)) (word : Nat.clog 2 P.n≤P.w)
        (addr : (P.a:ℝ)≤lam*P.w) (hp : 0<P.p) (half : P.p≤1/2) (hor : 4*(P.n:ℝ)/P.p≤P.N) :
        expProbes (A' κ P) (Arr κ P) wl P.p P.N ≤ ((κ+2:ℕ):ENNReal)^e := by
      by_cases h : ok P
      · simpa only [A',mask,if_pos h] using he κ P win hn h.1 word addr hp half hor h.2
      · simp [A',mask,h,idle_probes]
    obtain ⟨κ₀,eventually⟩ := comp wl wl.leak (Or.inl rfl) A' (mask_privacy priv ok) d Arr ⟨e,small⟩
    refine ⟨κ₀,?_⟩
    intro κ hκ P _ win hn mem word addr hp half hor hQ correct budget
    have h : ok P := ⟨mem,hQ⟩
    have eq : A' κ P = A κ P := if_pos h
    have law := (eventually κ hκ P win hn (public_read_memory_slack P.n P.m mem) word addr hp half hor (eq.symm ▸ correct)).1
    rw [eq] at law
    exact public_read_budget_finish ha hp half hor hQ _ _ _ inv law budget

end MixedORAM.PublicRead

end
end

/- EpochToPublic -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead

/-- A single threshold handles both rounding errors in the epoch window,
uniformly in the private request probability. -/
theorem epoch_window_geometry {ε M C : ℝ} (hε : 0<ε) (hM : 0<M) (hC : 0<C) :
    ∃ L : ℝ, 0<L ∧ ∃ n₀ : ℕ, ∀ n m : ℕ, n₀≤n →
      (m:ℝ)+1 ≤ M*(n:ℝ)^(1-ε) → ∀ p : ℝ, 0<p → p≤1/2 →
      0<ell0 C m p ∧ 2*ell0 C m p ≤ omegaW n p ∧
      Hn n m ≤ L * Real.logb 2 (2+(omegaW n p:ℝ)/ell0 C m p) := by
  let D := 256*(C+1)
  have hd : 1 ≤ D := by dsimp [D]; linarith
  obtain ⟨t,ht⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop hε) (4*D*M)
  refine ⟨1+Real.logb 2 D,by have := Real.logb_nonneg (by norm_num : (1:ℝ)<2) hd; linarith,
    max 1 ⌈t⌉₊,?_⟩
  intro n m hn hm p hp half
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have ha := ht (n:ℝ) ((Nat.le_ceil t).trans (by exact_mod_cast (le_max_right 1 ⌈t⌉₊).trans hn))
  have eq : (n:ℝ)^ε*(n:ℝ)^(1-ε) = n := by rw [← Real.rpow_add hn']; ring_nf; simp
  have h1 := mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hn'.le (1-ε))
  rw [eq] at h1
  have h2 := mul_le_mul_of_nonneg_left hm (show 0≤4*D by positivity)
  have big : 4*D*((m:ℝ)+1) ≤ n := by linarith
  let b := ell0 C m p
  let ω := omegaW n p
  have bt : (b:ℝ) < C*((m:ℝ)+1)/p + 1 := Nat.ceil_lt_add_one (by positivity)
  have bp : 0<b := Nat.ceil_pos.mpr (by positivity)
  have wt : (n:ℝ)/(128*p) < (ω:ℝ)+1 := Nat.lt_floor_add_one _
  have hb : (b:ℝ)*p ≤ (C+1)*((m:ℝ)+1) := by
    have := (lt_div_iff₀ hp).mp (by linarith : (b:ℝ)-1<C*((m:ℝ)+1)/p)
    linarith
  have hw : (n:ℝ) ≤ 256*((ω:ℝ)*p) := by
    have hh := (div_lt_iff₀ (by positivity)).mp wt
    dsimp [D] at big; nlinarith [mul_nonneg hC.le (Nat.cast_nonneg m : (0:ℝ)≤_)]
  have hfit : 2*b ≤ ω := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast; apply (le_of_mul_le_mul_right · hp)
    dsimp [D] at big; linarith
  refine ⟨bp,hfit,?_⟩
  have ratio : (n:ℝ)/((m:ℝ)+1) ≤ D*((ω:ℝ)/b) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by exact_mod_cast bp)]
    apply (le_of_mul_le_mul_right · hp)
    have h := mul_le_mul_of_nonneg_left hb hn'.le
    have j := mul_le_mul_of_nonneg_right hw (show 0 ≤ (C+1)*((m:ℝ)+1) by positivity)
    dsimp [D]; linarith
  let z := 2+(ω:ℝ)/b
  have hz : 2 ≤ z := by exact le_add_of_nonneg_right (by positivity)
  have H : 1 ≤ Real.logb 2 z := by
    simpa using Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2) hz
  unfold Hn
  calc
    _ ≤ Real.logb 2 (D*z) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      dsimp [z]; linarith
    _ = Real.logb 2 D + Real.logb 2 z := Real.logb_mul (by linarith) (by linarith)
    _ ≤ _ := by
      change _ ≤ (1+Real.logb 2 D)*Real.logb 2 z
      nlinarith [mul_nonneg (Real.logb_nonneg (by norm_num : (1:ℝ)<2) hd) (sub_nonneg.mpr H)]

theorem epoch_perspective {x y z : ℝ} (hx : 0≤x) (hy : 0<y) (hyz : y≤z) :
    y*Real.logb 2 (2+x/y) ≤ z*Real.logb 2 (2+x/z) := by
  have hz := hy.trans_le hyz
  let t := y/z
  have ht : 0≤t := div_nonneg hy.le hz.le
  have ht1 : t≤1 := (div_le_one hz).mpr hyz
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show 2+x/y ∈ Set.Ioi (0:ℝ) by exact Set.mem_Ioi.mpr (show 0 < 2+x/y by positivity))
    (show (1:ℝ) ∈ Set.Ioi 0 by norm_num) ht (sub_nonneg.mpr ht1) (show t+(1-t)=1 by ring)
  simp only [smul_eq_mul,Real.log_one,mul_zero,add_zero,mul_one] at h
  have tt : t*(2+x/y)+(1-t) ≤ 2+x/z := by
    have eq : t*(2+x/y)+(1-t) = 1+t+x/z := by dsimp [t]; field_simp; ring
    linarith
  have pos : 0<t*(2+x/y)+(1-t) := by
    have htpos : 0<t := div_pos hy hz
    exact add_pos_of_pos_of_nonneg (mul_pos htpos (by positivity)) (sub_nonneg.mpr ht1)
  have j := h.trans (Real.log_le_log pos tt)
  dsimp [t] at j
  rw [div_mul_eq_mul_div,div_le_iff₀ hz,mul_comm (Real.log (2+x/z)) z] at j
  unfold Real.logb; rw [←mul_div_assoc,←mul_div_assoc]
  exact div_le_div_of_nonneg_right j (Real.log_nonneg (by norm_num))

/-- The epoch inequalities imply the public-read tradeoff with constants
uniform in the workload and all implementation parameters. -/
theorem public_tradeoff_of_epoch_bounds {ε M C c η : ℝ} (hε : 0<ε) (hM : 0<M)
    (hC : 0<C) (hc : 0<c) (hη : 0<η) :
    ∃ k : ℝ, 0<k ∧ ∃ n₀ : ℕ, ∀ (n w m a N : ℕ) [NeZero n]
      (I : Impl n w m a) (A : Fin n → BitVec w) (wl : Workload) (p : ℝ),
      n₀≤n → (m:ℝ)+1 ≤ M*(n:ℝ)^(1-ε) → 0<p → p≤1/2 → 4*(n:ℝ)/p ≤ N →
      (∀ s ℓ : ℕ, ell0 C m p≤ℓ → s+ℓ≤omegaW n p → ENNReal.ofReal c ≤
        refExp I A wl p N (fun e _ xs => (edgesD e s ℓ (traceOf xs) : ENNReal)) +
        refExp I A wl p N (fun e _ xs => (edgesE e s ℓ (traceOf xs) : ENNReal)) / ENNReal.ofReal (η*p*ℓ)) →
      let R := RN I A wl p N
      let P := PiN I A wl p N
      ENNReal.ofReal k ≤ R ∧ (R=⊤ ∨ P=⊤ ∨
        k*Hn n m ≤ R.toReal*Real.logb 2 (2+P.toReal/R.toReal+(1-p)/p)) := by
  obtain ⟨L,hL,n₀,geom⟩ := epoch_window_geometry hε hM hC
  obtain ⟨c₁,h₁,rest⟩ := reference_epoch_tradeoffs c η hc hη
  obtain ⟨_,_,grid⟩ := rest 1 zero_lt_one
  let k := min (c/3) (c₁/(3*L))
  refine ⟨k,lt_min (by positivity) (by positivity),n₀,?_⟩
  intro n w m a N _ I A wl p hn hm hp half hor localEpoch
  obtain ⟨hb,fit,H⟩ := geom n m hn hm p hp half
  let Y := refExp I A wl p N (fun e _ xs => (terminalProbes e xs : ENNReal))
  let R := RN I A wl p N
  let P := PiN I A wl p N
  let X := TN I A (reqDist wl n w p) N / ENNReal.ofReal p
  change ENNReal.ofReal k ≤ R ∧ (R=⊤ ∨ P=⊤ ∨ _)
  by_cases rt : R=⊤
  · exact ⟨rt ▸ le_top,Or.inl rt⟩
  have upper : Y ≤ ENNReal.ofReal 3 * R := (reference_terminal_le_public_cost I A wl hp half hor).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by norm_num)) bot_le)
  have finite := ENNReal.mul_ne_top (a:=ENNReal.ofReal 3) ENNReal.ofReal_ne_top rt
  have yt : Y≠⊤ := ne_top_of_le_ne_top finite upper
  obtain ⟨low,ineq,_⟩ := grid n w m a N (ell0 C m p) I A wl p hp half hor hb fit localEpoch
  have lower := ENNReal.toReal_mono yt low
  rw [ENNReal.toReal_ofReal hc.le] at lower
  change c ≤ Y.toReal at lower
  have u := ENNReal.toReal_mono finite upper
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)] at u
  have rpos : 0<R.toReal := by linarith
  constructor
  · rw [← ENNReal.ofReal_toReal rt]; exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (by linarith))
  right
  by_cases pt : P=⊤
  · exact Or.inl pt
  right
  have qr : 0<1-p := by linarith
  have split : X = (ENNReal.ofReal p*P+ENNReal.ofReal (1-p)*R)/ENNReal.ofReal p := by
    unfold X; rw [total_cost_decomposition I A wl hp (by linarith)]
  have fP := ENNReal.mul_ne_top (a:=ENNReal.ofReal p) ENNReal.ofReal_ne_top pt
  have fR := ENNReal.mul_ne_top (a:=ENNReal.ofReal (1-p)) ENNReal.ofReal_ne_top rt
  have xt : X≠⊤ := by rw [split]; exact ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨fP,fR⟩) (ENNReal.ofReal_pos.mpr hp).ne'
  have xr : X.toReal = P.toReal + (1-p)/p*R.toReal := by
    rw [split,ENNReal.toReal_div,ENNReal.toReal_add fP fR,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hp.le,ENNReal.toReal_ofReal qr.le]
    field_simp
  have bound := (ineq.resolve_left yt).resolve_left xt
  let h := Real.logb 2 (2+(omegaW n p:ℝ)/ell0 C m p)
  change c₁*h ≤ Y.toReal * Real.logb 2 (2+X.toReal/Y.toReal) at bound
  have hh : 0≤h := Real.logb_nonneg (by norm_num) (by have := div_nonneg (Nat.cast_nonneg (omegaW n p) : (0:ℝ)≤_) (Nat.cast_nonneg (ell0 C m p)); linarith)
  have logbound := epoch_perspective (x:=X.toReal) ENNReal.toReal_nonneg (hc.trans_le lower) u
  have mono : Real.logb 2 (2+X.toReal/(3*R.toReal)) ≤ Real.logb 2 (2+P.toReal/R.toReal+(1-p)/p) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have v : X.toReal/(3*R.toReal) ≤ X.toReal/R.toReal := by gcongr; linarith
    have eq : X.toReal/R.toReal = P.toReal/R.toReal+(1-p)/p := by rw [xr,add_div]; field_simp
    linarith
  have chain := (bound.trans logbound).trans (mul_le_mul_of_nonneg_left mono (by positivity))
  have kpos : 0≤k := (lt_min (by positivity) (by positivity) : 0<k).le
  have kl : k*(3*L)≤c₁ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have i := mul_le_mul_of_nonneg_left H kpos
  have j := mul_le_mul_of_nonneg_right kl hh
  change Hn n m ≤ L*h at H
  change k*Hn n m ≤ k*(L*h) at i
  change k*Hn n m ≤ R.toReal*_ 
  linarith

theorem theorem_3_1_of_lemma_4_1 (epoch : ∀  (ε Cmem lam : ℝ) (hε : 0 < ε) (hC : 0 < Cmem) (hlam : 0 < lam) ,
    ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∃ n₀ : ℕ,
      (∀ (wl : Workload) (n w m a N : ℕ) [NeZero n] (p : ℝ),
        n₀ ≤ n → (m : ℝ) + 1 ≤ Cmem * (n : ℝ) ^ (1 - ε) → Nat.clog 2 n ≤ w →
        (a : ℝ) ≤ lam * w → 0 < p → p ≤ 1 / 2 → 4 * (n : ℝ) / p ≤ N →
        ∀ I : Impl n w m a, I.Correct → StatPrivate wl.leak I (N + 2) (1 / 16) →
          ∀ (A₀ : Fin n → BitVec w) (s ℓ : ℕ), ell0 C m p ≤ ℓ → s + ℓ ≤ omegaW n p →
            ENNReal.ofReal c ≤
              refExp I A₀ wl p N (fun e _ res => (edgesD e s ℓ (traceOf res) : ENNReal)) +
                refExp I A₀ wl p N (fun e _ res => (edgesE e s ℓ (traceOf res) : ENNReal)) /
                  ENNReal.ofReal (η * p * ℓ)) ∧
      (∀ (wl : Workload) (A : Family), CompPrivate wl.leak A →
        ∀ (d : ℕ) (Arr : (κ : ℕ) → (P : Params) → Fin P.n → BitVec P.w),
          (∃ e : ℕ, ∀ (κ : ℕ) (P : Params) [NeZero P.n], P.Within d κ → n₀ ≤ P.n →
            (P.m : ℝ) + 1 ≤ Cmem * (P.n : ℝ) ^ (1 - ε) → Nat.clog 2 P.n ≤ P.w →
            (P.a : ℝ) ≤ lam * P.w → 0 < P.p → P.p ≤ 1 / 2 → 4 * (P.n : ℝ) / P.p ≤ P.N →
              expProbes (A κ P) (Arr κ P) wl P.p P.N ≤ ((κ + 2 : ℕ) : ENNReal) ^ e) →
          ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ (P : Params) [NeZero P.n], P.Within d κ → n₀ ≤ P.n →
            (P.m : ℝ) + 1 ≤ Cmem * (P.n : ℝ) ^ (1 - ε) → Nat.clog 2 P.n ≤ P.w →
            (P.a : ℝ) ≤ lam * P.w → 0 < P.p → P.p ≤ 1 / 2 → 4 * (P.n : ℝ) / P.p ≤ P.N →
            (A κ P).Correct →
              ∀ s ℓ : ℕ, ell0 C P.m P.p ≤ ℓ →
                s + ℓ ≤ omegaW P.n P.p →
                ENNReal.ofReal c ≤
                  refExp (A κ P) (Arr κ P) wl P.p P.N
                      (fun e _ res => (edgesD e s ℓ (traceOf res) : ENNReal)) +
                    refExp (A κ P) (Arr κ P) wl P.p P.N
                        (fun e _ res => (edgesE e s ℓ (traceOf res) : ENNReal)) /
                      ENNReal.ofReal (η * P.p * ℓ))) (ε lam : ℝ) (hε : 0 < ε) (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      (∀ (wl : Workload) (n w m a N : ℕ) [NeZero n] (p Q : ℝ),
        n₀ ≤ n → (m : ℝ) ≤ (n : ℝ) ^ (1 - ε) → Nat.clog 2 n ≤ w → (a : ℝ) ≤ lam * w →
        0 < p → p ≤ 1 / 2 → 4 * (n : ℝ) / p ≤ N → 0 < Q →
        ∀ I : Impl n w m a, I.Correct → StatPrivate wl.leak I (N + 2) (1 / 16) →
          ∀ A₀ : Fin n → BitVec w,
            (PiN I A₀ wl p N ≤ ENNReal.ofReal Q ∨ WorstCaseBudget I Q) →
              ENNReal.ofReal (c * Gp n m p Q) ≤ RN I A₀ wl p N) ∧
      (∀ (wl : Workload) (A : Family), CompPrivate wl.leak A →
        ∀ (d : ℕ) (Arr : (κ : ℕ) → (P : Params) → Fin P.n → BitVec P.w),
          (∃ e : ℕ, ∀ (κ : ℕ) (P : Params) [NeZero P.n], P.Within d κ → n₀ ≤ P.n →
            (P.m : ℝ) ≤ (P.n : ℝ) ^ (1 - ε) → Nat.clog 2 P.n ≤ P.w → (P.a : ℝ) ≤ lam * P.w →
            0 < P.p → P.p ≤ 1 / 2 → 4 * (P.n : ℝ) / P.p ≤ P.N → 0 < P.Q →
              expProbes (A κ P) (Arr κ P) wl P.p P.N ≤ ((κ + 2 : ℕ) : ENNReal) ^ e) →
          ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ (P : Params) [NeZero P.n], P.Within d κ → n₀ ≤ P.n →
            (P.m : ℝ) ≤ (P.n : ℝ) ^ (1 - ε) → Nat.clog 2 P.n ≤ P.w → (P.a : ℝ) ≤ lam * P.w →
            0 < P.p → P.p ≤ 1 / 2 → 4 * (P.n : ℝ) / P.p ≤ P.N → 0 < P.Q →
            (A κ P).Correct →
              (PiN (A κ P) (Arr κ P) wl P.p P.N ≤ ENNReal.ofReal P.Q ∨
                  WorstCaseBudget (A κ P) P.Q) →
                ENNReal.ofReal (c * Gp P.n P.m P.p P.Q) ≤ RN (A κ P) (Arr κ P) wl P.p P.N) := by
  obtain ⟨C,c,η,hC,hc,hη,n₁,stat,comp⟩ := epoch (min ε 1) 2 lam (lt_min hε zero_lt_one) (by norm_num) hlam
  obtain ⟨k,hk,n₂,trade⟩ := public_tradeoff_of_epoch_bounds (lt_min hε zero_lt_one) (by norm_num : (0:ℝ)<2) hC hc hη
  obtain ⟨k',hk',inv⟩ := invert_public_budget hk
  let n₀ := max n₁ n₂
  refine ⟨k',hk',n₀,?_,?_⟩
  · intro wl n w m a N _ p Q hn mem word addr hp half hor hQ I corr priv A budget
    have slack := public_read_memory_slack n m mem
    have ep := stat wl n w m a N p ((le_max_left _ _).trans hn) slack word addr hp half hor I corr priv A
    exact public_read_budget_finish hk hp half hor hQ I A wl inv
      (trade n w m a N I A wl p ((le_max_right _ _).trans hn) slack hp half hor ep) budget
  · classical
    intro wl A priv d Arr polynomial
    let ok (P : Params) := n₀≤P.n ∧ (P.m:ℝ)≤(P.n:ℝ)^(1-ε) ∧ 0<P.Q
    let B := mask A ok
    obtain ⟨e,he⟩ := polynomial
    have small (κ : ℕ) (P : Params) [NeZero P.n] (win : P.Within d κ) (_hn : n₁≤P.n)
        (_mem : (P.m:ℝ)+1≤2*(P.n:ℝ)^(1-min ε 1)) (word : Nat.clog 2 P.n≤P.w)
        (addr : (P.a:ℝ)≤lam*P.w) (hp : 0<P.p) (half : P.p≤1/2) (hor : 4*(P.n:ℝ)/P.p≤P.N) :
        expProbes (B κ P) (Arr κ P) wl P.p P.N ≤ ((κ+2:ℕ):ENNReal)^e := by
      by_cases h : ok P
      · simpa only [B,mask,if_pos h] using he κ P win h.1 h.2.1 word addr hp half hor h.2.2
      · simp [B,mask,h,idle_probes]
    obtain ⟨κ₀,eventually⟩ := comp wl B (mask_privacy priv ok) d Arr ⟨e,small⟩
    refine ⟨κ₀,?_⟩
    intro κ hκ P _ win hn mem word addr hp half hor hQ corr budget
    have h : ok P := ⟨hn,mem,hQ⟩
    have eq : B κ P = A κ P := if_pos h
    have slack := public_read_memory_slack P.n P.m mem
    have ep := eventually κ hκ P win ((le_max_left _ _).trans hn) slack word addr hp half hor (eq.symm ▸ corr)
    rw [eq] at ep
    exact public_read_budget_finish hk hp half hor hQ _ _ wl inv
      (trade _ _ _ _ _ _ _ wl _ ((le_max_right _ _).trans hn) slack hp half hor ep) budget

end MixedORAM.PublicRead
end
end

/- ComputationalEpochReduction -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead

/-- A circuit on the published padded trace encoding, with the empty auxiliary
string, that accepts precisely crossings or overflows. The gate bound and
input length are polynomial in the address width, request count and cutoff.
The event parameters are constants of this nonuniform circuit. -/
def PolynomialCrossingCircuits : Prop :=
  ∃ t : ℕ, ∀ a N b e s ℓ cap : ℕ, ∃ L : ℕ, ∃ C : KarpLiptonOM.Circuit L,
    L≤(a+N+b+4)^t ∧ C.gates.length≤(a+N+b+4)^t ∧ ∀ tr : Trace a, tr.2.length≤N+2 →
      (C.eval (LaconicBarrier.padIn L (encStr [] ++ encTrunc (truncTrace b (flatTrace tr))))=true ↔
        tr∈epochCrossEvent e s ℓ cap ∨ b<symProbes (flatTrace tr))

theorem lemma_4_1_of_crossing_circuits (circuits : PolynomialCrossingCircuits) : ∀  (ε Cmem lam : ℝ) (hε : 0 < ε) (hC : 0 < Cmem) (hlam : 0 < lam) ,
    ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∃ n₀ : ℕ,
      (∀ (wl : Workload) (n w m a N : ℕ) [NeZero n] (p : ℝ),
        n₀ ≤ n → (m : ℝ) + 1 ≤ Cmem * (n : ℝ) ^ (1 - ε) → Nat.clog 2 n ≤ w →
        (a : ℝ) ≤ lam * w → 0 < p → p ≤ 1 / 2 → 4 * (n : ℝ) / p ≤ N →
        ∀ I : Impl n w m a, I.Correct → StatPrivate wl.leak I (N + 2) (1 / 16) →
          ∀ (A₀ : Fin n → BitVec w) (s ℓ : ℕ), ell0 C m p ≤ ℓ → s + ℓ ≤ omegaW n p →
            ENNReal.ofReal c ≤
              refExp I A₀ wl p N (fun e _ res => (edgesD e s ℓ (traceOf res) : ENNReal)) +
                refExp I A₀ wl p N (fun e _ res => (edgesE e s ℓ (traceOf res) : ENNReal)) /
                  ENNReal.ofReal (η * p * ℓ)) ∧
      (∀ (wl : Workload) (A : Family), CompPrivate wl.leak A →
        ∀ (d : ℕ) (Arr : (κ : ℕ) → (P : Params) → Fin P.n → BitVec P.w),
          (∃ e : ℕ, ∀ (κ : ℕ) (P : Params) [NeZero P.n], P.Within d κ → n₀ ≤ P.n →
            (P.m : ℝ) + 1 ≤ Cmem * (P.n : ℝ) ^ (1 - ε) → Nat.clog 2 P.n ≤ P.w →
            (P.a : ℝ) ≤ lam * P.w → 0 < P.p → P.p ≤ 1 / 2 → 4 * (P.n : ℝ) / P.p ≤ P.N →
              expProbes (A κ P) (Arr κ P) wl P.p P.N ≤ ((κ + 2 : ℕ) : ENNReal) ^ e) →
          ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ (P : Params) [NeZero P.n], P.Within d κ → n₀ ≤ P.n →
            (P.m : ℝ) + 1 ≤ Cmem * (P.n : ℝ) ^ (1 - ε) → Nat.clog 2 P.n ≤ P.w →
            (P.a : ℝ) ≤ lam * P.w → 0 < P.p → P.p ≤ 1 / 2 → 4 * (P.n : ℝ) / P.p ≤ P.N →
            (A κ P).Correct →
              ∀ s ℓ : ℕ, ell0 C P.m P.p ≤ ℓ →
                s + ℓ ≤ omegaW P.n P.p →
                ENNReal.ofReal c ≤
                  refExp (A κ P) (Arr κ P) wl P.p P.N
                      (fun e _ res => (edgesD e s ℓ (traceOf res) : ENNReal)) +
                    refExp (A κ P) (Arr κ P) wl P.p P.N
                        (fun e _ res => (edgesE e s ℓ (traceOf res) : ENNReal)) /
                      ENNReal.ofReal (η * P.p * ℓ)) := by
  intro ε M lam hε hM hlam
  let η := 1/(256*(lam+1))
  refine ⟨256,1/8,η,by norm_num,by norm_num,by dsimp [η]; positivity,16,?_,?_⟩
  · intro wl n w m a N _ p hn mem hw ha hp half hor I corr priv A s ℓ low fit
    exact (ENNReal.ofReal_le_ofReal (by norm_num : (1/8:ℝ)≤1/4)).trans
      (lemma_4_1_statistical wl hlam hn hw ha hp half hor I corr priv A s ℓ low fit)
  · intro wl A priv d Arr poly
    obtain ⟨c,poly⟩ := poly
    obtain ⟨t,compiler⟩ := circuits
    let g := max d (8+c)
    let f := g+(g+3)*t
    obtain ⟨K,uniform⟩ := uniform_reference_event_transfer priv f (1/16) (by norm_num)
    refine ⟨K,?_⟩
    intro κ hκ P _ win hn mem hw ha hp half hor corr s ℓ low fit
    let b := 192*(κ+2)^c
    let cap := ⌊η*P.p*ℓ⌋₊
    have inc {i j : ℕ} (h : i≤j) : (κ+2)^i≤(κ+2)^j := Nat.pow_le_pow_right (by omega) h
    have dg : d≤g := le_max_left _ _
    have gf : g≤f := Nat.le_add_right _ _
    have bb : b ≤ (κ+2)^g := by
      have coeff : 192 ≤ (κ+2)^8 := (show 192≤2^8 by decide).trans (Nat.pow_le_pow_left (by omega) _)
      exact (Nat.mul_le_mul_right _ coeff).trans (by rw [← pow_add]; apply inc; exact le_max_right _ _)
    have win' : P.Within f κ := by
      have h := inc (dg.trans gf)
      have h' : ((κ+2:ℕ):ℝ)^d ≤ ((κ+2:ℕ):ℝ)^f := by exact_mod_cast h
      exact ⟨win.1.trans h,win.2.1.trans h,win.2.2.1.trans h,win.2.2.2.1.trans h,
        win.2.2.2.2.1.trans h,win.2.2.2.2.2.1.trans h',win.2.2.2.2.2.2.trans h'⟩
    have size : (P.a + P.N + b + 4)^t ≤ (κ+2)^f := by
      have aa := win.2.2.2.1.trans (inc dg)
      have nn := win.2.2.2.2.1.trans (inc dg)
      have h1 : 0<(κ+2)^g := by positivity
      have h8 : 8≤(κ+2)^3 := Nat.pow_le_pow_left (by omega : 2≤κ+2) 3
      have mult := Nat.mul_le_mul_left ((κ+2)^g) h8
      have base : P.a+P.N+b+4 ≤ (κ+2)^(g+3) := by rw [pow_add]; omega
      exact (Nat.pow_le_pow_left base t).trans (by rw [← pow_mul]; apply inc; dsimp [f]; omega)
    have transfer : CrossingTransfer wl.leak (A κ P) (Arr κ P) P.N s ℓ cap b := by
      intro e he u v comp hu hv
      obtain ⟨L,C,hL,hC,test⟩ := compiler P.a P.N b e s ℓ cap
      let x : InputPair P.n P.w := ⟨Arr κ P,u,v,[]⟩
      have H := uniform κ hκ P win' x comp hu hv (Nat.zero_le _) b L (bb.trans (inc gf))
        (hL.trans size) C (hC.trans size) (epochCrossEvent e s ℓ cap) (by
          intro tr hs; apply test
          rcases hs with h|h
          · exact (cutoff_trace_request_count _ _ _ _ h).le.trans hu
          · exact (cutoff_trace_request_count _ _ _ _ h).le.trans hv)
      simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<16),ENNReal.ofReal_one,ENNReal.ofReal_ofNat] using H
    have epoch := epoch_bound_of_crossing_transfer wl hlam hn hw ha hp half hor (A κ P) corr (Arr κ P)
      s ℓ low fit b transfer
    have Nlarge : 2≤P.N := by
      have h := (div_le_iff₀ hp).mp hor
      have h' := mul_le_mul_of_nonneg_left half (Nat.cast_nonneg P.N : (0:ℝ)≤_)
      have nn : (16:ℝ)≤P.n := by exact_mod_cast hn
      exact_mod_cast (by nlinarith : (2:ℝ)≤P.N)
    have overflow := reference_overflow_probability (A κ P) (Arr κ P) wl hp half Nlarge κ c
      (poly κ P win hn mem hw ha hp half hor)
    have lower := tsub_le_iff_right.mpr (epoch.trans (add_le_add le_rfl overflow))
    have constants : ENNReal.ofReal (1/8) ≤ ENNReal.ofReal (1/4)-ENNReal.ofReal (1/64) := by
      rw [← ENNReal.ofReal_sub _ (by norm_num)]
      apply ENNReal.ofReal_le_ofReal; norm_num
    exact constants.trans lower

/-- Both clauses and both private budgets of the public-read tradeoff follow
from the same polynomial crossing-circuit construction. -/
theorem theorem_3_1_of_crossing_circuits (circuits : PolynomialCrossingCircuits) (ε lam : ℝ) (hε : 0 < ε) (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      (∀ (wl : Workload) (n w m a N : ℕ) [NeZero n] (p Q : ℝ),
        n₀ ≤ n → (m : ℝ) ≤ (n : ℝ) ^ (1 - ε) → Nat.clog 2 n ≤ w → (a : ℝ) ≤ lam * w →
        0 < p → p ≤ 1 / 2 → 4 * (n : ℝ) / p ≤ N → 0 < Q →
        ∀ I : Impl n w m a, I.Correct → StatPrivate wl.leak I (N + 2) (1 / 16) →
          ∀ A₀ : Fin n → BitVec w,
            (PiN I A₀ wl p N ≤ ENNReal.ofReal Q ∨ WorstCaseBudget I Q) →
              ENNReal.ofReal (c * Gp n m p Q) ≤ RN I A₀ wl p N) ∧
      (∀ (wl : Workload) (A : Family), CompPrivate wl.leak A →
        ∀ (d : ℕ) (Arr : (κ : ℕ) → (P : Params) → Fin P.n → BitVec P.w),
          (∃ e : ℕ, ∀ (κ : ℕ) (P : Params) [NeZero P.n], P.Within d κ → n₀ ≤ P.n →
            (P.m : ℝ) ≤ (P.n : ℝ) ^ (1 - ε) → Nat.clog 2 P.n ≤ P.w → (P.a : ℝ) ≤ lam * P.w →
            0 < P.p → P.p ≤ 1 / 2 → 4 * (P.n : ℝ) / P.p ≤ P.N → 0 < P.Q →
              expProbes (A κ P) (Arr κ P) wl P.p P.N ≤ ((κ + 2 : ℕ) : ENNReal) ^ e) →
          ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ (P : Params) [NeZero P.n], P.Within d κ → n₀ ≤ P.n →
            (P.m : ℝ) ≤ (P.n : ℝ) ^ (1 - ε) → Nat.clog 2 P.n ≤ P.w → (P.a : ℝ) ≤ lam * P.w →
            0 < P.p → P.p ≤ 1 / 2 → 4 * (P.n : ℝ) / P.p ≤ P.N → 0 < P.Q →
            (A κ P).Correct →
              (PiN (A κ P) (Arr κ P) wl P.p P.N ≤ ENNReal.ofReal P.Q ∨
                  WorstCaseBudget (A κ P) P.Q) →
                ENNReal.ofReal (c * Gp P.n P.m P.p P.Q) ≤ RN (A κ P) (Arr κ P) wl P.p P.N) :=
  theorem_3_1_of_lemma_4_1 (lemma_4_1_of_crossing_circuits circuits) ε lam hε hlam

end MixedORAM.PublicRead
end
end

/- CrossingComplete -/
section
set_option autoImplicit false
namespace MixedORAM.PublicRead.CrossingCircuit
open KarpLiptonOM

def countCost (a n : ℕ) :=
  let m := n*(a+3)
  let d := 5+n*(6+10*a+n*(5+10*a))
  let k := m*(n+3*featureCost n+1)+(m+3*d+1)+1
  n*(n+3*k+1)+(n+3*(5*(n+1)^2+1)+1)+1

def eventCost (a n : ℕ) := pairCost n 2 (pairCost n (countCost a n) (countCost a n))

theorem build_fixed_event (a n e s ℓ cap : ℕ) : Builds n (eventCost a n) (fixedEvent a e s ℓ cap) := by
  have count (t : ℕ) (dst : ℕ → Bool) :=
    fixed_count_circuit a n t (featureCost n) (fun x => decide (inEpoch e s ℓ x)) dst
      (feature_bit_circuit a n _ dst)
  exact builds_or (builds_wire n 1) (builds_or (count cap (fun y => decide (inYounger e s y))) (count 0 (fun y => decide (e ≤ y))))

private theorem width_poly : Poly eventWidth :=
  (poly_plus (poly_plus (poly_times (poly_plus poly_a (poly_const 2)) poly_b) poly_N) (poly_const 6))

private theorem event_poly : Poly (fun a N b => eventCost a (eventWidth a N b)) := by
  let w := eventWidth
  have W : Poly w := width_poly
  have Cl : Poly (fun a N b => classCost (w a N b)) := by
    unfold classCost; simp only [pow_two]
    exact (poly_plus (poly_plus (poly_times W (poly_plus (poly_plus W (poly_times (poly_const 3) (poly_plus (poly_times (poly_times (poly_plus W (poly_const 1)) (poly_plus W (poly_const 2))) (poly_const 8)) (poly_const 1)))) (poly_const 1))) (poly_plus (poly_plus W (poly_times (poly_const 3) (poly_plus (poly_times (poly_const 5) (poly_times (poly_plus W (poly_const 1)) (poly_plus W (poly_const 1)))) (poly_const 1)))) (poly_const 1))) (poly_const 1))
  have M : Poly (fun a N b => markCost (w a N b)) := by
    exact (poly_plus (poly_plus (poly_plus (poly_times (poly_const 2) W) (poly_times (poly_const 3) (poly_const 2))) (poly_times (poly_const 3) Cl)) (poly_const 32))
  have F : Poly (fun a N b => featureCost (w a N b)) := by
    exact (poly_plus (poly_plus (poly_plus (poly_times (poly_const 2) W) (poly_times (poly_const 3) (poly_plus (poly_times (poly_const 2) W) (poly_const 2)))) (poly_times (poly_const 3) (poly_plus (poly_plus (poly_plus (poly_times (poly_const 2) W) (poly_times (poly_const 3) (poly_const 2))) (poly_times (poly_const 3) M)) (poly_const 32)))) (poly_const 32))
  have m : Poly (fun a N b => w a N b*(a+3)) := by
    exact (poly_times W (poly_plus poly_a (poly_const 3)))
  have d : Poly (fun a N b => 5+w a N b*(6+10*a+w a N b*(5+10*a))) := by
    exact (poly_plus (poly_const 5) (poly_times W (poly_plus (poly_plus (poly_const 6) (poly_times (poly_const 10) poly_a)) (poly_times W (poly_plus (poly_const 5) (poly_times (poly_const 10) poly_a))))))
  have C : Poly (fun a N b => countCost a (w a N b)) := by
    unfold countCost; simp only [pow_two]
    exact (poly_plus (poly_plus (poly_times W (poly_plus (poly_plus W (poly_times (poly_const 3) (poly_plus (poly_plus (poly_times m (poly_plus (poly_plus W (poly_times (poly_const 3) F)) (poly_const 1))) (poly_plus (poly_plus m (poly_times (poly_const 3) d)) (poly_const 1))) (poly_const 1)))) (poly_const 1))) (poly_plus (poly_plus W (poly_times (poly_const 3) (poly_plus (poly_times (poly_const 5) (poly_times (poly_plus W (poly_const 1)) (poly_plus W (poly_const 1)))) (poly_const 1)))) (poly_const 1))) (poly_const 1))
  exact (poly_plus (poly_plus (poly_plus (poly_times (poly_const 2) W) (poly_times (poly_const 3) (poly_const 2))) (poly_times (poly_const 3) (poly_plus (poly_plus (poly_plus (poly_times (poly_const 2) W) (poly_times (poly_const 3) C)) (poly_times (poly_const 3) C)) (poly_const 32)))) (poly_const 32))

/-- Polynomial distinguisher for the exact padded mission event. -/
theorem polynomial_crossing_circuits : PolynomialCrossingCircuits := by
  obtain ⟨t,bound⟩ := poly_plus width_poly event_poly
  refine ⟨t,?_⟩; intro a N b e s ℓ cap
  let L := eventWidth a N b
  obtain ⟨C,size,ev⟩ := build_fixed_event a L e s ℓ cap
  have both : L+eventCost a L  ≤  (a+N+b+4)^t := bound a N b
  refine ⟨L,C,by omega,by omega,?_⟩
  intro tr hr
  let bits := LaconicBarrier.padIn L (encStr [] ++ encTrunc (truncTrace b (flatTrace tr)))
  have len : bits.length=L := by simp [bits,LaconicBarrier.padIn]; omega
  rw [ev bits len]; exact fixed_event_correct a N b e s ℓ cap tr hr

end MixedORAM.PublicRead.CrossingCircuit
end

/- MixedORAMPublicReadComplete -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead

theorem lemma_4_1 (ε Cmem lam : ℝ) (hε : 0 < ε) (hC : 0 < Cmem) (hlam : 0 < lam) :
    ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∃ n₀ : ℕ,
      (∀ (wl : Workload) (n w m a N : ℕ) [NeZero n] (p : ℝ),
        n₀ ≤ n → (m : ℝ) + 1 ≤ Cmem * (n : ℝ) ^ (1 - ε) → Nat.clog 2 n ≤ w →
        (a : ℝ) ≤ lam * w → 0 < p → p ≤ 1 / 2 → 4 * (n : ℝ) / p ≤ N →
        ∀ I : Impl n w m a, I.Correct → StatPrivate wl.leak I (N + 2) (1 / 16) →
          ∀ (A₀ : Fin n → BitVec w) (s ℓ : ℕ), ell0 C m p ≤ ℓ → s + ℓ ≤ omegaW n p →
            ENNReal.ofReal c ≤
              refExp I A₀ wl p N (fun e _ res => (edgesD e s ℓ (traceOf res) : ENNReal)) +
                refExp I A₀ wl p N (fun e _ res => (edgesE e s ℓ (traceOf res) : ENNReal)) /
                  ENNReal.ofReal (η * p * ℓ)) ∧
      (∀ (wl : Workload) (A : Family), CompPrivate wl.leak A →
        ∀ (d : ℕ) (Arr : (κ : ℕ) → (P : Params) → Fin P.n → BitVec P.w),
          (∃ e : ℕ, ∀ (κ : ℕ) (P : Params) [NeZero P.n], P.Within d κ → n₀ ≤ P.n →
            (P.m : ℝ) + 1 ≤ Cmem * (P.n : ℝ) ^ (1 - ε) → Nat.clog 2 P.n ≤ P.w →
            (P.a : ℝ) ≤ lam * P.w → 0 < P.p → P.p ≤ 1 / 2 → 4 * (P.n : ℝ) / P.p ≤ P.N →
              expProbes (A κ P) (Arr κ P) wl P.p P.N ≤ ((κ + 2 : ℕ) : ENNReal) ^ e) →
          ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ (P : Params) [NeZero P.n], P.Within d κ → n₀ ≤ P.n →
            (P.m : ℝ) + 1 ≤ Cmem * (P.n : ℝ) ^ (1 - ε) → Nat.clog 2 P.n ≤ P.w →
            (P.a : ℝ) ≤ lam * P.w → 0 < P.p → P.p ≤ 1 / 2 → 4 * (P.n : ℝ) / P.p ≤ P.N →
            (A κ P).Correct →
              ∀ s ℓ : ℕ, ell0 C P.m P.p ≤ ℓ →
                s + ℓ ≤ omegaW P.n P.p →
                ENNReal.ofReal c ≤
                  refExp (A κ P) (Arr κ P) wl P.p P.N
                      (fun e _ res => (edgesD e s ℓ (traceOf res) : ENNReal)) +
                    refExp (A κ P) (Arr κ P) wl P.p P.N
                        (fun e _ res => (edgesE e s ℓ (traceOf res) : ENNReal)) /
                      ENNReal.ofReal (η * P.p * ℓ)) :=
  lemma_4_1_of_crossing_circuits CrossingCircuit.polynomial_crossing_circuits ε Cmem lam hε hC hlam

theorem theorem_3_1 (ε lam : ℝ) (hε : 0 < ε) (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      (∀ (wl : Workload) (n w m a N : ℕ) [NeZero n] (p Q : ℝ),
        n₀ ≤ n → (m : ℝ) ≤ (n : ℝ) ^ (1 - ε) → Nat.clog 2 n ≤ w → (a : ℝ) ≤ lam * w →
        0 < p → p ≤ 1 / 2 → 4 * (n : ℝ) / p ≤ N → 0 < Q →
        ∀ I : Impl n w m a, I.Correct → StatPrivate wl.leak I (N + 2) (1 / 16) →
          ∀ A₀ : Fin n → BitVec w,
            (PiN I A₀ wl p N ≤ ENNReal.ofReal Q ∨ WorstCaseBudget I Q) →
              ENNReal.ofReal (c * Gp n m p Q) ≤ RN I A₀ wl p N) ∧
      (∀ (wl : Workload) (A : Family), CompPrivate wl.leak A →
        ∀ (d : ℕ) (Arr : (κ : ℕ) → (P : Params) → Fin P.n → BitVec P.w),
          (∃ e : ℕ, ∀ (κ : ℕ) (P : Params) [NeZero P.n], P.Within d κ → n₀ ≤ P.n →
            (P.m : ℝ) ≤ (P.n : ℝ) ^ (1 - ε) → Nat.clog 2 P.n ≤ P.w → (P.a : ℝ) ≤ lam * P.w →
            0 < P.p → P.p ≤ 1 / 2 → 4 * (P.n : ℝ) / P.p ≤ P.N → 0 < P.Q →
              expProbes (A κ P) (Arr κ P) wl P.p P.N ≤ ((κ + 2 : ℕ) : ENNReal) ^ e) →
          ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ (P : Params) [NeZero P.n], P.Within d κ → n₀ ≤ P.n →
            (P.m : ℝ) ≤ (P.n : ℝ) ^ (1 - ε) → Nat.clog 2 P.n ≤ P.w → (P.a : ℝ) ≤ lam * P.w →
            0 < P.p → P.p ≤ 1 / 2 → 4 * (P.n : ℝ) / P.p ≤ P.N → 0 < P.Q →
            (A κ P).Correct →
              (PiN (A κ P) (Arr κ P) wl P.p P.N ≤ ENNReal.ofReal P.Q ∨
                  WorstCaseBudget (A κ P) P.Q) →
                ENNReal.ofReal (c * Gp P.n P.m P.p P.Q) ≤ RN (A κ P) (Arr κ P) wl P.p P.N) :=
  theorem_3_1_of_crossing_circuits CrossingCircuit.polynomial_crossing_circuits ε lam hε hlam

end MixedORAM.PublicRead
end
end

/- AppendixPublic -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead

theorem comparable_hidden_of_disclosed {n w : ℕ} {u v : List (Request n w)}
    (h : Comparable .dis u v) : Comparable .hid u v := by
  let erase : Op n w ⊕ Kind → Option (Op n w) := Sum.elim some (fun _ => none)
  have one (r : Request n w) : erase (leakDis r)=leakHid r := by cases r with | mk mode op => cases mode <;> rfl
  have eq := congrArg (List.map erase) h
  simpa only [Comparable,List.map_map,Function.comp_def,one] using eq

theorem comp_workload_of_hidden {A : Family} (wl : Workload) (priv : CompPrivate .hid A) : CompPrivate wl.leak A := by
  cases wl with
  | RR => exact priv
  | RW =>
    intro d π win S valid
    exact priv d π win S ⟨valid.1, fun κ ρ => ⟨(valid.2 κ ρ).1, comparable_hidden_of_disclosed (valid.2 κ ρ).2⟩⟩

theorem theorem_A_1_public (ε Cmem lam : ℝ) (hε : 0 < ε) (hC : 0 < Cmem) (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      (∀ (n w m a N : ℕ) [NeZero n] (p : ℝ),
        n₀  ≤  n → (m : ℝ) + 1  ≤  Cmem * (n : ℝ) ^ (1 - ε) → Nat.clog 2 n  ≤  w →
        (a : ℝ)  ≤  lam * w → 0 < p → p  ≤  1 / 2 → 4 * (n : ℝ) / p  ≤  N →
        ∀ I : Impl n w m a, I.Correct →
          (∀ wl : Workload, StatPrivate wl.leak I (N + 2) (1 / 16) →
            ∀ A₀ : Fin n → BitVec w,
              ENNReal.ofReal c  ≤  RN I A₀ wl p N ∧
                (RN I A₀ wl p N = ⊤ ∨ PiN I A₀ wl p N = ⊤ ∨
                  c * Hn n m  ≤  (RN I A₀ wl p N).toReal * Real.logb 2
                    (2 + (PiN I A₀ wl p N).toReal / (RN I A₀ wl p N).toReal + (1 - p) / p)))) ∧
      (∀ (wl : Workload) (k : LeakKind), (k = wl.leak ∨ k = .hid) → ∀ A : Family, CompPrivate k A →
        ∀ (d : ℕ) (Arr : (κ : ℕ) → (P : Params) → Fin P.n → BitVec P.w),
          (∃ e : ℕ, ∀ (κ : ℕ) (P : Params) [NeZero P.n], P.Within d κ → n₀  ≤  P.n →
            (P.m : ℝ) + 1  ≤  Cmem * (P.n : ℝ) ^ (1 - ε) → Nat.clog 2 P.n  ≤  P.w →
            (P.a : ℝ)  ≤  lam * P.w → 0 < P.p → P.p  ≤  1 / 2 → 4 * (P.n : ℝ) / P.p  ≤  P.N →
              expProbes (A κ P) (Arr κ P) wl P.p P.N  ≤  ((κ + 2 : ℕ) : ENNReal) ^ e) →
          ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ (P : Params) [NeZero P.n], P.Within d κ → n₀  ≤  P.n →
            (P.m : ℝ) + 1  ≤  Cmem * (P.n : ℝ) ^ (1 - ε) → Nat.clog 2 P.n  ≤  P.w →
            (P.a : ℝ)  ≤  lam * P.w → 0 < P.p → P.p  ≤  1 / 2 → 4 * (P.n : ℝ) / P.p  ≤  P.N →
            (A κ P).Correct →
              let A₀ := Arr κ P;
                (ENNReal.ofReal c  ≤  RN (A κ P) A₀ wl P.p P.N ∧
                  (RN (A κ P) A₀ wl P.p P.N = ⊤ ∨ PiN (A κ P) A₀ wl P.p P.N = ⊤ ∨
                    c * Hn P.n P.m  ≤  (RN (A κ P) A₀ wl P.p P.N).toReal * Real.logb 2
                      (2 + (PiN (A κ P) A₀ wl P.p P.N).toReal / (RN (A κ P) A₀ wl P.p P.N).toReal +
                        (1 - P.p) / P.p)))) := by
  classical
  obtain ⟨C,c,η,hC',hc,hη,n₁,stat,comp⟩ := lemma_4_1 ε Cmem lam hε hC hlam
  obtain ⟨k,hk,n₂,trade⟩ := public_tradeoff_of_epoch_bounds (M:=Cmem) hε hC hC' hc hη
  let n₀ := max n₁ n₂
  refine ⟨k,hk,n₀,?_,?_⟩
  · intro n w m a N _ p hn hm word addr hp half hor I corr wl priv A
    exact trade n w m a N I A wl p (by dsimp [n₀] at hn; omega) hm hp half hor
      (stat wl n w m a N p (by dsimp [n₀] at hn; omega) hm word addr hp half hor I corr priv A)
  · intro wl leak allowed A priv d Arr small
    have privacy : CompPrivate wl.leak A := by
      rcases allowed with eq|eq <;> subst leak
      · exact priv
      · exact comp_workload_of_hidden wl priv
    let ok (P : Params) := n₀ ≤ P.n
    let B := mask A ok
    obtain ⟨e,he⟩ := small
    obtain ⟨κ₀,eventually⟩ := comp wl B (mask_privacy privacy ok) d Arr ⟨e,by
      intro κ P _ win hn hm word addr hp half hor
      by_cases h : ok P
      · simpa only [B,mask,if_pos h] using he κ P win h hm word addr hp half hor
      · simp [B,mask,h,idle_probes]⟩
    refine ⟨κ₀,?_⟩
    intro κ hκ P _ win hn hm word addr hp half hor corr
    have eq : B κ P=A κ P := if_pos (show ok P from hn)
    have localEpoch := eventually κ hκ P win (by dsimp [n₀] at hn; omega) hm word addr hp half hor (eq.symm ▸ corr)
    rw [eq] at localEpoch
    exact trade _ _ _ _ _ _ _ wl _ (by dsimp [n₀] at hn; omega) hm hp half hor localEpoch

end MixedORAM.PublicRead
end
end

/- PrivateEpoch -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead

def privateTail (wl : Workload) (n w : ℕ) [NeZero n] := (privateRequest wl n w).map (fun r => [r])

def privateRef {n w m a : ℕ} [NeZero n] (I : Impl n w m a) (A : Fin n → BitVec w)
    (wl : Workload) (p : ℝ) (N : ℕ) :=
  termExp I A (reqDist wl n w p) (endpoints N) (refG0 (omegaW n p)) (fun _ _ => privateTail wl n w)

theorem privateTail_support {n w : ℕ} [NeZero n] (wl : Workload) {t : List (Request n w)}
    (h : t∈(privateTail wl n w).support) : ∃ op, t=[⟨.priv,op⟩] := by
  unfold privateTail privateRequest at h
  simp only [PMF.mem_support_map_iff,PMF.mem_support_bind_iff] at h
  obtain ⟨r,⟨x,_,v,_,rfl⟩,rfl⟩ := h
  exact ⟨_,rfl⟩

private theorem avg_upper {α : Type} (P : PMF α) (f : α → ENNReal) (c : ENNReal)
    (h : ∀ x, f x ≤ c) : pexp P f  ≤  c := by
  calc
    _  ≤  ∑' x, P x*c := ENNReal.tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (h x) bot_le
    _ = c := by simp [ENNReal.tsum_mul_right]

private theorem event_le_of_tv {α : Type} (P Q : PMF α) {δ : ENNReal}
    (h : tvDist P Q ≤ δ) (S : Set α) : P.toOuterMeasure S ≤ Q.toOuterMeasure S + δ := by
  exact tsub_le_iff_left.mp ((le_iSup (fun T : Set α => P.toOuterMeasure T - Q.toOuterMeasure T) S).trans h)

/- The planted private read can be compared to every ordinary private terminal
operation under hidden-kind leakage, even when that operation is a write. -/
set_option maxHeartbeats 1000000 in
theorem private_epoch_with_loss {n w m a N : ℕ} [NeZero n] (wl : Workload)
    {lam p : ℝ} (hlam : 0<lam) (hn : 16 ≤ n) (hw : Nat.clog 2 n ≤ w)
    (ha : (a:ℝ) ≤ lam*w) (hp : 0<p) (hp1 : p ≤ 1/2) (hor : 4*(n:ℝ)/p ≤ N)
    (I : Impl n w m a) (corr : I.Correct)
    (A : Fin n → BitVec w) (s ℓ : ℕ) (low : ell0 256 m p  ≤  ℓ) (fit : s+ℓ ≤ omegaW n p)
    (loss : List (Request n w) → ENNReal)
    (transfer : ∀ e∈endpoints N, ∀ u v : List (Request n w), Comparable .hid u v →
      u.length≤N+2 → v.length≤N+2 →
      (I.traceDist A u).toOuterMeasure (epochCrossEvent e s ℓ ⌊(1/(256*(lam+1)))*p*ℓ⌋₊) ≤
        (I.traceDist A v).toOuterMeasure (epochCrossEvent e s ℓ ⌊(1/(256*(lam+1)))*p*ℓ⌋₊) + loss v + 1/16) :
    ENNReal.ofReal (1/4)  ≤  privateRef I A wl p N (fun e _ res => (edgesD e s ℓ (traceOf res):ENNReal)) +
      privateRef I A wl p N (fun e _ res => (edgesE e s ℓ (traceOf res):ENNReal)) /
        ENNReal.ofReal ((1/(256*(lam+1)))*p*ℓ) + terminalInputMean I A wl p N (fun _ _ => privateTail wl n w) loss := by
  classical
  let ω := omegaW n p
  let r := (1/(256*(lam+1)))*p*ℓ
  let k := ⌊p*ℓ/4⌋₊
  obtain ⟨large,kpos,w4,budget⟩ := epoch_packet_budget hp hlam hn hw ha low
  letI : NeZero k := ⟨kpos.ne'⟩
  have lpos : (0:ℝ)<ℓ := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le h]
  apply terminal_edges_with_input_loss I A wl hp (by linarith) (by positivity) hor fit large (fun _ _ => privateTail wl n w) loss
  intro e he u hu good enough
  have ue := iid_length _ _ _ hu
  have ee := Finset.mem_Icc.mp he
  have floorW : (ω:ℝ) ≤ n/(128*p) := Nat.floor_le (by positivity)
  have half : 2*ω ≤ N := by
    apply Nat.cast_le (α:=ℝ) |>.mp; push_cast; apply (le_of_mul_le_mul_right · hp)
    have h := (div_le_iff₀ hp).mp hor
    have g := (le_div_iff₀ (by positivity)).mp floorW
    nlinarith [mul_nonneg (Nat.cast_nonneg ω : (0:ℝ) ≤ _) hp.le]
  change (N+1)/2  ≤  e ∧ e ≤ N-1 at ee
  have span : s+ℓ ≤ e := by change s+ℓ ≤ ω at fit; omega
  obtain ⟨hk,slots,layout,allow,hit⟩ := eligible_epoch_planting wl hp fit u hu good enough
  let S := safeSet ω u
  have pos : S.Nonempty := Finset.card_pos.mp (kpos.trans_le hk)
  letI : NeZero S.card := ⟨(Finset.card_pos.mpr pos).ne'⟩
  obtain ⟨B,mem,marginal⟩ := planted_reference_marginal (k:=k) ω e u S rfl pos hk
  let pre := u.take (e-s-ℓ)
  let young := (u.drop (e-s-ℓ)).drop ℓ
  have splitU : pre++slots.map Prod.fst++young=u := by
    rw [layout,List.append_assoc,List.take_append_drop,List.take_append_drop]
  have yp : young.length=s := by simp only [young,List.length_drop,ue]; omega
  have sp : slots.length=ℓ := by
    have eq := congrArg List.length layout
    simp only [List.length_map,List.length_take,List.length_drop,ue] at eq; omega
  have ep : pre.length+slots.length+young.length=e := by
    simpa only [List.length_append,List.length_map,ue] using congrArg List.length splitU
  let sh := PMF.uniformOfFintype (Fin S.card)
  let msg := PMF.uniformOfFintype (Fin k → BitVec w)
  let query := PMF.uniformOfFintype (Fin k)
  have planted (t : Fin S.card) := implementation_planted_crossing I corr A pre young slots (B t)
    (fun j => safe_suffix (ω:=ω) pre (slots.map Prod.fst++young) (B t j) (by simp only [List.length_append,List.length_map,sp,yp]; omega)
      (by rw [← List.append_assoc,splitU]; exact mem t j)) hit w4 budget .priv
  have bound (op : Op n w) :
      (7/24:ENNReal)  ≤  (I.traceDist A (u++[⟨.priv,op⟩])).toOuterMeasure (epochCrossEvent e s ℓ ⌊r⌋₊) + loss (u++[⟨.priv,op⟩]) := by
    let event := epochCrossEvent (a:=a) e s ℓ ⌊r⌋₊
    let z := (I.traceDist A (u++[⟨.priv,op⟩])).toOuterMeasure event + loss (u++[⟨.priv,op⟩])
    let t : Fin S.card := 0
    have cmp (X : Fin k → BitVec w) (j : Fin k) :
        Comparable .hid (pre++slots.map (plantRequest (B t) X)++young++[⟨.priv,.read (B t j)⟩])
          (u++[⟨.priv,op⟩]) := by
      have same := planted_comparable .hid pre young slots (B t) X (B t j)
        (fun q hq i hi => ⟨(allow q hq i hi).1,by simp⟩)
      change List.map leakHid _ = List.map leakHid _ at same ⊢
      rw [←splitU]; simpa [List.map_append,leakHid] using same
    have point (X : Fin k → BitVec w) (j : Fin k) :
        (I.traceDist A (pre++slots.map (plantRequest (B t) X)++young++[⟨.priv,.read (B t j)⟩])).toOuterMeasure event ≤ z+1/16 := by
      exact transfer e he _ _ (cmp X j) (by simp; omega) (by simp [ue]; omega)
    have up := avg_upper msg _ (z+1/16) (fun X => avg_upper query _ _ (fun j => point X j))
    have hh : (17/48:ENNReal)  ≤  z+1/16 := (by simpa only [event,show pre.length+ℓ+s=e by omega,yp,sp] using planted t : (17/48:ENNReal)  ≤  _).trans up
    have h : (17/48:ENNReal)-1/16 ≤ z := tsub_le_iff_right.mpr hh
    have val : (7/24:ENNReal)=(17/48:ENNReal)-1/16 := by
      have := ENNReal.ofReal_sub (17/48) (by norm_num : (0:ℝ)≤1/16)
      norm_num [ENNReal.ofReal_div_of_pos] at this ⊢
      exact this
    exact val ▸ h
  let F (tail : List (Request n w)) := pexp (I.exec A (u++tail)) fun res =>
    if ⌊r⌋₊ < edgesE e s ℓ (traceOf res) ∨ 0 < edgesD e s ℓ (traceOf res) then 1 else 0
  let P := privateTail wl n w
  change ENNReal.ofReal (7/24)  ≤  pexp P F + pexp P (fun t => loss (u++t))
  have point (tail : List (Request n w)) (h : tail∈P.support) : (7/24:ENNReal)  ≤  F tail + loss (u++tail) := by
    obtain ⟨op,rfl⟩ := privateTail_support wl h
    exact (bound op).trans_eq (congrArg (· + loss _) (epoch_crossing_exec ..))
  calc
    _ = ∑' t, P t * (7/24:ENNReal) := by simp [ENNReal.tsum_mul_right]; norm_num [ENNReal.ofReal_div_of_pos]
    _ ≤ pexp P (fun t => F t + loss (u++t)) := ENNReal.tsum_le_tsum (fun t => by
      by_cases h : t∈P.support
      · exact mul_le_mul_of_nonneg_left (point t h) bot_le
      · simp [(P.apply_eq_zero_iff t).mpr h])
    _ = _ := by simp only [pexp,mul_add,ENNReal.tsum_add]

theorem private_epoch_statistical {n w m a N : ℕ} [NeZero n] (wl : Workload)
    {lam p : ℝ} (hlam : 0<lam) (hn : 16 ≤ n) (hw : Nat.clog 2 n ≤ w)
    (ha : (a:ℝ) ≤ lam*w) (hp : 0<p) (hp1 : p ≤ 1/2) (hor : 4*(n:ℝ)/p ≤ N)
    (I : Impl n w m a) (corr : I.Correct) (priv : StatPrivate .hid I (N+2) (1/16))
    (A : Fin n → BitVec w) (s ℓ : ℕ) (low : ell0 256 m p  ≤  ℓ) (fit : s+ℓ ≤ omegaW n p) :
    ENNReal.ofReal (1/4)  ≤  privateRef I A wl p N (fun e _ res => (edgesD e s ℓ (traceOf res):ENNReal)) +
      privateRef I A wl p N (fun e _ res => (edgesE e s ℓ (traceOf res):ENNReal)) /
        ENNReal.ofReal ((1/(256*(lam+1)))*p*ℓ) := by
  have h := private_epoch_with_loss wl hlam hn hw ha hp hp1 hor I corr A s ℓ low fit (fun _ => 0)
    (by intro e he u v cmp hu hv; simpa only [add_zero] using event_le_of_tv _ _ (priv A u v cmp hu) (epochCrossEvent e s ℓ _))
  simpa [terminalInputMean,pexp] using h

end MixedORAM.PublicRead
end
end

/- PrivateTradeoff -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead

private theorem private_good_mass {n w m a : ℕ} [NeZero n] (I : Impl n w m a)
    (A : Fin n → BitVec w) (wl : Workload) {p : ℝ} (hp : 0<p) (hp1 : p ≤ 1)
    {N : ℕ} (hN : 2 ≤ N) : ENNReal.ofReal (7/8)  ≤  termProbG I A (reqDist wl n w p)
      (endpoints N) (refG0 (omegaW n p)) (fun _ _ => privateTail wl n w) := by
  simpa only [termProbG,prefix_mass] using reference_good_mass I A wl hp hp1 hN

theorem private_terminal_le_cost {n w m a : ℕ} [NeZero n] (I : Impl n w m a)
    (A : Fin n → BitVec w) (wl : Workload) {p : ℝ} (hp : 0<p) (half : p ≤ 1/2)
    {N : ℕ} (hor : 4*(n:ℝ)/p  ≤  N) :
    privateRef I A wl p N (fun e _ xs => (terminalProbes e xs : ENNReal))  ≤ 
      ENNReal.ofReal 3 * PiN I A wl p N := by
  classical
  let V := endpoints N
  let G := refG0 (n:=n) (w:=w) (omegaW n p)
  let τ := fun (_ : ℕ) (_ : List (Request n w)) => privateTail wl n w
  let d := reqDist wl n w p
  let z := termProbG I A d V G τ
  let M := termMass I A d V G τ (fun e _ xs => (terminalProbes e xs : ENNReal))
  have hn : (1:ℝ)  ≤  n := by exact_mod_cast (Nat.succ_le_of_lt (NeZero.pos n))
  have hN : 8 ≤ N := by
    exact_mod_cast (show (8:ℝ)  ≤  N from (le_div_iff₀ hp).mpr (by linarith : (8:ℝ)*p ≤ 4*n) |>.trans hor)
  have hz : ENNReal.ofReal (7/8)  ≤  z := private_good_mass I A wl hp (by linarith) (by omega)
  have hm : M  ≤  (V.card:ENNReal)⁻¹*(∑ e ∈ Finset.range N, privateTerminal I A wl p e) := by
    apply le_trans (b:=(V.card:ENNReal)⁻¹*∑ e ∈ V, privateTerminal I A wl p e)
    · rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro e he
      apply mul_le_mul_of_nonneg_left _ bot_le; apply ENNReal.tsum_le_tsum; intro u
      apply mul_le_mul_of_nonneg_left _ bot_le
      split_ifs
      · exact le_of_eq (epoch_expect_map (privateRequest wl n w) (fun r => [r]) _)
      · exact bot_le
    · gcongr
      intro e he; obtain ⟨_,lt⟩ := Finset.mem_Icc.mp he; apply Finset.mem_range.mpr; omega
  let P := PiN I A wl p N
  have sum : (∑ e ∈ Finset.range N, privateTerminal I A wl p e) = N*P := by
    dsimp [P]; rw [private_probe_accounting I A wl hp (by linarith)]
    exact (ENNReal.mul_div_cancel (by exact_mod_cast (show N≠0 by omega)) (ENNReal.natCast_ne_top _)).symm
  have sz : V.card = N-((N+1)/2) := by simp [V,endpoints,Nat.card_Icc]; omega
  have pos : (0:ℝ)<V.card := by exact_mod_cast (show 0<V.card by omega)
  have ratio : 4*(N:ℝ)  ≤  9*V.card := by exact_mod_cast (show 4*N ≤ 9*V.card by omega)
  have lim : (N:ℝ)/(V.card:ℝ)/(7/8)  ≤  3 := by
    apply (div_le_iff₀ (by norm_num)).mpr; apply (div_le_iff₀ pos).mpr; linarith
  rw [sum] at hm
  calc
    M/z  ≤  ((V.card:ENNReal)⁻¹*(N*P))*(ENNReal.ofReal (7/8))⁻¹ := mul_le_mul' hm (ENNReal.inv_le_inv' hz)
    _ = ((N:ENNReal)/V.card/ENNReal.ofReal (7/8))*P := by simp only [div_eq_mul_inv]; ac_rfl
    _  ≤  _ := mul_le_mul_of_nonneg_right (by simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<7/8),ENNReal.ofReal_div_of_pos pos,ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal lim) bot_le

theorem private_epoch_tradeoffs (c η : ℝ) (hc : 0<c) (hη : 0<η) :
    ∃ c₁ : ℝ, 0<c₁ ∧ ∀ c₀ : ℝ, 0<c₀ → ∃ c₂ : ℝ, 0<c₂ ∧
    ∀ (n w m a N b : ℕ) [NeZero n] (I : Impl n w m a) (A₀ : Fin n → BitVec w)
      (wl : Workload) (p : ℝ), 0<p → p ≤ 1/2 → 4*(n:ℝ)/p  ≤  N →
      0<b → 2*b  ≤  omegaW n p →
      (∀ s ℓ : ℕ, b ≤ ℓ → s+ℓ ≤ omegaW n p → ENNReal.ofReal c  ≤ 
        privateRef I A₀ wl p N (fun e _ xs => (edgesD e s ℓ (traceOf xs) : ENNReal)) +
        privateRef I A₀ wl p N (fun e _ xs => (edgesE e s ℓ (traceOf xs) : ENNReal)) / ENNReal.ofReal (η*p*ℓ)) →
      let Y := privateRef I A₀ wl p N (fun e _ xs => (terminalProbes e xs : ENNReal))
      let X := TN I A₀ (reqDist wl n w p) N / ENNReal.ofReal p
      let h := Real.logb 2 (2+(omegaW n p : ℝ)/b)
      ENNReal.ofReal c  ≤  Y ∧ (Y=⊤ ∨ X=⊤ ∨ c₁*h  ≤  Y.toReal*Real.logb 2 (2+X.toReal/Y.toReal)) ∧
        (ENNReal.ofReal c₀  ≤  X → X=⊤ ∨ Y=⊤ ∨ c₂*h  ≤  Phi X.toReal Y.toReal) := by
  obtain ⟨c₁,hc₁,rest⟩ := lemma_A_6 c η (7/8) hc hη (by norm_num)
  refine ⟨c₁,hc₁,?_⟩
  intro c₀ hc₀
  obtain ⟨c₂,hc₂,grid⟩ := rest c₀ hc₀
  refine ⟨c₂,hc₂,?_⟩
  intro n w m a N b _ I A₀ wl p hp half hor hb fits localBound
  have ow : (omegaW n p : ℝ)  ≤  n/(128*p) := Nat.floor_le (by positivity)
  have scaled := (le_div_iff₀ (by positivity)).mp ow
  have nh := (div_le_iff₀ hp).mp hor
  have small : 2*omegaW n p  ≤  N := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith [mul_nonneg (Nat.cast_nonneg (omegaW n p) : (0:ℝ) ≤ _) hp.le]
  have hN : 2 ≤ N := by omega
  have ends (e : ℕ) (he : e ∈ endpoints N) : omegaW n p ≤ e ∧ e ≤ N := by
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp he
    constructor <;> omega
  have den : (N:ℝ)  ≤  4*(endpoints N).card := by
    have eq : (endpoints N).card = N-((N+1)/2) := by simp [endpoints,Nat.card_Icc]; omega
    exact_mod_cast (by rw [eq]; omega : N ≤ 4*(endpoints N).card)
  apply grid n w m a I A₀ (reqDist wl n w p) N (omegaW n p) b (endpoints N)
    (refG0 (omegaW n p)) (fun _ _ => privateTail wl n w) p hb fits ends den
    (private_good_mass I A₀ wl hp (by linarith) hN) _ hp localBound
  intro e u τ hτ; obtain ⟨op,rfl⟩ := privateTail_support wl hτ; simp

theorem private_tradeoff_of_epoch_bounds {ε M C c η : ℝ} (hε : 0<ε) (hM : 0<M)
    (hC : 0<C) (hc : 0<c) (hη : 0<η) :
    ∃ k : ℝ, 0<k ∧ ∃ n₀ : ℕ, ∀ (n w m a N : ℕ) [NeZero n]
      (I : Impl n w m a) (A : Fin n → BitVec w) (wl : Workload) (p : ℝ),
      n₀ ≤ n → (m:ℝ)+1  ≤  M*(n:ℝ)^(1-ε) → 0<p → p ≤ 1/2 → 4*(n:ℝ)/p  ≤  N →
      (∀ s ℓ : ℕ, ell0 C m p ≤ ℓ → s+ℓ ≤ omegaW n p → ENNReal.ofReal c  ≤ 
        privateRef I A wl p N (fun e _ xs => (edgesD e s ℓ (traceOf xs) : ENNReal)) +
        privateRef I A wl p N (fun e _ xs => (edgesE e s ℓ (traceOf xs) : ENNReal)) / ENNReal.ofReal (η*p*ℓ)) →
      let R := RN I A wl p N
      let P := PiN I A wl p N
      ENNReal.ofReal k  ≤  P ∧ (P=⊤ ∨ R=⊤ ∨
        k*Hn n m  ≤  P.toReal*Real.logb 2 (3+(1-p)*R.toReal/(p*P.toReal))) := by
  obtain ⟨L,hL,n₀,geom⟩ := epoch_window_geometry hε hM hC
  obtain ⟨c₁,h₁,rest⟩ := private_epoch_tradeoffs c η hc hη
  obtain ⟨_,_,grid⟩ := rest 1 zero_lt_one
  let k := min (c/3) (c₁/(3*L))
  refine ⟨k,lt_min (by positivity) (by positivity),n₀,?_⟩
  intro n w m a N _ I A wl p hn hm hp half hor localEpoch
  obtain ⟨hb,fit,H⟩ := geom n m hn hm p hp half
  let Y := privateRef I A wl p N (fun e _ xs => (terminalProbes e xs : ENNReal))
  let R := RN I A wl p N
  let P := PiN I A wl p N
  let X := TN I A (reqDist wl n w p) N / ENNReal.ofReal p
  change ENNReal.ofReal k  ≤  P ∧ (P=⊤ ∨ R=⊤ ∨ _)
  by_cases rt : P=⊤
  · exact ⟨rt ▸ le_top,Or.inl rt⟩
  have upper : Y  ≤  ENNReal.ofReal 3 * P := private_terminal_le_cost I A wl hp half hor
  have finite := ENNReal.mul_ne_top (a:=ENNReal.ofReal 3) ENNReal.ofReal_ne_top rt
  have yt : Y≠⊤ := ne_top_of_le_ne_top finite upper
  obtain ⟨low,ineq,_⟩ := grid n w m a N (ell0 C m p) I A wl p hp half hor hb fit localEpoch
  have lower := ENNReal.toReal_mono yt low
  rw [ENNReal.toReal_ofReal hc.le] at lower
  change c  ≤  Y.toReal at lower
  have u := ENNReal.toReal_mono finite upper
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)] at u
  have rpos : 0<P.toReal := by linarith
  constructor
  · rw [← ENNReal.ofReal_toReal rt]; exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (by linarith))
  right
  by_cases pt : R=⊤
  · exact Or.inl pt
  right
  have qr : 0<1-p := by linarith
  have split : X = (ENNReal.ofReal p*P+ENNReal.ofReal (1-p)*R)/ENNReal.ofReal p := by
    unfold X; rw [total_cost_decomposition I A wl hp (by linarith)]
  have fP := ENNReal.mul_ne_top (a:=ENNReal.ofReal p) ENNReal.ofReal_ne_top rt
  have fR := ENNReal.mul_ne_top (a:=ENNReal.ofReal (1-p)) ENNReal.ofReal_ne_top pt
  have xt : X≠⊤ := by rw [split]; exact ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨fP,fR⟩) (ENNReal.ofReal_pos.mpr hp).ne'
  have xr : X.toReal = P.toReal + (1-p)/p*R.toReal := by
    rw [split,ENNReal.toReal_div,ENNReal.toReal_add fP fR,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hp.le,ENNReal.toReal_ofReal qr.le]
    field_simp
  have bound := (ineq.resolve_left yt).resolve_left xt
  let h := Real.logb 2 (2+(omegaW n p:ℝ)/ell0 C m p)
  change c₁*h  ≤  Y.toReal * Real.logb 2 (2+X.toReal/Y.toReal) at bound
  have hh : 0 ≤ h := Real.logb_nonneg (by norm_num) (by have := div_nonneg (Nat.cast_nonneg (omegaW n p) : (0:ℝ) ≤ _) (Nat.cast_nonneg (ell0 C m p)); linarith)
  have logbound := epoch_perspective (x:=X.toReal) ENNReal.toReal_nonneg (hc.trans_le lower) u
  have mono : Real.logb 2 (2+X.toReal/(3*P.toReal))  ≤  Real.logb 2 (3+(1-p)*R.toReal/(p*P.toReal)) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have v : X.toReal/(3*P.toReal)  ≤  X.toReal/P.toReal := by gcongr; linarith
    have eq : X.toReal/P.toReal = 1+(1-p)*R.toReal/(p*P.toReal) := by rw [xr]; field_simp
    linarith
  have chain := (bound.trans logbound).trans (mul_le_mul_of_nonneg_left mono (by positivity))
  have kpos : 0 ≤ k := (lt_min (by positivity) (by positivity) : 0<k).le
  have kl : k*(3*L) ≤ c₁ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have i := mul_le_mul_of_nonneg_left H kpos
  have j := mul_le_mul_of_nonneg_right kl hh
  change Hn n m  ≤  L*h at H
  change k*Hn n m  ≤  k*(L*h) at i
  change k*Hn n m  ≤  P.toReal*_ 
  linarith

end MixedORAM.PublicRead
end
end

/- AppendixStatistical -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead

theorem tradeoff_lower_mono {c h : ℝ} {A B : ENNReal} {x y : ℝ} (hc : c ≤ h) (hx : 0 ≤ x)
    (H : ENNReal.ofReal h ≤ A ∧ (A=⊤ ∨ B=⊤ ∨ h*x ≤ y)) :
    ENNReal.ofReal c ≤ A ∧ (A=⊤ ∨ B=⊤ ∨ c*x ≤ y) := by
  exact ⟨(ENNReal.ofReal_le_ofReal hc).trans H.1,H.2.imp_right (Or.imp_right (fun z => (mul_le_mul_of_nonneg_right hc hx).trans z))⟩

theorem theorem_A_1_statistical (ε Cmem lam : ℝ) (hε : 0 < ε) (hC : 0 < Cmem) (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      (∀ (n w m a N : ℕ) [NeZero n] (p : ℝ),
        n₀ ≤ n → (m : ℝ) + 1 ≤ Cmem * (n : ℝ) ^ (1 - ε) → Nat.clog 2 n ≤ w →
        (a : ℝ) ≤ lam * w → 0 < p → p ≤ 1 / 2 → 4 * (n : ℝ) / p ≤ N →
        ∀ I : Impl n w m a, I.Correct →
          (∀ wl : Workload, StatPrivate wl.leak I (N + 2) (1 / 16) →
            ∀ A₀ : Fin n → BitVec w,
              ENNReal.ofReal c ≤ RN I A₀ wl p N ∧
                (RN I A₀ wl p N = ⊤ ∨ PiN I A₀ wl p N = ⊤ ∨
                  c * Hn n m ≤ (RN I A₀ wl p N).toReal * Real.logb 2
                    (2 + (PiN I A₀ wl p N).toReal / (RN I A₀ wl p N).toReal + (1 - p) / p))) ∧
          (∀ wl : Workload, StatPrivate .hid I (N + 2) (1 / 16) →
            ∀ A₀ : Fin n → BitVec w,
              ENNReal.ofReal c ≤ PiN I A₀ wl p N ∧
                (PiN I A₀ wl p N = ⊤ ∨ RN I A₀ wl p N = ⊤ ∨
                  c * Hn n m ≤ (PiN I A₀ wl p N).toReal * Real.logb 2
                    (3 + (1 - p) * (RN I A₀ wl p N).toReal / (p * (PiN I A₀ wl p N).toReal))))) := by
  obtain ⟨r,hr,n₁,pub,_⟩ := theorem_A_1_public ε Cmem lam hε hC hlam
  have eta : 0 < 1/(256*(lam+1)) := by positivity
  obtain ⟨q,hq,n₂,trade⟩ := private_tradeoff_of_epoch_bounds (C:=256) (c:=1/4) hε hC (by norm_num) (by norm_num) eta
  refine ⟨min r q,lt_min hr hq,max 16 (max n₁ n₂),?_⟩
  intro n w m a N _ p hn hm word addr hp half hor I corr
  have H : 0 ≤ Hn n m := by
    unfold Hn; apply Real.logb_nonneg (by norm_num)
    have := div_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) (show 0 ≤ (m:ℝ)+1 by positivity)
    linarith
  constructor
  · intro wl priv A
    exact tradeoff_lower_mono (min_le_left _ _) H (pub n w m a N p (by omega) hm word addr hp half hor I corr wl priv A)
  · intro wl priv A
    apply tradeoff_lower_mono (min_le_right _ _) H
    apply trade n w m a N I A wl p (by omega) hm hp half hor
    intro s ℓ low fit
    exact private_epoch_statistical wl hlam (by omega) word addr hp half hor I corr priv A s ℓ low fit

end MixedORAM.PublicRead
end
end

/- PrivateCutoff -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead
open Classical in
def privateInputMean {n w m a : ℕ} [NeZero n] (I : Impl n w m a) (A : Fin n → BitVec w)
    (wl : Workload) (p : ℝ) (N : ℕ) (F : List (Request n w) → ENNReal) :=
  let V := endpoints N
  let d := reqDist wl n w p
  let G := refG0 (n:=n) (w:=w) (omegaW n p)
  let τ := fun (_ : ℕ) (_ : List (Request n w)) => privateTail wl n w
  (∑ e ∈ V, (V.card:ENNReal)⁻¹ * pexp (iidList d e) (fun u =>
    if G e u then pexp (τ e u) (fun t => F (u++t)) else 0)) / termProbG I A d V G τ

theorem private_full_cost_bound {n w m a : ℕ} [NeZero n] (I : Impl n w m a) (A : Fin n → BitVec w)
    (wl : Workload) {p : ℝ} (hp : 0<p) (half : p ≤ 1/2) {N : ℕ} (hN : 2 ≤ N) :
    privateInputMean I A wl p N (fullInputCost I A)  ≤ 
      ENNReal.ofReal (8/7)*((ENNReal.ofReal p)⁻¹*expProbes I A wl p N) := by
  classical
  let V := endpoints N
  let d := reqDist wl n w p
  let G := refG0 (n:=n) (w:=w) (omegaW n p)
  let τ := fun (_ : ℕ) (_ : List (Request n w)) => privateTail wl n w
  let cost := (ENNReal.ofReal p)⁻¹*expProbes I A wl p N
  have low : ENNReal.ofReal (7/8)  ≤  termProbG I A d V G τ := by
    simpa only [termProbG,prefix_mass] using reference_good_mass I A wl hp (by linarith) hN
  have hv : V.card≠0 := Finset.card_ne_zero.mpr ⟨N-1,Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩⟩
  have one (e : ℕ) (he : e∈V) : pexp (iidList d e) (fun u =>
      if G e u then pexp (τ e u) (fun t => fullInputCost I A (u++t)) else 0)  ≤  cost := by
    have lt := (Finset.mem_Icc.mp he).2
    apply le_trans _ (private_endpoint_full_cost I A wl hp (by linarith) (show e<N by omega))
    apply ENNReal.tsum_le_tsum; intro u; apply mul_le_mul_of_nonneg_left _ bot_le
    dsimp only; split_ifs
    · exact le_of_eq (epoch_expect_map (privateRequest wl n w) (fun r => [r]) _)
    · exact bot_le
  unfold privateInputMean
  apply le_trans (mul_le_mul' (Finset.sum_le_sum (fun e he => mul_le_mul_of_nonneg_left (one e he) (bot_le : 0  ≤  (V.card:ENNReal)⁻¹))) (ENNReal.inv_le_inv' low))
  simp only [Finset.sum_const,nsmul_eq_mul,←mul_assoc,ENNReal.mul_inv_cancel (by exact_mod_cast hv) (ENNReal.natCast_ne_top _),one_mul]
  rw [←ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<7/8),mul_comm cost]; norm_num [cost,mul_assoc]

theorem private_overflow_budget {n w m a : ℕ} [NeZero n] (I : Impl n w m a) (A : Fin n → BitVec w)
    (wl : Workload) {p : ℝ} (hp : 0<p) (half : p ≤ 1/2) {N : ℕ} (hN : 2 ≤ N) (b : ℕ) :
    privateInputMean I A wl p N (fun u => (I.traceDist A u).toOuterMeasure
      {tr | b<symProbes (flatTrace tr)}) * b  ≤  ENNReal.ofReal (8/7)*((ENNReal.ofReal p)⁻¹*expProbes I A wl p N) := by
  refine le_trans ?_ (private_full_cost_bound I A wl hp half hN)
  unfold privateInputMean
  rw [← ENNReal.mul_div_right_comm]; apply ENNReal.div_le_div_right
  rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro e he
  rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ bot_le
  unfold pexp; rw [← ENNReal.tsum_mul_right]; apply ENNReal.tsum_le_tsum; intro u
  rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ bot_le
  dsimp only
  split_ifs
  · rw [← ENNReal.tsum_mul_right]; apply ENNReal.tsum_le_tsum; intro t
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (full_trace_overflow_bound I A _ b) bot_le
  · simp

theorem private_overflow_probability {n w m a : ℕ} [NeZero n] (I : Impl n w m a) (A : Fin n → BitVec w)
    (wl : Workload) {p : ℝ} (hp : 0<p) (half : p ≤ 1/2) {N : ℕ} (hN : 2 ≤ N) (κ c : ℕ)
    (budget : (ENNReal.ofReal p)⁻¹*expProbes I A wl p N  ≤  ((κ+2:ℕ):ENNReal)^c) :
    privateInputMean I A wl p N (fun u => (I.traceDist A u).toOuterMeasure
      {tr | 192*(κ+2)^c < symProbes (flatTrace tr)})  ≤  ENNReal.ofReal (1/64) := by
  let H := (κ+2)^c
  have hH : H≠0 := by dsimp [H]; positivity
  have h := (private_overflow_budget I A wl hp half hN (192*H)).trans
    (mul_le_mul_of_nonneg_left budget bot_le)
  have num : ENNReal.ofReal (8/7)  ≤  ENNReal.ofReal (1/64)*192 := by
    rw [show (192:ENNReal)=ENNReal.ofReal 192 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal; norm_num
  have bound := mul_le_mul_of_nonneg_right num (bot_le : (0:ENNReal) ≤ H)
  change _  ≤  ENNReal.ofReal (1/64)
  apply (ENNReal.mul_le_mul_iff_left (c:=(192*H:ℕ)) (by exact_mod_cast (Nat.mul_ne_zero (by decide) hH))
    (ENNReal.natCast_ne_top _)).mp
  refine h.trans ?_
  rw [Nat.cast_mul,← mul_assoc]
  simpa only [H,Nat.cast_pow,Nat.cast_ofNat] using bound

end MixedORAM.PublicRead
end
end

/- PrivateComputational -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead

/-- Uniform bounded-input privacy transfers the private-terminal crossing
event; the ordinary private terminal bears the entire overflow loss. -/
theorem private_epoch_computational {A : Family} (priv : CompPrivate .hid A) (wl : Workload)
    {lam : ℝ} (hlam : 0<lam) (d c : ℕ) (Arr : (κ : ℕ) → (P : Params) → Fin P.n → BitVec P.w) :
    ∃ K : ℕ, ∀ κ≥K, ∀ (P : Params) [NeZero P.n], P.Within d κ → 16 ≤ P.n →
      Nat.clog 2 P.n  ≤  P.w → (P.a:ℝ) ≤ lam*P.w → 0<P.p → P.p ≤ 1/2 → 4*(P.n:ℝ)/P.p ≤ P.N →
      (A κ P).Correct → expProbes (A κ P) (Arr κ P) wl P.p P.N  ≤  ((κ+2:ℕ):ENNReal)^c →
      ∀ s ℓ, ell0 256 P.m P.p ≤ ℓ → s+ℓ ≤ omegaW P.n P.p →
      ENNReal.ofReal (1/8)  ≤  privateRef (A κ P) (Arr κ P) wl P.p P.N (fun e _ res => (edgesD e s ℓ (traceOf res):ENNReal)) +
      privateRef (A κ P) (Arr κ P) wl P.p P.N (fun e _ res => (edgesE e s ℓ (traceOf res):ENNReal)) /
        ENNReal.ofReal ((1/(256*(lam+1)))*P.p*ℓ) := by
  let η := 1/(256*(lam+1))
  obtain ⟨t,compiler⟩ := CrossingCircuit.polynomial_crossing_circuits
  let g := max d (8+(c+d))
  let f := g+(g+3)*t
  obtain ⟨K,uniform⟩ := uniform_reference_event_transfer priv f (1/16) (by norm_num)
  refine ⟨K,?_⟩
  intro κ hκ P _ win hn hw ha hp half hor corr budget s ℓ low fit
  let b := 192*(κ+2)^(c+d)
  let cap := ⌊η*P.p*ℓ⌋₊
  have inc {i j : ℕ} (h : i ≤ j) : (κ+2)^i ≤ (κ+2)^j := Nat.pow_le_pow_right (by omega) h
  have dg : d ≤ g := le_max_left _ _
  have gf : g ≤ f := Nat.le_add_right _ _
  have bb : b  ≤  (κ+2)^g := by
    have coeff : 192  ≤  (κ+2)^8 := (show 192 ≤ 2^8 by decide).trans (Nat.pow_le_pow_left (by omega) _)
    exact (Nat.mul_le_mul_right _ coeff).trans (by rw [← pow_add]; apply inc; exact le_max_right _ _)
  have win' : P.Within f κ := by
    have h := inc (dg.trans gf)
    have h' : ((κ+2:ℕ):ℝ)^d  ≤  ((κ+2:ℕ):ℝ)^f := by exact_mod_cast h
    exact ⟨win.1.trans h,win.2.1.trans h,win.2.2.1.trans h,win.2.2.2.1.trans h,
      win.2.2.2.2.1.trans h,win.2.2.2.2.2.1.trans h',win.2.2.2.2.2.2.trans h'⟩
  have size : (P.a + P.N + b + 4)^t  ≤  (κ+2)^f := by
    have aa := win.2.2.2.1.trans (inc dg)
    have nn := win.2.2.2.2.1.trans (inc dg)
    have h1 : 0<(κ+2)^g := by positivity
    have h8 : 8 ≤ (κ+2)^3 := Nat.pow_le_pow_left (by omega : 2 ≤ κ+2) 3
    have mult := Nat.mul_le_mul_left ((κ+2)^g) h8
    have base : P.a+P.N+b+4  ≤  (κ+2)^(g+3) := by rw [pow_add]; omega
    exact (Nat.pow_le_pow_left base t).trans (by rw [← pow_mul]; apply inc; dsimp [f]; omega)
  have transfer : CrossingTransfer .hid (A κ P) (Arr κ P) P.N s ℓ cap b := by
    intro e he u v comp hu hv
    obtain ⟨L,C,hL,hC,test⟩ := compiler P.a P.N b e s ℓ cap
    let x : InputPair P.n P.w := ⟨Arr κ P,u,v,[]⟩
    have H := uniform κ hκ P win' x comp hu hv (Nat.zero_le _) b L (bb.trans (inc gf))
      (hL.trans size) C (hC.trans size) (epochCrossEvent e s ℓ cap) (by
        intro tr hs; apply test
        rcases hs with h|h
        · exact (cutoff_trace_request_count _ _ _ _ h).le.trans hu
        · exact (cutoff_trace_request_count _ _ _ _ h).le.trans hv)
    simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<16),ENNReal.ofReal_one,ENNReal.ofReal_ofNat] using H
  let loss (v : List (Request P.n P.w)) := ((A κ P).traceDist (Arr κ P) v).toOuterMeasure {tr | b<symProbes (flatTrace tr)}
  have epoch := private_epoch_with_loss wl hlam hn hw ha hp half hor (A κ P) corr (Arr κ P) s ℓ low fit loss (by
    intro e he u v comp hu hv
    exact (transfer e he u v comp hu hv).trans_eq (by dsimp only [loss,cap,η]; ac_rfl))
  have hN : 2 ≤ P.N := by
    have hh := (div_le_iff₀ hp).mp hor
    have hh' := mul_le_mul_of_nonneg_left half (Nat.cast_nonneg P.N : (0:ℝ) ≤ _)
    have nn : (16:ℝ) ≤ P.n := by exact_mod_cast hn
    exact_mod_cast (by nlinarith : (2:ℝ) ≤ P.N)
  have factor : (ENNReal.ofReal P.p)⁻¹  ≤  ((κ+2:ℕ):ENNReal)^d := by
    have hr : P.p⁻¹ ≤ ((κ+2:ℕ):ℝ)^d := by simpa only [one_div,Nat.cast_add,Nat.cast_ofNat] using win.2.2.2.2.2.1
    simpa only [ENNReal.ofReal_inv_of_pos hp,ENNReal.ofReal_pow (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
      using ENNReal.ofReal_le_ofReal hr
  have limit : (ENNReal.ofReal P.p)⁻¹*expProbes (A κ P) (Arr κ P) wl P.p P.N  ≤  ((κ+2:ℕ):ENNReal)^(c+d) := by
    rw [Nat.add_comm c d,pow_add]; exact mul_le_mul' factor budget
  have overflow := private_overflow_probability (A κ P) (Arr κ P) wl hp half hN κ (c+d) limit
  have lower := tsub_le_iff_right.mpr (epoch.trans (add_le_add le_rfl overflow))
  have constants : ENNReal.ofReal (1/8)  ≤  ENNReal.ofReal (1/4)-ENNReal.ofReal (1/64) := by
    rw [← ENNReal.ofReal_sub _ (by norm_num)]
    apply ENNReal.ofReal_le_ofReal; norm_num
  exact constants.trans lower

end MixedORAM.PublicRead
end
end

/- AppendixComplete -/
section
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead

theorem theorem_A_1 (ε Cmem lam : ℝ) (hε : 0 < ε) (hC : 0 < Cmem) (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      (∀ (n w m a N : ℕ) [NeZero n] (p : ℝ),
        n₀  ≤  n → (m : ℝ) + 1  ≤  Cmem * (n : ℝ) ^ (1 - ε) → Nat.clog 2 n  ≤  w →
        (a : ℝ)  ≤  lam * w → 0 < p → p  ≤  1 / 2 → 4 * (n : ℝ) / p  ≤  N →
        ∀ I : Impl n w m a, I.Correct →
          (∀ wl : Workload, StatPrivate wl.leak I (N + 2) (1 / 16) →
            ∀ A₀ : Fin n → BitVec w,
              ENNReal.ofReal c  ≤  RN I A₀ wl p N ∧
                (RN I A₀ wl p N = ⊤ ∨ PiN I A₀ wl p N = ⊤ ∨
                  c * Hn n m  ≤  (RN I A₀ wl p N).toReal * Real.logb 2
                    (2 + (PiN I A₀ wl p N).toReal / (RN I A₀ wl p N).toReal + (1 - p) / p))) ∧
          (∀ wl : Workload, StatPrivate .hid I (N + 2) (1 / 16) →
            ∀ A₀ : Fin n → BitVec w,
              ENNReal.ofReal c  ≤  PiN I A₀ wl p N ∧
                (PiN I A₀ wl p N = ⊤ ∨ RN I A₀ wl p N = ⊤ ∨
                  c * Hn n m  ≤  (PiN I A₀ wl p N).toReal * Real.logb 2
                    (3 + (1 - p) * (RN I A₀ wl p N).toReal / (p * (PiN I A₀ wl p N).toReal))))) ∧
      (∀ (wl : Workload) (k : LeakKind), (k = wl.leak ∨ k = .hid) → ∀ A : Family, CompPrivate k A →
        ∀ (d : ℕ) (Arr : (κ : ℕ) → (P : Params) → Fin P.n → BitVec P.w),
          (∃ e : ℕ, ∀ (κ : ℕ) (P : Params) [NeZero P.n], P.Within d κ → n₀  ≤  P.n →
            (P.m : ℝ) + 1  ≤  Cmem * (P.n : ℝ) ^ (1 - ε) → Nat.clog 2 P.n  ≤  P.w →
            (P.a : ℝ)  ≤  lam * P.w → 0 < P.p → P.p  ≤  1 / 2 → 4 * (P.n : ℝ) / P.p  ≤  P.N →
              expProbes (A κ P) (Arr κ P) wl P.p P.N  ≤  ((κ + 2 : ℕ) : ENNReal) ^ e) →
          ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ (P : Params) [NeZero P.n], P.Within d κ → n₀  ≤  P.n →
            (P.m : ℝ) + 1  ≤  Cmem * (P.n : ℝ) ^ (1 - ε) → Nat.clog 2 P.n  ≤  P.w →
            (P.a : ℝ)  ≤  lam * P.w → 0 < P.p → P.p  ≤  1 / 2 → 4 * (P.n : ℝ) / P.p  ≤  P.N →
            (A κ P).Correct →
              let A₀ := Arr κ P;
                (ENNReal.ofReal c  ≤  RN (A κ P) A₀ wl P.p P.N ∧
                  (RN (A κ P) A₀ wl P.p P.N = ⊤ ∨ PiN (A κ P) A₀ wl P.p P.N = ⊤ ∨
                    c * Hn P.n P.m  ≤  (RN (A κ P) A₀ wl P.p P.N).toReal * Real.logb 2
                      (2 + (PiN (A κ P) A₀ wl P.p P.N).toReal / (RN (A κ P) A₀ wl P.p P.N).toReal +
                        (1 - P.p) / P.p))) ∧
                (k = .hid →
                  ENNReal.ofReal c  ≤  PiN (A κ P) A₀ wl P.p P.N ∧
                    (PiN (A κ P) A₀ wl P.p P.N = ⊤ ∨ RN (A κ P) A₀ wl P.p P.N = ⊤ ∨
                      c * Hn P.n P.m  ≤  (PiN (A κ P) A₀ wl P.p P.N).toReal * Real.logb 2
                        (3 + (1 - P.p) * (RN (A κ P) A₀ wl P.p P.N).toReal /
                          (P.p * (PiN (A κ P) A₀ wl P.p P.N).toReal))))) := by
  classical
  obtain ⟨r,hr,n₁,stat⟩ := theorem_A_1_statistical ε Cmem lam hε hC hlam
  obtain ⟨q,hq,n₂,_,pub⟩ := theorem_A_1_public ε Cmem lam hε hC hlam
  have eta : 0 < 1/(256*(lam+1)) := by positivity
  obtain ⟨t,ht,n₃,trade⟩ := private_tradeoff_of_epoch_bounds (C:=256) (c:=1/8) hε hC (by norm_num) (by norm_num) eta
  let c := min r (min q t)
  let n₀ := max n₁ (max n₂ (max n₃ 16))
  have cr : c ≤ r := min_le_left _ _
  have cq : c ≤ q := (min_le_right _ _).trans (min_le_left _ _)
  have ct : c ≤ t := (min_le_right _ _).trans (min_le_right _ _)
  have H (n m : ℕ) : 0  ≤  Hn n m := by
    unfold Hn; apply Real.logb_nonneg (by norm_num)
    have := div_nonneg (Nat.cast_nonneg n : 0  ≤  (n:ℝ)) (show 0  ≤  (m:ℝ)+1 by positivity)
    linarith
  refine ⟨c,lt_min hr (lt_min hq ht),n₀,?_,?_⟩
  · intro n w m a N _ p hn hm word addr hp half hor I corr
    obtain ⟨st,sh⟩ := stat n w m a N p (by dsimp [n₀] at hn; omega) hm word addr hp half hor I corr
    exact ⟨fun wl priv A => tradeoff_lower_mono cr (H n m) (st wl priv A),
      fun wl priv A => tradeoff_lower_mono cr (H n m) (sh wl priv A)⟩
  · intro wl k allowed A priv d Arr poly
    obtain ⟨b,budget⟩ := poly
    let ok (P : Params) := n₀ ≤ P.n
    let B := mask A ok
    obtain ⟨K,pubBound⟩ := pub wl k allowed B (mask_privacy priv ok) d Arr ⟨b,by
      intro κ P _ win hn hm word addr hp half hor
      by_cases h : ok P
      · simpa only [B,mask,if_pos h] using budget κ P win h hm word addr hp half hor
      · simp [B,mask,h,idle_probes]⟩
    have publicBound (κ : ℕ) (hκ : K ≤ κ) (P : Params) [NeZero P.n] (win : P.Within d κ)
        (hn : n₀ ≤ P.n) (hm : (P.m:ℝ)+1 ≤ Cmem*(P.n:ℝ)^(1-ε)) (word : Nat.clog 2 P.n ≤ P.w)
        (addr : (P.a:ℝ) ≤ lam*P.w) (hp : 0<P.p) (half : P.p ≤ 1/2) (hor : 4*(P.n:ℝ)/P.p ≤ P.N) (corr : (A κ P).Correct) :=
      let eq : B κ P=A κ P := if_pos (show ok P from hn)
      tradeoff_lower_mono cq (H P.n P.m) (eq ▸ pubBound κ hκ P win (by dsimp [n₀] at hn; omega) hm word addr hp half hor (eq.symm ▸ corr))
    by_cases hidden : k=.hid
    · subst k
      obtain ⟨J,epoch⟩ := private_epoch_computational priv wl hlam d b Arr
      refine ⟨max K J,?_⟩
      intro κ hκ P _ win hn hm word addr hp half hor corr
      refine ⟨publicBound κ (by omega) P win hn hm word addr hp half hor corr,fun _ => ?_⟩
      apply tradeoff_lower_mono ct (H P.n P.m)
      apply trade _ _ _ _ _ _ _ wl _ (by dsimp [n₀] at hn; omega) hm hp half hor
      exact epoch κ (by omega) P win (by dsimp [n₀] at hn; omega) word addr hp half hor corr
        (budget κ P win hn hm word addr hp half hor)
    · refine ⟨K,?_⟩
      intro κ hκ P _ win hn hm word addr hp half hor corr
      exact ⟨publicBound κ hκ P win hn hm word addr hp half hor corr,fun h => (hidden h).elim⟩

end MixedORAM.PublicRead
end
end

open MixedORAM.PublicRead
noncomputable section
theorem solution (ε Cmem lam : ℝ) (hε : 0 < ε) (hC : 0 < Cmem) (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      (∀ (n w m a N : ℕ) [NeZero n] (p : ℝ),
        n₀ ≤ n → (m : ℝ) + 1 ≤ Cmem * (n : ℝ) ^ (1 - ε) → Nat.clog 2 n ≤ w →
        (a : ℝ) ≤ lam * w → 0 < p → p ≤ 1 / 2 → 4 * (n : ℝ) / p ≤ N →
        ∀ I : Impl n w m a, I.Correct →
          (∀ wl : Workload, StatPrivate wl.leak I (N + 2) (1 / 16) →
            ∀ A₀ : Fin n → BitVec w,
              ENNReal.ofReal c ≤ RN I A₀ wl p N ∧
                (RN I A₀ wl p N = ⊤ ∨ PiN I A₀ wl p N = ⊤ ∨
                  c * Hn n m ≤ (RN I A₀ wl p N).toReal * Real.logb 2
                    (2 + (PiN I A₀ wl p N).toReal / (RN I A₀ wl p N).toReal + (1 - p) / p))) ∧
          (∀ wl : Workload, StatPrivate .hid I (N + 2) (1 / 16) →
            ∀ A₀ : Fin n → BitVec w,
              ENNReal.ofReal c ≤ PiN I A₀ wl p N ∧
                (PiN I A₀ wl p N = ⊤ ∨ RN I A₀ wl p N = ⊤ ∨
                  c * Hn n m ≤ (PiN I A₀ wl p N).toReal * Real.logb 2
                    (3 + (1 - p) * (RN I A₀ wl p N).toReal / (p * (PiN I A₀ wl p N).toReal))))) ∧
      (∀ (wl : Workload) (k : LeakKind), (k = wl.leak ∨ k = .hid) → ∀ A : Family, CompPrivate k A →
        ∀ (d : ℕ) (Arr : (κ : ℕ) → (P : Params) → Fin P.n → BitVec P.w),
          (∃ e : ℕ, ∀ (κ : ℕ) (P : Params) [NeZero P.n], P.Within d κ → n₀ ≤ P.n →
            (P.m : ℝ) + 1 ≤ Cmem * (P.n : ℝ) ^ (1 - ε) → Nat.clog 2 P.n ≤ P.w →
            (P.a : ℝ) ≤ lam * P.w → 0 < P.p → P.p ≤ 1 / 2 → 4 * (P.n : ℝ) / P.p ≤ P.N →
              expProbes (A κ P) (Arr κ P) wl P.p P.N ≤ ((κ + 2 : ℕ) : ENNReal) ^ e) →
          ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ (P : Params) [NeZero P.n], P.Within d κ → n₀ ≤ P.n →
            (P.m : ℝ) + 1 ≤ Cmem * (P.n : ℝ) ^ (1 - ε) → Nat.clog 2 P.n ≤ P.w →
            (P.a : ℝ) ≤ lam * P.w → 0 < P.p → P.p ≤ 1 / 2 → 4 * (P.n : ℝ) / P.p ≤ P.N →
            (A κ P).Correct →
              let A₀ := Arr κ P;
                (ENNReal.ofReal c ≤ RN (A κ P) A₀ wl P.p P.N ∧
                  (RN (A κ P) A₀ wl P.p P.N = ⊤ ∨ PiN (A κ P) A₀ wl P.p P.N = ⊤ ∨
                    c * Hn P.n P.m ≤ (RN (A κ P) A₀ wl P.p P.N).toReal * Real.logb 2
                      (2 + (PiN (A κ P) A₀ wl P.p P.N).toReal / (RN (A κ P) A₀ wl P.p P.N).toReal +
                        (1 - P.p) / P.p))) ∧
                (k = .hid →
                  ENNReal.ofReal c ≤ PiN (A κ P) A₀ wl P.p P.N ∧
                    (PiN (A κ P) A₀ wl P.p P.N = ⊤ ∨ RN (A κ P) A₀ wl P.p P.N = ⊤ ∨
                      c * Hn P.n P.m ≤ (PiN (A κ P) A₀ wl P.p P.N).toReal * Real.logb 2
                        (3 + (1 - P.p) * (RN (A κ P) A₀ wl P.p P.N).toReal /
                          (P.p * (PiN (A κ P) A₀ wl P.p P.N).toReal))))) :=
  theorem_A_1 ε Cmem lam hε hC hlam
end
#print axioms solution
