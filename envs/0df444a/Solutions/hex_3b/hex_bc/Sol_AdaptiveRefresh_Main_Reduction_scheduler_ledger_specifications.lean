-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_ledger_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T22:27:26.049515+00:00
-- url     : https://prove2.me/submissions/38603b27-5dfb-48ea-9cef-c9a6dcb4540f

import Definitions.hex_4d.hex_05.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedger
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private ledgerRowTransform ledgerLinks from Definitions.hex_4d.hex_05.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedger

namespace AdaptiveRefresh.Main.Reduction

theorem imported_contextAddress_injective : (∀ {bits c₁ c₂ a₁ a₂ : ℕ}
    (hc₁ : c₁ < 2 ^ bits) (hc₂ : c₂ < 2 ^ bits)
    (h : contextAddress bits c₁ a₁ = contextAddress bits c₂ a₂),
    c₁ = c₂ ∧ a₁ = a₂) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.1

theorem imported_contextAddressCode_correct : (∀ (tail : List ArithmeticInstruction)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false),
    let t := (arithmeticStep (contextAddressCode ++ tail))^[4 * s.nr 2 + 6] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 4 = contextAddress (s.nr 2) (s.nr 1) (s.nr 0) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.nr 7 = s.nr 7 ∧ t.rr = s.rr) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.1

theorem imported_contextAddressCode_registers : (∀ (s : ArithmeticState) (steps reg : ℕ)
    (hr : reg < 3 ∨ 7 ≤ reg),
    let t := (arithmeticStep contextAddressCode)^[steps] s
    t.nr reg = s.nr reg ∧ t.rr = s.rr) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.1

theorem imported_relocateBranch_liveRun : (∀ (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false),
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s)) :=
  instruction_block_specifications.2.2.2.2.2.2.2.1

theorem ledgerRowAddress_injective {b offset slot index field slot' index' field' : ℕ}
    (hs : slot < 2^b) (ht : slot' < 2^b) (hf : field < 4) (hg : field' < 4)
    (eq : ledgerRowAddress b offset slot index field = ledgerRowAddress b offset slot' index' field') :
    slot = slot' ∧ index = index' ∧ field = field' := by
  have pos : 0 < 2^b := by positivity
  have h := (imported_contextAddress_injective pos pos eq).2
  have key : contextAddress b slot index = contextAddress b slot' index' := by omega
  exact ⟨(imported_contextAddress_injective hs ht key).1,(imported_contextAddress_injective hs ht key).2,by omega⟩

theorem ledger_tables_disjoint (b offset slot index field pos i key : ℕ) :
    ledgerRowAddress b offset slot index field ≠ ledgerOwnerAddress b offset pos ∧
    ledgerRowAddress b offset slot index field ≠ ledgerLogAddress b offset i ∧
    ledgerOwnerAddress b offset pos ≠ ledgerLogAddress b offset i ∧
    ledgerRowAddress b offset slot index field ≠ contextAddress b 0 (offset+4*key) := by
  have positive : 0 < 2^b := by positivity
  refine ⟨?_,?_,?_,?_⟩ <;> intro eq <;>
    simp only [ledgerRowAddress,ledgerOwnerAddress,ledgerLogAddress] at eq <;>
    have h := (imported_contextAddress_injective positive positive eq).2 <;> omega

theorem ledger_address_outside_io {b offset logical : ℕ} (above : offset ≤ logical) :
    offset ≤ contextAddress b 0 logical := by
  have one : 1 ≤ 2^b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  simpa [contextAddress] using above.trans (Nat.le_mul_of_pos_right logical (by omega : 0 < 2^b))

theorem ledgerOwnerAddress_injective (b offset : ℕ) : Function.Injective (ledgerOwnerAddress b offset) := by
  intro i j eq
  have positive : 0 < 2^b := by positivity
  unfold ledgerOwnerAddress at eq
  have same := (imported_contextAddress_injective positive positive eq).2
  omega

theorem ledgerRowAddress_field (b offset slot index field : ℕ) :
    ledgerRowAddress b offset slot index (field+1) =
      ledgerRowAddress b offset slot index field + 8*2^b := by
  unfold ledgerRowAddress contextAddress
  ring

theorem ledgerRowAddress_add_field (b offset slot index field : ℕ) :
    ledgerRowAddress b offset slot index 0 + field*(8*2^b) =
      ledgerRowAddress b offset slot index field := by
  unfold ledgerRowAddress contextAddress
  ring

theorem ledgerRow_fields_disjoint {b offset slot slot' i j f g : ℕ}
    (fits : slot < 2^b) (fits' : slot' < 2^b) (low : f < 4) (low' : g < 4) (different : f ≠ g) :
    ledgerRowAddress b offset slot i 0 + f*(8*2^b) ≠
      ledgerRowAddress b offset slot' j 0 + g*(8*2^b) := by
  rw [ledgerRowAddress_add_field,ledgerRowAddress_add_field]
  exact fun eq => different (ledgerRowAddress_injective fits fits' low low' eq).2.2

theorem LedgerNode.above {b offset address : ℕ} (h : LedgerNode b offset address) : offset ≤ address := by
  obtain ⟨slot,index,_,rfl⟩ := h
  apply ledger_address_outside_io
  omega

theorem LedgerNode.ne_owner {b offset address : ℕ} (h : LedgerNode b offset address) (i : ℕ) :
    address ≠ ledgerOwnerAddress b offset i := by
  obtain ⟨slot,index,_,rfl⟩ := h
  exact (ledger_tables_disjoint b offset slot index 0 i 0 0).1

theorem LedgerNode.ne_link {b offset a p field : ℕ} (aNode : LedgerNode b offset a)
    (pNode : LedgerNode b offset p) (positive : 0 < field) (small : field < 4) :
    a ≠ p+field*(8*2^b) := by
  obtain ⟨slot,i,hs,rfl⟩ := aNode
  obtain ⟨slot',j,ht,rfl⟩ := pNode
  have distinct := ledgerRow_fields_disjoint (i := i) (j := j) (offset := offset) (f := 0) hs ht
    (by decide) small (by omega)
  simpa using distinct

theorem LedgerNode.link_disjoint {b offset a p f g : ℕ} (aNode : LedgerNode b offset a)
    (pNode : LedgerNode b offset p) (hf : f < 4) (hg : g < 4) (different : f ≠ g) :
    a+f*(8*2^b) ≠ p+g*(8*2^b) := by
  obtain ⟨slot,i,hs,rfl⟩ := aNode
  obtain ⟨slot',j,ht,rfl⟩ := pNode
  exact ledgerRow_fields_disjoint (i := i) (j := j) (offset := offset) hs ht hf hg different

theorem ledgerRowAddress_lt_row {b offset slot i j : ℕ} (h : i < j) :
    ledgerRowAddress b offset slot i 0 < ledgerRowAddress b offset slot j 0 := by
  have pos : 0 < 2^b := by positivity
  have ordered : i*2^b < j*2^b := Nat.mul_lt_mul_of_pos_right h pos
  unfold ledgerRowAddress contextAddress
  apply Nat.mul_lt_mul_of_pos_right _ pos
  omega

theorem LedgerNode.owner_ne_link {b offset p field : ℕ} (pNode : LedgerNode b offset p)
    (i : ℕ) : ledgerOwnerAddress b offset i ≠ p+field*(8*2^b) := by
  obtain ⟨slot,j,_,rfl⟩ := pNode
  rw [ledgerRowAddress_add_field]
  exact (ledger_tables_disjoint b offset slot j field i 0 0).1.symm

theorem ledgerRowPointer_correct (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false) :
    let ticks := 2*(4*s.nr 2+6)+9
    let t := (arithmeticStep ledgerRowPointerCode)^[ticks] s
    t.pc = 27 ∧ t.halted = false ∧
      t.nr 4 = ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) (s.nr 0) 0 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → t.nr j = s.nr j) := by
  let step := arithmeticStep ledgerRowPointerCode
  let remaining := contextAddressCode.map (relocateBranch 17) ++ [.natSub 4 4 1]
  let ticks := 4*s.nr 2+6
  let q := (arithmeticStep contextAddressCode)^[ticks] s
  have split : ledgerRowPointerCode = contextAddressCode ++ (ledgerRowTransform ++ remaining) := rfl
  obtain ⟨pc,alive,address,nat,real,_,rr⟩ := imported_contextAddressCode_correct [] s hp hl
  simp only [List.append_nil] at pc alive address nat real rr
  change q.pc = 9 at pc
  change q.nr 4 = contextAddress (s.nr 2) (s.nr 1) (s.nr 0) at address
  change q.halted = false at alive
  let key := s.nr 56 + 32*contextAddress (s.nr 2) (s.nr 1) (s.nr 0) + 1
  let u : ArithmeticState :=
    {q with pc := 0,nr := Function.update (Function.update q.nr 0 key) 8 1}
  have middle (i : Fin 8) :
      ledgerRowPointerCode[9+i.val]? = ledgerRowTransform[i.val]? := by
    fin_cases i <;> rfl
  have g0 := middle 0; have g1 := middle 1; have g2 := middle 2; have g3 := middle 3
  have g4 := middle 4; have g5 := middle 5; have g6 := middle 6; have g7 := middle 7
  have keep (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ 8 < j) : q.nr j = s.nr j :=
    (imported_contextAddressCode_registers s ticks j (by omega)).1
  have first : step^[ticks] s = q := by
    rw [show step = arithmeticStep
      ([] ++ contextAddressCode.map (relocateBranch 0) ++ (ledgerRowTransform ++ remaining)) by
      have zero (op : ArithmeticInstruction) : relocateBranch 0 op = op := by
        cases op <;> simp [relocateBranch]
      have maps : contextAddressCode.map (relocateBranch 0) = contextAddressCode := by
        conv_rhs => rw [← List.map_id contextAddressCode]
        exact List.map_congr_left (fun op _ => zero op)
      simp [step,split,maps]]
    have run := imported_relocateBranch_liveRun [] contextAddressCode (ledgerRowTransform ++ remaining) s ticks alive
    simpa [shiftPC] using run
  have advance : step^[8] q = shiftPC 17 u := by
    dsimp at g0 g1 g2 g3 g4 g5 g6 g7
    simp [step,u,key,shiftPC,arithmeticStep,Function.iterate_succ_apply',pc,alive,address,
      ledgerRowTransform,g0,g1,g2,g3,g4,g5,g6,g7,keep 56 (by omega)]
    funext j
    by_cases j0 : j = 0 <;> by_cases j8 : j = 8 <;> simp_all <;> ring
  have bits : u.nr 2 = s.nr 2 := by simp [u,keep 2 (by simp)]
  let v := (arithmeticStep contextAddressCode)^[ticks] u
  obtain ⟨pcV,liveV,addrV,natV,realV,_,rrV⟩ := imported_contextAddressCode_correct [] u rfl alive
  simp only [List.append_nil,bits] at pcV liveV addrV natV realV rrV
  change v.pc = 9 at pcV
  change v.halted = false at liveV
  change v.nr 4 = contextAddress (s.nr 2) (u.nr 1) (u.nr 0) at addrV
  have regV (j : ℕ) (hj : j < 3 ∨ 7 ≤ j) : v.nr j = u.nr j := by
    simpa only [bits] using (imported_contextAddressCode_registers u (4*u.nr 2+6) j hj).1
  have link := imported_relocateBranch_liveRun (contextAddressCode ++ ledgerRowTransform)
    contextAddressCode [.natSub 4 4 1] u ticks liveV
  change step^[ticks] (shiftPC 17 u) = shiftPC 17 v at link
  have last : ledgerRowPointerCode[26]? = some (.natSub 4 4 1) := rfl
  have here : v.nr 4 - v.nr 1 = ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) (s.nr 0) 0 := by
    rw [addrV, regV 1 (by omega)]
    simp [ledgerRowAddress,contextAddress,u,key]
  have state : step^[2*ticks+9] s = step (shiftPC 17 v) := by
    rw [show 2*ticks+9 = 1+(ticks+(8+ticks)) by omega,
      Function.iterate_add_apply step 1 (ticks+(8+ticks)),
      Function.iterate_add_apply step ticks (8+ticks),
      Function.iterate_add_apply step 8 ticks,Function.iterate_one,
      first,advance,link]
  have regKeep (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ 8 < j) : v.nr j = s.nr j := by
    rw [regV j (by omega)]
    have h0 : j ≠ 0 := by omega
    have h8 : j ≠ 8 := by omega
    simpa [u,h0,h8] using keep j hj
  have final : step (shiftPC 17 v) =
      {v with
        pc := 27
        nr := Function.update v.nr 4 (ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) (s.nr 0) 0)} := by
    simp [step,arithmeticStep,shiftPC,pcV,liveV,last,here]
  dsimp only
  rw [show (arithmeticStep ledgerRowPointerCode)^[2*ticks+9] s = _ from state]
  rw [final]
  refine ⟨rfl,liveV,by simp,natV.trans nat,realV.trans real,rrV.trans rr,?_⟩
  intro j hj
  simpa [Function.update_of_ne (by omega : j ≠ 4)] using regKeep j hj

theorem initializeLedgerHead_correct (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false) :
    let t := (arithmeticStep initializeLedgerHeadCode)^[4] s
    let h := s.nr 45
    let d := s.nr 41
    t.pc = 4 ∧ t.halted = false ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      t.nm = Function.update (Function.update s.nm (h+d) h) (h+d+d) h ∧
      ∀ j ≠ 46, t.nr j = s.nr j := by
  simp [initializeLedgerHeadCode,arithmeticStep,Function.iterate_succ_apply',hp,hl]
  intro j hj
  simp [hj]

theorem linkLedgerRow_correct (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false) :
    let t := (arithmeticStep linkLedgerRowCode)^[10] s
    let h := s.nr 45
    let p := s.nr 44
    let d := s.nr 41
    let next := s.nm (h+d)
    t.pc = 10 ∧ t.halted = false ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      t.nm = Function.update (Function.update (Function.update (Function.update
        s.nm (p+d) next) (p+d+d) h) (h+d) p) (next+d+d) p ∧
      ∀ j, j ≠ 46 → j ≠ 47 → j ≠ 48 → j ≠ 49 → t.nr j = s.nr j := by
  simp [linkLedgerRowCode,arithmeticStep,Function.iterate_succ_apply',hp,hl]
  intro j a b c d
  simp [a,b,c,d]

theorem unlinkLedgerRow_correct (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false) :
    let t := (arithmeticStep unlinkLedgerRowCode)^[9] s
    let p := s.nr 44
    let d := s.nr 41
    let next := s.nm (p+d)
    let prev := s.nm (p+d+d)
    t.pc = 9 ∧ t.halted = false ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      t.nm = Function.update (Function.update s.nm (prev+d) next) (next+d+d) prev ∧
      ∀ j, j ≠ 46 → j ≠ 47 → j ≠ 48 → j ≠ 49 → t.nr j = s.nr j := by
  simp [unlinkLedgerRowCode,arithmeticStep,Function.iterate_succ_apply',hp,hl]
  intro j a b c d
  simp [a,b,c,d]

private theorem ledgerLinks_left (source : ℕ) (nodes : List ℕ) (target : ℕ) :
    (ledgerLinks source nodes target).map Prod.fst = source::nodes := by
  induction nodes generalizing source <;> simp [ledgerLinks, *]

private theorem ledgerLinks_right (source : ℕ) (nodes : List ℕ) (target : ℕ) :
    (ledgerLinks source nodes target).map Prod.snd = nodes ++ [target] := by
  induction nodes generalizing source <;> simp [ledgerLinks, *]

theorem LedgerCycle.empty {mem : ℕ → ℕ} {stride head : ℕ}
    (next : mem (head+stride) = head) (previous : mem (head+stride+stride) = head) :
    LedgerCycle mem stride head [] := by
  intro p h
  have equal : p = (head,head) := by simpa [ledgerLinks] using h
  subst p
  exact ⟨next,previous⟩

theorem ledgerCycle_first (mem : ℕ → ℕ) (stride head : ℕ) (nodes : List ℕ)
    (cycle : LedgerCycle mem stride head nodes) :
    mem (head+stride) = nodes.headD head := by
  cases nodes with
  | nil => exact (cycle (head,head) (by simp [ledgerLinks])).1
  | cons first rest => exact (cycle (head,first) (by simp [ledgerLinks])).1

theorem LedgerCycle.congr {mem next : ℕ → ℕ} {stride head : ℕ} {nodes : List ℕ}
    (cycle : LedgerCycle mem stride head nodes)
    (same : ∀ node ∈ head::nodes, next (node+stride) = mem (node+stride) ∧
      next (node+stride+stride) = mem (node+stride+stride)) :
    LedgerCycle next stride head nodes := by
  intro edge present
  have src : edge.1 ∈ head::nodes := by
    simpa only [ledgerLinks_left] using List.mem_map_of_mem (f := Prod.fst) present
  have dst : edge.2 ∈ head::nodes := by
    have := List.mem_map_of_mem (f := Prod.snd) present
    simpa [ledgerLinks_right,or_comm] using this
  exact ⟨(same _ src).1.trans (cycle _ present).1,(same _ dst).2.trans (cycle _ present).2⟩

private theorem ledgerLinks_split (head : ℕ) (before after : List ℕ) (node : ℕ) :
    let previous := (head::before).getLast (by simp)
    let next := after.headD head
    ∃ left right : List (ℕ × ℕ),
      ledgerLinks head (before++node::after) head = left ++ [(previous,node),(node,next)] ++ right ∧
      ledgerLinks head (before++after) head = left ++ (previous,next)::right := by
  have all (source : ℕ) (initial : List ℕ) :
      ∃ edges : List (ℕ × ℕ), ∀ suffix target,
        ledgerLinks source (initial++suffix) target =
          edges ++ ledgerLinks ((source::initial).getLast (by simp)) suffix target := by
    induction initial generalizing source with
    | nil => exact ⟨[],fun _ _ => rfl⟩
    | cons a rest ih =>
      obtain ⟨edges,found⟩ := ih a
      exact ⟨(source,a)::edges,fun suffix target => by
        simpa [ledgerLinks] using congrArg ((source,a)::·) (found suffix target)⟩
  obtain ⟨earlier,found⟩ := all head before
  dsimp only
  cases after with
  | nil => exact ⟨earlier,[],by simpa [ledgerLinks] using found [node] head,
      by simpa [ledgerLinks] using found [] head⟩
  | cons a rest => exact ⟨earlier,ledgerLinks a rest head,
      by simpa [ledgerLinks,List.append_assoc] using found (node::a::rest) head,
      by simpa [ledgerLinks] using found (a::rest) head⟩

theorem LedgerCycle.erase {mem updated : ℕ → ℕ} {stride head node : ℕ} {before after : List ℕ}
    (cycle : LedgerCycle mem stride head (before++node::after))
    (unique : (head::(before++node::after)).Nodup)
    (writes : ∀ a ∈ head::(before++after),
      let next := mem (node+stride)
      let prev := mem (node+stride+stride)
      updated (a+stride) = (if a = prev then next else mem (a+stride)) ∧
      updated (a+stride+stride) = (if a = next then prev else mem (a+stride+stride))) :
    LedgerCycle updated stride head (before++after) := by
  let previous := (head::before).getLast (by simp)
  let next := after.headD head
  obtain ⟨left,right,original,remaining⟩ := ledgerLinks_split head before after node
  have prevAt : mem (node+stride+stride) = previous :=
    (cycle (previous,node) (by rw [original]; simp [previous])).2
  have nextAt : mem (node+stride) = next :=
    (cycle (node,next) (by rw [original]; simp [next])).1
  have sources : ((left ++ [(previous,node),(node,next)] ++ right).map Prod.fst).Nodup := by
    rw [← original,ledgerLinks_left]
    exact unique
  have targets : ((left ++ [(previous,node),(node,next)] ++ right).map Prod.snd).Nodup := by
    rw [← original,ledgerLinks_right]
    obtain ⟨outside,tailUnique⟩ := List.nodup_cons.mp unique
    refine List.nodup_append.mpr ⟨tailUnique,by simp,?_⟩
    intro a ha b hb same
    have headAt : a = head := same.trans (List.mem_singleton.mp hb)
    exact outside (headAt ▸ ha)
  have only (edge : ℕ × ℕ) (old : edge ∈ left ++ right) : edge.1 ≠ previous ∧ edge.2 ≠ next := by
    have noDupMiddle {f : ℕ × ℕ → ℕ} (which : ℕ) (hit : which ∈ [(previous,node),(node,next)].map f)
        (nd : ((left ++ [(previous,node),(node,next)] ++ right).map f).Nodup) : f edge ≠ which := by
      intro collision
      rw [List.map_append,List.map_append,List.nodup_append,List.nodup_append] at nd
      rcases List.mem_append.mp old with h|h
      · have mem := List.mem_map_of_mem (f := f) h
        rw [collision] at mem
        exact (nd.1.2.2 _ mem _ hit) rfl
      · have mem := List.mem_map_of_mem (f := f) h
        rw [collision] at mem
        exact (nd.2.2 _ (List.mem_append_right _ hit) _ mem) rfl
    exact ⟨noDupMiddle previous (by simp) sources,noDupMiddle next (by simp) targets⟩
  intro edge present
  have src : edge.1 ∈ head::(before++after) := by
    simpa only [ledgerLinks_left] using List.mem_map_of_mem (f := Prod.fst) present
  have dst : edge.2 ∈ head::(before++after) := by
    simpa [ledgerLinks_right,or_comm,or_assoc,or_left_comm] using List.mem_map_of_mem (f := Prod.snd) present
  have first := (writes edge.1 src).1
  have second := (writes edge.2 dst).2
  rw [prevAt,nextAt] at first second
  have choice : edge = (previous,next) ∨ edge ∈ left ++ right := by
    rw [remaining] at present
    simpa [previous,next,or_comm,or_left_comm,or_assoc] using present
  rcases choice with rfl|old
  · exact ⟨by simpa using first,by simpa using second⟩
  · have unchanged := only edge old
    have was := cycle edge (by
      rw [original]
      simp only [List.mem_append] at old ⊢
      tauto)
    exact ⟨(first.trans (if_neg unchanged.1)).trans was.1,(second.trans (if_neg unchanged.2)).trans was.2⟩

theorem LedgerCycle.neighbors {mem : ℕ → ℕ} {stride head node : ℕ} {nodes : List ℕ}
    (cycle : LedgerCycle mem stride head nodes) (inside : node ∈ nodes) :
    mem (node+stride) ∈ head::nodes ∧ mem (node+stride+stride) ∈ head::nodes := by
  obtain ⟨before,after,rfl⟩ := List.append_of_mem inside
  obtain ⟨left,right,split,_⟩ := ledgerLinks_split head before after node
  let prev := (head::before).getLast (by simp)
  let next := after.headD head
  have outgoing : (node,next) ∈ ledgerLinks head (before++node::after) head := by rw [split]; simp [next]
  have incoming : (prev,node) ∈ ledgerLinks head (before++node::after) head := by rw [split]; simp [prev]
  have nextMem := List.mem_map_of_mem (f := Prod.snd) outgoing
  have prevMem := List.mem_map_of_mem (f := Prod.fst) incoming
  rw [(cycle _ outgoing).1,(cycle _ incoming).2]
  exact ⟨by simpa [ledgerLinks_right,or_comm,or_assoc,or_left_comm] using nextMem,by simpa only [ledgerLinks_left] using prevMem⟩

theorem LedgerCycle.prepend {mem updated : ℕ → ℕ} {stride head node : ℕ} {nodes : List ℕ}
    (cycle : LedgerCycle mem stride head nodes)
    (unique : (head::node::nodes).Nodup)
    (headNext : updated (head+stride) = node)
    (nodePrev : updated (node+stride+stride) = head)
    (nodeNext : updated (node+stride) = nodes.headD head)
    (firstPrev : updated (nodes.headD head+stride+stride) = node)
    (frameNext : ∀ p ∈ nodes, updated (p+stride) = mem (p+stride))
    (framePrev : ∀ p ∈ head::nodes, p ≠ nodes.headD head → updated (p+stride+stride) = mem (p+stride+stride)) :
    LedgerCycle updated stride head (node::nodes) := by
  intro edge inside
  cases nodes with
  | nil =>
    rcases (show edge = (head,node) ∨ edge = (node,head) by simpa [ledgerLinks] using inside) with rfl|rfl
    · exact ⟨headNext,nodePrev⟩
    · exact ⟨nodeNext,firstPrev⟩
  | cons first rest =>
    have choices : edge = (head,node) ∨ edge = (node,first) ∨ edge ∈ ledgerLinks first rest head := by
      simpa [ledgerLinks] using inside
    rcases choices with rfl|rfl|other
    · exact ⟨headNext,nodePrev⟩
    · exact ⟨nodeNext,firstPrev⟩
    · have src : edge.1 ∈ first::rest := by
        simpa only [ledgerLinks_left] using List.mem_map_of_mem (f := Prod.fst) other
      have dst : edge.2 ∈ rest++[head] := by
        simpa only [ledgerLinks_right] using List.mem_map_of_mem (f := Prod.snd) other
      have dstNe : edge.2 ≠ first := by
        intro eq
        rw [eq,List.mem_append] at dst
        rcases dst with again | same
        · exact (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp unique).2).2).1 again
        · have sameHead : first = head := List.mem_singleton.mp same
          exact (List.nodup_cons.mp unique).1 (by simp [← sameHead])
      have old := cycle edge (by simp [ledgerLinks,other])
      have eligible : edge.2 ∈ head::first::rest := by
        rcases List.mem_append.mp dst with inRest | atHead
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inRest)
        · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp atHead))
      exact ⟨(frameNext _ src).trans old.1,(framePrev _ eligible dstNe).trans old.2⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ {b offset slot index field slot' index' field' : ℕ}
    (hs : slot < 2^b) (ht : slot' < 2^b) (hf : field < 4) (hg : field' < 4)
    (eq : ledgerRowAddress b offset slot index field = ledgerRowAddress b offset slot' index' field'),
    slot = slot' ∧ index = index' ∧ field = field') ∧
  (∀ (b offset slot index field pos i key : ℕ),
    ledgerRowAddress b offset slot index field ≠ ledgerOwnerAddress b offset pos ∧
    ledgerRowAddress b offset slot index field ≠ ledgerLogAddress b offset i ∧
    ledgerOwnerAddress b offset pos ≠ ledgerLogAddress b offset i ∧
    ledgerRowAddress b offset slot index field ≠ contextAddress b 0 (offset+4*key)) ∧
  (∀ {b offset logical : ℕ} (above : offset ≤ logical),
    offset ≤ contextAddress b 0 logical) ∧
  (∀ (b offset : ℕ),
    Function.Injective (ledgerOwnerAddress b offset)) ∧
  (∀ (b offset slot index field : ℕ),
    ledgerRowAddress b offset slot index (field+1) =
      ledgerRowAddress b offset slot index field + 8*2^b) ∧
  (∀ (b offset slot index field : ℕ),
    ledgerRowAddress b offset slot index 0 + field*(8*2^b) =
      ledgerRowAddress b offset slot index field) ∧
  (∀ {b offset slot slot' i j f g : ℕ}
    (fits : slot < 2^b) (fits' : slot' < 2^b) (low : f < 4) (low' : g < 4) (different : f ≠ g),
    ledgerRowAddress b offset slot i 0 + f*(8*2^b) ≠
      ledgerRowAddress b offset slot' j 0 + g*(8*2^b)) ∧
  (∀ {b offset address : ℕ} (h : LedgerNode b offset address),
    offset ≤ address) ∧
  (∀ {b offset address : ℕ} (h : LedgerNode b offset address) (i : ℕ),
    address ≠ ledgerOwnerAddress b offset i) ∧
  (∀ {b offset a p field : ℕ} (aNode : LedgerNode b offset a)
    (pNode : LedgerNode b offset p) (positive : 0 < field) (small : field < 4),
    a ≠ p+field*(8*2^b)) ∧
  (∀ {b offset a p f g : ℕ} (aNode : LedgerNode b offset a)
    (pNode : LedgerNode b offset p) (hf : f < 4) (hg : g < 4) (different : f ≠ g),
    a+f*(8*2^b) ≠ p+g*(8*2^b)) ∧
  (∀ {b offset slot i j : ℕ} (h : i < j),
    ledgerRowAddress b offset slot i 0 < ledgerRowAddress b offset slot j 0) ∧
  (∀ {b offset p field : ℕ} (pNode : LedgerNode b offset p)
    (i : ℕ),
    ledgerOwnerAddress b offset i ≠ p+field*(8*2^b)) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let ticks := 2*(4*s.nr 2+6)+9
    let t := (arithmeticStep ledgerRowPointerCode)^[ticks] s
    t.pc = 27 ∧ t.halted = false ∧
      t.nr 4 = ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) (s.nr 0) 0 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → t.nr j = s.nr j)) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep initializeLedgerHeadCode)^[4] s
    let h := s.nr 45
    let d := s.nr 41
    t.pc = 4 ∧ t.halted = false ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      t.nm = Function.update (Function.update s.nm (h+d) h) (h+d+d) h ∧
      ∀ j ≠ 46, t.nr j = s.nr j) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep linkLedgerRowCode)^[10] s
    let h := s.nr 45
    let p := s.nr 44
    let d := s.nr 41
    let next := s.nm (h+d)
    t.pc = 10 ∧ t.halted = false ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      t.nm = Function.update (Function.update (Function.update (Function.update
        s.nm (p+d) next) (p+d+d) h) (h+d) p) (next+d+d) p ∧
      ∀ j, j ≠ 46 → j ≠ 47 → j ≠ 48 → j ≠ 49 → t.nr j = s.nr j) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep unlinkLedgerRowCode)^[9] s
    let p := s.nr 44
    let d := s.nr 41
    let next := s.nm (p+d)
    let prev := s.nm (p+d+d)
    t.pc = 9 ∧ t.halted = false ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      t.nm = Function.update (Function.update s.nm (prev+d) next) (next+d+d) prev ∧
      ∀ j, j ≠ 46 → j ≠ 47 → j ≠ 48 → j ≠ 49 → t.nr j = s.nr j) ∧
  (∀ {mem : ℕ → ℕ} {stride head : ℕ}
    (next : mem (head+stride) = head) (previous : mem (head+stride+stride) = head),
    LedgerCycle mem stride head []) ∧
  (∀ (mem : ℕ → ℕ) (stride head : ℕ) (nodes : List ℕ)
    (cycle : LedgerCycle mem stride head nodes),
    mem (head+stride) = nodes.headD head) ∧
  (∀ {mem next : ℕ → ℕ} {stride head : ℕ} {nodes : List ℕ}
    (cycle : LedgerCycle mem stride head nodes)
    (same : ∀ node ∈ head::nodes, next (node+stride) = mem (node+stride) ∧
      next (node+stride+stride) = mem (node+stride+stride)),
    LedgerCycle next stride head nodes) ∧
  (∀ {mem updated : ℕ → ℕ} {stride head node : ℕ} {before after : List ℕ}
    (cycle : LedgerCycle mem stride head (before++node::after))
    (unique : (head::(before++node::after)).Nodup)
    (writes : ∀ a ∈ head::(before++after),
      let next := mem (node+stride)
      let prev := mem (node+stride+stride)
      updated (a+stride) = (if a = prev then next else mem (a+stride)) ∧
      updated (a+stride+stride) = (if a = next then prev else mem (a+stride+stride))),
    LedgerCycle updated stride head (before++after)) ∧
  (∀ {mem : ℕ → ℕ} {stride head node : ℕ} {nodes : List ℕ}
    (cycle : LedgerCycle mem stride head nodes) (inside : node ∈ nodes),
    mem (node+stride) ∈ head::nodes ∧ mem (node+stride+stride) ∈ head::nodes) ∧
  (∀ {mem updated : ℕ → ℕ} {stride head node : ℕ} {nodes : List ℕ}
    (cycle : LedgerCycle mem stride head nodes)
    (unique : (head::node::nodes).Nodup)
    (headNext : updated (head+stride) = node)
    (nodePrev : updated (node+stride+stride) = head)
    (nodeNext : updated (node+stride) = nodes.headD head)
    (firstPrev : updated (nodes.headD head+stride+stride) = node)
    (frameNext : ∀ p ∈ nodes, updated (p+stride) = mem (p+stride))
    (framePrev : ∀ p ∈ head::nodes, p ≠ nodes.headD head → updated (p+stride+stride) = mem (p+stride+stride)),
    LedgerCycle updated stride head (node::nodes)) :=
  ⟨@ledgerRowAddress_injective,
    @ledger_tables_disjoint,
    @ledger_address_outside_io,
    @ledgerOwnerAddress_injective,
    @ledgerRowAddress_field,
    @ledgerRowAddress_add_field,
    @ledgerRow_fields_disjoint,
    @LedgerNode.above,
    @LedgerNode.ne_owner,
    @LedgerNode.ne_link,
    @LedgerNode.link_disjoint,
    @ledgerRowAddress_lt_row,
    @LedgerNode.owner_ne_link,
    @ledgerRowPointer_correct,
    @initializeLedgerHead_correct,
    @linkLedgerRow_correct,
    @unlinkLedgerRow_correct,
    @LedgerCycle.empty,
    @ledgerCycle_first,
    @LedgerCycle.congr,
    @LedgerCycle.erase,
    @LedgerCycle.neighbors,
    @LedgerCycle.prepend⟩

#print axioms solution
