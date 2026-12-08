-- Prove2me | solution 1 for OAI.Computability.BorderVNP.CellPrivate.translateClock_physical
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T20:16:11.774403+00:00
-- url     : https://prove2.me/submissions/63108413-4fd4-4f33-b833-ac1060e898a6

import Mathlib
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Theorems.hex_8a.hex_47.Thm_OAI_Computability_BorderVNP_CellSparse_Packet_Emit_Local_sweepPrinter_meter_static_width
import Theorems.hex_77.hex_87.Thm_OAI_Computability_BorderVNP_CellSparse_Packet_Emit_getRecordGuards_meter_physical
import Theorems.hex_cc.hex_13.Thm_OAI_Computability_BorderVNP_CellSparse_Packet_Emit_rangeSweep_meter_width
import Theorems.hex_e5.hex_d1.Thm_OAI_Computability_BorderVNP_CellSparse_Packet_Emit_subtotalGuards_meter_static_width
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
-- Reduced names in polynomial degree certificates.

set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.BorderVNP.CellEmitWordCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)

variable {α : Type} {ea : α → List Bool} {a b : α → List Bool}

/-- The framing table uses seven source steps per payload bit and fixed overhead. -/
theorem meter_codeWordP (xs : List Bool) : codeWordP.meter xs ≤ 10*xs.length+7 := by
  have h := codeWordP.cost_le_bound xs
  change _ ≤ (Polynomial.C 7*Polynomial.X+Polynomial.C 5).eval xs.length at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] at h
  simp only [Procedure.meter,id_eq,RationalHitting.StackLanguage.codeWord_length]
  omega

/-- The physical concatenation program has linear overhead in both of its child
executions and the words copied through its registers. -/
theorem meter_wordAppend (p : Word ea a) (q : Word ea b) (x : α) :
    (wordAppend p q).meter x ≤ 10^12*(p.meter x+q.meter x) := by
  have h := Procedure.meter_comp Procedure.append (p.pair q) x
  have hp := Procedure.meter_pair p q x
  have ha := Procedure.meter_append (a x,b x)
  have hw := p.words_le_meter x
  have hz := q.words_le_meter x
  simp only [id_eq] at hw hz
  simp only [prodCode,pairBits_length,id_eq] at ha
  unfold wordAppend
  omega

/-- Prepending a fixed prefix charges its actual length in addition to the
child's clean execution. -/
theorem meter_wordPrepend (tag : List Bool) (p : Word ea a) (x : α) :
    (wordPrepend tag p).meter x ≤ 32*(p.meter x+tag.length+1) := by
  let q := Procedure.prepend id tag
  have h := Procedure.meter_comp q p x
  have hp := q.cost_le_bound (a x)
  change q.cost (a x) ≤ (Polynomial.C (tag.length+1)).eval _ at hp
  rw [Polynomial.eval_C] at hp
  have hw := p.words_le_meter x
  simp only [id_eq] at hw
  have hq : q.meter (a x) ≤ 2*((a x).length+tag.length+1) := by
    simp only [Procedure.meter,id_eq,List.length_append]
    omega
  simpa only [wordPrepend,Procedure.meter_result] using (h.trans (by omega))

/-- A constant emitter clears its actual input and prints the fixed result. -/
theorem meter_constWord (ea : α → List Bool) (w : List Bool) (x : α) :
    (constWord (ea:=ea) w).meter x ≤ 3*((ea x).length+w.length+1) :=
  Procedure.meter_constant ea id w x

/-- Framing a computed payload is linear in its own measured execution. -/
theorem meter_framed (p : Word ea a) (x : α) : (framed p).meter x ≤ 120*p.meter x := by
  have h := Procedure.meter_comp codeWordP p x
  have hq := meter_codeWordP (a x)
  have hw := p.words_le_meter x
  simp only [id_eq] at hw
  exact h.trans (by omega)

/-- One complete native instruction record uses a marker and one framed payload. -/
theorem meter_singleRecord (p : Word ea a) (x : α) : (singleRecord p).meter x ≤ 4000*p.meter x := by
  have h := meter_wordPrepend [true] (framed p) x
  have hf := meter_framed p x
  have hw := p.words_le_meter x
  simp only [List.length_singleton] at h
  simpa only [singleRecord,Procedure.meter_congrFun] using h.trans (by omega)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

private theorem small_cons {x U : ℕ} {xs : List ℕ} (hx : x ≤ max 3 U) (h : Small U xs) :
    Small U (x::xs) := by
  intro y hy; rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · exact h y hy

private theorem small_append {U : ℕ} {xs ys : List ℕ} (h : Small U xs) (g : Small U ys) :
    Small U (xs++ys) := by
  intro x hx; rcases List.mem_append.mp hx with hx|hx
  · exact h x hx
  · exact g x hx

private theorem small_list {α : Type} {U : ℕ} (f : α → List ℕ) (xs : List α)
    (hlen : xs.length ≤ U) (h : ∀ x ∈ xs, Small U (f x)) : Small U (fieldList f xs) := by
  apply small_cons (hlen.trans (le_max_right ..))
  intro i hi
  obtain ⟨x,hx,hi⟩ := List.mem_flatMap.mp hi
  exact h x hx i hi

private theorem small_vector {xs : List ℕ} {U : ℕ}
    (hl : xs.length ≤ U) (hs : Small U xs) : Small U (vector xs) :=
  small_cons (hl.trans (le_max_right ..)) hs

private theorem port_fields {p : Port} {U : ℕ} (hp : Profile.PortBound U p) : Small U (port p) := by
  rcases hp with ⟨hb,hc,hl⟩
  intro x hx
  simp only [port,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> omega

private theorem factor_fields (f : Factor) {U : ℕ} (h : FactorFields f U) : Small U (factor f) := by
  cases f with
  | truth ws rs | sign ws rs =>
    obtain ⟨⟨⟨hw,hr⟩,hws⟩,_⟩ := h
    apply small_append (small_append (by intro x hx; simp at hx; omega)
      (small_vector hw (fun i hi => (hws i hi).trans (le_max_right ..))))
    apply small_vector (by simpa using hr)
    intro i hi
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hi
    cases b with
    | false => exact (show 0 ≤ max 3 U from Nat.zero_le _)
    | true => exact (show 1 ≤ max 3 U by omega)
  | gadget ws ids =>
    obtain ⟨⟨⟨hw,hr⟩,hws⟩,hids⟩ := h
    exact small_append (small_append (by intro x hx; simp at hx; omega)
      (small_vector hw (fun i hi => (hws i hi).trans (le_max_right ..))))
      (small_vector hr (fun i hi => (hids i hi).trans (le_max_right ..)))
  | unary w p =>
    obtain ⟨⟨_,hw,hp⟩,_⟩ := h
    apply small_append _ (port_fields hp)
    intro x hx; simp at hx; omega

private theorem record_fields (r : Record) {U : ℕ} (h : RecordFields r U) : Small U (record r) := by
  cases r with
  | zero c l p =>
    obtain ⟨⟨hc,hl,hp⟩,_⟩ := h
    exact small_append (by intro x hx; simp at hx; omega) (port_fields hp)
  | equal c l p q =>
    obtain ⟨⟨hc,hl,hp,hq⟩,_⟩ := h
    exact small_append (small_append (by intro x hx; simp at hx; omega) (port_fields hp)) (port_fields hq)
  | box id base c stride =>
    obtain ⟨_,hi,hb,hc,hs⟩ := h
    intro x hx; simp [record] at hx; omega
  | profile c p w hist rs =>
    obtain ⟨⟨hc,hw,hh,hr,hp,hrs⟩,hvalues⟩ := h
    apply small_append (small_append (small_append (small_append ?_ (port_fields hp)) ?_) ?_) ?_
    · intro x hx; simp at hx; omega
    · intro x hx; simp at hx; omega
    · exact small_vector hh (fun i hi => (hvalues i hi).trans (le_max_right ..))
    · apply small_list _ _ hr
      intro rt ht
      obtain ⟨ht,hl,ho,hc⟩ := hrs rt ht
      apply small_append (small_append ?_ (port_fields ho)) (port_fields hc)
      intro x hx; simp at hx; omega

/-- Every transported scalar is bounded by the numeric data scale or the fixed tag 3. -/
theorem words_bounded (D : Directory) (p : ℕ) {U : ℕ} (h : RawFields D p U) :
    ∀ x ∈ words D p, x ≤ max 3 U := by
  apply small_append (small_append (small_append ?_ ?_) ?_) ?_
  · intro x hx; simp at hx; have := h.privateWires; omega
  · apply small_list _ _ h.lengths.1
    intro fs hs
    obtain ⟨hl,hf⟩ := h.boxes fs hs
    exact small_list _ _ hl (fun f hmem => factor_fields f (hf f hmem))
  · exact small_list _ _ h.lengths.2.1 (fun r hr => record_fields r (h.records r hr))
  · apply small_list _ _ h.lengths.2.2
    intro bs hb
    obtain ⟨hl,ha⟩ := h.reports bs hb
    exact small_vector hl (fun x hx => (ha x hx).trans (le_max_right ..))

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellTypedRecordSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open ExactQuantumFactoring.BitStackProgram

/-- The raw scalar count of a profile header includes two list counts and eight
fields per route. -/
theorem record_profile_length (c : ℕ) (p : Port) (w : ℕ) (hs : List ℕ) (rs : List Route) :
    (record (.profile c p w hs rs)).length = 8 + hs.length + 8*rs.length := by
  have hr : (rs.flatMap route).length = 8*rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [route,port] at ih ⊢; omega
  simp [record,port,vector,fieldList,hr]; omega

private theorem route_length_le (r : Route) {U : ℕ}
    (hr : r.term ≤ U ∧ r.lanes ≤ U ∧ Profile.PortBound U r.original ∧ Profile.PortBound U r.compact) :
    (Typed.route r).length ≤ 24*(U.size+1) := by
  have ht := Nat.size_le_size hr.1
  have hl := Nat.size_le_size hr.2.1
  have ho := port_length_le r.original hr.2.2.1
  have hc := port_length_le r.compact hr.2.2.2
  simp only [Typed.route,Typed.routeFields,prodCode,pairBits_length,Nat.size_eq_bits_len]
  omega

/-- One record in the CQF procedure encoding has length linear in its actual
number of transported scalars and the maximum binary field width. -/
theorem typed_record_length (r : Record) {U : ℕ} (hu : RecordFields r U) :
    (Typed.record r).length ≤ 64*(record r).length*(U.size+1) := by
  cases r with
  | zero c l p =>
    obtain ⟨⟨hc,hl,hp⟩,_⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hl; have := port_length_le p hp
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*6*(U.size+1); omega
  | equal c l p q =>
    obtain ⟨⟨hc,hl,hp,hq⟩,_⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hl; have := port_length_le p hp; have := port_length_le q hq
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*9*(U.size+1); omega
  | box i b c s =>
    obtain ⟨_,hi,hb,hc,hs⟩ := hu
    have := Nat.size_le_size hi; have := Nat.size_le_size hb; have := Nat.size_le_size hc; have := Nat.size_le_size hs
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*5*(U.size+1); omega
  | profile c p w hist rs =>
    obtain ⟨⟨hc,hw,_,_,hp,hr⟩,hh⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hw; have := port_length_le p hp
    have hx := list_length_le Nat.bits hist U.size (fun x h => by simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (hh x h))
    have hz := list_length_le Typed.route rs (24*(U.size+1)) (fun r h => route_length_le r (hr r h))
    rw [record_profile_length]
    simp only [Typed.record,Typed.recordFields,Typed.naturals,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    nlinarith only [hx,hz,Nat.size_le_size hc,Nat.size_le_size hw,port_length_le p hp,
      Nat.zero_le (hist.length*U.size),Nat.zero_le (rs.length*U.size),Nat.zero_le U.size,Nat.zero_le hist.length,Nat.zero_le rs.length]

/-- For a fixed number of fields in each source record, only a logarithmic input
reaches the individual leaf serializer on that record. -/
theorem typed_record_length_of_field_count (D : Directory) (p : ℕ) {U B : ℕ}
    (h : RawFields D p U) (hrows : ∀ r ∈ D.records, (record r).length ≤ B) :
    ∀ r ∈ D.records, (Typed.record r).length ≤ 64*B*(U.size+1) := fun r hr =>
  (typed_record_length r (h.records r hr)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hrows _ hr)))

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellEmitAddressCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (exprBits)
open RationalHitting.StackLanguage (codeWord)

variable {α : Type} {ea : α → List Bool} {a b : α → NatExpr} {n : α → ℕ}

/-- Every layout read by the native generator lies in this common maximum. -/
theorem meter_le_addrMeter (p : Address ea a) (x : α) {d : ℕ} (hd : d ≤ 8) :
    (p d).meter x ≤ addrMeter p x := by
  unfold addrMeter
  exact Finset.le_sup (f := fun k => (p k).meter x) (Finset.mem_range.mpr (by omega))

private theorem layout_le (e : NatExpr) {d : ℕ} (h : d ≤ 8) : (exprBits d e).length ≤ layoutSize e :=
  Finset.le_sup (f := fun k => (exprBits k e).length) (Finset.mem_range.mpr (by omega))

private theorem meter_litHead (p : Procedure ea Nat.bits n) (x : α) :
    (litAddr p 0).meter x ≤ 5000*p.meter x := by
  let raw : Word ea (fun z => (n z).bits) := p.result (fun _ => rfl)
  let tag := codeWord [false] ++ codeWord [false] ++ codeWord [false]
  have h := meter_wordPrepend tag (framed raw) x
  have hf := meter_framed raw x
  have hw := p.words_le_meter x
  have hraw : raw.meter x = p.meter x := Procedure.meter_result ..
  have ht : tag.length = 9 := rfl
  rw [ht] at h
  simp only [litAddr,OAI.Computability.BorderVNP.CellSparse.Packet.Emit.litHead,Procedure.meter_congrFun]
  change (wordPrepend tag (framed raw)).meter x ≤ _
  omega

/-- Even a padded dynamic literal is printed with only linear overhead in the
input-specific numeric procedure and the fixed padding word. -/
theorem meter_litAddr (p : Procedure ea Nat.bits n) (x : α) :
    addrMeter (litAddr p) x ≤ 10^19*(p.meter x+layoutSize (.lit 0)+1) := by
  apply Finset.sup_le
  intro d hd
  have h₀ := meter_litHead p x
  cases d with
  | zero => omega
  | succ d =>
    let pad := codeWord (exprBits d (.lit 0)) ++ exprBits d (.lit 0)
    have ha := meter_wordAppend (framed (litAddr p 0)) (constWord (ea:=ea) pad) x
    have hf := meter_framed (litAddr p 0) x
    have hc := meter_constWord ea pad x
    have hw := p.words_le_meter x
    have hl := layout_le (.lit 0) (d:=d) (by simp only [Finset.mem_range] at hd; omega)
    have hpad : pad.length = 3*(exprBits d (.lit 0)).length+1 := by
      simp only [pad,List.length_append,RationalHitting.StackLanguage.codeWord_length]; omega
    rw [hpad] at hc
    simp only [litAddr]
    change (wordAppend (framed (litAddr p 0)) (constWord (ea:=ea) pad)).meter x ≤ _
    omega

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellEmitStatementCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (serialized)

variable {α : Type} {ea : α → List Bool} {a b : α → NatExpr} {s t : α → Stmt}

/-- Printing a constant statement charges its actual sparse serialization. -/
theorem meter_constStmt (ea : α → List Bool) (s : Stmt) (x : α) :
    (constStmt ea s).meter x ≤ 3*((ea x).length+(serialized 8 s).length+1) :=
  meter_constWord ea _ x

/-- Sequential composition concatenates the actual two outputs. -/
theorem meter_seqStmt (p : Statement ea s) (q : Statement ea t) (x : α) :
    (seqStmt p q).meter x ≤ 10^12*(p.meter x+q.meter x) := by
  have he (z : α) : serialized 8 (s z) ++ serialized 8 (t z) = serialized 8 (.seq (s z) (t z)) := by
    simp [serialized,CellMacro.Generator.wire,records_append]
  change ((wordAppend p q).congrFun he).meter x ≤ _
  rw [Procedure.meter_congrFun (wordAppend p q) he x]
  exact meter_wordAppend p q x

/-- A dynamic loop prints its compact body just once. -/
theorem meter_loopStmt (p : Address ea a) (q : Statement ea s) (x : α) :
    (loopStmt p q).meter x ≤ 10^20*(addrMeter p x+q.meter x+1) := by
  let payload := wordAppend (framed (p 8)) q
  have h := meter_singleRecord (wordPrepend [true,false] payload) x
  have h₁ := meter_wordPrepend [true,false] payload x
  have h₂ := meter_wordAppend (framed (p 8)) q x
  have h₃ := meter_framed (p 8) x
  have h₄ := meter_le_addrMeter p x (d:=8) (by decide)
  change payload.meter x ≤ _ at h₂
  simp only [List.length_cons,List.length_nil] at h₁
  exact h.trans (by omega)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketInputSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open CellMacro.Generator RationalHitting.StackLanguage

private theorem flatMap_le {α β : Type} (xs : List α) (f : α → List β) (w : α → ℕ) (C : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ C*w x) : (xs.flatMap f).length ≤ C*(xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (.tail _ hy))

private theorem record_length_le (r : Record) : (record r).length ≤ r.guardMassBound := by
  cases r with
  | zero c l p | equal c l p q | box id b c stride => simp [record,port,Record.guardMassBound]
  | profile c p w hist rs =>
    have hr := flatMap_le rs route (fun _ => 1) 8 (fun _ _ => le_rfl)
    simp only [List.map_const',List.sum_replicate_nat,Nat.mul_one] at hr
    simp only [record,Record.guardMassBound,port,vector,fieldList,List.length_cons,List.length_append,List.length_nil]
    nlinarith [Nat.zero_le (w*hist.length),Nat.zero_le (w*rs.length)]

private theorem boxes_words_le (bs : List (List Factor)) :
    (bs.flatMap (fieldList factor)).length ≤
      bs.length + 5*(bs.map fun fs => (fs.map Factor.staticMass).sum).sum := by
  induction bs with
  | nil => simp
  | cons fs bs ih =>
    have h := flatMap_le fs factor Factor.staticMass 5 (fun f _ => factor_length_le f)
    simp only [List.flatMap_cons,List.length_append,fieldList,List.length_cons,List.map_cons,List.sum_cons] at ⊢
    omega

private theorem reports_words (reports : List (List ℕ)) :
    (reports.flatMap vector).length = reports.length + (reports.map List.length).sum := by
  induction reports with
  | nil => rfl
  | cons bs r ih => simp [vector,ih]; omega

/-- Number of transported scalar fields; all emitted private factors and public rows
are charged directly to the input that contains them. -/
theorem words_length_le (D : Directory) (p : ℕ) : (words D p).length ≤
    5*storedMass D + D.recordMass + D.reportWidth + D.reportedCounts.length + 4 := by
  have hb := boxes_words_le D.boxes
  have hr := flatMap_le D.records record Record.guardMassBound 1 (fun r _ => by simpa using record_length_le r)
  simp only [Nat.one_mul] at hr
  simp only [words,fieldList,List.length_append,List.length_cons,List.length_nil,
    storedMass,Directory.recordMass,Directory.reportWidth,reports_words]
  omega

private theorem scalar_records_le (ws : List ℕ) {L : ℕ} (h : ∀ x ∈ ws, x.size ≤ L) :
    (records (ws.map Nat.bits)).length ≤ ws.length*(2*L+2) := by
  induction ws with
  | nil => simp [records]
  | cons x ws ih =>
    have ht := ih fun y hy => h y (.tail _ hy)
    have hx := h x List.mem_cons_self
    simp only [List.map_cons,records,List.length_cons,List.length_append,codeWord_length,Nat.size_eq_bits_len]
    rw [Nat.succ_mul ws.length]
    omega

/-- Bounding all stored one-copy factors and the public rows bounds the number
of transported scalars quadratically in the local load scale. -/
theorem words_length_from_static (D : Directory) (p : ℕ) {A M : ℕ}
    (hstatic : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) :
    (words D p).length ≤ (8*A+4)*(M+1)^2 := by
  let X := M+1
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hX2 : X ≤ X^2 := by simpa [pow_two] using Nat.mul_le_mul_left X hX
  have hr := hstatic.records
  have hd := hstatic.digits
  have hl := hstatic.reports.trans (Nat.mul_le_mul_left A hX2)
  have hw : 5*storedMass D + D.recordMass + D.reportWidth + D.reportedCounts.length + 4 ≤
      (8*A+4)*X^2 := by
    change storedMass D ≤ A*X^2 at hstore
    change D.recordMass ≤ A*X^2 at hr
    change D.reportWidth ≤ A*X^2 at hd
    nlinarith only [hstore,hr,hd,hl,hX2,hX]
  exact (words_length_le D p).trans hw

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketTypedDecoder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram

/-- The native private parser has a quadratic time polynomial in the public packet length. -/
theorem decoder_quadratic : ∃ C : ℕ, ∀ n : ℕ, decoder.bound.eval n = C*(n+1)^2 := by
  refine ⟨3*physicalReader.scale+1, fun n => ?_⟩
  change (Polynomial.C (3*physicalReader.scale+1)*(Polynomial.X+1)^2).eval n = _
  simp

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalFactorLength
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open ExactQuantumFactoring.BitStackProgram

private theorem naturals_width (xs : List ℕ) {U : ℕ} (h : ∀ x ∈ xs, x ≤ U) :
    (Typed.naturals xs).length ≤ xs.length*(2*U.size+2)+1 :=
  OAI.Computability.BorderVNP.CellSparse.Packet.list_length_le Nat.bits xs U.size fun x hx => by
    simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (h x hx)

private theorem booleans_width (xs : List Bool) :
    (Typed.booleans xs).length ≤ xs.length*4+1 :=
  OAI.Computability.BorderVNP.CellSparse.Packet.list_length_le Procedure.boolCode xs 1 (fun _ _ => le_rfl)

/-- The typed encoding of a factor scales with its transported scalar count,
including every stored gadget ID. -/
theorem typed_factor_length (f : Factor) {U : ℕ} (hf : FactorFields f U) :
    (Typed.factor f).length ≤ 32*(factor f).length*(U.size+1) := by
  cases f with
  | truth ws rs | sign ws rs =>
    obtain ⟨⟨_,hw⟩,_⟩ := hf
    have w := naturals_width ws hw
    have r := booleans_width rs
    simp only [Typed.factor,Typed.factorFields,sumCode,List.length_cons,prodCode,pairBits_length,
      factor,vector,List.length_append,List.length_nil,List.length_map]
    nlinarith only [w,r,Nat.zero_le (ws.length*U.size),Nat.zero_le (rs.length*U.size),
      Nat.zero_le ws.length,Nat.zero_le rs.length,Nat.zero_le U.size]
  | gadget ws rs =>
    obtain ⟨⟨_,hw⟩,hr⟩ := hf
    have w := naturals_width ws hw
    have r := naturals_width rs hr
    simp only [Typed.factor,Typed.factorFields,sumCode,List.length_cons,prodCode,pairBits_length,
      factor,vector,List.length_append,List.length_nil]
    nlinarith only [w,r,Nat.zero_le (ws.length*U.size),Nat.zero_le (rs.length*U.size),
      Nat.zero_le ws.length,Nat.zero_le rs.length,Nat.zero_le U.size]
  | unary i p =>
    obtain ⟨⟨_,hi,hp⟩,_⟩ := hf
    have h := Nat.size_le_size hi
    have hp' := OAI.Computability.BorderVNP.CellSparse.Packet.port_length_le p hp
    simp only [Typed.factor,Typed.factorFields,sumCode,List.length_cons,prodCode,pairBits_length,
      Nat.size_eq_bits_len]
    change _ ≤ 32*5*(U.size+1)
    omega

/-- The same typed factor size charged to its one-copy table mass. -/
theorem typed_factor_length_of_mass (f : Factor) {U : ℕ} (hf : FactorFields f U) :
    (Typed.factor f).length ≤ 160*f.staticMass*(U.size+1) := by
  exact (typed_factor_length f hf).trans (by
    calc 32*(factor f).length*(U.size+1) ≤ 32*(5*f.staticMass)*(U.size+1) :=
           Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (OAI.Computability.BorderVNP.CellSparse.Packet.factor_length_le f))
         _ = _ := by ring)

namespace Emit.Local

end Emit.Local
end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellTypedDirectorySize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open ExactQuantumFactoring.BitStackProgram

private theorem list_charge {α : Type} (raw : α → List ℕ) (enc : α → List Bool) (xs : List α)
    {C W : ℕ} (hW : 0 < W) (hr : ∀ x ∈ xs, 0 < (raw x).length)
    (he : ∀ x ∈ xs, (enc x).length ≤ C*(raw x).length*W) :
    (listCode enc xs).length ≤ (2*C+2)*(fieldList raw xs).length*W := by
  induction xs with
  | nil =>
    change 1 ≤ (2*C+2)*1*W
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | cons x xs ih =>
    have hx := he x List.mem_cons_self
    have hpos := hr x List.mem_cons_self
    have htail := ih (fun z hz => hr z (.tail _ hz)) (fun z hz => he z (.tail _ hz))
    have hlen : (fieldList raw (x::xs)).length = (raw x).length + (fieldList raw xs).length := by
      simp only [fieldList,List.flatMap_cons,List.length_cons,List.length_append,Nat.add_assoc]
    rw [listCode_length_cons,hlen,Nat.mul_add,Nat.add_mul]
    apply Nat.add_le_add _ htail
    calc 2*(enc x).length+2 ≤ 2*(C*(raw x).length*W)+2*((raw x).length*W) := by
           have h := Nat.mul_pos hpos hW
           omega
         _ = _ := by ring

private theorem typed_vector (bs : List ℕ) {U : ℕ} (h : ∀ i ∈ bs, i ≤ U) :
    (Typed.naturals bs).length ≤ 4*(vector bs).length*(U.size+1) := by
  have hh := list_charge (fun i : ℕ => [i]) Nat.bits bs (C := 1) (W := U.size+1)
    (by omega) (fun _ _ => by simp)
    (fun i hi => by simp only [List.length_singleton,Nat.size_eq_bits_len,Nat.one_mul]; have := Nat.size_le_size (h i hi); omega)
  have hv : fieldList (fun i : ℕ => [i]) bs = vector bs := by simp [fieldList,vector]
  simpa only [hv] using hh

/-- The complete typed CQF directory has length linear in its scalar count and largest
field width. Every stored factor is charged, including factors in unreferenced boxes. -/
theorem typed_directory_length (D : Directory) (p : ℕ) {U : ℕ} (h : RawFields D p U) :
    (Typed.directory D).length ≤ 300*(words D p).length*(U.size+1) := by
  let W := U.size+1
  have hW : 0 < W := by dsimp [W]; omega
  have hf (f : Factor) : 0 < (factor f).length := by cases f <;> simp [factor,port,vector]
  have hr (r : Record) : 0 < (record r).length := by cases r <;> simp [record,port,vector,fieldList]
  have hbox (fs : List Factor) (hm : fs ∈ D.boxes) :
      (listCode Typed.factor fs).length ≤ 66*(fieldList factor fs).length*W :=
    list_charge factor Typed.factor fs (C := 32) hW (fun f _ => hf f)
      (fun f hf' => typed_factor_length f ((h.boxes fs hm).2 f hf'))
  have hb := list_charge (fieldList factor) (listCode Typed.factor) D.boxes (C := 66) hW
    (fun fs _ => by simp [fieldList]) hbox
  have hrec := list_charge record Typed.record D.records (C := 64) hW (fun r _ => hr r)
    (fun r hm => typed_record_length r (h.records r hm))
  have hrep := list_charge vector Typed.naturals D.reportedCounts (C := 4) hW
    (fun bs _ => by simp [vector]) (fun bs hm => typed_vector bs ((h.reports bs hm).2))
  simp only [Typed.directory,prodCode,pairBits_length,words,List.length_append,List.length_singleton]
  change _ ≤ 300*(1+_+_+_)*W
  rw [show 300*(1+(fieldList (fieldList factor) D.boxes).length+(fieldList record D.records).length+
      (fieldList vector D.reportedCounts).length)*W =
      300*W+300*((fieldList (fieldList factor) D.boxes).length*W)+300*((fieldList record D.records).length*W)+
      300*((fieldList vector D.reportedCounts).length*W) by ring]
  rw [Nat.mul_assoc] at hb hrec hrep
  omega

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellRecordEmitCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- A raw per-record field count and the maximum binary integer width control
the small words submitted to the isolated compiler. -/
theorem rowInputs_of_fields (D : Directory) (p : ℕ) {U B : ℕ} (h : RawFields D p U)
    (hrows : ∀ r ∈ D.records, (Packet.record r).length ≤ B) :
    RowInputs D ((64*B+3)*(U.size+1)) := by
  intro r hr
  have := typed_record_length_of_field_count D p h hrows r hr
  have := Nat.size_le_size h.lengths.1
  simp only [prodCode,pairBits_length,Nat.size_eq_bits_len]
  rw [Nat.add_mul]
  omega

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellRecordEmitPhysicalCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- The public pass also works with a binary width bound directly, allowing
record addresses to depend on both the base input and the stretching factor. -/
theorem getRecordGuards_meter_of_width (A B j R : ℕ) :
    ∃ K k : ℕ, 0 < K ∧ 0 < k ∧ ∀ (D : Directory) (p M E U L : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U →
      1 ≤ L → U.size+1 ≤ B*L^j → (∀ r ∈ D.records, (Packet.record r).length ≤ R) →
      getRecordGuards.meter D ≤ K*(M+E+1)^20*L^k := by
  let c₁ := 300*(8*A+4)*B
  let c₂ := (64*R+3)*B
  let c := max c₁ c₂
  obtain ⟨K,k,h⟩ := getRecordGuards_meter_physical c j
  refine ⟨K+1,k+1,by omega,by omega,?_⟩
  intro D p M E U L hs hm hr hL hw hrows
  apply (h D M E L hL ?_ ?_).trans
  · exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.pow_le_pow_right hL (by omega))
  · apply (typed_directory_length D p hr).trans
    have hW := words_length_from_static D p hs hm
    calc _ ≤ 300*((8*A+4)*(M+1)^2)*(B*L^j) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hW) hw
         _ = c₁*(M+1)^2*L^j := by dsimp [c₁]; ring
         _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_max_left ..) (Nat.pow_le_pow_left (by omega) _))
  · intro r hx
    apply (rowInputs_of_fields D p hr hrows r hx).trans
    calc _ ≤ (64*R+3)*(B*L^j) := Nat.mul_le_mul_left _ hw
         _ = c₂*L^j := (Nat.mul_assoc ..).symm
         _ ≤ c*L^j := Nat.mul_le_mul_right _ (le_max_right ..)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellTypedBlockSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- Field widths of resolved references are inherited from the original public records
and the actual referenced private tables. A missing private table has no factors. -/
theorem resolved_fields (D : Directory) {p U : ℕ} (h : RawFields D p U) (b : BoxBlock)
    (hb : b ∈ D.blocks) : b.base ≤ U ∧ b.copies ≤ U ∧ b.stride ≤ U ∧
      ∀ f ∈ b.factors, FactorFields f U := by
  obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp hb
  cases r with
  | zero | equal | profile => contradiction
  | box id base c stride =>
    change some (⟨base,c,stride,D.boxes.getD id []⟩ : BoxBlock) = some b at he
    obtain rfl := Option.some.inj he
    obtain ⟨_,_,hbase,hc,hs⟩ := h.records (.box id base c stride) hr
    refine ⟨hbase,hc,hs,?_⟩
    intro f hf
    by_cases hi : id < D.boxes.length
    · exact (h.boxes D.boxes[id] (List.getElem_mem hi)).2 f
        (by simpa only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some] using hf)
    · simp only [List.getD,List.getElem?_eq_none (Nat.le_of_not_gt hi),Option.getD_none,List.not_mem_nil] at hf

private theorem factor_list_length (fs : List Factor) {U : ℕ}
    (h : ∀ f ∈ fs, FactorFields f U) :
    (listCode Typed.factor fs).length ≤ 2*(fs.length+factorMass fs)*(U.size+1)+1 := by
  induction fs with
  | nil => simp [listCode,factorMass]
  | cons f fs ih =>
    have hx := typed_factor_length_of_mass f (h f List.mem_cons_self)
    have hi := ih (fun x hx => h x (.tail _ hx))
    simp only [factorMass,List.map_cons,List.sum_cons,List.length_cons,listCode_length_cons] at hi ⊢
    nlinarith only [hx,hi,Nat.zero_le (f.staticMass*(U.size+1)),Nat.zero_le U.size]

private theorem block_entry_length (b : BoxBlock) {U : ℕ}
    (h : b.base ≤ U ∧ b.copies ≤ U ∧ b.stride ≤ U ∧ ∀ f ∈ b.factors, FactorFields f U) :
    2*(blockCode b).length+2 ≤
      8*(4+b.factors.length+factorMass b.factors)*(U.size+1) := by
  have hl := factor_list_length b.factors h.2.2.2
  have hb := Nat.size_le_size h.1
  have hc := Nat.size_le_size h.2.1
  have hs := Nat.size_le_size h.2.2.1
  simp only [blockCode,prodCode,pairBits_length,Nat.size_eq_bits_len]
  nlinarith only [hl,hb,hc,hs,Nat.zero_le (b.factors.length*(U.size+1)),
    Nat.zero_le (factorMass b.factors*(U.size+1)),Nat.zero_le U.size]

/-- Resolving repeated private references increases stored data only according to the
actual one-copy sweep mass and the widths of the original scalar fields. -/
theorem resolved_length_le (D : Directory) {p U : ℕ} (h : RawFields D p U) :
    (listCode blockCode D.blocks).length ≤ 8*D.boxMass*(U.size+1) := by
  have gen (bs : List BoxBlock) (hh : ∀ b ∈ bs, b ∈ D.blocks) :
      (listCode blockCode bs).length ≤
        8*((bs.map fun b => 4+b.factors.length+factorMass b.factors).sum+1)*(U.size+1) := by
    induction bs with
    | nil => simp [listCode]; omega
    | cons b bs ih =>
      have hi := ih (fun z hz => hh z (.tail _ hz))
      have hx := block_entry_length b (resolved_fields D h b (hh b List.mem_cons_self))
      simp only [listCode_length_cons,List.map_cons,List.sum_cons]
      nlinarith only [hi,hx]
  exact gen D.blocks (fun _ hx => hx)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBoxSpanWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- The raw numerical maximum enters the block-span estimate only through its binary width. -/
theorem blockSpan_static_width (D : Directory) (p : ℕ) {A M U : ℕ} (hs : D.StaticBounds A M)
    (hstore : storedMass D ≤ A*(M+1)^2) (h : RawFields D p U) :
    blockSpan D ≤ (300*(8*A+4)+8*A)*(M+1)^2*(U.size+1) := by
  have hw := words_length_from_static D p hs hstore
  have hd := (typed_directory_length D p h).trans
    (Nat.mul_le_mul_right (U.size+1) (Nat.mul_le_mul_left 300 hw))
  have hm : M+1 ≤ (M+1)^2 := Nat.le_self_pow (by decide) _
  have hb := (resolved_length_le D h).trans
    (Nat.mul_le_mul_right (U.size+1) (Nat.mul_le_mul_left 8 (hs.boxes.trans (Nat.mul_le_mul_left A hm))))
  exact (Nat.add_le_add hd hb).trans_eq (by ring)

/-- An actual degree-`d` clock on box span gives degree `2*d` in local load and
degree `j*d` in any global width scale controlling the scalar fields. -/
theorem meter_width_of_blockSpan {β : Type} {eb : β → List Bool} {f : Directory → β}
    {d : ℕ} {prog : Procedure Typed.directory eb f} (hp : Procedure.Measured blockSpan d prog id)
    (A B j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      prog.meter D ≤ C*(M+1)^(2*d)*L^(j*d) := by
  obtain ⟨K,hK⟩ := hp
  let H := (300*(8*A+4)+8*A)*B
  refine ⟨(K+1)*(H+1)^d,by positivity,?_⟩
  intro D p M U L hL hs hstore h hu
  have hb := (blockSpan_static_width D p hs hstore h).trans (Nat.mul_le_mul_left _ hu)
  let S := (M+1)^2*L^j
  have hS : 0 < S := by dsimp [S]; positivity
  have hspan : blockSpan D+1 ≤ (H+1)*S := by
    have : (300*(8*A+4)+8*A)*(M+1)^2*(B*L^j) = H*S := by dsimp [H,S]; ring
    rw [this] at hb
    rw [Nat.add_mul,Nat.one_mul]; omega
  calc prog.meter D ≤ K*(blockSpan D+1)^d := hK D
       _ ≤ (K+1)*((H+1)*S)^d := Nat.mul_le_mul (Nat.le_succ K) (Nat.pow_le_pow_left hspan d)
       _ = _ := by simp only [S,Nat.mul_pow,← pow_mul,Nat.mul_assoc]

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrivateTranslateBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- The three sequencing operations between the four directory passes add only
a fixed linear factor. -/
theorem meter_checkStmt (D : Directory) : checkStmt.meter D ≤ 10^36*passMeters D := by
  let totals := subtotalGuardsStmt (Procedure.identity Typed.directory)
  let count := seqStmt rangeSweep totals
  let signed := seqStmt factorSweep count
  have h₁ := meter_seqStmt rangeSweep totals D
  have h₂ := meter_seqStmt factorSweep count D
  have h₃ := meter_seqStmt getRecordGuards signed D
  change count.meter D ≤ _ at h₁
  change signed.meter D ≤ _ at h₂
  change checkStmt.meter D ≤ _ at h₃
  change _ ≤ 10^36*(getRecordGuards.meter D+factorSweep.meter D+rangeSweep.meter D+totals.meter D)
  omega

/-- The guessed wire count is a single binary word. Both the source and the
fixed address-layout padding are included in the actual printer cost. -/
theorem meter_guessPrefix (k : ℕ) :
    guessPrefix.meter k ≤ 10^41*(k.bits.length+layoutSize (.lit 0)+(CellMacro.Generator.serialized 8 (.fixed .guess)).length+1) := by
  have h := meter_loopStmt (litAddr (Procedure.identity Nat.bits)) (constStmt Nat.bits (.fixed .guess)) k
  have hl := meter_litAddr (Procedure.identity Nat.bits) k
  have hi := Procedure.meter_identity Nat.bits k
  have hc := meter_constStmt Nat.bits (.fixed .guess) k
  exact h.trans (by omega)

/-- Printing the top-level program adds the binary guessing prefix and projects
the typed directory once. -/
theorem meter_programStmt (D : Directory) (k : ℕ) :
    programStmt.meter (k,D) ≤ 10^51*(passMeters D + guessPrefix.meter k + (Typed.input (k,D)).length+1) := by
  let p := Procedure.first Nat.bits Typed.directory
  let q := Procedure.second Nat.bits Typed.directory
  have hs := meter_seqStmt (guessPrefix.comp p) (checkStmt.comp q) (k,D)
  have hp := Procedure.meter_comp guessPrefix p (k,D)
  have hq := Procedure.meter_comp checkStmt q (k,D)
  have h₁ := Procedure.meter_first Nat.bits Typed.directory (k,D)
  have h₂ := Procedure.meter_second Nat.bits Typed.directory (k,D)
  have h₃ := meter_checkStmt D
  change p.meter (k,D) ≤ _ at h₁
  change q.meter (k,D) ≤ _ at h₂
  change (guessPrefix.comp p).meter (k,D) ≤ 6*(p.meter (k,D)+guessPrefix.meter k) at hp
  change (checkStmt.comp q).meter (k,D) ≤ 6*(q.meter (k,D)+checkStmt.meter D) at hq
  change _ ≤ 10^51*(passMeters D + guessPrefix.meter k + (prodCode Nat.bits Typed.directory (k,D)).length+1)
  exact hs.trans (by omega)

/-- The typed decoder's actual charge is uniformly quadratic in the literal
wire packet length, including the complete decoded tuple. -/
theorem meter_decoder : ∃ C : ℕ, ∀ (D : Directory) (k : ℕ),
    Native.decoder.meter (k,D) ≤ C*((bits D k).length+1)^2 := by
  obtain ⟨C,hC⟩ := Native.decoder_quadratic
  refine ⟨2*C+3,fun D k => ?_⟩
  have hc := Native.decoder.cost_le_bound (k,D)
  have hl := Native.decoder.output_length_le (k,D)
  change _ ≤ Native.decoder.bound.eval (bits D k).length at hc
  change (Typed.input (k,D)).length ≤ (bits D k).length + Native.decoder.bound.eval (bits D k).length at hl
  rw [hC] at hc hl
  change Native.decoder.cost (k,D)+(bits D k).length+(Typed.input (k,D)).length+1 ≤ _
  have h : (bits D k).length+1 ≤ ((bits D k).length+1)^2 := by nlinarith
  nlinarith

end CellSparse.Packet.Emit

namespace CellPrivate

open CellSparse ExactQuantumFactoring.BitStackProgram

/-- All remaining compiler charges are the four explicit sparse passes. Packet
decoding is quadratic and the guessing-prefix fields contribute linearly. -/
theorem translateClock_le_passes : ∃ C : ℕ, ∀ D k,
    translateClock D k ≤ C*(Packet.Emit.passMeters D + ((Packet.bits D k).length+1)^2 + k.bits.length+1) := by
  obtain ⟨A,hA⟩ := Packet.Emit.meter_decoder
  let pad := Packet.Emit.layoutSize (.lit 0) + (CellMacro.Generator.serialized 8 (.fixed .guess)).length
  refine ⟨10^96*(A+pad+2),fun D k => ?_⟩
  have ht : translateClock D k ≤ 32*Packet.Emit.compiler.meter (k,D) := by
    simp only [translateClock,Procedure.meter,id_eq]
    omega
  have h := Procedure.meter_comp Packet.Emit.programStmt Packet.Native.decoder (k,D)
  have hp := Packet.Emit.meter_programStmt D k
  have hg := Packet.Emit.meter_guessPrefix k
  have hd := hA D k
  have hz := Packet.Native.decoder.words_le_meter (k,D)
  change _ ≤ 6*(Packet.Native.decoder.meter (k,D)+Packet.Emit.programStmt.meter (k,D)) at h
  change (Packet.bits D k).length + (Packet.Typed.input (k,D)).length + 1 ≤ Packet.Native.decoder.meter (k,D) at hz
  change Packet.Emit.guessPrefix.meter k ≤ 10^41*(k.bits.length+Packet.Emit.layoutSize (.lit 0)+
    (CellMacro.Generator.serialized 8 (.fixed .guess)).length+1) at hg
  have hg' : Packet.Emit.guessPrefix.meter k ≤ 10^41*(k.bits.length+pad+1) := by simpa [pad,Nat.add_assoc] using hg
  let s := Packet.Emit.passMeters D + ((Packet.bits D k).length+1)^2 + k.bits.length+1
  have hs : ((Packet.bits D k).length+1)^2 ≤ s := by dsimp [s]; omega
  have hs' : 1 ≤ s := by dsimp [s]; omega
  have hA' := Nat.mul_le_mul_left A hs
  have hpad := Nat.mul_le_mul_left pad hs'
  change translateClock D k ≤ 10^96*(A+pad+2)*s
  change _ ≤ 6*(Packet.Native.decoder.meter (k,D)+Packet.Emit.programStmt.meter (k,D)) at h
  change Packet.Emit.compiler.meter (k,D) ≤ _ at h
  have hp' : Packet.Emit.passMeters D + k.bits.length+1 ≤ s := by dsimp [s]; omega
  nlinarith only [ht,h,hp,hg',hd,hz,hs,hs',hA',hpad,hp']

end CellPrivate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrivateTranslateScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

/-- The first packet field contains the entire private wire count in binary. -/
theorem privateBits_le_packet (D : Directory) (k : ℕ) : k.bits.length ≤ (bits D k).length := by
  obtain ⟨tail,ht⟩ : ∃ tail : List Bool, bits D k = true :: (RationalHitting.StackLanguage.codeWord k.bits ++ tail) :=
    ⟨_,rfl⟩
  rw [ht,List.length_cons,List.length_append,RationalHitting.StackLanguage.codeWord_length]
  omega

/-- A common load and numerical bit bound control both the public transport
packet and the internal typed directory on which the four private passes run. -/
theorem compiler_input_sizes (A B j : ℕ) : ∃ C : ℕ, ∀ (D : Directory) k M E U L,
    1 ≤ L → D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D k U →
    U.size+1 ≤ B*L^j →
    (bits D k).length ≤ C*(M+E+1)^2*L^j ∧
    (Typed.directory D).length ≤ C*(M+E+1)^2*L^j := by
  refine ⟨320*(8*A+4)*(B+3),fun D k M E U L hL hs hm hr hu => ?_⟩
  have hw := words_length_from_static D k hs hm
  have ht := typed_directory_length D k hr
  have hp := OAI.Computability.BorderVNP.CellSparse.Packet.scalar_records_le (words D k) (L:=(max 3 U).size)
    (fun x hx => Nat.size_le_size (words_bounded D k hr x hx))
  have hwidth : (max 3 U).size ≤ U.size+2 := by
    by_cases h : 3 ≤ U
    · rw [max_eq_right h]; omega
    · rw [max_eq_left (by omega)]
      have h3 : (3:ℕ).size = 2 := by decide
      omega
  have h1 := Nat.one_le_pow j L hL
  have hfield : 2*(max 3 U).size+2 ≤ 2*(B+3)*L^j := by nlinarith
  have hwords : (words D k).length ≤ (8*A+4)*(M+E+1)^2 :=
    hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  let core := (8*A+4)*(B+3)*(M+E+1)^2*L^j
  constructor
  · calc
      (bits D k).length ≤ _ := hp
      _ ≤ ((8*A+4)*(M+E+1)^2)*(2*(B+3)*L^j) := Nat.mul_le_mul hwords hfield
      _ = 2*core := by dsimp [core]; ring
      _ ≤ 320*core := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by dsimp [core]; ring
  · calc
      (Typed.directory D).length ≤ _ := ht
      _ ≤ 300*((8*A+4)*(M+E+1)^2)*((B+3)*L^j) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hwords) (hu.trans (Nat.mul_le_mul_right _ (by omega)))
      _ = 300*core := by dsimp [core]; ring
      _ ≤ 320*core := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by dsimp [core]; ring

end CellSparse.Packet

namespace CellPrivate

open CellSparse

/-- With one common expanded-size bound `W` and a separate field bit length
`L`, the four actual sparse passes and a quadratic-size packet give the stated
full translator clock. The exponent of `W` is preserved. -/
theorem translateClock_of_degree (d : ℕ) (hd : 4 ≤ d) : ∃ C : ℕ, ∀ (D : Directory) k B W L j,
    1 ≤ W → 1 ≤ L →
    Packet.Emit.passMeters D ≤ B*W^d*L^j →
    (Packet.bits D k).length ≤ B*W^2*L^j →
    translateClock D k ≤ C*(B+1)^2*W^d*L^(j+j+2) := by
  obtain ⟨C,hC⟩ := translateClock_le_passes
  refine ⟨3*C,fun D k B W L j hW hL hpasses hpacket => ?_⟩
  let T := (B+1)^2*W^d*L^(j+j+2)
  have hB : B ≤ (B+1)^2 := by nlinarith
  have hp : Packet.Emit.passMeters D ≤ T := hpasses.trans (by
    dsimp [T]
    gcongr; omega)
  have hW2 : 1 ≤ W^2 := Nat.one_le_pow _ _ hW
  have hLj := Nat.one_le_pow j L hL
  have hl : (Packet.bits D k).length+1 ≤ (B+1)*W^2*L^j := by
    have := Nat.mul_le_mul hW2 hLj
    nlinarith
  have hlen : ((Packet.bits D k).length+1)^2 ≤ T := calc
    _ ≤ ((B+1)*W^2*L^j)^2 := Nat.pow_le_pow_left hl 2
    _ = (B+1)^2*W^4*L^(j+j) := by rw [pow_add]; ring
    _ ≤ T := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left ((B+1)^2)
        (Nat.pow_le_pow_right hW hd)) (Nat.pow_le_pow_right hL (show j+j ≤ j+j+2 by omega))
  have hpriv := Packet.privateBits_le_packet D k
  have hlin : (Packet.bits D k).length+1 ≤ ((Packet.bits D k).length+1)^2 := by nlinarith
  have hsum : Packet.Emit.passMeters D+((Packet.bits D k).length+1)^2+k.bits.length+1 ≤ 3*T := by omega
  calc
    translateClock D k ≤ _ := hC D k
    _ ≤ C*(3*T) := Nat.mul_le_mul_left C hsum
    _ = _ := by dsimp [T]; ring

end CellPrivate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSignedRangeSweepCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

private theorem prepared_sweep_width {ps : Directory → Local.Params} (mode : Local.Pass)
    (hp : Procedure Typed.directory Local.paramsCode ps)
    (measured : Procedure.Measured blockSpan 30 (hp.pair (Procedure.identity Typed.directory)) id)
    (hw : ∀ (D : Directory) {p U : ℕ}, RawFields D p U → Local.ParamsWidth (ps D) (U.size+1))
    (A T B j : ℕ) :
    ∃ C k : ℕ, 0 < C ∧ 0 < k ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (Local.sweepStmt mode (Procedure.identity Typed.directory) hp).meter D ≤ C*(M+1)^62*L^k := by
  obtain ⟨P,hP,prep⟩ := meter_width_of_blockSpan measured A B j
  obtain ⟨S,k,hS,hk,sweep⟩ := Local.sweepPrinter_meter_static_width mode A T B j
  refine ⟨6*(P+S),max (j*30) k,by positivity,lt_max_of_lt_right hk,?_⟩
  intro D p M U L hL hs hstore hraw hu ht
  have hp' := prep D p M U L hL hs hstore hraw hu
  have hd := hw D hraw
  have hw' : Local.ParamsWidth (ps D) (B*L^j) :=
    ⟨hd.1.trans hu,hd.2.1.trans hu,hd.2.2.trans hu⟩
  have hs' := sweep (ps D) D p M U L hL hs hstore hraw hu hw' ht
  let t := (M+1)^62*L^(max (j*30) k)
  have h₁ : (hp.pair (Procedure.identity Typed.directory)).meter D ≤ P*t := by
    calc _ ≤ P*(M+1)^(2*30)*L^(j*30) := hp'
      _ ≤ P*(M+1)^62*L^(max (j*30) k) := Nat.mul_le_mul
        (Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by omega) (by decide)))
        (Nat.pow_le_pow_right hL (le_max_left ..))
      _ = P*t := Nat.mul_assoc ..
  have h₂ : (Local.sweepPrinter mode).meter (ps D,D) ≤ S*t := by
    calc _ ≤ S*(M+1)^62*L^k := hs'
      _ ≤ S*(M+1)^62*L^(max (j*30) k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (le_max_right ..))
      _ = S*t := Nat.mul_assoc ..
  have hcomp := Procedure.meter_comp (Local.sweepPrinter mode) (hp.pair (Procedure.identity Typed.directory)) D
  change (Local.sweepStmt mode (Procedure.identity Typed.directory) hp).meter D ≤
    6*((hp.pair (Procedure.identity Typed.directory)).meter D+(Local.sweepPrinter mode).meter (ps D,D)) at hcomp
  exact hcomp.trans (by
    calc 6*((hp.pair (Procedure.identity Typed.directory)).meter D+(Local.sweepPrinter mode).meter (ps D,D))
        ≤ 6*(P*t+S*t) := Nat.mul_le_mul_left _ (Nat.add_le_add h₁ h₂)
      _ = _ := by dsimp only [t]; ring)

/-- The real signed-factor pass prepares the zero parameter tuple, retains the typed
directory, and prints every original signed factor with a uniform physical clock. -/
theorem factorSweep_meter_width (A T B j : ℕ) :
    ∃ C k : ℕ, 0 < C ∧ 0 < k ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      factorSweep.meter D ≤ C*(M+1)^62*L^k := by
  unfold factorSweep
  apply prepared_sweep_width
  · exact Procedure.Measured.of_degree _ _ (by decide) _ _ (by set_option maxRecDepth 40000 in set_option maxHeartbeats 6000000 in exact ((@Nat.le_trans _ 1 _ (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))))) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))))))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 0 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.numeral _))) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _)))))))) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))))) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))))))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 0 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.numeral _))) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _)))))))))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))))) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))))))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 0 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.numeral _))) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))) (StackProcedure.DegreeCertificate.comp _ _ 1 1 (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _)))) (StackProcedure.DegreeCertificate.c _))))))))))) (StackProcedure.DegreeCertificate.add _ _ 1 1 (StackProcedure.DegreeCertificate.x ) (StackProcedure.DegreeCertificate.add _ _ 1 0 (StackProcedure.DegreeCertificate.mul _ _ 0 1 (StackProcedure.DegreeCertificate.c _) (StackProcedure.DegreeCertificate.x )) (StackProcedure.DegreeCertificate.c _))))) (by decide)))) (H:=1) (by simp [blockSpan])
  · intro D p U _
    change Nat.size 0+1 ≤ U.size+1 ∧ Nat.size 0+1 ≤ U.size+1 ∧ Nat.size 0+1 ≤ U.size+1
    simp

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrivateCompilePhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPrivate

set_option maxHeartbeats 1200000

open CellSparse
open CellSparse.Packet.Emit

private theorem enlarge {x C W W' L a b d e : ℕ} (h : x ≤ C*W^a*L^b)
    (hW : W ≤ W') (hp : 1 ≤ W') (hL : 1 ≤ L) (ha : a ≤ d) (hb : b ≤ e) :
    x ≤ C*(W'^d*L^e) := by
  rw [← Nat.mul_assoc]
  exact h.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hW a).trans
    (Nat.pow_le_pow_right hp ha))) (Nat.pow_le_pow_right hL hb))

/-- Uniform true-clock bound for original typed data, including all four
data-dependent passes, binary packet decoding, and clean transfers. Large
global identifiers are charged by their bit length. -/
theorem reductionHelper25ecbb734c73 (A T B j G g H R k : ℕ) :
    ∃ K e : ℕ, 0 < K ∧ 0 < e ∧ ∀ (D : Directory) (p M E U V L : ℕ),
      1 ≤ L → D.StaticBounds A M → Packet.storedMass D ≤ A*(M+1)^2 →
      Packet.RawFields D p U → U.size+1 ≤ B*L^j →
      D.CompactFields p V → V.size+1 ≤ G*L^g →
      (∀ r ∈ D.records, (Packet.record r).length ≤ H) →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (∀ bs ∈ D.reportedCounts, bs.length ≤ R*L^k) →
      translateClock D p ≤ K*(M+E+1)^63*L^e := by
  obtain ⟨C,hC⟩ := translateClock_of_degree 63 (by decide)
  obtain ⟨Cp,hp⟩ := Packet.compiler_input_sizes A B j
  obtain ⟨Cw,jw,_,_,hw⟩ := getRecordGuards_meter_of_width A B j H
  obtain ⟨Cf,jf,_,_,hf⟩ := factorSweep_meter_width A T B j
  obtain ⟨Cr,jr,_,_,hr⟩ := rangeSweep_meter_width A T B j
  obtain ⟨Ct,jt,_,_,ht⟩ := subtotalGuards_meter_static_width A T B j G g R k
  let J := jw+jf+jr+jt+j+1
  let coeff := Cw+Cf+Cr+Ct+Cp
  refine ⟨(C+1)*(coeff+1)^2,J+J+2,by positivity,by omega,?_⟩
  intro D p M E U V L hL hstatic hstore hraw hu hcompact hv hrecords hfactors hreports
  let W := M+E+1
  have hW : 1 ≤ W := by dsimp [W]; omega
  have hm : M+1 ≤ W := by dsimp [W]; omega
  let T₀ := W^63*L^J
  have w : getRecordGuards.meter D ≤ Cw*T₀ :=
    enlarge (hw D p M E U L hstatic hstore hraw hL hu hrecords) (le_refl _) hW hL (by decide) (by dsimp [J]; omega)
  have f : factorSweep.meter D ≤ Cf*T₀ :=
    enlarge (hf D p M U L hL hstatic hstore hraw hu hfactors) hm hW hL (by decide) (by dsimp [J]; omega)
  have r : rangeSweep.meter D ≤ Cr*T₀ :=
    enlarge (hr D p M U L hL hstatic hstore hraw hu hfactors) hm hW hL (by decide) (by dsimp [J]; omega)
  have t : (subtotalGuardsStmt (ExactQuantumFactoring.BitStackProgram.Procedure.identity Packet.Typed.directory)).meter D ≤ Ct*T₀ :=
    enlarge (ht D p M E U V L hstatic hstore hraw hcompact hL hu hv hfactors hreports) (le_refl _)
      hW hL (le_refl _) (by dsimp [J]; omega)
  have hpass : passMeters D ≤ coeff*W^63*L^J := calc
    _ ≤ Cw*T₀+Cf*T₀+Cr*T₀+Ct*T₀ := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add w f) r) t
    _ = (Cw+Cf+Cr+Ct)*T₀ := by simp only [Nat.add_mul]
    _ ≤ coeff*T₀ := Nat.mul_le_mul_right _ (by dsimp [coeff]; omega)
    _ = _ := (Nat.mul_assoc ..).symm
  have hb : (Packet.bits D p).length ≤ coeff*W^2*L^J :=
    (hp D p M E U L hL hstatic hstore hraw hu).1.trans (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (show Cp ≤ coeff by dsimp [coeff]; omega))
      (Nat.pow_le_pow_right hL (by dsimp [J]; omega)))
  exact (hC D p coeff W L J hW hL hpass hb).trans (by gcongr; omega)

end CellPrivate

end BorderVNP
end Computability
end OAI

end

section
set_option linter.all false
set_option autoImplicit false
open OAI
open OAI.Computability
open OAI.Computability.BorderVNP
open OAI.Computability.BorderVNP.CellPrivate
set_option maxHeartbeats 1200000
open CellSparse
open CellSparse.Packet.Emit
theorem solution (A T B j G g H R k : ℕ) :
    ∃ K e : ℕ, 0 < K ∧ 0 < e ∧ ∀ (D : Directory) (p M E U V L : ℕ),
      1 ≤ L → D.StaticBounds A M → Packet.storedMass D ≤ A*(M+1)^2 →
      Packet.RawFields D p U → U.size+1 ≤ B*L^j →
      D.CompactFields p V → V.size+1 ≤ G*L^g →
      (∀ r ∈ D.records, (Packet.record r).length ≤ H) →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (∀ bs ∈ D.reportedCounts, bs.length ≤ R*L^k) →
      translateClock D p ≤ K*(M+E+1)^63*L^e := by
  first
  | exact @OAI.Computability.BorderVNP.CellPrivate.reductionHelper25ecbb734c73
  | apply OAI.Computability.BorderVNP.CellPrivate.reductionHelper25ecbb734c73 <;> assumption
end
