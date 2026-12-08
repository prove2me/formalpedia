-- Prove2me | Definitions.hex_07.hex_92.Def_BorderPrefix433D04Input
-- name    : BorderPrefix433D04Input
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T21:32:16.544925+00:00
-- url     : https://prove2.me/theorems/079231d2-b3f6-52d4-b341-71e9e763b38d
-- title:
--   Scans and native data writers for a signed transmission
-- statement:
--   The pin scans and interval passes locate the exterior words used by the signed input writer and specify its joint program. Adapted from OpenAI under Apache 2.0 for Lean 4.33.1.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/TransmissionJointProgram.lean

import Definitions.hex_8c.hex_ef.Def_BorderPrefix433D02

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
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
-- OAI.Computability.BorderVNP.TransmissionPinsRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

theorem readFrameSafe {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0 + f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,
    addressOpFits]
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
/-- Pin setup loads the frame and computes every persistent register without wrapping. -/
theorem pinSetup_run {w : ℕ} (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (h : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) :
    ∃ es t, Runs pub macros pinSetup s m es t m ∧ traceCost es ≤ pinSetup.slots ∧ Ready L 0 t := by
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hframe
  have safe : pinSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [pinSetup, Code.block, Code.safeReadOnly, readFrameSafe,
      readFrameFixed, Code.evalNat, addressOp, addressOpFits, h.teams, h.link, h.literal,
      h.processors]
    unfold Layout.stride Layout.offset at hs
    unfold Layout.count at hc
    omega
  obtain ⟨es, t, run, cost, agree⟩ := pinSetup.runReadOnly pub macros m s safe
  refine ⟨es, t, run, cost, ?_⟩
  constructor <;>
    simp (config := { decide := true }) [agree, pinSetup, Code.block, readFrameFixed, Code.evalNat,
      addressOp, h.team, h.teams, h.processors, h.literal, h.link, h.width, h.ibase, h.hbase,
      h.starbase, Layout.offset, Layout.stride, Layout.count]

/-- The processor stride and pin-field offset give the physical address used by the reader. -/
theorem livePinAddress_layout (L : Layout) (x : ℕ) :
    livePinAddress L.teams L.literal L.link x =
      x / L.literal * L.stride + L.offset + x % L.literal := by
  unfold livePinAddress Layout.stride Layout.offset
  rw [show 2 * L.literal + (L.teams-1)*L.link =
    L.literal + (L.teams-1)*L.link + L.literal by omega]

/-- Every valid flat cursor addresses a word inside the physical processor region. -/
theorem livePinAddress_lt (L : Layout) {x : ℕ} (hx : x < L.count) :
    livePinAddress L.teams L.literal L.link x < L.processors * L.stride := by
  change x < L.processors * L.literal at hx
  have hl : 0 < L.literal := Nat.pos_of_ne_zero (by
    intro h
    simp [h] at hx)
  have hq : x / L.literal < L.processors := (Nat.div_lt_iff_lt_mul hl).2 hx
  rw [livePinAddress_layout]
  calc
    _ < x / L.literal * L.stride + L.stride := by
      have hr := Nat.mod_lt x hl
      unfold Layout.stride
      omega
    _ = (x / L.literal + 1) * L.stride := by rw [Nat.add_mul, one_mul]
    _ ≤ L.processors * L.stride := Nat.mul_le_mul_right _ hq

/-- Reading a secondary pin returns the word at its physical address and preserves the cursor. -/
theorem fetchLivePin_run {w : ℕ} (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (h : Ready L x s)
    (hl : 0 < L.literal) (ha : livePinAddress L.teams L.literal L.link x < 2^w) :
    ∃ es t, Runs pub macros fetchLivePin s m es t m ∧ traceCost es ≤ fetchLivePin.slots ∧
      Ready L x t ∧ readings t 14 = readings m (livePinAddress L.teams L.literal L.link x) := by
  rw [livePinAddress_layout] at ha ⊢
  have safe : fetchLivePin.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [fetchLivePin, Code.block, Code.safeReadOnly, Code.evalNat,
      addressOp, addressOpFits, h.cursor, h.literal, h.stride, h.offset, hl]
    omega
  obtain ⟨es, t, run, cost, agree⟩ := fetchLivePin.runReadOnly pub macros m s safe
  refine ⟨es, t, run, cost, h.congr (fun i hi ↦ ?_), ?_⟩
  · rw [agree]
    exact fetchLivePin.evalNat_protected _ _ _ (by decide : fetchLivePin.protects 12 = true) i hi
  · simp (config := { decide := true }) [agree, fetchLivePin, Code.block, Code.evalNat, addressOp,
      h.cursor, h.literal, h.stride, h.offset]

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ}

/-- The endpoint formula depends only on the indicated peer, ordinal, current offset, and
the true memory frame and address directory. Scratch words never select a physical wire. -/
theorem endpointNat_eq (peer : Reg) (pub : Arg → Word w) (s : Bank w) (m : Memory w) :
    endpointNat peer pub s m =
      let p := readings pub
      let a := readings m
      let self := frameField p a 0
      let R := frameField p a 1
      let ordinal := (s 15).val + (s 16).val
      routedAddress p a self (endpointRelay R self (s peer).val ordinal)
        (s peer).val (ordinal / (R-2)) := by
  simp [endpointNat,endpoint,Code.block,Code.evalNat,readings,endpointAddress_evalNat,addressOp]

theorem output_sameRange (mode : Role) (pub : Arg → Word w) {s t : Bank w}
    (m : Memory w) (b : Bool) (h : sameRange s t) : mode.output pub t m b = mode.output pub s m b := by
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h9 := h 9 (by decide)
  have h10 := h 10 (by decide)
  have h12 := h 12 (by decide)
  have h13 := h 13 (by decide)
  have h14 := h 14 (by decide)
  have h15 := h 15 (by decide)
  have h16 := h 16 (by decide)
  cases mode <;> simp_all only [Role.output,write,endpointNat_eq]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionExteriorInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP BurstRAM

namespace ProcessorFields

variable {L : Layout} (r : ProcessorFields L)

/-- The physical link address selects the intended processor, exterior string
and bit inside that string in the flattened initialization stream. -/
theorem header_exterior (partner pos : ℕ) (ht : L.team < L.teams) (hp : partner < L.teams)
    (hd : partner ≠ L.team) (hpos : pos < L.processors * L.link) :
    r.header[physicalBitAddress L.team L.teams L.literal L.link partner pos]? =
      (r.exteriorBlock (L.exteriorProcessor pos hpos) partner)[pos % L.link]? := by
  let i := L.exteriorProcessor pos hpos
  let k := if partner < L.team then partner else partner - 1
  have hk : k < L.teams - 1 := by dsimp [k]; split <;> omega
  have hk' : k < (r.exterior i).length := r.exterior_count i ▸ hk
  have hj : pos % L.link < L.link := Nat.mod_lt _ (by
    by_contra! h
    simp [show L.link = 0 by omega] at hpos)
  let off := k * L.link + pos % L.link
  have hoff : off < (L.teams - 1) * L.link := by
    have h := Nat.mul_le_mul_right L.link (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at h
    dsimp [off]
    omega
  have hrow : L.literal + off < L.stride := by unfold Layout.stride Layout.offset; omega
  have addr : physicalBitAddress L.team L.teams L.literal L.link partner pos =
      i.val * L.stride + (L.literal + off) := by
    simp only [physicalBitAddress, i, Layout.exteriorProcessor, Layout.stride, Layout.offset, off, k]
    ring
  rw [addr, header, getElem?_rows r.row r.row_length i _ hrow, row, TeamTapeInput.inputData]
  have hpre : L.literal + off < (r.literal i ++ (r.exterior i).flatten).length := by
    rw [List.length_append, r.literal_length, r.exterior_length]
    omega
  rw [List.getElem?_append_left hpre,
    List.getElem?_append_right (by rw [r.literal_length]; omega), r.literal_length,
    Nat.add_sub_cancel_left]
  change (r.exterior i).flatten[k * L.link + pos % L.link]? =
    ((r.exterior i)[k]?.getD [])[pos % L.link]?
  rw [RAMSort.getElem?_flatten_rect (r.link_length i) hk' hj, List.getElem?_eq_getElem hk']
  rfl

/-- Every valid exterior address falls inside the complete processor header. -/
theorem exterior_address_lt_header (partner pos : ℕ) (ht : L.team < L.teams)
    (hp : partner < L.teams) (hd : partner ≠ L.team) (hpos : pos < L.processors * L.link) :
    physicalBitAddress L.team L.teams L.literal L.link partner pos < r.header.length := by
  have hl : 0 < L.link := Nat.pos_of_ne_zero (by intro h; simp [h] at hpos)
  obtain ⟨hq, _, hu⟩ := physicalBitAddress_bounds (literal := L.literal) ht hp hd hl hpos
  have hs : 2 * L.literal + (L.teams - 1) * L.link = L.stride := by
    unfold Layout.stride Layout.offset
    omega
  have hh := Nat.mul_le_mul_right L.stride (Nat.succ_le_of_lt hq)
  rw [Nat.succ_mul] at hh
  rw [hs] at hu
  rw [r.header_length]
  have : L.literal + (L.teams - 1) * L.link ≤ L.stride := by
    unfold Layout.stride Layout.offset
    omega
  omega

/-- Any memory preserving the initialized processor input reads this exterior word,
including after boot or scratch stores above the header. -/
theorem ContainsInput.exterior {w : ℕ} {r : ProcessorFields L} {m : Memory w}
    (h : r.ContainsInput m) (partner pos : ℕ) (ht : L.team < L.teams)
    (hp : partner < L.teams) (hd : partner ≠ L.team) (hpos : pos < L.processors * L.link) :
    m (physicalBitAddress L.team L.teams L.literal L.link partner pos) =
      TeamTapeInputEmit.headerWord w (r.exteriorBlock (L.exteriorProcessor pos hpos) partner)
        (pos % L.link) := by
  rw [h _ (r.exterior_address_lt_header partner pos ht hp hd hpos)]
  simp only [TeamTapeInputEmit.headerWord, r.header_exterior partner pos ht hp hd hpos]

end ProcessorFields

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

theorem word_sum {s : Bank w} {u v : Reg} {a b : ℕ}
    (hu : readings s u = a) (hv : readings s v = b) (fit : a+b < 2^w) :
    (s u + s v).val = a+b := by
  change ((s u).val+(s v).val) % 2^w = a+b
  rw [show (s u).val = a from hu, show (s v).val = b from hv, Nat.mod_eq_of_lt fit]

theorem Ready.agree {L : Layout} {x : ℕ} {s t : Bank w} (h : Ready L x s)
    (he : SamePrefix s t) : Ready L x t := h.congr fun i hi => congrArg Fin.val (he i hi)

theorem Ready.advance {L : Layout} {x : ℕ} {s t : Bank w} (h : Ready L x s)
    (hx : x < L.count) (he : SamePrefix (Function.update s 6 (s 6+s 1)) t) :
    Ready L (x+1) t := by
  have fit : x+1 < 2^w := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hx) (h.count ▸ (s 7).isLt)
  have h6 := word_sum h.cursor h.one fit
  have hup : Ready L (x+1) (Function.update s 6 (s 6+s 1)) := by
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    constructor <;> simp (config := {decide := true}) only [readings, Function.update_apply, ite_false,
      ite_true] at * <;> assumption
  exact hup.agree he

theorem zeroBit (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (L : Layout) (x : ℕ) (h : Ready L x s) :
    ∃ es t, Runs pub macros (.copy 15 2) s m es t m ∧ traceCost es = 1 ∧
      es.flatMap TeamRAM.Event.choices = [] ∧ Ready L x t ∧ t 15 = 0 := by
  refine ⟨_,_,Runs.localStep m rfl rfl, rfl, rfl, h.agree ?_, ?_⟩
  · intro i hi
    have ne : i ≠ 15 := by intro he; subst i; omega
    simp [ne]
  · exact (Function.update_self ..).trans (Fin.ext h.zero)

theorem chooseRealPin_run (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (b : Bool)
    (h : Ready L x s) (hl : 0<L.literal)
    (ha : livePinAddress L.teams L.literal L.link x < 2^w) (hc : L.hbase+x < 2^w) :
    ∃ es t, Runs pub macros chooseRealPin s m es t
      (Function.update m (L.hbase+x) (m (livePinAddress L.teams L.literal L.link x))) ∧
      traceCost es ≤ 10 ∧ es.flatMap TeamRAM.Event.choices = [b] ∧ Ready L x t ∧
      t 15 = Fin.ofNat _ b.toNat := by
  obtain ⟨es,t,r,ct,hr,h14⟩ := fetchLivePin_run L x pub macros m s h hl ha
  obtain ⟨fs,z,q,cs,hs,hpref,hbit⟩ := realTail_run pub macros t m b
  have read : t 14 = m (livePinAddress L.teams L.literal L.link x) := Fin.ext h14
  rw [word_sum hr.hbase hr.cursor hc, read] at q
  refine ⟨es++fs,z, r.seq q, ?_, ?_, hr.agree hpref, ?_⟩
  · have : fetchLivePin.slots = 6 := rfl
    have hcost : traceCost (es++fs) = traceCost es + traceCost fs := VPVNP.RAMBuckets.cost_append ..
    rw [hcost, cs]
    omega
  · simp [List.flatMap_append, noChoices r (by rfl), hs]
  · rw [hbit]
    cases b
    · exact Fin.ext hr.zero
    · apply Fin.ext
      change (t 1).val = 1 % 2^w
      exact hr.one.trans (Nat.mod_eq_of_lt (hr.one ▸ (t 1).isLt)).symm

theorem condition_run (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (b : Bool)
    (h : Ready L x s) (hl : 0<L.literal)
    (ha : livePinAddress L.teams L.literal L.link x < 2^w) (hc : L.active x → L.hbase+x < 2^w) :
    ∃ es t, Runs pub macros condition s m es t
      (if L.active x then Function.update m (L.hbase+x) (m (livePinAddress L.teams L.literal L.link x)) else m) ∧
      traceCost es ≤ 12 ∧ es.flatMap TeamRAM.Event.choices = stepBits L x b ∧ Ready L x t ∧
      t 15 = (if L.active x then Fin.ofNat _ b.toNat else 0) := by
  have he : s 0 = s 2 ↔ L.team = 0 := (Fin.ext_iff).trans (by change readings s 0 = readings s 2 ↔ _; rw [h.team,h.zero])
  have hw : s 6 < s 8 ↔ x < L.width := by change readings s 6 < readings s 8 ↔ _; rw [h.cursor,h.width]
  by_cases ht : L.team = 0
  · by_cases hh : x < L.width
    · have hact : L.active x := ⟨ht,hh⟩
      obtain ⟨es,t,r,ct,bs,hr,hb⟩ := chooseRealPin_run L x pub macros m s b h hl ha (hc hact)
      refine ⟨tick w :: tick w :: es,t,.ifEq ?_, ?_, ?_, hr, ?_⟩
      · rw [ite_eq_left (he.mpr ht), ite_eq_left hact]
        exact .ifLt (by rw [ite_eq_left (hw.mpr hh)]; exact r)
      · change 1+(1+traceCost es) ≤ 12; omega
      · simp [tick,stepBits,hact,bs]
      · simpa [hact] using hb
    · have hact : ¬ L.active x := fun a => hh a.2
      obtain ⟨es,t,r,ct,bs,hr,hb⟩ := zeroBit pub macros s m L x h
      refine ⟨tick w :: tick w :: es,t,.ifEq ?_, ?_, ?_, hr, ?_⟩
      · rw [ite_eq_left (he.mpr ht), ite_eq_right hact]
        exact .ifLt (by rw [ite_eq_right (hw.not.mpr hh)]; exact r)
      · change 1+(1+traceCost es) ≤ 12; omega
      · simp [tick,stepBits,hact,bs]
      · simpa [hact] using hb
  · have hact : ¬ L.active x := fun a => ht a.1
    obtain ⟨es,t,r,ct,bs,hr,hb⟩ := zeroBit pub macros s m L x h
    refine ⟨tick w :: es,t,.ifEq ?_, ?_, ?_, hr, ?_⟩
    · rw [ite_eq_right (he.not.mpr ht), ite_eq_right hact]
      exact r
    · change 1+traceCost es ≤ 12; omega
    · simp [tick,stepBits,hact,bs]
    · simpa [hact] using hb

/-- One actual evaluation-loop iteration costs at most sixteen ticks, records its guess
only on the real prefix, preserves the frame registers and makes precisely the prescribed
physical memory updates. -/
theorem preparePinStep_run (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (b : Bool) (h : Ready L x s)
    (hx : x < L.count) (hl : 0<L.literal)
    (ha : livePinAddress L.teams L.literal L.link x < 2^w) (hi : L.ibase+x < 2^w)
    (hc : L.active x → L.hbase+x < 2^w) :
    ∃ es t, Runs pub macros preparePinStep s m es t (nextMemory L x m b) ∧
      traceCost es ≤ 16 ∧ es.flatMap TeamRAM.Event.choices = stepBits L x b ∧ Ready L (x+1) t := by
  obtain ⟨es,t,r,ct,bs,hr,hv⟩ := condition_run L x pub macros m s b h hl ha hc
  obtain ⟨fs,z,q,cs,hs,pref⟩ := stepTail_run pub macros t _
  rw [word_sum hr.ibase hr.cursor hi, hv] at q
  refine ⟨es++fs,z, ?_, ?_, ?_, hr.advance hx pref⟩
  · have run := r.seq q
    by_cases act : L.active x <;> simpa only [preparePinStep, condition, stepTail, Code.block,
      nextMemory, act, ite_true, ite_false] using run
  · have hcost : traceCost (es++fs) = traceCost es + traceCost fs := VPVNP.RAMBuckets.cost_append ..
    rw [hcost, cs]; omega
  · simp only [List.flatMap_append, bs, hs, List.append_nil]

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionInverseScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

namespace Transmission

variable {w : ℕ}

/-- The trace word for the first `k` positions of a role, empty at nonlocal roles. -/
def Role.prefixBits (mode : Role) (k : ℕ) (bits : ℕ → Bool) : List Bool :=
  if mode = .sharedHere then List.ofFn (fun i : Fin k => bits i.val) else []

/-- All endpoint arithmetic stays in range on each possible guessed prefix. This
assumption does not require any source/link equality. -/
def SafeScan (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) : Prop :=
  ∀ bits : ℕ → Bool, ∀ j < (s 11).val, ∀ t,
    sameRange (Function.update s 16 (Fin.ofNat _ j)) t →
    mode.addressSafe pub t (rangeMemory mode pub s m bits j)

end Transmission
end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionExteriorWire
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Pins

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- A surviving processor input in the true RAM image reads exactly the common
summation variable at the queried partner and flat link position. -/
theorem Wiring.read_exterior (u v : Fin (R + 1)) (hd : u ≠ v) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (m : Memory w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (pos : Fin (r * link)) :
    m (physicalBitAddress u.val (R + 1) (G.program.length + t) link v.val pos.val) =
      TeamTapeInputEmit.word w (ext (blockOf u v hd, pos.divNat, pos.modNat)).toNat := by
  have hn : v.val ≠ u.val := fun h => hd (Fin.ext h.symm)
  exact (physical.exterior v.val pos.val u.isLt v.isLt hn pos.isLt).trans
    (exteriorRows_word w u v hd pos.divNat pos.modNat (assignments ext (fun _ (_ : Edge) => false)))

/-- At every positive machine word width the bit read by the routing ISA is its
ordinary Boolean value, with no modular truncation. -/
theorem Wiring.read_exterior_val (hw : 0 < w) (u v : Fin (R + 1)) (hd : u ≠ v)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (m : Memory w) (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (pos : Fin (r * link)) :
    readings m (physicalBitAddress u.val (R + 1) (G.program.length + t) link v.val pos.val) =
      (ext (blockOf u v hd, pos.divNat, pos.modNat)).toNat := by
  rw [readings, G.read_exterior u v hd pin ext ibase hbase starbase m physical pos]
  change _ % 2 ^ w = _
  apply Nat.mod_eq_of_lt
  have htwo : 1 < 2 ^ w := Nat.one_lt_pow hw.ne' (by decide)
  cases ext (blockOf u v hd, pos.divNat, pos.modNat) with
  | false => exact Nat.two_pow_pos w
  | true => exact htwo

/-- Opposite team memories at the two ends of the same physical link contain
equal words, even with different scratch bases and subsequent scratch states. -/
theorem Wiring.read_exterior_swap (u v : Fin (R + 1)) (hd : u ≠ v) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (iu hu su iv hv sv : ℕ) (mu mv : Memory w)
    (pu : (G.processorFields u pin ext iu hu su).ContainsInput mu)
    (pv : (G.processorFields v pin ext iv hv sv).ContainsInput mv)
    (pos : Fin (r * link)) :
    mu (physicalBitAddress u.val (R + 1) (G.program.length + t) link v.val pos.val) =
      mv (physicalBitAddress v.val (R + 1) (G.program.length + t) link u.val pos.val) := by
  rw [G.read_exterior u v hd pin ext iu hu su mu pu pos,
    G.read_exterior v u hd.symm pin ext iv hv sv mv pv pos, blockOf_swap u v hd]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeDirectedIntervalInit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

theorem read_eval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (s : NatState) :
    (readFrame d 62 63 f).fixedEval pub s = ⟨Function.update
      (Function.update (Function.update s.reg 63 f.val) 62 (pub 0+f.val)) d
        (s.mem (pub 0+f.val)), s.mem⟩ := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.fixedEval, Code.evalNat, addressOp,
    Function.update_comm (show (62 : Reg) ≠ 63 by decide)]

theorem read_safe (d : Reg) (f : Word 8) (pub : Arg → ℕ) (s : NatState)
    (w : ℕ) (hf : pub 0+f.val < 2^w) :
    (readFrame d 62 63 f).fixedSafe w pub s := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.fixedSafe, Code.fixedEval,
    Code.safeReadOnly, Code.evalNat, addressOpFits, hf]
  omega

/-- Execute the fixed configuration code from any incoming register bank. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub macros setup s m setup.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  obtain ⟨h3,h4,h5,h6,h7,h8⟩ := fields
  have hs : l.alphabet*l.alphabet < 2^w := by simpa only [pow_two] using fit.squareFit
  have ha := fit.frameFit
  have hf' : readings pub 0 = l.frame := hf
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 58) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    read_safe d f _ _ _ (by rw [hf']; omega)
  apply (Code.runFixed setup pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    constructor
    · intro j hj
      rcases j with ⟨j,hj'⟩
      change j ≤ 9 at hj
      interval_cases j <;>
        simp (config := { decide := true }) [setup, Code.block, read_eval, Code.fixedEval, Code.evalNat,
          addressOp, NatState.ofWords, hf', h3,h4,h5,h6,h7,h8, Layout.regValue, pow_two]
    · simp (config := { decide := true }) [setup, Code.block, read_eval, Code.fixedEval, Code.evalNat,
        NatState.ofWords]
  · simp (config := { decide := true }) [setup, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, read_eval, NatState.ofWords, hf', h6, hs,
      fs _ _ _ (by decide : (6 : Word 8).val ≤ 58), fs _ _ _ (by decide : (7 : Word 8).val ≤ 58),
      fs _ _ _ (by decide : (48 : Word 8).val ≤ 58), fs _ _ _ (by decide : (56 : Word 8).val ≤ 58),
      fs _ _ _ (by decide : (57 : Word 8).val ≤ 58), fs _ _ _ (by decide : (58 : Word 8).val ≤ 58)]
    constructor
    · rintro rfl
      simp at ha
    · omega

theorem zero_succ (base n : ℕ) (mem : ℕ → ℕ) :
    Function.update (zeroPrefix base n mem) (base+n) 0 = zeroPrefix base (n+1) mem := by
  funext a
  by_cases h : a = base+n
  · simp [h,zeroPrefix]
  · rw [Function.update_of_ne h]
    have he : (base ≤ a ∧ a < base+n) ↔ (base ≤ a ∧ a < base+(n+1)) := by omega
    simp only [zeroPrefix, he]

/-- After clearing, all directed widths are zero and the other addresses have their incoming words. -/
theorem run_clear {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m))
    (widthsFit : l.widths+l.alphabet^2 ≤ 2^w) (squareFit : l.alphabet^2 < 2^w) :
    BoundedRun pub macros clear s m (4*l.alphabet^2+2)
      (fun z => l.Ready z ∧ z.mem = zeroPrefix l.widths (l.alphabet^2) (readings m)) := by
  let b := Code.block [.binary .add 14 7 13, .store 14 0, .binary .add 13 13 1]
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 13 = i ∧ z.mem = zeroPrefix l.widths i (readings m)
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 13 = i ∧ z.reg 9 = l.alphabet^2 :=
    ⟨h.2.1, h.1 9 (by decide)⟩
  have step (i : ℕ) (hi : i < l.alphabet^2) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros b u mu 3 (P (i+1)) := by
    let z := NatState.ofWords u mu
    have h0 : z.reg 0 = 0 := h.1 0 (by decide)
    have h1 : z.reg 1 = 1 := h.1 1 (by decide)
    have h7 : z.reg 7 = l.widths := h.1 7 (by decide)
    have h13 : z.reg 13 = i := h.2.1
    have fit : l.widths+i < 2^w := by omega
    have inc : i+1 < 2^w := by omega
    have hs : b.fixedSafe w (readings pub) z := by
      simp (config := { decide := true }) [b, Code.block, Code.fixedSafe, Code.fixedEval,
        Code.safeReadOnly, Code.evalNat, addressOpFits, h1,h7,h13,fit,inc]
    apply (b.runFixed pub macros u mu hs).mono (by decide)
    rintro y rfl
    refine ⟨Layout.Ready.fixed h.1 (c := b) (by decide) _, ?_, ?_⟩
    · change (b.fixedEval (readings pub) z).reg 13 = i+1
      simp (config := { decide := true }) [b, Code.block, Code.fixedEval, Code.evalNat, addressOp,h13,h1]
    · change (b.fixedEval (readings pub) z).mem = _
      simp (config := { decide := true }) [b, Code.block, Code.fixedEval, Code.evalNat, addressOp,h7,h13,h0]
      rw [show z.mem = _ from h.2.2, zero_succ]
  have start := (Code.copy 13 0).runFixed pub macros s m trivial
  have run := start.seq (b := .whileLt 13 9 b) (t := (l.alphabet^2-0)*(3+1)+1) (Q := P (l.alphabet^2))
    (fun u mu hu => run_counted_loop pub macros 13 9 b (l.alphabet^2) 3 P regs step 0 (Nat.zero_le _) u mu (by
      rw [hu]
      refine ⟨Layout.Ready.fixed ready (c := .copy 13 0) (by decide) _, ?_, ?_⟩
      · simp [Code.fixedEval,Code.evalNat, show (NatState.ofWords s m).reg 0 = 0 from ready 0 (by decide)]
      · funext a
        simp [zeroPrefix, Code.fixedEval, NatState.ofWords]))
  exact run.mono (by change 1+(l.alphabet^2-0)*(3+1)+1 ≤ _; omega) fun _ h => ⟨h.1,h.2.2⟩

/-- Full native initialization, with the instruction budget uniform in the incoming bank and memory. -/
theorem run_init {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub macros init s m (setup.slots+(4*l.alphabet^2+2))
      (fun z => l.Ready z ∧ z.mem = zeroPrefix l.widths (l.alphabet^2) (readings m)) := by
  apply (run_setup pub macros s m l fit hf fields).seq
  intro u mu hu
  exact (run_clear pub macros l u mu hu.1 fit.widthsFit fit.squareFit).mono le_rfl
    fun z hz => ⟨hz.1, by rw [hz.2, show readings mu = readings m from hu.2]⟩

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeDirectedIntervalKernel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

set_option maxHeartbeats 2000000 in
/-- The fixed native instruction block reads this cable's real row and label words,
stores its correct ordered-bin ordinal, and retains every other completed interval. -/
theorem run_cableStep {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count)
    (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i)
    (image : l.Image before i (readings m)) :
    BoundedRun pub macros cableStep s m cableStep.slots (fun z =>
      l.Ready z ∧ z.reg 13 = i+1 ∧ l.Image before (i+1) z.mem) := by
  let z := NatState.ofWords s m
  have r0 : z.reg 0 = 0 := ready 0 (by decide)
  have r1 : z.reg 1 = 1 := ready 1 (by decide)
  have r2 : z.reg 2 = 3 := ready 2 (by decide)
  have r3 : z.reg 3 = l.cables := ready 3 (by decide)
  have r5 : z.reg 5 = l.labels := ready 5 (by decide)
  have r6 : z.reg 6 = l.alphabet := ready 6 (by decide)
  have r7 : z.reg 7 = l.widths := ready 7 (by decide)
  have r8 : z.reg 8 = l.ordinals := ready 8 (by decide)
  have r13 : z.reg 13 = i := idx
  have same (a : ℕ) (ha : a ∈ [l.cables+3*i,l.cables+3*i+1,l.cables+3*i+2,
      l.labels+l.src before i,l.labels+l.dst before i]) : z.mem a = before a :=
    image.outside _ (fit.input i hi a ha).1 (fit.input i hi a ha).2
  have e0 : z.mem (l.cables+3*i) = l.src before i := same _ (by simp)
  have e1 : z.mem (l.cables+3*i+1) = l.dst before i := same _ (by simp)
  have e2 : z.mem (l.cables+3*i+1+1) = l.width before i := same (l.cables+3*i+2) (by simp)
  have ls : z.mem (l.labels+l.src before i) = before (l.labels+l.src before i) := same _ (by simp)
  have ld : z.mem (l.labels+l.dst before i) = before (l.labels+l.dst before i) := same _ (by simp)
  have key := l.key_lt fit hi
  have width := image.widths _ key
  change z.mem (l.widths+l.key before i) = l.prefix before i (l.key before i) at width
  have keyEq : before (l.labels+l.src before i)*l.alphabet+before (l.labels+l.dst before i) = l.key before i := rfl
  have a0 : 3*i < 2^w := by have := fit.cableFit; omega
  have a1 : l.cables+3*i < 2^w := by have := fit.cableFit; omega
  have a2 : l.cables+3*i+1 < 2^w := by have := fit.cableFit; omega
  have a3 : l.cables+3*i+1+1 < 2^w := by have := fit.cableFit; omega
  have ao : l.ordinals+i < 2^w := by have := fit.ordinalsFit; omega
  have ai : i+1 < 2^w := by have := fit.countFit; omega
  have asrc := (fit.labelsFit i hi (l.src before i) (by simp)).1
  have adst := (fit.labelsFit i hi (l.dst before i) (by simp)).1
  have ak : l.key before i < 2^w := key.trans fit.squareFit
  have am : before (l.labels+l.src before i)*l.alphabet < 2^w := by omega
  have aw : l.widths+l.key before i < 2^w := by have := fit.widthsFit; omega
  have updateFits (hc : l.src before i ≠ l.dst before i) :
      z.mem (l.widths+l.key before i)+l.width before i < 2^w := by
    rw [width]
    simpa [Layout.prefix,Finset.sum_range_succ,hc] using fit.volume (i+1) hi (l.key before i)
  have safe : cableStep.fixedSafe w (readings pub) z := by
    by_cases eq : l.src before i = l.dst before i
    · simp (config := {decide := true}) [cableStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r0,r1,r2,r3,r8,r13,e0,e1,e2,
        eq,a0,a1,a2,a3,ai,ao]
    · simp (config := {decide := true}) [cableStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r1,r2,r3,r5,r6,r7,r8,r13,e0,e1,e2,ls,ld,
        keyEq,eq,a0,a1,a2,a3,ai,ao,asrc,adst,ak,am,aw,updateFits eq]
  apply (cableStep.runFixed pub macros s m safe).mono le_rfl
  rintro t rfl
  refine ⟨ready.fixed (c := cableStep) (by decide) _,?_,?_⟩
  · change (cableStep.fixedEval (readings pub) z).reg 13 = i+1
    by_cases eq : l.src before i = l.dst before i <;>
      simp (config := {decide := true}) [cableStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,
        r0,r1,r2,r3,r5,r6,r7,r8,r13,e0,e1,eq]
  have wrote : (cableStep.fixedEval (readings pub) z).mem = l.store before z.mem i := by
    by_cases eq : l.src before i = l.dst before i <;>
      simp (config := {decide := true}) [cableStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,
        r0,r1,r2,r3,r5,r6,r7,r8,r13,e0,e1,e2,ls,ld,keyEq,eq,Layout.store]
  rw [wrote]
  exact image.store fit hi

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeDirectedIntervalPass
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The native pass consumes one fixed block per input descriptor and leaves the
entire directed width and ordinal image in RAM. It accepts empty directories. -/
theorem run_cablePass {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) (s : Bank w) (m : Memory w)
    (ready : l.Ready (.ofWords s m)) (image : l.Image before 0 (readings m)) :
    BoundedRun pub macros cablePass s m (2+l.count*(cableStep.slots+1))
      (fun z => l.Ready z ∧ l.Image before l.count z.mem) := by
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 13 = i ∧ l.Image before i z.mem
  have regs (i : ℕ) (z : NatState) (hz : P i z) : z.reg 13 = i ∧ z.reg 4 = l.count :=
    ⟨hz.2.1,hz.1 4 (by decide)⟩
  have step (i : ℕ) (hi : i < l.count) (s : Bank w) (m : Memory w) (hz : P i (.ofWords s m)) :
      BoundedRun pub macros cableStep s m cableStep.slots (P (i+1)) :=
    run_cableStep pub macros l before fit hi s m hz.1 hz.2.1 hz.2.2
  have init := (Code.copy 13 0).runFixed pub macros s m trivial
  have run := init.seq (b := .whileLt 13 4 cableStep) (t := (l.count-0)*(cableStep.slots+1)+1) (Q := P l.count)
    (fun u mu hu => run_counted_loop pub macros 13 4 cableStep l.count cableStep.slots P regs step
      0 (Nat.zero_le _) u mu (by
        rw [hu]
        exact ⟨ready.fixed (c := .copy 13 0) (by decide) _,ready 0 (by decide),image⟩))
  exact run.mono (by change 1+((l.count-0)*(cableStep.slots+1)+1) ≤ _; rw [Nat.sub_zero]; omega) fun _ h => ⟨h.1,h.2.2⟩

/-- The cleared square array is the image of the empty prefix, with arbitrary previous memory. -/
theorem cleared_image (l : Layout) (before : ℕ → ℕ) :
    l.Image before 0 (zeroPrefix l.widths (l.alphabet^2) before) := by
  constructor
  · intro k hk
    simp [zeroPrefix,Layout.prefix,hk]
  · intro i hi
    omega
  · intro x hx _
    simp [zeroPrefix,hx]

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDataWriter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission.DataWriter

open VPVNP.BurstRAM Packing.Directory
open DiagonalResidueRAM (word)
open Packing.Directory.ISA (pushWords)

/-- Read the actual public dimensions and both table bases. -/
def layout (pub : Arg → ℕ) (mem : ℕ → ℕ) : Layout :=
  let f := frameField pub mem
  ⟨⟨f 0,f 1,f 2,f 3,f 4,f 23,f 21,f 22,f 24⟩,f 8,f 9,f 12,f 72⟩

/-- The low registers of the data writer at the beginning of row `i`. -/
structure Prepared (d : Layout) (i : ℕ) (s : Reg → ℕ) : Prop where
  /-- The four physical literal constants. -/
  constants : s 0 = 0 ∧ s 1 = 1 ∧ s 2 = 2 ∧ s 3 = 7
  /-- Input records, count and cell-owner directory. -/
  input : s 4 = d.input ∧ s 5 = d.count ∧ s 6 = d.owners
  /-- Literal, substitution base and complete processor stride. -/
  source : s 7 = d.pins.literal ∧ s 8 = d.pins.ibase ∧ s 9 = d.pins.stride
  /-- The current demand index. -/
  index : s 10 = i
  /-- The next emitted record begins at this word address. -/
  cursor : s 20 = d.output+i*7

/-- Unbounded arithmetic evaluation of initialization. -/
theorem setup_eval (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    Prepared (layout pub mem) 0 (setup.evalNat pub mem s) := by
  constructor <;> simp (config := {decide := true}) [setup,layout,Code.block,Code.evalNat,readFrameFixed,
    Pins.Layout.stride,Pins.Layout.offset,addressOp]

/-- Numeric word room for the setup's reached address and stride instructions. -/
theorem setup_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (fitted : pub 0+72 < 2^w) (teams : 0 < (layout pub mem).pins.teams)
    (stride : (layout pub mem).pins.stride < 2^w) :
    setup.safeReadOnly w pub mem s := by
  simp (config := {decide := true}) [setup,Code.block,Code.safeReadOnly,Code.evalNat,readFrame,
    addressOp,addressOpFits]
  simp only [layout, Pins.Layout.stride, Pins.Layout.offset, frameField] at stride teams
  have hw : w ≠ 0 := by rintro rfl; simp at fitted
  repeat' apply And.intro
  all_goals first | exact hw | omega

/-- The concrete registers contain exactly the seven mathematical transmission columns. -/
theorem compute_eval {d : Layout} {i : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (h : Prepared d i s) : columns.map (compute.evalNat pub mem s) =
      record d mem (demandAt mem (d.input+i*7)) := by
  obtain ⟨⟨z,u,two,seven⟩,⟨input,_,owners⟩,⟨lit,sub,stride⟩,idx,_⟩ := h
  by_cases literal : mem (d.input+i*7+2) = 0 <;>
    simp only [Nat.add_assoc] at literal <;>
    simp (config := {decide := true}) [columns,compute,popWord,Code.block,Code.evalNat,addressOp,
      z,u,two,seven,input,owners,lit,sub,stride,idx,demandAt,record,Row.sourceBase,
      Nat.add_assoc, literal]

/-- The four genuine scalar bounds for decoding one row. The input table and the
two owner words, the source sum and the destination sum all fit their words. -/
structure RowFits (w : ℕ) (d : Layout) (mem : ℕ → ℕ) (i : ℕ) : Prop where
  /-- The last of the seven input words is addressable. -/
  input : d.input+i*7+6 < 2^w
  /-- Both words of the owner directory entry fit. -/
  owner : d.owners+(demandAt mem (d.input+i*7)).cell*2+1 < 2^w
  /-- Adding the within-cell slot to the absolute bank base fits. -/
  destination : let r := demandAt mem (d.input+i*7)
                mem (d.owners+r.cell*2+1)+r.slot < 2^w
  /-- The literal or substituted-pin address fits. -/
  source : (demandAt mem (d.input+i*7)).sourceBase d.pins < 2^w

/-- The native read-only computation has no wrapped arithmetic on a fitted row. -/
theorem compute_safe {w : ℕ} {d : Layout} {i : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (h : Prepared d i s) (fit : RowFits w d mem i) : compute.safeReadOnly w pub mem s := by
  obtain ⟨⟨z,u,two,seven⟩,⟨input,_,owners⟩,⟨lit,sub,stride⟩,idx,_⟩ := h
  obtain ⟨raw,own,dst,src⟩ := fit
  by_cases literal : mem (d.input+i*7+2) = 0 <;>
    simp only [Nat.add_assoc] at literal <;>
    simp [demandAt, Row.sourceBase, Nat.add_assoc, literal] at own dst src <;>
    simp (config := {decide := true}) [compute,popWord,Code.block,Code.evalNat,Code.safeReadOnly,
      addressOp,addressOpFits,z,u,two,seven,input,owners,lit,sub,stride,idx,Nat.add_assoc,literal] <;> omega

end RoutingISA.Transmission.DataWriter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDataStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission.DataWriter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open Packing.Directory.ISA (pushWords putWords pushWords_runs)
open DiagonalResidueRAM (word word_val)

variable {w : ℕ}

/-- The body performs the actual owner-directory lookup and seven stores. Only
the output region is changed. Its runtime is independent of the bit width of the row. -/
theorem step_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {d : Layout} {i : ℕ} (h : Prepared d i (readings s)) (fit : RowFits w d (readings m) i)
    (room : d.output+(i+1)*7 < 2^w) :
    let r := demandAt (readings m) (d.input+i*7)
    let mt := putWords m (d.output+i*7) ((record d (readings m) r).map (word w))
    ∃ es t, Runs pub macros step s m es t mt ∧ Prepared d (i+1) (readings t) ∧
      traceCost es ≤ step.slots := by
  intro r mt
  obtain ⟨es,a,calcRun,costA,ha⟩ := compute.runReadOnly pub macros m s (compute_safe _ _ _ h fit)
  have eq (j : Reg) (hj : j.val < 22) : a j = s j :=
    Fin.ext ((congrFun ha j).trans (compute.evalNat_protected _ _ _ (lo := 22) (by decide) j hj))
  have out : a 20 = word w (d.output+i*7) := by
    apply Fin.ext
    rw [eq 20 (by decide),word_val _ _ (by omega)]
    exact h.cursor
  have one : a 1 = 1 := by
    apply Fin.ext
    rw [eq 1 (by decide),Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2^w)]
    exact h.constants.2.1
  have regVals : columns.map a = (record d (readings m) r).map (word w) := by
    have hn : columns.map (readings a) = record d (readings m) r := ha ▸ compute_eval _ _ _ h
    rw [← hn,List.map_map]
    exact List.map_congr_left (fun i _ => (Fin.ofNat_val_eq_self (a i)).symm)
  let addr := d.output+i*7
  obtain ⟨fs,storeRun,costB⟩ := pushWords_runs pub macros columns a m addr out one
    (by change d.output+i*7+7 < 2^w; omega) (by decide)
  rw [regVals] at storeRun
  let b := Function.update a 20 (word w (addr+7))
  let t := Function.update b 10 (b 10 + b 1)
  have inc : Runs pub macros (.binary .add 10 10 1) b mt [tick w] t mt := Runs.localStep _ rfl rfl
  refine ⟨_,t,calcRun.seq (storeRun.seq inc),?_,?_⟩
  · have same (j : Reg) (hj : j.val < 10) : readings t j = readings s j := by
      simp only [readings,t,b,Function.update_of_ne (by intro e; subst j; omega : j ≠ 10),
        Function.update_of_ne (by intro e; subst j; omega : j ≠ 20), eq j (by omega)]
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [same 0 (by decide),same 1 (by decide),same 2 (by decide),same 3 (by decide)] using h.constants
    · simpa only [same 4 (by decide),same 5 (by decide),same 6 (by decide)] using h.input
    · simpa only [same 7 (by decide),same 8 (by decide),same 9 (by decide)] using h.source
    · have iv : (s 10).val = i := h.index
      have hw : 1 < 2^w := by omega
      simp [readings,t,b,eq 10 (by decide),one,Fin.val_add,iv,
        Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt (by omega : i+1 < 2^w)]
    · change (Function.update b 10 (b 10+b 1) (20 : Reg)).val = _
      rw [Function.update_of_ne (by decide : (20 : Reg) ≠ 10)]
      change (word w (addr+7)).val = _
      rw [word_val _ _ (by dsimp [addr]; omega)]
      dsimp [addr]; omega
  · rw [cost_append,cost_append,costB]
    change traceCost es + (15+1) ≤ compute.slots+(15+1)
    omega

end RoutingISA.Transmission.DataWriter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAExtendedFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ExtendedFrame

open VPVNP VPVNP.BurstRAM
open DiagonalTallyBits

theorem readFrame_safe {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0+f.val < 2^w := by
  simp (config := {decide:=true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (dense entryWords : ℕ)
    (loaded : Loaded (readings pub) (readings m) dense entryWords w)
    (fit : Fits w (pub 0).val dense entryWords) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧
      readings t 50 = dense+entryWords*w ∧ readings t 53 = (pub 0).val+31 ∧
      readings t 51 = 81 ∧ readings t 52 = w ∧ readings t 63 = 1 := by
  obtain ⟨h28,h29,h30⟩ := loaded
  have bound : readings pub 0+112 < 2^w := fit.frameBound
  have source := fit.inputBound
  have hw : w ≠ 0 := by rintro rfl; simp at bound
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide:=true}) [setup,Code.block,Code.safeReadOnly,Code.evalNat,readFrame_safe,
      readFrameFixed,addressOp,addressOpFits,h28,h29,h30]
    omega
  obtain ⟨es,t,run,cost,he⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨es,t,run,cost,?_⟩
  rw [he]
  simp (config := {decide:=true}) [setup,Code.block,Code.evalNat,readFrameFixed,addressOp,h28,h29,h30,readings]

/-- Every addressed frame word receives its own decoded field. -/
theorem installed_at {w : ℕ} (m : Memory w) (frame : ℕ) (fields : Fin 81 → Word w)
    (i : Fin 81) : installed m frame fields (frame+31+i.val) = fields i := by
  have all := DiagonalResidueRAM.words_after_pack m (frame+31) (List.ofFn fields)
  exact (all ⟨i.val,by simpa only [List.length_ofFn] using i.isLt⟩).trans (by simp only [List.getElem_ofFn])

/-- All addresses outside the new frame preserve their former contents. -/
theorem installed_outside {w : ℕ} (m : Memory w) (frame : ℕ) (fields : Fin 81 → Word w)
    (a : ℕ) (h : a < frame+31 ∨ frame+112 ≤ a) : installed m frame fields a = m a :=
  outputMemory_outside m _ a _ (by simpa [Nat.add_assoc] using h)

/-- Actual native instructions install all 81 scalar fields, preserve the
other words, spend O(w) ticks and take no private guesses or negative signs. -/
theorem install_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (dense entryWords : ℕ) (fields : Fin 81 → Word w)
    (loaded : Loaded (readings pub) (readings m) dense entryWords w)
    (fit : Fits w (pub 0).val dense entryWords)
    (input : WordsAt m (dense+entryWords*w) ((List.ofFn fields).map BurstRAM.wordBits)) :
    ∃ es t, Runs pub mac install s m es t (installed m (pub 0).val fields) ∧
      traceCost es ≤ setup.slots+8*81*(w+1)+8 ∧ ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus := by
  obtain ⟨fs,t,first,cost,h50,h53,h51,h52,h63⟩ := setup_run pub mac s m dense entryWords loaded fit
  let xs := (List.ofFn fields).map BurstRAM.wordBits
  have length : xs.length = 81 := by simp [xs]
  have wordLengths : ∀ b ∈ xs, b.length = w := by
    intro b hb
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
    simp [BurstRAM.wordBits]
  obtain ⟨gs,z,last,trace,_,_,_⟩ := pack_runs pub mac t m xs h50 h53 (h51.trans length.symm) h52
    h63 le_rfl wordLengths (by rw [length]; exact fit.inputBound)
    (by rw [length]; exact fit.frameBound) (Or.inr (by rw [length]; have := fit.separate; omega)) input
  let run : Runs pub mac install s m (fs++gs) z (installed m (pub 0).val fields) := first.seq last
  refine ⟨_,z,run,?_,run.unsigned_events (by decide)⟩
  have len := last.deterministic_cost (by decide)
  have bound := ticks_le 81 w
  have ct := trace.1
  rw [length] at ct
  change RAMBuckets.cost _ (fs++gs) ≤ _
  rw [RAMBuckets.cost_append]
  change traceCost fs + traceCost gs ≤ _
  omega

end RoutingISA.ExtendedFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionJointProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine RoutingISA RoutingISA.Pins

variable {pc reg k routines R r w a d link n e : ℕ}
variable (physical : Program) (P : TeamOpcode.Program pc reg k routines) (S : SiteData R r reg k w a)
variable (D : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
variable (fit : fitsWith physical reg k r w a R link n e)
variable (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ib hb sb : ℕ)

local notation "start" => freeStartWith physical r k reg w n
local notation "sites" => S.joint D start pack boot geom bootBits geomBits strings
local notation "wired" => wiringWith physical P sites d link n e fit
local notation "fields" => Wiring.processorFields (wired) u pin ext ib hb sb

/-- The real field-valued, or signed, processor with its own program prefix obtains
the same canonical joint image. Its physical prefix length is computed from that program. -/
theorem joint_image_with (room : JointRoom D start a boot geom) :
    JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val (fields) := by
  refine ⟨room, fun j {addr} lo hi => ?_⟩
  have len := room.literal
  let z : Fin a := ⟨addr-start,by omega⟩
  have off : start+z.val = addr := by dsimp only [z]; omega
  have bit := literal_free_getWith physical P sites link n e fit u j pin ext ib hb sb z
  change ((fields).literal j)[start+z.val]? = some (D.literalBit (fun _ =>
    jointHead boot geom (bootBits u) (geomBits u)) strings u.val j.val (start+z.val)) at bit
  rwa [off] at bit

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end


