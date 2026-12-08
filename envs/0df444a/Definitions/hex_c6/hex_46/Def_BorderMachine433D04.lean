-- Prove2me | Definitions.hex_c6.hex_46.Def_BorderMachine433D04
-- name    : BorderMachine433D04
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T16:59:25.280299+00:00
-- url     : https://prove2.me/theorems/c646eab7-ce3e-5ae6-bcde-d9a0d98b939c
-- title:
--   Processor rows, private cell execution and the machine budget
-- statement:
--   The data describe how a native row realizes the site computation and how the private packet translator consumes time and produces signed output. The budget gives a common feasible growth range for these procedures. Adapted from OpenAI under Apache 2.0 to Lean 4.33.1.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalSchedulePrivateBudget.lean

import Mathlib
import Definitions.hex_56.hex_c9.Def_BorderTapes433
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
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
-- OAI.Computability.BorderVNP.TeamSiteProcessorSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape RAMSerialization Layout TeamTapeSorting
open scoped Classical

variable {Q Γ : Type} {p r k a m g d e w n : ℕ}

/-- Stream positions needed by the physical sorter, apart from the shared record buffer. -/
structure RouteReady (n : ℕ) (f : Fields d e w) (v : Word d) (other : Option (Word d))
    (s : Stacks (Layout.Port r k (m*g))) : Prop where
  literal : ∃ tail, s metadata = TeamTapeInputRoute.metadataBits n e w v other ++ tail
  wires : ∃ rest, s incident = TeamTapeInputRoute.ownerBits f v other ++ rest
  width : (s (.route (.inr TeamTapeInputRoute.widthSource))).length = w
  bucket : (s (.route (.inr TeamTapeInputRoute.bucket))).length = 2^e
  suffix : s (.route (.inr .suffixSize)) = []
  bits : s (entry (.inl .bits)) = []
  high : s (entry (.inl .high)) = []
  tmp : s (entry (.inl .scratch)) = []
  count : s (.route (.inr (.work .count))) = []
  scratch : s (.route (.inr (.work .tmp))) = []
  post : ∀ b i, s (.route (.inr (.post b i))) = []
  guard : ∀ i, s (.route (.inl i)) = []

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Bank

open VPVNP BurstRAM RAMTape Layout TeamTapeSorting
open RAMSerialization (WordRecord)

variable {r k d w : ℕ}

/-- All of the raw parser's retained stacks, with the processor work area still empty. -/
def fromEntry (s : Stacks TeamTapeInput.Entry.Port) : Stacks (Layout.Port r k d)
  | .route (.inr (.entry p)) => s p
  | _ => []

/-- Public and constant words loaded before the incident handoff is decoded.
Architectural registers and the incoming elapsed time have empty destinations. -/
def preClock (pub : Fin k → Word w) (H limit max : Word w) : Stacks (TeamLocalClock.Port r k)
  | .isa (.pub i) => wordBits (pub i)
  | .isa .persistent | .meter .persistent => wordBits (0 : Word w)
  | .meter (.reg i) => ![wordBits H,wordBits limit,[],wordBits (0 : Word w),
      wordBits (1 : Word w),wordBits (0 : Word w)] i
  | .maxBurst => wordBits max
  | _ => []

/-- Loaded clock words, unary frame geometry and the unconsumed portions of the physical
streams. All other input-parser stacks, including the actual record buffer, are retained. -/
def loaded (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w) (H limit max : Word w)
    (literalTail wires marks ingress egress : List Bool) : Stacks (Layout.Port r k d)
  | .route (.inr (.entry (.inl (.peek .input)))) => literalTail
  | .route (.inr (.entry (.inl (.cut .incident)))) => wires
  | .work (.clock u) => preClock pub H limit max u
  | .width => List.replicate w true
  | .frameWidth => marks
  | .incoming => ingress
  | .outgoing => egress
  | u => fromEntry s u

variable (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w) (H limit max : Word w)
    (literalTail wires marks ingress egress : List Bool)

variable {m g n e D : ℕ}

end TeamSite.Processor.Bank

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape Layout TeamTapeSorting

variable {r k m g d e w n : ℕ}

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorEntry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor
open VPVNP BurstRAM RAMTape Layout

variable {Q Γ : Type} {p r k a m g d w : ℕ}

abbrev blankPublic (s : Stacks TeamTapeInput.Entry.Port) : Stacks (TeamPublicStartup.Port (k+8)) :=
  Sum.elim s (fun _ => [])

abbrev paramsLoaded (small : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (tail : List Bool) : Stacks (Layout.Port r k d) :=
  Bank.loaded small pub H limit max tail (small (.inl (.cut .incident))) [] [] []

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorRoles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape Layout

variable {Q Γ : Type} {p r k a m g w : ℕ}

local notation "Bank" => Stacks (Layout.Port r k (m*g))

/-- Public role flags, the initial frame only at the first processor, and the residual literal. -/
def roleBytes (first last : Bool) (incoming tail : List Bool) : List Bool :=
  first :: last :: ((if first then incoming else []) ++ tail)

/-- Interior frame fields followed by the physical sorter stream. A missing endpoint
consumes no wire variables. -/
def incidentBytes (first last : Bool) (incoming outgoing tail : List Bool) : List Bool :=
  (if first then [] else incoming) ++ (if last then [] else outgoing) ++ tail

/-- Full poststate of the actual frame cutter. -/
def staged (s : Bank) (literalTail wires incoming outgoing : List Bool) : Bank :=
  Function.update (Function.update (Function.update (Function.update s metadata literalTail) incident wires)
    .incoming incoming) .outgoing outgoing

/-- Deterministic cost of reading the two flags, one incoming frame, and any outgoing frame. -/
def roleTime (last : Bool) (size : ℕ) := 2+(6*size+2)+(if last then 0 else 6*size+2)

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Budget

open Filter TeamTapeSorting

/-- Upper bound from the real input parser and time-zero emitter. The sorter uses words
one bit wider than the ISA so the two phases of the last address fit. -/
def inputCost (n w capacity dataLength : ℕ) : ℕ :=
  46*n+19 + (3*(w+1)+9*Nat.clog 2 (n+1)+7*capacity+4) +
    (10*(w+1)+20*capacity+13+TeamTapeInputEmit.budget (w+1) dataLength)

/-- Exact startup instruction count after time-zero emission and before frame decoding. -/
def prefixCost (r k w : ℕ) (last : Bool) : ℕ :=
  ((5*(w+1)+2+2) + ((k+8)*(6*w+2)+1)) +
    ((r+2)*(5*w+2)+1) + roleTime last (Layout.frameSize r w)

/-- Physical clock envelope for either a live block or a propagated halt, including
the final transition from an accepted endpoint to buffer closure. -/
def endpoint (r w body : ℕ) : ℕ :=
  TeamLocalClock.Startup.budget r w + 1 + body + (7*r+45)*(w+1) + 1

/-- Exact closure cost for the shared record buffer. -/
def close (w capacity rowCount : ℕ) : ℕ :=
  (4*capacity-rowCount)*(25*(w+1)+12)+1+(2*(4*capacity*5*(w+1))+1)

/-- Both sorting lanes of the real owner, with their actual routing-table startup. -/
def sort (n d e w : ℕ) : ℕ :=
  600*(n+1)^2+2*siteBudget d e (w+1)+1

/-- The whole processor path, including the sorter fuel needed after the last
deterministic transition. -/
def total (r k n d e w dataLength body rowCount : ℕ) (last : Bool) : ℕ :=
  inputCost n w (2^e) dataLength + prefixCost r k w last + endpoint r w body +
    close w (2^e) rowCount + sort n d e w

end TeamSite.Processor.Budget

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorSortReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape RAMSerialization Layout TeamTapeSorting
attribute [local instance] TeamTapeSorting.portDecidableEq

def quiet {K Q : Type} : StackOp K Q → Bool
  | .choose .. => false
  | _ => true

variable {K L Q : Type} [DecidableEq K] [DecidableEq L]

/-- An internal halting row reached by a deterministic execution. The routine's ordinary
return port is excluded so the verdict survives installation into a larger routine. -/
def Ends (r : FiniteRoutine K) (s : Stacks K) := ∃ t q out b,
  StackRuns r.body.standalone t (some r.body.entry) s (some q) out ∧ r.body.code q = .halt b

variable {d e w : ℕ}

def firstLane (r : FiniteRoutine K) : FiniteRoutine K := .ofRoutine
  { entry := r.body.entry
    code := fun q => match r.body.code q with
      | .halt true => .goto none
      | op => op }

variable {Γ : Type} {p r k a m g n : ℕ}

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSiteRoles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM TeamTapeHandoff TeamSite.Processor

variable {r k reg w e a : ℕ}

/-- Physical endpoint flags from the processor ordinal. -/
def first (j : Fin r) : Bool := decide (j.val = 0)

/-- The right boundary of the real processor range. -/
def last (j : Fin r) : Bool := decide (j.val+1 = r)

/-- The first owner takes its incoming frame from its public literal. Other owners receive
the raw, unrestricted handoff from the preceding processor. -/
def ingress (start : Frame w reg) (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) : List Bool :=
  if j.val=0 then start.bits else Wires.frameInput (Wires.edgeEquiv int).1 true j

/-- Actual proposed outgoing frame, empty at the last processor. -/
def egress (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) : List Bool :=
  Wires.frameInput (Wires.edgeEquiv int).1 false j

/-- Remaining interior fields after both physical register messages have been consumed. -/
def sortTail (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) : List Bool :=
  TeamTapeInputRoute.ownerBits (Wires.edgeEquiv int).2 (Wires.primary j) (Wires.secondary j) ++
    List.replicate (Wires.innerWidth r reg w e (w+1) -
      (Wires.activeSlots j : List (Option (Wires.Edge r reg w e (w+1)))).length) false

/-- The unconsumed literal after reading both endpoint flags and the optional first frame.
Its head carries the real metadata required by the owner sorter. -/
def metadataTail (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) : List Bool :=
  TeamTapeInputRoute.metadataBits n e (w+1) (Wires.primary j) (Wires.secondary j) ++
    List.replicate (prefixCapacity r k reg w n-(sitePrefix pub H limit burst start j e n).length) false ++
      [advice] ++ List.ofFn free

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteConsistencyHistory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMTape.PublicExprMachine TeamRAM TeamTapeHandoff TeamContraction.Wires
open TeamTapeSorting TeamTapeInputRoute.Verify
open BurstRAM (Word)
variable {teams w p r k a e : ℕ}

/-- Fields of a complete one-team validator path. All physical interior wires occur once. -/
structure RawHistory (teams r w e : ℕ) where
  /-- The actual ordered events at each real site. -/
  blocks : Fin teams → List (Event w)
  /-- Complete outgoing register frame, with the accepted frame propagated across idle sites. -/
  frames : Fin teams → Frame w r
  /-- Every physical register, sorter-send and boundary field bit. -/
  links : Edge teams r w e (w+1) → Bool

/-- Actual typed inputs and raw frame wires are forced by the outgoing frames. -/
theorem frameChecks_iff {first : Frame w r} {ins out : Fin teams → Frame w r}
    {raw : Fin (teams-1) → Fin (frameWidth r w) → Bool} :
    FrameChecks raw first ins out ↔ raw = frameAssignment (internalFrames out) ∧ ins = predecessor first out := by
  constructor
  · intro check
    refine ⟨check.assignment,?_⟩
    funext j
    by_cases h : 0 < j.val
    · let i : Fin teams := ⟨j.val-1,by have := j.isLt; omega⟩
      have hij : j.val = i.val+1 := by dsimp [i]; omega
      simpa only [predecessor,dite_eq_left_iff,h,↓reduceDIte] using check.adjacent i j hij
    · simpa [predecessor,h] using check.initial j (by omega)
  · rintro ⟨rfl,rfl⟩
    exact native_frame_checks first out

/-- The finite-PC schedule checked on the physical path, including the mandatory
accepted frame on the final real processor. -/
def Scheduled (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (start : TeamOpcode.State w p r) (H limit cap : Word w) (es : List (Event w))
    (blocks : Fin teams → List (Event w)) (out : Fin teams → Frame w r) : Prop :=
  (List.ofFn blocks).flatten = es ∧ TeamSite.ChargedRows P pub lib H limit cap
    (initial (packed w start.pc.val) start.reg) (List.ofFn blocks) (List.ofFn out) ∧
    (List.ofFn out).getLast? = some (.accepted (packed w (cost es)))

/-- Both raw handoff checks and all actual real-owner memory checks, including the
secondary virtual lane when one is assigned to that owner. -/
def RawHistory.WireChecks (z : RawHistory teams r w e) (first : Frame w r) (input : Fin teams → List Bool)
    (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1)) : Prop :=
  FrameChecks (edgeEquiv z.links).1 first (predecessor first z.frames) z.frames ∧
    ∀ j, ownerValid hw hc (edgeEquiv z.links).2 (array e input z.blocks) (primary j) (secondary j)

theorem wireChecks_iff_owners (z : RawHistory teams r w e) (first : Frame w r) (input : Fin teams → List Bool)
    (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1)) :
    z.WireChecks first input hw hc ↔ OwnerChecks hw hc input z.blocks (internalFrames z.frames) z.links := by
  simp only [RawHistory.WireChecks,OwnerChecks,frameChecks_iff,eq_self,and_true]
  apply and_congr_left'
  constructor
  · intro eq j; rw [eq,frameAssignment_bits]
  · intro h; funext j; exact List.ofFn_injective ((h j).trans (frameAssignment_bits _ _).symm)

/-- The real sender/receiver conditions and paired buffer checks at each site recover
the native execution and force the actual bit assignment, for every proposed path. -/
theorem RawHistory.wireChecks_iff_execute (z : RawHistory teams r w e) (first : Frame w r)
    (input : Fin teams → List Bool) {S : Type*} {P : S → Instr w S} {start : S}
    (hr : 0 < teams) (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1))
    (loc : Local P start (List.ofFn z.blocks).flatten)
    (time : 1+cost (List.ofFn z.blocks).flatten ≤ 2^w)
    (header : (List.ofFn input).flatten.length ≤ 2^w)
    (size : ∀ j, (realRows input z.blocks j).length ≤ 4*2^e) :
    z.WireChecks first input hw hc ↔ z.links = canonicalLinks hw (internalFrames z.frames) (array e input z.blocks) ∧
      execute P start (inputMemory w input) ((List.ofFn z.blocks).flatten.map Event.choices) =
        some (List.ofFn z.blocks).flatten :=
  (wireChecks_iff_owners ..).trans (ownerChecks_iff_execute hr hw hc input z.blocks _ z.links loc time header size)

/-- Signed contribution of all actual per-processor event paths, including an absorbed zero. -/
def RawHistory.weight (z : RawHistory teams r w e) : ℤ :=
  ((List.ofFn z.blocks).map fun es => (TeamPrivateCall.sign (TeamSite.chunkSign (some false) es)).value).prod

theorem RawHistory.weight_eq (z : RawHistory teams r w e) :
    z.weight = ((List.ofFn z.blocks).flatten.map (Sign.value ∘ Event.sign)).prod := by
  unfold RawHistory.weight
  have weight (es : List (Event w)) : (TeamPrivateCall.sign (TeamSite.chunkSign (some false) es)).value =
      (es.map (Sign.value ∘ Event.sign)).prod := by
    rw [TeamSite.chunkSign_value]
    change 1 * _ = _
    exact one_mul _
  simp_rw [weight]
  exact Team.prod_block_weights (Sign.value ∘ Event.sign) rfl

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteConsistency
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMTape.PublicExprMachine TeamRAM TeamTapeHandoff TeamContraction.Wires
open TeamTapeSorting TeamTapeInputRoute.Verify
open BurstRAM (Word)
variable {teams w p r k a e : ℕ}

/-- The locally charged events and real shared bits validating a specified finite path.
The trace specifies its entire choice list, including the internal native choices of
each private call. The old-word and record correctness is decided by the physical sorter. -/
def RawHistory.Valid (z : RawHistory teams r w e) (P : TeamOpcode.Program p r k a)
    (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a) (start : TeamOpcode.State w p r)
    (H limit cap : Word w) (input : Fin teams → List Bool) (hw : 2 ≤ w+1)
    (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1)) (es : List (Event w)) (bits : List (List Bool)) : Prop :=
  Scheduled P pub lib start H limit cap es z.blocks z.frames ∧ es.map Event.choices = bits ∧
    z.WireChecks (initial (packed w start.pc.val) start.reg) input hw hc

theorem valid_block_cost {α : Type*} {f : α → ℕ} {H : ℕ} {bs : List (List α)}
    (h : Team.ValidBlocks f H bs) : ∀ b ∈ bs, RAMBuckets.cost f b ≤ H := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.1
    · exact ih h.2 _ hx

theorem scheduled_size (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (fits : p ≤ 2^w) (start : TeamOpcode.State w p r)
    (H limit cap : Word w) (input : Fin teams → List Bool) (es : List (Event w))
    (bound : ∀ z ∈ es, z.action.extra ≤ cap.val)
    (own : ∀ j, (input j).length ≤ 3*H.val) (space : 2*H.val ≤ 2^e)
    (blocks : Fin teams → List (Event w)) (out : Fin teams → Frame w r)
    (h : Scheduled P pub lib start H limit cap es blocks out) :
    ∀ j, (realRows input blocks j).length ≤ 4*2^e := by
  obtain ⟨flat,charged,_⟩ := h
  have hb := (charged.spec fits (fun z hz => bound z (flat ▸ hz))).1
  intro j
  have costJ := valid_block_cost hb _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  exact (realRows_length_le input blocks j H.val (own j) costJ).trans (by omega)

/-- Each passing complete physical history yields a true accepting RAM computation.
Soundness is for every individual witness, without a uniqueness assumption. -/
theorem RawHistory.execute_of_valid (z : RawHistory teams r w e) (P : TeamOpcode.Program p r k a)
    (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a) (start : TeamOpcode.State w p r)
    (H limit cap : Word w) (input : Fin teams → List Bool) (hr : 0 < teams) (fits : p ≤ 2^w)
    (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1))
    (header : (List.ofFn input).flatten.length ≤ 2^w) (own : ∀ j, (input j).length ≤ 3*H.val)
    (space : 2*H.val ≤ 2^e) (es : List (Event w)) (bits : List (List Bool))
    (bound : ∀ x ∈ es, x.action.extra ≤ cap.val) (time : cost es ≤ limit.val)
    (ok : z.Valid P pub lib start H limit cap input hw hc es bits) :
    execute (P.fetch pub lib) start (inputMemory w input) bits = some es ∧
      z.links = canonicalLinks hw (internalFrames z.frames) (array e input z.blocks) := by
  obtain ⟨sched,choices,wires⟩ := ok
  have flat := sched.1
  have charged := sched.2.1
  have ne : List.ofFn z.blocks ≠ [] := by simp [List.ofFn_eq_nil_iff,hr.ne']
  have loc := charged.local_initial fits ne
  have clock : 1+cost (List.ofFn z.blocks).flatten ≤ 2^w := by rw [flat]; have := limit.isLt; omega
  have size := scheduled_size P pub lib fits start H limit cap input es bound own space _ _ sched
  have result := (z.wireChecks_iff_execute _ input hr hw hc loc clock header size).mp wires
  rw [flat,choices] at result
  exact ⟨result.2,result.1⟩

/-- A genuine bounded accepting computation extends to one and only one full history:
the actual greedy finite-PC rows, their complete outgoing frames, and every physical
shared sorting and register bit. Every path retains its native choices and sign. -/
theorem execute_iff_unique_rawHistory (P : TeamOpcode.Program p r k a)
    (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a) (start : TeamOpcode.State w p r)
    (H limit cap : Word w) (input : Fin teams → List Bool) (hr : 0 < teams) (fits : p ≤ 2^w)
    (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1))
    (header : (List.ofFn input).flatten.length ≤ 2^w) (own : ∀ j, (input j).length ≤ 3*H.val)
    (space : 2*H.val ≤ 2^e) (es : List (Event w)) (bits : List (List Bool))
    (bound : ∀ x ∈ es, x.action.extra ≤ cap.val) (time : cost es ≤ limit.val)
    (capacity : cost es ≤ teams*(H.val-cap.val)) :
    execute (P.fetch pub lib) start (inputMemory w input) bits = some es ↔
      ∃! z : RawHistory teams r w e, z.Valid P pub lib start H limit cap input hw hc es bits := by
  constructor
  · intro native
    obtain ⟨loc,_,choices⟩ := execute_spec native
    obtain ⟨⟨blocks,out⟩,sched,unique⟩ :=
      TeamSite.existsUnique_schedule P pub lib H limit cap fits hr start es loc bound time capacity
    change Scheduled P pub lib start H limit cap es blocks out at sched
    let z : RawHistory teams r w e := ⟨blocks,out,canonicalLinks hw (internalFrames out) (array e input blocks)⟩
    have flat := sched.1
    have loc' : Local (P.fetch pub lib) start (List.ofFn z.blocks).flatten := flat ▸ loc
    have clock : 1+cost (List.ofFn z.blocks).flatten ≤ 2^w := by rw [show z.blocks = blocks from rfl,flat]; have := limit.isLt; omega
    have size := scheduled_size P pub lib fits start H limit cap input es bound own space _ _ sched
    refine ⟨z,⟨sched,choices,(z.wireChecks_iff_execute _ input hr hw hc loc' clock header size).mpr ⟨rfl,?_⟩⟩,?_⟩
    · simpa only [z,flat,choices] using native
    · rintro ⟨other,frames,links⟩ ok
      have eq := unique (other,frames) ok.1
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have link := (RawHistory.execute_of_valid _ P pub lib start H limit cap input hr fits hw hc header own space
        es bits bound time ok).2
      exact congrArg (RawHistory.mk other frames) link
  · rintro ⟨z,ok,_⟩
    exact (z.execute_of_valid P pub lib start H limit cap input hr fits hw hc header own space es bits bound time ok).1

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionReadout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape UniversalMachine Diagonal
open scoped BigOperators Classical

variable {R r t d link inner n p regs pub a m g : ℕ} {Edge Q Γ : Type}

/-- Genuine accepting replay choices at all processors of a team on one common physical
assignment, for the compiled initialization, endpoint, record closure and sorting table. -/
abbrev SiteWitness (G : Wiring R r t d link inner n Edge) (P : TeamOpcode.Program p regs pub a)
    (lib : Fin a → TeamSite.Macro Q Γ m g) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (team : Fin (R+1)) :=
  Σ int : Edge → Bool, (j : Fin r) → ↥(physicalLeaves G TeamSite.Layout.input
    (TeamSite.Processor.code P lib) TeamSite.Processor.negative TeamSite.Processor.start 36 pin ext int team j)

/-- Product of the actual signed terminal values at every processor, after all physical
checks pass. -/
def siteWeight {G : Wiring R r t d link inner n Edge} {P : TeamOpcode.Program p regs pub a}
    {lib : Fin a → TeamSite.Macro Q Γ m g} {pin ext team} (z : SiteWitness G P lib pin ext team) : ℤ :=
  ∏ j, TeamTape.haltWeight true (z.2 j).val.2

/-- An accepting physical leaf always has sign one or minus one, even when the RAM model
also permits a valid branch with absorbed zero weight. -/
theorem siteWeight_ne_zero {G : Wiring R r t d link inner n Edge} {P : TeamOpcode.Program p regs pub a}
    {lib : Fin a → TeamSite.Macro Q Γ m g} {pin ext team} (z : SiteWitness G P lib pin ext team) : siteWeight z ≠ 0 := by
  unfold siteWeight
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  cases (z.2 j).val.2 <;> decide

/-- Genuine native accepting paths of nonzero weight, retaining exact branch scripts,
all executed instructions and true old words. -/
abbrev NonzeroPath {w : ℕ} {S : Type*} (M : MachineInput w S) (ticks burst privateClock : ℕ) :=
  {p : NativePath M ticks burst privateClock // pathWeight p.val ≠ 0}

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteConsistencyPaths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP TeamRAM TeamContraction TeamTapeHandoff
open BurstRAM (Word)
variable {teams w p r k a e : ℕ}

/-- Fixed data and word bounds for the physical team implementing a particular RAM. -/
structure Setup (teams w p r k a e : ℕ) where
  /-- The signed instruction table. -/
  program : TeamOpcode.Program p r k a
  /-- Shared public input words. -/
  pub : Fin k → Word w
  /-- Native routines called at the private instructions. -/
  lib : TeamOpcode.Macros w a
  /-- Initial finite-PC control. -/
  start : TeamOpcode.State w p r
  /-- Per-processor charged tick bound. -/
  block : Word w
  /-- Whole-team charged tick bound. -/
  limit : Word w
  /-- Largest admitted consecutive read. -/
  cap : Word w
  /-- Maximum native choice bits at each instruction. -/
  privateClock : ℕ
  /-- Real local memory portions initialized by the processor input parser. -/
  input : Fin teams → List Bool
  /-- Positive processor count. -/
  positive : 0 < teams
  /-- Each finite PC is representable in the transmitted frame. -/
  pcs : p ≤ 2^w
  /-- Sufficient width for physical tags and phase bits. -/
  width : 2 ≤ w+1
  /-- Global sorter indices fit the physical width. -/
  sorter : 2^(Nat.clog 2 teams)*2^e < 2^(w+1)
  /-- All header addresses fit the logical width. -/
  header : (List.ofFn input).flatten.length ≤ 2^w
  /-- Input prefix bound per real processor. -/
  localInput : ∀ j, (input j).length ≤ 3*block.val
  /-- Doubling each logical record fits the physical array. -/
  rowCapacity : 2*block.val ≤ 2^e
  /-- Global ticks fit after allowing idle suffixes at handoff. -/
  schedule : limit.val ≤ teams*(block.val-cap.val)

namespace Setup

variable (g : Setup teams w p r k a e)

/-- Native RAM and its complete initialized input on the same physical layout. -/
def machine : MachineInput w (TeamOpcode.State w p r) :=
  ⟨g.program.fetch g.pub g.lib,g.start,(List.ofFn g.input).flatten.length,
    TeamTapeInputEmit.headerWord w (List.ofFn g.input).flatten⟩

/-- Native accepting paths under the charged, burst and private path bounds. -/
abbrev Paths := NativePath g.machine g.limit.val g.cap.val g.privateClock

/-- The complete semantic histories with an actual interior assignment and all the
physically imposed native resource bounds. -/
abbrev Histories := {z : RawHistory teams r w e //
  let es := (List.ofFn z.blocks).flatten
  z.Valid g.program g.pub g.lib g.start g.block g.limit g.cap g.input g.width g.sorter es (es.map Event.choices) ∧
    Within g.limit.val g.cap.val g.privateClock es}

theorem unique_raw (path : g.Paths) : ∃! z : RawHistory teams r w e,
    z.Valid g.program g.pub g.lib g.start g.block g.limit g.cap g.input g.width g.sorter path.val
      (path.val.map Event.choices) :=
  (execute_iff_unique_rawHistory g.program g.pub g.lib g.start g.block g.limit g.cap g.input g.positive g.pcs
    g.width g.sorter g.header g.localInput g.rowCapacity _ _ path.property.2.length path.property.2.cost
    (path.property.2.cost.trans g.schedule)).mp path.property.1

def recover (z : g.Histories) : g.Paths := by
  refine ⟨(List.ofFn z.val.blocks).flatten,?_,z.property.2⟩
  have ok := z.property.1
  have within := z.property.2
  exact (z.val.execute_of_valid g.program g.pub g.lib g.start g.block g.limit g.cap g.input g.positive g.pcs g.width
    g.sorter g.header g.localInput g.rowCapacity _ _ within.length within.cost ok).1

noncomputable def expand (path : g.Paths) : g.Histories := by
  let z := (g.unique_raw path).exists.choose
  have ok := (g.unique_raw path).exists.choose_spec
  have eq : (List.ofFn z.blocks).flatten = path.val := ok.1.1
  exact ⟨z,eq ▸ ⟨ok,path.property.2⟩⟩

/-- The native path and its unique bit-level shared history are mutually inverse.
The inverse reads the actual chronological list from the local blocks. -/
noncomputable def rawEquivNative : g.Histories ≃ g.Paths where
  toFun := g.recover
  invFun := g.expand
  left_inv z := by
    apply Subtype.ext
    exact (g.unique_raw (g.recover z)).unique (g.unique_raw (g.recover z)).exists.choose_spec z.property.1
  right_inv path := Subtype.ext (g.unique_raw path).exists.choose_spec.1.1

/-- Signed products agree on every path, including a valid zero-weight history. -/
theorem rawEquivNative_weight (z : g.Histories) : z.val.weight = pathWeight (g.rawEquivNative z).val :=
  z.val.weight_eq

/-- Real raw histories corresponding to accepting nonzero leaves. -/
abbrev NonzeroHistories := { z : g.Histories // z.val.weight ≠ 0 }

/-- Restrict the complete path bijection to the nonzero leaves observed by the signed
universal machine. -/
noncomputable def nonzeroEquiv : g.NonzeroHistories ≃ NonzeroPath g.machine g.limit.val g.cap.val g.privateClock :=
  g.rawEquivNative.subtypeEquiv (fun z => by rw [g.rawEquivNative_weight z])

end Setup
end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProcessorWeight
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateTape UniversalMachine Filter
variable {Q Γ : Type} {p r k a m g : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Each routine's arbitrary field output depends on its true scanned symbols
and native terminal state and sign. -/
abbrev Returns (Q Γ F : Type*) (m a : ℕ) := Fin a → FieldSelect.Return Q Γ F m

/-- Decode the live finite-control head bits into the native symbol on every tape. -/
noncomputable def symbols (A : Alphabet Γ g) (bits : Fin (m*g) → Bool) : Fin m → Γ :=
  fun i => A.read (fun j => bits (finProdFinEquiv (i,j)))

/-- Compensate the original signed halt without dividing by any scalar. -/
def signed (sg : Bool) (z : F) : F := if sg then -z else z

/-- The factor at a private stack control. Loading, sweeping and cleanup are neutral. -/
noncomputable def privateFactor (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) :
    TeamPrivateCompiler.Control Q m g → F
  | .run (.inl (.ready q bs)) => match (trackTable M.alphabet M.table) q bs with
    | .halt true neg => signed neg (w q (symbols M.alphabet bs) neg)
    | _ => 1
  | _ => 1

/-- The actual processor's finite-control multiplier. Every preparation, probe,
handoff and sorting instruction is neutral. -/
noncomputable def factor {P : TeamOpcode.Program p r k a} (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) : Processor.Label P Q m g → F
  | .block (.loop _ (.privateCall _ j _ q)) => privateFactor (lib j) (w j) q
  | _ => 1

/-- The signed endpoint value retained by the final sorter. -/
def terminal {P : TeamOpcode.Program p r k a} (q : Processor.Label P Q m g) : F :=
  if Processor.negative q then -1 else 1

/-- The unchanged processor instruction table with a finite field accumulator. -/
noncomputable def code (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) :=
  FieldStack.productCode (Processor.code P lib) (factor lib w)

/-- Literal field program carrying the ordinary local validator and the finite accumulator. -/
noncomputable def machine [Fintype Q] (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) : UniversalMachine.Program :=
  FieldStack.clockedMachine TeamSite.Layout.input 36 (code P lib w)
    (FieldStack.productOutput (factor lib w) terminal) (Processor.start,Fintype.equivFin F 1)

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProcessorWeightSegments
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP.RAMTape TeamSite TeamPrivateTape TeamPrivateFragment

variable {Q Γ : Type} {m g : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Field instrumentation of the exact private compiler before its installation. -/
noncomputable def privateCode (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) :=
  FieldStack.productCode (TeamPrivateCompiler.code M.alphabet M.digit M.inputTape M.table M.start) (privateFactor M w)

omit [Field F] in
theorem rename_acc {K L Q R : Type} (op : StackOp K Q) (ports : K → L) (labels : Q → R) (acc : F) :
    (op.rename ports labels).rename id (fun q => (q,Fintype.equivFin F acc)) =
      op.rename ports (fun z => (labels z,Fintype.equivFin F acc)) := by cases op <;> rfl

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProcessorWeightPrivate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP.RAMTape TeamSite TeamPrivateTape TeamPrivateFragment

variable {Q Γ : Type} {m g d : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Decode the arbitrary field value on the synchronized native bit tracks. -/
def trackReturn (T : Table Q d) (w : Q → (Fin d → Bool) → Bool → F) :
    ℕ → Q → (Fin d → Track) → List Bool → Option F
  | 0, _, _, _ => none
  | f+1, q, ts, bs => match T q (heads ts) with
    | .halt ok neg => if ok && bs.isEmpty then some (w q (heads ts) neg) else none
    | .one c => trackReturn T w f c.next (c.apply ts) bs
    | .two l h => match bs with
      | [] => none
      | b :: tail => let c := if b then h else l; trackReturn T w f c.next (c.apply ts) tail

/-- The adjustment applied at the unique native terminal. A native rejection
keeps the field accumulator while the original signed validator records rejection. -/
def adjustment (out : Option Bool) (ret : Option F) : F :=
  match out,ret with
  | some sg, some v => signed sg v
  | _, _ => 1

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteRowUnique
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape RAMTape.PublicExprMachine TeamTapeHandoff TeamSiteChoices TeamSiteEvents SupplyRun
open BurstRAM (Word)
open TeamRAM (Event)

variable {Q Γ : Type} {w p r k a m g : ℕ}

/-- Decode a local physical end mode back to its canonical output frame. -/
def resultFrame (z : TeamOpcode.State w p r) (fin : Window w) (out : Frame w r) : Verdict → Prop
  | .accepted => out = .accepted fin.elapsed
  | .handoff => out = .live (packed w z.pc.val) z.reg fin.elapsed
  | .reject => False

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteEndpointTimes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamSiteConsistency

variable {w p r k a teams : ℕ}

/-- The clock recorded by a single independent physical endpoint is exactly the
incoming clock plus the charged local path, without wraparound. -/
theorem EndpointRow.elapsed_cost {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {first out : Frame w r}
    {es : List (TeamRAM.Event w)} (row : EndpointRow P pub lib H limit cap first es out) :
    out.elapsed.val = first.elapsed.val + cost es ∧ out.elapsed ≤ limit := by
  cases first with
  | accepted t =>
    obtain ⟨rfl,ht,rfl⟩ := row
    exact ⟨by simp [Frame.elapsed,cost,RAMBuckets.cost],ht⟩
  | live word regs t =>
    obtain ⟨ht,pc,z,fin,_,run,endMode⟩ := row
    have tot := blockWindow_total H limit t cap ht
    have safe : (blockWindow H limit t cap).Safe := by unfold Window.Safe; rw [← tot]; exact limit.isLt
    obtain ⟨_,hg,_,_,_,hz,_⟩ := run.clock safe
    change limit.val = t.val+(blockWindow H limit t cap).global.val at tot
    change fin.elapsed.val = t.val+cost es at hz
    have bounded : fin.elapsed ≤ limit := show fin.elapsed.val ≤ limit.val by omega
    rcases endMode with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact ⟨hz,bounded⟩

theorem offset_indices (teams : ℕ) (first : Frame w r) (input out : Fin teams → Frame w r)
    (blocks : Fin teams → List (TeamRAM.Event w)) (head : ∀ j, j.val = 0 → input j = first)
    (adj : ∀ i j, j.val = i.val+1 → input j = out i)
    (time : ∀ j, (out j).elapsed.val = (input j).elapsed.val + cost (blocks j)) :
    ∀ j, (input j).elapsed.val = first.elapsed.val + blockOffset blocks j := by
  induction teams generalizing first with
  | zero => intro j; exact j.elim0
  | succ n ih =>
    refine Fin.cases ?_ ?_
    · simp [head 0 rfl,blockOffset,RAMBuckets.cost]
    · intro j
      have sub := ih (out 0) (fun j => input j.succ) (fun j => out j.succ) (fun j => blocks j.succ)
        (fun j h => adj 0 j.succ (by simp [h]))
        (fun i j h => adj i.succ j.succ (by simp [h])) (fun j => time j.succ) j
      rw [sub,time 0,head 0 rfl]
      simp [blockOffset,cost,Nat.add_assoc]

/-- The physical incoming clock agrees with the timestamp used to lay out this
processor's sorter records. This holds even for empty trailing blocks after acceptance. -/
theorem EndpointRows.predecessor_elapsed {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {first : Frame w r}
    {blocks : Fin teams → List (TeamRAM.Event w)} {out : Fin teams → Frame w r}
    (rows : EndpointRows P pub lib H limit cap first (List.ofFn blocks) (List.ofFn out)) (j : Fin teams) :
    (predecessor first out j).elapsed.val = first.elapsed.val + blockOffset blocks j :=
  let checks := native_frame_checks first out
  offset_indices teams first _ out blocks checks.initial checks.adjacent
    (fun i => (((endpointRows_iff_pointwise ..).mp rows i).elapsed_cost).1) j

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorPrelude
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape Layout TeamPrivateFragment

variable {Q Γ : Type} {p r k a m g w d : ℕ}

/-- Source-stack time for the deterministic prefix, including the actual initialization
run and all role-dependent frame reads. -/
def preludeTime (entryTicks r k w : ℕ) (last : Bool) :=
  entryTicks + ((5*(w+1)+2+2)+((k+8)*(6*w+2)+1)) + ((r+2)*(5*w+2)+1) + roleTime last (frameSize r w)

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorRow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape RAMSerialization TeamPrivateFragment Layout TeamTapeSorting TeamTapeHandoff
open scoped Classical

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}

/-- The prepared row, together with its actual deterministic execution from the raw input.
The input layout construction supplies these data and proofs for every interior assignment. -/
structure Context (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (n d e w : ℕ) where
  /-- The complete physical processor input, including its own program prefix. -/
  raw : List Bool
  /-- All physical stacks after the deterministic prefix. -/
  base : Stacks (Layout.Port r k (m*g))
  /-- Whether this processor must check the final halt. -/
  last : Bool
  /-- Exact source-stack steps spent before decoding the incoming frame. -/
  preludeTicks : ℕ
  startupRun : StackRuns (code P lib) preludeTicks start (StackCompiler.labeledInput input raw) (beginBlock last) base
  /-- Public operands of the fixed RAM template. -/
  pub : Fin k → Word w
  /-- The logical tick allocation for this block. -/
  block : Word w
  /-- The global tick limit for the whole team. -/
  limit : Word w
  /-- The maximum length of a private read. -/
  cap : Word w
  /-- The typed incoming register frame supplied by the predecessor or first literal. -/
  frame : Frame w r
  startup : base ∘ endpoint ∘ Endpoint.startup = TeamLocalClock.Startup.input pub block limit cap frame.bits
  payload : base .payload = []
  /-- The actual assignment to physical sorting and boundary wires. -/
  fields : Fields d e (w+1)
  /-- The real virtual-sorter block owned by the processor. -/
  primary : Word d
  /-- The optional padding block checked by the same physical processor. -/
  secondary : Option (Word d)
  distinct : ∀ u, secondary = some u → u ≠ primary
  /-- Time-zero records emitted from this processor’s own initialized memory segment. -/
  initial : List (WordRecord (w+1))
  hw₂ : 2 ≤ w+1
  capacity : 2^d*2^e < 2^(w+1)
  hd : d ≤ n
  hw : w+1 ≤ n
  hB : 2^e ≤ n
  hL : TeamTapeInputRoute.comparisonSize d e (w+1) ≤ n
  work : Work.Ready hw₂ (2^e) initial (base ∘ site)
  space : initial.length+2*block.val ≤ 4*(2^e)
  fits : p ≤ 2^w
  route : RouteReady n fields primary secondary base

variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- Word records for the real sorting lane of this row. -/
def Context.slots (es : List (TeamRAM.Event w)) :=
  X.initial ++ chunkSlots (X.frame.elapsed.val+1) es

/-- Virtual padding owners have empty rows. Only the primary lane consumes the records
of this RAM block. -/
def Context.rows (es : List (TeamRAM.Event w)) (v : Word d) : List (WordRecord (w+1)) :=
  if v = X.primary then X.slots es else []

@[simp] theorem Context.rows_primary (es : List (TeamRAM.Event w)) : X.rows es X.primary = X.slots es := by
  simp [Context.rows]

/-- All physical comparisons and boundary checks on the owner's occupied lanes. -/
def Context.sorted (es : List (TeamRAM.Event w)) : Prop :=
  TeamTapeInputRoute.Verify.ownerValid X.hw₂ X.capacity X.fields (rowInput e (X.rows es)) X.primary X.secondary

/-- Required final halt, or exact equality of all proposed bits of the successor. -/
def Context.guard (output : Frame w r) : Bool :=
  if X.last then output.halted else decide (output.bits=X.base .outgoing)

/-- A concrete whole-processor time envelope using this prefix's actual elapsed time. -/
def Context.cost (body : ℕ) (es : List (TeamRAM.Event w)) : ℕ :=
  X.preludeTicks + Budget.endpoint r w body + Budget.close w (2^e) (X.slots es).length + Budget.sort n d e w

/-- A physically checked terminal carries the original sorter accept bit even when
the coefficient machine assigns that path weight zero. -/
def Checked (q : Label P Q m g) (sg : Option Bool) : Prop :=
  ∃ z, q = .sort sg (some z) ∧ TeamTapeInputRoute.Verify.processor.body.code z = .halt true

/-- Complete replay from the sole input stack, with its physical and unmasked terminal
outcomes. The recorded finite bit list is exactly the consumed choice prefix. -/
def Context.Model (bits : List Bool) (sg : Option Bool) (pass : Prop) (clock : ℕ) : Prop :=
  ∃ t < clock, ∃ q out b, StackRuns (replay (code P lib)) t (start,bits)
    (StackCompiler.labeledInput input X.raw) (q,[]) out ∧ code P lib q = .halt b ∧
    (b = true ↔ pass ∧ sg.isSome = true) ∧
    (∀ z, Checked q z ↔ pass ∧ z = sg) ∧ (b = true → negative q = sg.getD false)

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorRowLive
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape RAMSerialization TeamPrivateFragment Layout TeamTapeHandoff TeamLocalClock
open TeamSiteChoices TeamSiteEvents SupplyRun RAMTape.PublicExprMachine

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- Clock window after successful reception of a live predecessor. -/
abbrev Context.window (elapsed : Word w) := blockWindow X.block X.limit elapsed X.cap

/-- Canonical actual register/clock installation inside the full endpoint's work bank. -/
noncomputable def Context.loopBank (s : TeamOpcode.State w p r) (elapsed : Word w) :=
  installStacks TeamSite.Port.clock (X.base ∘ site) ((X.window elapsed).bank X.pub s)

/-- Time envelope of one complete physical instruction loop, including its terminal fetch. -/
abbrev nativeCost (w m g fuel : ℕ) (es : List (TeamRAM.Event w)) :=
  Work.chunkBudget w m g fuel es + Work.closeBudget w

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorRowReadout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape TeamPrivateFragment TeamTapeHandoff
open TeamSiteChoices TeamSiteEvents
open TeamContraction.Replay (leaves mem_leaves_iff)

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- A physically valid sorter halt at its exact consumed branch string. It retains
the sign, including zero, before the accepting bit is masked by that sign. -/
def Context.checkedRun (clock : ℕ) (bits : List Bool) (sg : Option Bool) : Prop :=
  ∃ t < clock, ∃ q bank, StackRuns (replay (code P lib)) t (start,bits)
    (StackCompiler.labeledInput Layout.input X.raw) (q,[]) bank ∧ Checked q sg

/-- The physical inputs certify a native event sequence with this exact spelling
and accumulated sign. Both the frame test and the memory tests are required. -/
def Context.certified (fuel : ℕ) (bits : List Bool) (sg : Option Bool) : Prop :=
  ∃ es out, EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out ∧
    X.guard out = true ∧ X.sorted es ∧ bits = chunkBits es ∧ chunkSign (some false) es = sg

/-- Every choice supply follows either a genuinely rejected physical row or an exact
native event sequence whose checked frame and sort tests determine its contribution. -/
def Context.coverage (fuel : ℕ) (envelope : List (TeamRAM.Event w) → ℕ) : Prop :=
  ∀ u : Supply,
    (∃ bs sg T, Prefix u bs ∧ X.Model bs sg False T) ∨
    (∃ es out, Prefix u (chunkBits es) ∧
      EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out ∧
      X.Model (chunkBits es) (chunkSign (some false) es)
        (X.guard out = true ∧ X.sorted es) (envelope es))

/-- Every native endpoint replays on the same input within its event-specific
cost. The finite branch string and native signed weight are preserved. -/
def Context.forwardModels (fuel : ℕ) (envelope : List (TeamRAM.Event w) → ℕ) : Prop :=
  ∀ es out, EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out →
    X.Model (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es) (envelope es)

/-- A uniform processor clock covers every proposed endpoint's measured cost. -/
def Context.coversClock (fuel T : ℕ) (envelope : List (TeamRAM.Event w) → ℕ) : Prop :=
  ∀ es out, EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out → envelope es ≤ T

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSiteProcessor
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RAMTape TeamSite TeamSite.Processor TeamTapeHandoff

variable {pc reg k routines m g R r w a : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- The clock allowance for parsing and building the initialization pairs from a raw site. -/
def entryBudget (w n e size : ℕ) : ℕ :=
  46*n+19+(3*(w+1)+9*Nat.clog 2 (n+1)+7*(2^e)+4) +
    (10*(w+1)+20*(2^e)+13+TeamTapeInputEmit.budget (w+1) size)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSiteRowContext
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RAMTape TeamTapeHandoff TeamSite TeamSite.Processor

variable {pc reg k routines m g R r w a n e : ℕ} {Q Γ : Type}
variable {P : TeamOpcode.Program pc reg k routines} {lib : Fin routines → Macro Q Γ m g}

/-- Field-by-field identification of a physical processor context with the owner,
the fixed team parameters, and the interior assignment of the actual contraction. -/
structure RowInstalled (S : SiteData R r reg k w a) (u : Fin (R+1)) (j : Fin r)
    (int : Wires.Edge r reg w e (w+1) → Bool) (f : Frame w reg)
    (raw data : List Bool) (address : ℕ)
    (X : Row.Context P lib n (Nat.clog 2 r) e w) : Prop where
  rawEq : X.raw = raw
  lastEq : X.last = last j
  frameEq : X.frame = f
  pubEq : X.pub = S.publicWords u
  blockEq : X.block = S.block
  limitEq : X.limit = S.limit
  capEq : X.cap = S.burst
  primaryEq : X.primary = Wires.primary j
  secondaryEq : X.secondary = Wires.secondary j
  fieldsEq : X.fields = (Wires.edgeEquiv int).2
  initialEq : X.initial = TeamTapeInputEmit.records (w+1) address data
  outgoing : X.base .outgoing = egress int j
  dataWithin : data.length ≤ n
  preludeBound : X.preludeTicks ≤ preludeTime (entryBudget w n e data.length) reg k w (last j)

variable {S : SiteData R r reg k w a} {u : Fin (R+1)} {j : Fin r}
    {int : Wires.Edge r reg w e (w+1) → Bool} {f : Frame w reg}
    {raw data : List Bool} {address : ℕ} {X : Row.Context P lib n (Nat.clog 2 r) e w}

variable [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionJointLiteral
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA RoutingISA.Pins
open Packing.Directory

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)

/-- The start of the free part of a complete processor literal, immediately following
the single fixed advice bit. -/
noncomputable def freeStart (r w n : ℕ) := adviceOffset P lib r w n+1

variable (S : SiteData R r reg k w a)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteWideBootScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteBoot

open GeometryAdvice RoutingISA TeamContraction VPVNP Filter

/-- Start of the independent bootstrap advice after the program, ordinary
public arguments, handoff fields, and the older one-bit advice slot. -/
def offset (p : UniversalMachine.Program) (args regs r W n : ℕ) :=
  entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1)

end FiniteBoot

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteLiteral
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA.Pins

variable {pc reg k routines R r w a d : ℕ}

/-- Absolute offset of the first free bit, using the actual field-program length. -/
abbrev freeStartWith (physical : Program) (r k reg w n : ℕ) :=
  FiniteBoot.offset physical k reg r w n

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteConsistencyScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP TeamScales TeamContraction.Wires Filter
open BurstRAM (Word)

/-- Numerical range of every public field and physical block of the one-team path bijection. -/
structure Geometry (teams n p w H q T e : ℕ) : Prop where
  /-- Finite native program counter fits. -/
  pcs : p ≤ 2^w
  /-- Physical tags fit. -/
  width : 2 ≤ w+1
  /-- Charged local block length fits its logical word. -/
  blockWord : H < 2^w
  /-- Largest private burst fits its logical word. -/
  capWord : q < 2^w
  /-- Entire global tick cutoff fits its logical word. -/
  tickWord : T < 2^w
  /-- Every virtual sorter index fits the phase-extended width. -/
  sorter : 2^(Nat.clog 2 teams)*2^e < 2^(w+1)
  /-- All real local initialized memory words fit in the shared logical address space. -/
  header : teams*(3*H) ≤ 2^w
  /-- Physical slot allocation accommodates paired read/write records. -/
  rowCapacity : 2*H ≤ 2^e
  /-- The greedy charged schedule admits the entire native cutoff. -/
  schedule : T ≤ teams*(H-q)
  /-- Padded local sorter block parameter fits within processor input length. -/
  localSort : 2^e ≤ n

/-- Concatenating all real header chunks respects their common per-processor input cap. -/
theorem header_length_le {teams B : ℕ} (input : Fin teams → List Bool) (fit : ∀ j, (input j).length ≤ B) :
    (List.ofFn input).flatten.length ≤ teams*B := by
  induction teams with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,Nat.succ_mul]
    have h := ih (fun j => input j.succ) (fun j => fit j.succ)
    have head := fit 0
    omega

/-- Supply the native machine, its actual input bits, and the private clock to the
verified path bijection with all numerical obligations discharged by the paper's geometry. -/
def Geometry.setup {teams n p w H q T e r k a : ℕ} (geo : Geometry teams n p w H q T e)
    (hr : 0 < teams) (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (start : TeamOpcode.State w p r) (privateClock : ℕ) (input : Fin teams → List Bool)
    (own : ∀ j, (input j).length ≤ 3*H) : Setup teams w p r k a e :=
  ⟨P,pub,lib,start,⟨H,geo.blockWord⟩,⟨T,geo.tickWord⟩,⟨q,geo.capWord⟩,privateClock,input,hr,geo.pcs,
    geo.width,geo.sorter,(header_length_le input own).trans geo.header,own,geo.rowCapacity,geo.schedule⟩

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamProcessorLiteralScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamScales Wires Filter
open TeamTapeInputRoute (comparisonSize)

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)

/-- Free coordinates after the program, all encoded parameters and the designated advice bit. -/
noncomputable def siteFree (α : ℝ) (teams w n : ℕ) : ℕ :=
  literal α n - freeStart P lib teams w n

theorem log_width (teams n : ℕ) : logWidth teams n = Nat.clog 2 (2*n*teams) := by
  unfold logWidth
  rw [← Real.natCeil_logb_natCast]
  norm_cast

theorem log_dominates {teams n : ℕ} (ht : 0 < teams) (hn : 0 < n) :
    1 ≤ logWidth teams n ∧ Nat.clog 2 (n+1) ≤ logWidth teams n ∧ Nat.clog 2 teams ≤ logWidth teams n := by
  rw [log_width]
  have h : 2*n ≤ 2*n*teams := Nat.le_mul_of_pos_right _ ht
  have t : teams ≤ 2*n*teams := Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨Nat.clog_pos (by decide) (by omega), Nat.clog_mono_right _ (by omega), Nat.clog_mono_right _ t⟩

/-- Uniform geometric and input-layout facts used by the actual compiler and validator.
The literal has the exact prescribed length, and at least half is available for the
two shared geometry stripes and original private descriptions. -/
structure SiteGeometry (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
    (α ξ : ℝ) (teams n other w e : ℕ) : Prop where
  /-- Word arithmetic, global sort addresses and the exact manuscript clock fit. -/
  baseline : TeamSiteConsistency.Geometry teams n pc w (block ξ n) (width n (1/2)) (ticks ξ teams n) e
  /-- Every real processor and virtual sorter index can be decoded at input length n. -/
  dimensions : 2+e+Nat.clog 2 teams ≤ n
  /-- The widened paired read/write sorter uses words of at most n bits. -/
  widened : w+1 ≤ n
  /-- The actual comparator portion, including every Batcher layer, fits the public input. -/
  comparators : comparisonSize (Nat.clog 2 teams) e (w+1) ≤ n
  /-- Free suffix in the actual literal, after the advice bit and code. -/
  reserved : 2*freeStart P lib teams w n ≤ literal α n
  /-- Exact complete literal, including the encoded finite machine's program prefix. -/
  literalSize : entryLiteral (TeamSite.Processor.machine P lib) (w+1) n
    (prefixCapacity teams k reg w n+1+siteFree P lib α teams w n) = literal α n
  /-- The initialized field order is literal, exterior, then the optional pin copy. -/
  stride : entryStride (TeamSite.Processor.machine P lib) (w+1) n
    (prefixCapacity teams k reg w n+1+siteFree P lib α teams w n) other (link ξ (other+1) n) =
    2*literal α n+other*link ξ (other+1) n
  /-- All three fields together require at most three local logical blocks. -/
  localInput : 2*literal α n+other*link ξ (other+1) n ≤ 3*block ξ n
  /-- The actual per-site parser, its pin input and the interior wiring fit in n physical slots. -/
  fits : Fits P lib teams w (siteFree P lib α teams w n) other (link ξ (other+1) n) n e

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProcessorWeightEvents
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP TeamSite TeamRAM TeamPrivateFragment TeamPrivateTape TeamContraction
open VPVNP.BurstRAM (Word)
open scoped BigOperators Classical

variable {Q Γ : Type} {p r k a m g width : ℕ} {F : Type*} [Field F]

/-- The selected native routine sees its actual words and its own exact branch tape. -/
noncomputable def returned (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) (fuel : ℕ) (e : Event width) : Option F :=
  FieldSelect.nativeReturn M.table M.alphabet.blank w fuel M.start
    (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits e.old)) e.choices

/-- Scalar factor of the source instruction fetched at the actual program counter. -/
noncomputable def eventWeight (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ)
    (tag : TeamOpcode.Exit p r a) (e : Event width) : F :=
  match tag with
  | .call j .. => (returned (lib j) (w j) fuel e).getD 0
  | _ => (e.sign.value : F)

/-- The factor added by the field instrumentation of that same private instruction. -/
noncomputable def eventAdjustment (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ)
    (tag : TeamOpcode.Exit p r a) (e : Event width) : F :=
  match tag with
  | .call j .. => adjustment (signBit e.sign) (returned (lib j) (w j) fuel e)
  | _ => 1

/-- Fold native event factors by reconstructing the actual next program counter
and registers at every branch, including data-dependent read instructions. -/
noncomputable def foldEvents (P : TeamOpcode.Program p r k a) (pub : Fin k → Word width)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (factor : TeamOpcode.Exit p r a → Event width → F) :
    TeamOpcode.State width p r → List (Event width) → F
  | _, [] => 1
  | s, e :: es => match (P.fetch pub (TeamSiteEvents.macros lib fuel) s).advance e.choices e.old with
    | none => 0
    | some (next,_) => factor (TeamOpcode.prepare P pub s).1 e * foldEvents P pub lib fuel factor next es

/-- Full source-side field product along an adaptive architectural path. -/
noncomputable def pathProduct (P : TeamOpcode.Program p r k a) (pub : Fin k → Word width)
    (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ) :=
  foldEvents P pub lib fuel (eventWeight lib w fuel)

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProcessorLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateFragment
open VPVNP.BurstRAM (Word wordBits)
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {p r k a m g width H : ℕ} {F : Type*} [Field F] [Fintype F] {hw : 2 ≤ width+1}

/-- The private-halt factor in the actual nested instruction loop. -/
noncomputable def loopFactor {P : TeamOpcode.Program p r k a} (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) : Loop.Label P Q m g → F
  | .privateCall _ j _ q => privateFactor (lib j) (w j) q
  | _ => 1

/-- The original loop code with field weights, ready to install in the physical processor. -/
noncomputable def loopCode (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) :=
  FieldStack.productCode (Loop.code P lib) (loopFactor lib w)

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProcessorWeightContraction
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamContraction UniversalMachine Filter
open scoped BigOperators Classical

variable {Q Γ : Type} [Fintype Q] {p r k a m g : ℕ} {F : Type*} [Field F] [Fintype F]
variable {R batch t d link inner n : ℕ} {Edge : Type}

/-- Weight of one actual original signed physical leaf under the finite-field processor. -/
noncomputable def leafValue (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) (G : Wiring R batch t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R batch link → Bool) (int : Edge → Bool) (team : Fin (R+1)) (j : Fin batch)
    (x : ↥(TeamContraction.physicalLeaves G TeamSite.Layout.input (Processor.code P lib) Processor.negative
      Processor.start 36 pin ext int team j)) : F :=
  ((FieldStack.leafEquiv (Processor.code P lib) (factor lib w) terminal Processor.negative (n^36)
    Processor.start (StackCompiler.labeledInput TeamSite.Layout.input (G.input pin ext int team j)) 1) x).val.2

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteConsistencyEndpoints
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency.Setup

open VPVNP RAMTape RAMTape.PublicExprMachine TeamRAM TeamTapeHandoff TeamSite TeamContraction
open BurstRAM (Word)
variable {teams w p r k a e m g : ℕ} {Q Γ : Type}
variable (cfg : Setup teams w p r k a e)

/-- Prescribed public incoming state of the first physical processor. -/
def first : Frame w r := initial (packed w cfg.start.pc.val) cfg.start.reg

/-- Conditions observed locally at the raw endpoints. Their final halt-bit check
does not compare the cumulative timestamp against the complete event list. -/
def EndpointChecks (z : RawHistory teams r w e) : Prop :=
  (∀ j, EndpointRow cfg.program cfg.pub cfg.lib cfg.block cfg.limit cfg.cap
    (predecessor cfg.first z.frames j) (z.blocks j) (z.frames j)) ∧
  (∀ j, j.val+1 = teams → (z.frames j).halted = true) ∧
  z.WireChecks cfg.first cfg.input cfg.width cfg.sorter

def finalIndex : Fin teams := ⟨teams-1,by have := cfg.positive; omega⟩

end TeamSiteConsistency.Setup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionSpelling
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSiteConsistency TeamContraction.Wires TeamSite TeamSiteEvents
open scoped BigOperators Classical

variable {R teams t d link inner n p regs pub a e w m g : ℕ} {Q Γ : Type}
variable {P : TeamOpcode.Program p regs pub a} {lib : Fin a → Macro Q Γ m g}
variable {G : Wiring R teams t d link inner n (Edge teams regs w e (w+1))}
variable {pin : Fin d → Bool} {ext : Exterior R teams link → Bool} {team : Fin (R+1)}

/-- The link assignment, each complete native choice spelling, and each nonzero local
sign agree between an actual physical universal witness and a checked team history. -/
structure Spells (z : RawHistory teams regs w e) (s : SiteWitness G P lib pin ext team) : Prop where
  /-- The concrete assignment on the shared register and sorter fields. -/
  links : s.1 = z.links
  /-- Every guessed word and every native choice bit appears in the physical script. -/
  bits : ∀ j, chunkBits (z.blocks j) = (s.2 j).val.1
  /-- Actual terminal sign of the accumulator on every real site. -/
  sign : ∀ j, chunkSign (some false) (z.blocks j) = some (s.2 j).val.2

/-- The integer contribution in a checked history factors over exactly its real sites. -/
theorem rawWeight_prod (z : RawHistory teams regs w e) :
    z.weight = ∏ j, (TeamPrivateCall.sign (chunkSign (some false) (z.blocks j))).value := by
  rw [RawHistory.weight,← List.ofFn_comp', Fin.prod_ofFn]

/-- The sign of the physical tensor factor is the product of the actual native signs. -/
theorem Spells.weight {z : RawHistory teams regs w e} {s : SiteWitness G P lib pin ext team}
    (h : Spells z s) : siteWeight s = z.weight := by
  rw [siteWeight,rawWeight_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [h.sign]
  cases (s.2 j).val.2 <;> rfl

/-- Every checked history has at most one physical witness with the specified spellings. -/
theorem Spells.physical_unique {z : RawHistory teams regs w e} {s₁ s₂ : SiteWitness G P lib pin ext team}
    (h₁ : Spells z s₁) (h₂ : Spells z s₂) : s₁ = s₂ := by
  obtain ⟨f₁,s₁⟩ := s₁
  obtain ⟨f₂,s₂⟩ := s₂
  obtain rfl : f₁ = f₂ := h₁.links.trans h₂.links.symm
  apply congrArg (Sigma.mk f₁)
  funext j
  apply Subtype.ext
  exact Prod.ext ((h₁.bits j).symm.trans (h₂.bits j)) (Option.some.inj ((h₁.sign j).symm.trans (h₂.sign j)))

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionSiteEquiv
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSiteConsistency TeamContraction.Wires TeamSite TeamSiteEvents
open scoped BigOperators Classical

variable {R teams t d link inner n p regs pub a e w m g : ℕ} {Q Γ : Type}
variable {M : Setup teams w p regs pub a e} {lib : Fin a → Macro Q Γ m g}
variable {G : Wiring R teams t d link inner n (Edge teams regs w e (w+1))}
variable {pin : Fin d → Bool} {ext : Exterior R teams link → Bool} {team : Fin (R+1)}

/-- The verified physical parsing and the checked row reconstruction supply these two
directions. Their common relation contains the exact machine input bits and sign, so
finite terminal paths are never counted by a guessed multiplicity. -/
structure SpellingBijection (M : Setup teams w p regs pub a e) (G : Wiring R teams t d link inner n (Edge teams regs w e (w+1)))
    (lib : Fin a → Macro Q Γ m g) (pin : Fin d → Bool) (ext : Exterior R teams link → Bool) (team : Fin (R+1)) : Prop where
  /-- Each actual collection of successful processor scripts recovers one native history. -/
  sound : ∀ s : SiteWitness G M.program lib pin ext team, ∃! z : M.Histories, Spells z.val s
  /-- Each nonzero history runs its exact script successfully on every real processor. -/
  complete : ∀ z : M.NonzeroHistories, ∃ s : SiteWitness G M.program lib pin ext team, Spells z.val.val s

variable (b : SpellingBijection M G lib pin ext team)

/-- The explicit bijection from physical finite scripts and shared bits to nonzero
checked histories. It retains the original links, private choices and endpoint sign. -/
noncomputable def SpellingBijection.rawEquiv : SiteWitness G M.program lib pin ext team ≃ M.NonzeroHistories where
  toFun s := ⟨(b.sound s).choose, ((b.sound s).choose_spec.1.weight ▸ siteWeight_ne_zero s)⟩
  invFun z := (b.complete z).choose
  left_inv s := (b.complete _).choose_spec.physical_unique (b.sound s).choose_spec.1
  right_inv z := Subtype.ext (((b.sound _).choose_spec.2 _ (b.complete z).choose_spec).symm)

/-- Physical accepted witnesses correspond to genuine nonzero RAM paths on the entire
shared mutable memory, with their complete native tapes and original word bounds. -/
noncomputable def SpellingBijection.nativeEquiv :
    SiteWitness G M.program lib pin ext team ≃ NonzeroPath M.machine M.limit.val M.cap.val M.privateClock :=
  b.rawEquiv.trans M.nonzeroEquiv

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTraversalSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteTraversal

open VPVNP RAMTape TeamTapeHandoff TeamContraction.Wires TeamSiteConsistency TeamTapeSorting
open TeamSite TeamTapeInputRoute.Verify TeamEventRecords
open BurstRAM (Word)
open RAMSerialization (WordRecord)
open TeamRAM (Event)

variable {w r k e d W p pub a m g : ℕ} {Q Γ : Type}

/-- The actual sort predicate evaluated on the real row data and the empty secondary
row, before any data at other sites is known. -/
def sorted (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1))
    (input : Fin r → List Bool) (links : Edge r k w e (w+1) → Bool) (j : Fin r) (f : Frame w k) (es : List (Event w)) : Prop :=
  let slots := TeamTapeInputEmit.records (w+1) (TeamTapeInputEmit.rowStart input j) (input j) ++
    TeamEventRecords.historySlots (f.elapsed.val+1) es
  let rows := fun v => if v = primary j then slots else []
  ownerValid hw hc (edgeEquiv links).2 (rowInput e rows) (primary j) (secondary j)

end TeamSiteTraversal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSiteConsistency TeamContraction.Wires TeamSite TeamSiteEvents TeamTapeHandoff TeamSiteTraversal
open scoped Classical

variable {R teams t d link inner n p regs pub a e w m g : ℕ} {Q Γ : Type}
variable (M : Setup teams w p regs pub a e) (G : Wiring R teams t d link inner n (Edge teams regs w e (w+1)))
    (lib : Fin a → Macro Q Γ m g) (pin : Fin d → Bool) (ext : Exterior R teams link → Bool) (team : Fin (R+1))

/-- The single-site dictionary on the true physical assignment. It is tested only for
a canonical predecessor already present on the incident wires, exactly as at startup. -/
def RowDictionary : Prop :=
  ∀ links j incoming, Reads (edgeEquiv links).1 M.first j incoming → ∀ (bits : List Bool) (neg : Bool),
    (bits,neg) ∈ physicalLeaves G Layout.input (Processor.code M.program lib) Processor.negative Processor.start
      36 pin ext links team j ↔
    ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap incoming es out ∧
      Writes (edgeEquiv links).1 j out ∧ sorted M.width M.sorter M.input links j incoming es ∧
      bits = chunkBits es ∧ chunkSign (some false) es = some neg

theorem elapsed {blocks : Fin teams → List (TeamRAM.Event w)} {outs : Fin teams → Frame w regs}
    (row : ∀ j, EndpointRow M.program M.pub M.lib M.block M.limit M.cap (predecessor M.first outs j) (blocks j) (outs j))
    (j : Fin teams) : (predecessor M.first outs j).elapsed.val+1 = 1+blockOffset blocks j := by
  have rows := (endpointRows_iff_pointwise ..).mpr row
  have eq := rows.predecessor_elapsed j
  change (predecessor M.first outs j).elapsed.val = 0+blockOffset blocks j at eq
  omega

variable {M G lib pin ext team}

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLoopDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Loop

open VPVNP.RAMTape RationalHitting.StackLanguage

def limitPorts : IO → Ports
  | .row => .inr .limit
  | .env => .inl .env
  | .out => .inl .out

/-- Loop payload stores one expression and just one body, irrespective of the bound. -/
def payload (expr body : List Bool) := codeWord expr ++ body

/-- Actual private repeat dispatcher, including expression evaluation, index update and
release of every retained input and work word. -/
def dispatch (evaluator child : Fragment IO) : Fragment IO := Fragment.hide <|
  (Fragment.split (.inl .row) (.inr .limit)).seq <|
  (evaluator.mount limitPorts).seq <|
  (loopBound (.inr .limit) (.inr .remaining)).seq <|
  (Fragment.each (.inr .remaining) (iteration child)).seq <|
  (Fragment.erase (.inr .index)).seq (Fragment.erase (.inl .row))

def baseFrame (body env out : List Bool) (i n : ℕ) : Frame :=
  {row := body,env := env,out := out,index := i.bits,remaining := List.replicate n true}

/-- Dynamic time of the repeat sweep with actual child costs; empty loops still check the
end marker. -/
def sweepCost (body env : List Bool) (cost : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => 1 + (overhead body env i + cost i) + sweepCost body env cost (i+1) n

/-- Chronological concatenation over consecutive ordinal numbers. -/
def emittedRange (emit : ℕ → List Bool) (i : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => emit i ++ emittedRange emit (i+1) n

/-- Decoding and releasing the preserved body and bounds. -/
def overheadDispatch (expr body : List Bool) (n : ℕ) : ℕ :=
  2*(7*expr.length+10) + (7*n+8)*n.bits.length+3 + 2*(2*n.bits.length+1) + 2*(2*body.length+1)

end CellMacro.Generator.Loop

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorRowSupply
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape RAMSerialization TeamPrivateFragment Layout TeamTapeHandoff TeamLocalClock
open TeamSiteChoices TeamSiteEvents SupplyRun RAMTape.PublicExprMachine

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- One of the two genuine alternatives for a physical branch supply. -/
def Context.Supplied (fuel : ℕ) (u : Supply) : Prop :=
  (∃ bits sg clock, Prefix u bits ∧ X.Model bits sg False clock) ∨
  ∃ es out, Prefix u (chunkBits es) ∧ EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out ∧
    X.Model (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es)
      (X.cost (nativeCost w m g fuel es) es)

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionAllPaths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSite TeamSiteEvents TeamSiteConsistency TeamSiteTraversal TeamContraction.Wires
open TeamPrivateFragment TeamTapeHandoff

variable {R r t d link inner n p regs k a e w m g : ℕ} {Q Γ : Type}

variable (M : Setup r w p regs k a e) (G : Wiring R r t d link inner n (Edge r regs w e (w+1)))
    (lib : Fin a → Macro Q Γ m g) (pin : Fin d → Bool) (team : Fin (R+1))

/-- The physical run reaches the successful unmasked sorting terminal of the full
processor code, with no surplus binary choices. Its local coefficient can be zero. -/
def checkedSite (ext : Exterior R r link → Bool) (int : Edge r regs w e (w+1) → Bool)
    (j : Fin r) (bits : List Bool) (sign : Option Bool) : Prop :=
  ∃ h < n^36, ∃ q b, StackRuns (replay (Processor.code M.program lib)) h (Processor.start,bits)
    (StackCompiler.labeledInput Layout.input (G.input pin ext int team j)) (q,[]) b ∧ Processor.Row.Checked q sign

/-- Dictionary for the unmasked physical verdict on every supplied canonical predecessor. -/
def CheckedDictionary (ext : Exterior R r link → Bool) : Prop :=
  ∀ int j f, Reads (edgeEquiv int).1 M.first j f → ∀ bits sign,
    checkedSite M G lib pin team ext int j bits sign ↔
      ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
        Writes (edgeEquiv int).1 j out ∧ sorted M.width M.sorter M.input int j f es ∧
        bits = chunkBits es ∧ chunkSign (some false) es = sign

variable {M G lib pin team}
variable {extBits : Exterior R r link → Bool}

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGeneratorWire
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open CellSparse RationalHitting.StackLanguage

/-- An encoded address node in a compact private record. -/
def exprBits (d : ℕ) (e : NatExpr) := Coding.code (Address.pack d e)

/-- A compact command record sequence, prior to record framing. -/
def wire (d : ℕ) : Stmt → List (List Bool)
  | .nil => []
  | .seq a b => wire d a ++ wire d b
  | .fixed (.read k) => [[false,false,true] ++ exprBits d (.lit k)]
  | .fixed o => [[false,false,false] ++ o.bits]
  | .read e => [[false,false,true] ++ exprBits d e]
  | .bit v i => [[false,true] ++ Coding.code (Address.pack d v,Address.pack d i)]
  | .loop e b => [[true,false] ++ Loop.payload (exprBits d e) (records (wire d b))]
  | .ifEq a b y n => [[true,true] ++ branchPayload (exprBits d (difference a b))
      (records (wire d y)) (records (wire d n))]

/-- The actual compact generator argument at the outer RAM/private-tape boundary. -/
def serialized (d : ℕ) (s : Stmt) : List Bool := records (wire d s)

/-- A command's compact input, its actual generated instruction bits, and an upper bound
on the native stack work of this invocation of the installed command handler. -/
structure Job where
  /-- One compact command payload. -/
  input : List Bool
  /-- The chronological elementary instruction bits generated by this invocation. -/
  output : List Bool
  /-- Time of the command handler before including the outer record scan. -/
  ticks : ℕ

/-- Charge of a sparse list of command invocations, including input record framing. -/
def scanCost (js : List Job) : ℕ :=
  (js.map (fun j => 2*(7*j.input.length+10)+j.ticks+1)).sum+1

/-- Dynamic time bounds of the two fixed binary expression procedures. -/
structure Clocks where
  /-- Evaluate one expression on the lexical environment. -/
  expr : NatExpr → List ℕ → ℕ
  /-- Extract one binary digit at an expression-specified offset. -/
  bit : NatExpr → NatExpr → List ℕ → ℕ

def fixedJob (o : Op) : Job :=
  ⟨[false,false,false] ++ o.bits, o.bits, 3+4*o.bits.length+2⟩

def readJob (cl : Clocks) (d : ℕ) (e : NatExpr) (env : List ℕ) : Job :=
  let n := e.eval env
  ⟨[false,false,true] ++ exprBits d e, (Op.read n).bits,
    3+cl.expr e env + (7*n+8)*n.bits.length+4*n+9⟩

/-- Dynamic account of the private visits to a sparse program. It is a cost specification;
the tape input is always the compact `serialized` representation. -/
def jobs (cl : Clocks) (d : ℕ) : Stmt → List ℕ → List Job
  | .nil, _ => []
  | .seq a b, env => jobs cl d a env ++ jobs cl d b env
  | .fixed (.read k), env => [readJob cl d (.lit k) env]
  | .fixed o, _ => [fixedJob o]
  | .read a, env => [readJob cl d a env]
  | .bit v i, env => [⟨[false,true] ++ Coding.code (Address.pack d v, Address.pack d i),
      (Op.literal ((v.eval env).testBit (i.eval env))).bits, 2 + cl.bit v i env⟩]
  | .loop a b, env =>
    let e := exprBits d a
    let body := serialized d b
    let n := a.eval env
    [⟨[true,false] ++ Loop.payload e body, stream ((Stmt.loop a b).expand env),
      2+Loop.overheadDispatch e body n+cl.expr a env+
        Loop.sweepCost body (Coding.code env) (fun i => scanCost (jobs cl d b (i::env))) 0 n⟩]
  | .ifEq a b y n, env =>
    let e := difference a b
    let yes := serialized d y
    let no := serialized d n
    let c := if a.eval env = b.eval env then scanCost (jobs cl d y env) else scanCost (jobs cl d n env)
    [⟨[true,true] ++ branchPayload (exprBits d e) yes no, stream ((Stmt.ifEq a b y n).expand env),
      2+cl.expr e env+c+Branch.overhead (exprBits d e) yes no (e.eval env).bits⟩]

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGeneratorMachine
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape CellSparse RationalHitting.StackLanguage

/-- Actual binary arithmetic clocks of the installed address and bit procedures. -/
noncomputable def clocks (d : ℕ) : Clocks where
  expr a env := (evalClock d).eval ((Coding.code (Address.pack d a,env)).length+1)
  bit v i env := (bitClock d).eval ((Coding.code ((Address.pack d v,Address.pack d i),env)).length+1)

def reject : Fragment IO := .plain (.ofRoutine (.halt false))

noncomputable def leaves (d : ℕ) : Fragment IO :=
  Fragment.select .row (Fragment.select .row fixedLeaf (readLeaf (eval d))) (bitLeaf d)

/-- Finite command dispatcher. The two nested constructs can call only the next smaller
nesting depth, while a sequence has no effect on that depth. -/
noncomputable def handler (d : ℕ) : ℕ → Fragment IO
  | 0 => Fragment.select .row (leaves d) reject
  | h+1 => let child := scan (handler d h)
           Fragment.select .row (leaves d) (Fragment.select .row
             (Loop.dispatch (eval d) child) (Branch.dispatch (eval d) child))

/-- Executable fixed private generator on compact framed input. -/
noncomputable def generate (d h : ℕ) : Fragment IO := scan (handler d h)

def checked (d h : ℕ) (env : List ℕ) (j : Job) : Prop :=
  ∀ acc, ∃ t ≤ j.ticks, (handler d h).Runs t (io j.input (Coding.code env) acc)
    (io [] (Coding.code env) (j.output.reverse ++ acc))

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrefixLexical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Largest referenced loop counter index in a Boolean expression. -/
def Term.lexical : Term → ℕ
  | .lit _ => 0
  | .wire a => a.lexical
  | .paramBit a b => max a.lexical b.lexical
  | .not a => a.lexical
  | .and a b | .or a b => max a.lexical b.lexical

/-- The value-stack adjustments inserted by compilation reference no extra lexical counters. -/
@[simp] theorem Term.emit_lexical (a : Term) (tmp : ℕ) : (a.emit tmp).lexical = a.lexical := by
  induction a generalizing tmp <;>
    simp [emit,sequence,flip,Stmt.lexical,lexical,NatExpr.lexical, *]

@[simp] theorem Term.guard_lexical (a : Term) : a.guard.lexical = a.lexical := by simp [guard,Stmt.lexical]
@[simp] theorem Term.sign_lexical (a : Term) : a.sign.lexical = a.lexical := by simp [sign,Stmt.lexical]

@[simp] theorem Term.equal_lexical (a b : Term) : (a.equal b).lexical = max a.lexical b.lexical := by
  simp [equal,lexical]

@[simp] theorem Term.implies_lexical (a b : Term) : (a.implies b).lexical = max a.lexical b.lexical := rfl

@[simp] theorem Port.expr_lexical (p : Port) (i k : NatExpr) : (p.expr i k).lexical = max i.lexical k.lexical := by
  simp [expr,NatExpr.lexical]

namespace Prefix

@[simp] theorem flagTerm_lexical (base cap : ℕ) (i k : NatExpr) :
    (flagTerm base cap i k).lexical = max i.lexical k.lexical := by simp [flagTerm,Term.lexical,NatExpr.lexical]

/-- Initializing a prefix table only refers to the innermost candidate counter. -/
@[simp] theorem initGen_lexical (base cap : ℕ) : (initGen base cap).lexical = 0 := by
  simp [initGen,Stmt.lexical,NatExpr.lexical,Term.lexical]

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASparseCells
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro CellMacro.Generator CellSparse CellDispatch VPVNP.BurstRAM

/-- Information specific to one call of the fixed sparse generator. -/
structure CellInput where
  /-- Sparse wiring, local table and subtotal declarations. -/
  directory : Directory
  /-- Number of freely chosen internal wire bits. -/
  privateWires : ℕ
  /-- Actual supplied bits in the order of their external wire addresses. -/
  external : List Bool

/-- Fixed literal pushes followed by one guess per private wire and all sparse checks. -/
def CellInput.stmt (c : CellInput) : Stmt := withExternal c.external (c.directory.program c.privateWires)

/-- Complete signed weight of this cell on the supplied external assignment. -/
noncomputable def CellInput.weight (c : CellInput) : ℤ :=
  ∑ x : Fin c.privateWires → Bool, c.directory.weight (lookup (List.ofFn x ++ c.external))

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellEmitWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord pairWord)

/-- A deterministic finite program printing an actual bit string. -/
abbrev Word {α : Type} (ea : α → List Bool) (f : α → List Bool) := Procedure ea id f

/-- Print a sparse statement with the native generator's fixed address depth. -/
abbrev Statement {α : Type} (ea : α → List Bool) (s : α → Stmt) :=
  Word ea (fun x => CellMacro.Generator.serialized 8 (s x))

/-- Print the padded address representation for every compile-time depth. -/
abbrev Address {α : Type} (ea : α → List Bool) (a : α → NatExpr) :=
  ∀ d, Word ea (fun x => CellMacro.Generator.exprBits d (a x))

/-- A Boolean expression can be printed at any supplied temporary stack depth. -/
abbrev Boolean {α : Type} (ea : α → List Bool) (a : α → Term) :=
  Statement (prodCode ea Nat.bits) (fun x => (a x.1).emit x.2)

variable {α : Type} {ea : α → List Bool} {a b : α → List Bool}

/-- Print two dynamically produced strings in order. -/
noncomputable def wordAppend (p : Word ea a) (q : Word ea b) : Word ea (fun x => a x ++ b x) :=
  Procedure.append.comp (p.pair q)

/-- Prepend a fixed command tag to the computed payload. -/
noncomputable def wordPrepend (tag : List Bool) (p : Word ea a) : Word ea (fun x => tag ++ a x) :=
  ((Procedure.prepend id tag).comp p).result (fun _ => rfl)

/-- A constant bit-string field. -/
noncomputable def constWord (w : List Bool) : Word ea (fun _ => w) := Procedure.constant _ _ w

def frameLoop : Program (Fin 3) := .loop 0
  (.seq (.push 2 false) (.push 2 false)) (.seq (.push 2 false) (.push 2 true))

theorem frameLoop_runs (s : Store (Fin 3)) :
    Runs frameLoop s (Function.update (Function.update s 0 []) 2 ((pairWord (s 0)).reverse ++ s 2))
      (3*(s 0).length+1) := by
  generalize hs : s 0 = xs at *
  induction xs generalizing s with
  | nil =>
    have h : Function.update (Function.update s 0 []) 2 ((pairWord []).reverse ++ s 2) = s := by
      simp only [RationalHitting.StackLanguage.pairWord_nil,List.reverse_nil,List.nil_append]
      rw [← hs,Function.update_eq_self,Function.update_eq_self]
    rw [h]
    exact Runs.loop_nil hs
  | cons x xs ih =>
    let u := Function.update s 0 xs
    let v := Function.update u 2 (x::false::u 2)
    have hv : v 0 = xs := by simp [v,u]
    have hb : Runs (.seq (.push 2 false) (.push 2 x)) u v 2 := by
      simpa only [Function.update_self,Function.update_idem] using
        Runs.seq (Runs.push u 2 false) (Runs.push (Function.update u 2 (false::u 2)) 2 x)
    have hh : Runs frameLoop s (Function.update (Function.update v 0 []) 2 ((pairWord xs).reverse ++ v 2))
        (3*xs.length+1+2+1) := by
      cases x
      · exact Runs.loop_false (a:=2) (b:=3*xs.length+1) hs hb (ih v hv)
      · exact Runs.loop_true (a:=2) (b:=3*xs.length+1) hs hb (ih v hv)
    convert hh using 1 <;> try { simp only [List.length_cons] <;> omega }
    · funext k
      fin_cases k <;> simp [v,u,Function.update, List.append_assoc]

/-- A finite linear-time procedure for the exact native generator field framing. -/
noncomputable def codeWordP : Word id codeWord where
  K := Fin 3
  finiteK := inferInstance
  decideK := inferInstance
  input := 0
  output := 1
  program := .seq frameLoop (.seq (.push 2 true) (reverseMove 2 1))
  bound := Polynomial.C 7*Polynomial.X+Polynomial.C 5
  runs x := by
    let s := singletonStore (0 : Fin 3) x
    let u := Function.update (Function.update s 0 []) 2 ((pairWord x).reverse)
    let v := Function.update u 2 (true :: u 2)
    have h₀ : Runs frameLoop s u (3*x.length+1) := by
      simpa [s,u,singletonStore] using frameLoop_runs s
    have h := Runs.seq h₀ (Runs.seq (Runs.push u 2 true) (reverseMove_runs 2 1 (by decide) v))
    have hout : Function.update (Function.update v 2 []) 1 ((v 2).reverse ++ v 1) =
        singletonStore 1 (codeWord x) := by
      funext k
      fin_cases k <;> simp [s,u,v,singletonStore,Function.update,RationalHitting.StackLanguage.codeWord_pair]
    have hlen : (pairWord x).length = 2*x.length := by
      have hl := RationalHitting.StackLanguage.codeWord_length x
      rw [RationalHitting.StackLanguage.codeWord_pair,List.length_append] at hl
      simp only [List.length_singleton] at hl
      omega
    have ht : 2*(v 2).length+1+1+(3*x.length+1) = 7*x.length+5 := by
      simp only [v,u,Function.update_self,List.length_cons,List.length_reverse,hlen]
      omega
    rw [hout,ht] at h
    exact ⟨7*x.length+5,by simp,h⟩

/-- Frame one dynamically printed payload. -/
noncomputable def framed (p : Word ea a) : Word ea (fun x => codeWord (a x)) := codeWordP.comp p

/-- Record of one dynamic generator instruction. -/
noncomputable def singleRecord (p : Word ea a) :
    Word ea (fun x => CellMacro.Generator.records [a x]) :=
  (wordPrepend [true] (framed p)).congrFun (by intro x; simp [CellMacro.Generator.records])

/-- Framing commutes with concatenation of sparse instruction lists. -/
theorem records_append (xs ys : List (List Bool)) :
    CellMacro.Generator.records (xs ++ ys) = CellMacro.Generator.records xs ++ CellMacro.Generator.records ys := by
  induction xs with
  | nil => rfl
  | cons a «as» ih => simp [CellMacro.Generator.records, ih, List.append_assoc]

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellEmitAddress
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (exprBits)
open RationalHitting.StackLanguage (codeWord)

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
variable {f : β → α} {a b : α → NatExpr} {n : α → ℕ}

/-- Change the source of an address computation by an actual preprocessing procedure. -/
noncomputable def preAddr (p : Address ea a) (q : Procedure eb ea f) :
    Address eb (fun x => a (f x)) := fun d => (p d).comp q

/-- Print a fixed lexical index or other constant address template. -/
noncomputable def constAddr (ea : α → List Bool) (a : NatExpr) : Address ea (fun _ => a) :=
  fun d => constWord (exprBits d a)

noncomputable def litHead (p : Procedure ea Nat.bits n) : Word ea (fun x => exprBits 0 (.lit (n x))) :=
  let raw : Word ea (fun x => (n x).bits) := p.result (fun _ => rfl)
  (wordPrepend (codeWord [false] ++ codeWord [false] ++ codeWord [false]) (framed raw)).congrFun (by
    intro x
    change _ = codeWord [false] ++ (codeWord [false] ++ (codeWord [false] ++ (codeWord (n x).bits ++ [])))
    simp [List.append_assoc])

/-- The private source field supplies the binary literal at every chosen output depth. -/
noncomputable def litAddr (p : Procedure ea Nat.bits n) : Address ea (fun x => .lit (n x))
  | 0 => litHead p
  | d+1 => (wordAppend (framed (litHead p))
      (constWord (codeWord (exprBits d (.lit 0)) ++ exprBits d (.lit 0)))).congrFun (fun _ => rfl)

noncomputable def binAddr (op : NatExpr → NatExpr → NatExpr)
    (h0 : ∀ u v, exprBits 0 (op u v) = exprBits 0 (op (.lit 0) (.lit 0)))
    (hs : ∀ d u v, exprBits (d+1) (op u v) =
      codeWord (exprBits 0 (op (.lit 0) (.lit 0))) ++ (codeWord (exprBits d u) ++ exprBits d v))
    (p : Address ea a) (q : Address ea b) : Address ea (fun x => op (a x) (b x))
  | 0 => (constWord _).congrFun (fun _ => (h0 ..).symm)
  | d+1 => (wordPrepend (codeWord (exprBits 0 (op (.lit 0) (.lit 0))))
      (wordAppend (framed (p d)) (q d))).congrFun (fun _ => (hs ..).symm)

/-- Native expression serialization for a sum of two dynamic addresses. -/
noncomputable def addAddr (p : Address ea a) (q : Address ea b) : Address ea (fun x => .add (a x) (b x)) :=
  binAddr NatExpr.add (fun _ _ => rfl) (fun _ _ _ => rfl) p q

/-- Native expression serialization for a product of two dynamic addresses. -/
noncomputable def mulAddr (p : Address ea a) (q : Address ea b) : Address ea (fun x => .mul (a x) (b x)) :=
  binAddr NatExpr.mul (fun _ _ => rfl) (fun _ _ _ => rfl) p q

/-- Native expression serialization for truncated subtraction. -/
noncomputable def subAddr (p : Address ea a) (q : Address ea b) : Address ea (fun x => .sub (a x) (b x)) :=
  binAddr NatExpr.sub (fun _ _ => rfl) (fun _ _ _ => rfl) p q

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileTermFold
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.TermFold

open CellMacro CellMacro.Generator

/-- The Boolean operator used by a right fold. -/
def join (disj : Bool) : Term → Term → Term := if disj then .or else .and

/-- Bytes following each left operand in the forward pass. -/
def between (depth : ℕ) (disj : Bool) : List Bool :=
  if disj then serialized depth flip else []

/-- Bytes returning from a right operand to its caller. -/
def finish (depth : ℕ) (disj : Bool) : List Bool :=
  if disj then serialized depth flip ++ serialized depth (.fixed .nand)
  else serialized depth (.fixed .nand) ++ serialized depth flip

theorem emit_join (depth tmp : ℕ) (disj : Bool) (a b : Term) :
    serialized depth ((join disj a b).emit tmp) =
      (serialized depth (a.emit tmp) ++ between depth disj) ++
        serialized depth (b.emit (tmp+1)) ++ finish depth disj := by
  cases disj <;>
    simp only [join, between, finish, Bool.false_eq_true, ↓reduceIte, Term.emit,
      sequence, List.foldr_cons, List.foldr_nil, serialized, wire, records_append,
      records, List.append_nil, List.append_assoc]

theorem emit_range' (depth tmp start count : ℕ) (disj terminal : Bool) (f : ℕ → Term) :
    serialized depth ((((List.range' start count).map f).foldr (join disj)
      (.lit terminal)).emit (tmp+start)) =
    (List.range' start count).flatMap (fun i =>
      serialized depth ((f i).emit (tmp+i)) ++ between depth disj) ++
    serialized depth (.fixed (.literal terminal)) ++
    (List.range count).flatMap (fun _ => finish depth disj) := by
  induction count generalizing start with
  | zero => simp [Term.emit]
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.foldr_cons, emit_join]
    rw [Nat.add_assoc, ih, List.flatMap_cons, List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- Exact serialization as two flat maps; the depth of the fold does not duplicate
any previously emitted partial word. -/
theorem emit_range (depth tmp count : ℕ) (disj terminal : Bool) (f : ℕ → Term) :
    serialized depth ((((List.range count).map f).foldr (join disj)
      (.lit terminal)).emit tmp) =
    (List.range count).flatMap (fun i =>
      serialized depth ((f i).emit (tmp+i)) ++ between depth disj) ++
    serialized depth (.fixed (.literal terminal)) ++
    (List.range count).flatMap (fun _ => finish depth disj) := by
  simpa only [← List.range_eq_range',Nat.add_zero] using emit_range' depth tmp 0 count disj terminal f

theorem wordIs_range' (start count j : ℕ) (a : ℕ → NatExpr) :
    wordIs ((List.range' start count).map a) (j >>> start) =
    ((List.range' start count).map (fun i => (Term.wire (a i)).equal (.lit (j.testBit i)))).foldr
      Term.and (.lit (decide (j >>> (start+count) = 0))) := by
  induction count generalizing start with
  | zero => simp [wordIs]
  | succ n ih =>
    simp only [List.range'_succ, List.map_cons, List.foldr_cons, wordIs]
    have hd : (j >>> start)/2 = j >>> (start+1) := by
      rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (j >>> start)]
    rw [← Nat.testBit_zero, Nat.testBit_shiftRight, Nat.add_zero, hd, ih]
    rw [show start+1+n = start+(n+1) by omega]

/-- Word equality is the right fold of the actual digit tests. Its terminal bit
rejects any remaining high digits, including when the declared width is zero. -/
theorem wordIs_range (count j : ℕ) (a : ℕ → NatExpr) :
    wordIs ((List.range count).map a) j =
    ((List.range count).map (fun i => (Term.wire (a i)).equal (.lit (j.testBit i)))).foldr
      Term.and (.lit (decide (j.size ≤ count))) := by
  have hz : j >>> count = 0 ↔ j.size ≤ count := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (by positivity), Nat.size_le]
  simpa only [← List.range_eq_range', Nat.shiftRight_zero, Nat.zero_add,hz] using
    wordIs_range' 0 count j a

end CellSparse.Packet.TermFold

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellEmitLists
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator

/-- Serialized sequences concatenate their component streams, including the empty sequence. -/
theorem serialized_sequence_list (d : ℕ) (l : List Stmt) :
    serialized d (sequence l) = l.flatMap (serialized d) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simpa only [List.flatMap_cons,sequence,List.foldr_cons,serialized,wire,records_append] using
      congrArg (serialized d x ++ ·) ih

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool}

/-- Visit each metadata record and emit the corresponding stored command tree. -/
noncomputable def sequenceMap (b : β) {l : α → List β} {f : α → β → Stmt}
    (hl : Procedure ea (listCode eb) l) (hf : Statement (prodCode ea eb) (fun z => f z.1 z.2)) :
    Statement ea (fun x => sequence ((l x).map (f x))) :=
  (flatMapList (f := fun a i => serialized 8 (f a i)) b hl hf).congrFun (fun x => by rw [serialized_sequence_list,List.flatMap_def,List.flatMap_def,List.map_map]; rfl)

/-- Emit a command body for each explicitly stored row together with its zero-based index. -/
noncomputable def sequenceMapIdx (b : β) {l : α → List β} {f : α → ℕ → β → Stmt}
    (hl : Procedure ea (listCode eb) l)
    (hf : Statement (prodCode ea (prodCode Nat.bits eb)) (fun z => f z.1 z.2.1 z.2.2)) :
    Statement ea (fun x => sequence ((l x).zipIdx.map fun z => f x z.2 z.1)) :=
  (flatMapIdxList (f := fun a i b => serialized 8 (f a i b)) b hl hf).congrFun (fun x => by
    rw [serialized_sequence_list,List.mapIdx_eq_zipIdx_map,List.flatMap_def,List.map_map]
    rfl)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamProcessorInstallation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP RAMTape BurstRAM TeamTapeHandoff TeamSite TeamSite.Processor TeamScales Filter

variable {pc reg k routines m g teams other n e w d : ℕ} {Q Γ : Type} [Fintype Q]
variable {P : TeamOpcode.Program pc reg k routines} {lib : Fin routines → Macro Q Γ m g}
variable {α ξ : ℝ}

/-- At this geometry every incoming verified frame has a measured physical context
on the actual input tape, for arbitrary pins, comparator wires and successor guess. -/
def SiteGeometry.measured (geo : SiteGeometry P lib α ξ teams n other w e) : Prop :=
  ∀ (S : SiteData other teams reg k w (siteFree P lib α teams w n)), S.block.val = block ξ n →
    ∀ (fuel : ℕ), fuel ≤ n^25+1 → ∀ {d : ℕ} (u : Fin (other+1)) (j : Fin teams) (pin : Fin d → Bool)
    (ext : Exterior other teams (link ξ (other+1) n) → Bool) (int : Wires.Edge teams reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) (f : Frame w reg), f.bits = ingress (S.start P u) int j →
    let G := wiring P lib S d (link ξ (other+1) n) n e geo.fits
    let F := G.processorFields u pin ext ibase hbase starbase
    let stride := 2*literal α n+other*link ξ (other+1) n
    ∃ X : Row.Context P lib n (Nat.clog 2 teams) e w,
      RowInstalled S u j int f (List.ofFn (G.word pin ext int u j)) (F.row j) (j.val*stride) X ∧
      X.coversClock fuel (n^36) (fun es => X.cost (Row.nativeCost w m g fuel es) es)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketReadMany
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram

/-- A checked conversion of a binary length to unary loop tokens. Its clock is measured in
the number of declared members, each of which has a nonempty literal packet encoding. -/
structure CountRoutine (k : Fin 3) where
  /-- Program using the digit scratch stack and the designated list counter. -/
  program : Program Register
  /-- Absolute numerical clock multiplier. -/
  scale : ℕ
  /-- Conversion leaves every other counter and both public streams intact. -/
  runs (n : ℕ) (rest out : List Bool) (ct : Fin 3 → List Bool) (hc : ct k = []) :
    ∃ c ≤ scale*(n+1)^2, Runs program
      (Function.update (bank rest out ct) Register.digits n.bits.reverse)
      (bank rest out (Function.update ct k (List.replicate n true))) c

theorem update_count (k : Fin 3) (s out : List Bool) (ct : Fin 3 → List Bool) (v : List Bool) :
    Function.update (bank s out ct) (Register.counter k) v = bank s out (Function.update ct k v) := by
  funext r
  cases r <;> simp [bank,Function.update]

def visitsCost {α : Type} (src : α → List Bool) (C : ℕ) (xs : List α) :=
  (xs.map (fun a => C*((src a).length+1)^2+1)).sum

theorem visitsCost_le {α : Type} (src : α → List Bool) (C : ℕ)
    (hp : ∀ a, 0 < (src a).length) (xs : List α) :
    visitsCost src C xs ≤ (4*C+1)*(xs.flatMap src).length^2 := by
  induction xs with
  | nil => simp [visitsCost]
  | cons a «as» ih =>
    have hl := hp a
    have hw : (src a).length+1 ≤ 2*(src a).length := by omega
    have he := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hw 2)
    have hu : 1 ≤ (src a).length^2 := Nat.one_le_pow _ _ hl
    simp only [visitsCost, List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append] at ih ⊢
    nlinarith only [ih,he,hu,Nat.zero_le (C*(src a).length*(«as».flatMap src).length),
      Nat.zero_le ((src a).length*(«as».flatMap src).length)]

theorem many_runs {α : Type} {src dst : α → List Bool} {K : Finset (Fin 3)} (k : Fin 3)
    (hk : k ∉ K) (p : Reader src dst K) (xs : List α) (rest out : List Bool)
    (ct : Fin 3 → List Bool) (hc : ∀ j ∈ K, ct j = []) (h0 : ct k = []) :
    ∃ c ≤ visitsCost src p.scale xs+1, Runs (.loop (.counter k) p.program p.program)
      (bank (xs.flatMap src ++ rest) out (Function.update ct k (List.replicate xs.length true)))
      (bank rest ((xs.flatMap dst).reverse ++ out) ct) c := by
  induction xs generalizing out with
  | nil =>
    have he : Function.update ct k [] = ct := by rw [← h0, Function.update_eq_self]
    simp only [List.length_nil, List.replicate_zero, he, List.flatMap_nil, List.nil_append,
      List.reverse_nil, visitsCost, List.map_nil, List.sum_nil, Nat.zero_add]
    exact ⟨1,le_rfl,Runs.loop_nil h0⟩
  | cons a «as» ih =>
    let ctx := Function.update ct k (List.replicate «as».length true)
    obtain ⟨u,hu,run⟩ := p.runs a («as».flatMap src ++ rest) out ctx (fun j hj => by
      have he : j ≠ k := fun h => hk (h ▸ hj)
      simpa only [ctx,Function.update_of_ne he] using hc j hj)
    obtain ⟨v,hv,again⟩ := ih ((dst a).reverse ++ out)
    let start := bank (src a ++ («as».flatMap src ++ rest)) out
      (Function.update ct k (List.replicate (a::«as»).length true))
    have hs : start (.counter k) = true :: List.replicate «as».length true := by simp [start,bank,List.replicate_succ]
    have hup : Function.update start (.counter k) (List.replicate «as».length true) =
        bank (src a ++ («as».flatMap src ++ rest)) out ctx := by
      simp only [start,update_count,Function.update_idem,ctx]
    have hloop := Runs.loop_true (p := p.program) hs (hup.symm ▸ run) again
    refine ⟨v+u+1,?_,?_⟩
    · simp only [visitsCost, List.map_cons,List.sum_cons] at hv ⊢
      omega
    · simpa only [start,List.flatMap_cons,List.reverse_append,List.append_assoc] using hloop

/-- Execute the count header, fill a designated counter and visit each serialized member.
The child program sees the remaining count on its caller-owned stack. -/
def readMany {α : Type} {src dst : α → List Bool} {K : Finset (Fin 3)}
    (k : Fin 3) (counter : CountRoutine k) (p : Reader src dst K)
    (hk : k ∉ K) (hp : ∀ a, 0 < (src a).length) :
    Reader (fun xs : List α => wire [xs.length] ++ xs.flatMap src) (fun xs => xs.flatMap dst) (insert k K) where
  program := .seq (readScalarCode .digits (fun b => [b]))
    (.seq counter.program (.loop (.counter k) p.program p.program))
  scale := 8+counter.scale+(4*p.scale+1)
  runs xs rest out ct h := by
    let tail := xs.flatMap src ++ rest
    let s := bank (wire [xs.length] ++ tail) out ct
    have h0 := h k (Finset.mem_insert_self ..)
    obtain ⟨u,hu,word⟩ := readScalarCode_runs s .digits (by decide) (by decide) (fun b => [b])
      xs.length.bits tail (by simp [s,bank]) rfl
    have he : Function.update (Function.update s .input tail) .digits
        ((xs.length.bits.flatMap fun b => [b]).reverse ++ s .digits) =
        Function.update (bank tail out ct) .digits xs.length.bits.reverse := by
      funext r; cases r <;> simp [s,bank,Function.update]
    rw [he] at word
    obtain ⟨v,hv,tokens⟩ := counter.runs xs.length tail out ct h0
    obtain ⟨w,hw,body⟩ := many_runs k hk p xs rest out ct (fun j hj => h j (Finset.mem_insert_of_mem hj)) h0
    refine ⟨w+v+u,?_,?_⟩
    · have hvst := visitsCost_le src p.scale hp xs
      have hlen := length_le_flat src xs hp
      have hwl : xs.length.bits.length+1 ≤ (wire [xs.length]).length := by simp [wire,CellMacro.Generator.records]; omega
      let n := (wire [xs.length] ++ xs.flatMap src).length
      have hB : xs.length.bits.length+1 ≤ (n+1)^2 := by
        have hl : xs.length.bits.length+1 ≤ n+1 := by dsimp only [n]; rw [List.length_append]; omega
        nlinarith only [hl, Nat.zero_le n, Nat.zero_le (n^2)]
      have hN : xs.length+1 ≤ n+1 := by dsimp only [n]; rw [List.length_append]; omega
      have hT : (xs.flatMap src).length ≤ n+1 := by dsimp only [n]; rw [List.length_append]; omega
      have hV := Nat.mul_le_mul_left counter.scale (Nat.pow_le_pow_left hN 2)
      have hW := Nat.mul_le_mul_left (4*p.scale+1) (Nat.pow_le_pow_left hT 2)
      have hn : 1 ≤ (n+1)^2 := Nat.one_le_pow _ _ (by omega)
      change _ ≤ (8+counter.scale+(4*p.scale+1))*(n+1)^2
      simp only [List.length_singleton, max_self] at hu
      rw [Nat.add_mul,Nat.add_mul]
      omega
    · simpa only [s,tail,List.append_assoc] using Runs.seq word (Runs.seq tokens body)

/-- A typed prefix reader can operate under any fixed number of CQF quote layers. -/
abbrev TypedReader {α : Type} (raw : α → List ℕ) (dst : α → List Bool) (clean : Finset (Fin 3)) :=
  (emit : Emit) → Reader (fun a => wire (raw a)) (fun a => (dst a).flatMap emit) clean

/-- Relabel a typed input with pointwise-equal physical field sequences and output bits. -/
def typedOn {α β : Type} {raw : α → List ℕ} {dst : α → List Bool} {K : Finset (Fin 3)}
    (p : TypedReader raw dst K) (f : β → α) {src' : β → List ℕ} {dst' : β → List Bool}
    (hs : ∀ b, raw (f b) = src' b) (hd : ∀ b, dst (f b) = dst' b) : TypedReader src' dst' K :=
  fun emit => ((p emit).on f).castCode (fun b => congrArg wire (hs b)) (fun b => congrArg (List.flatMap emit) (hd b))

/-- Pairing two actual typed readers implements precisely the upstream first-component framing. -/
def typedPair {α β : Type} {raw : α → List ℕ} {dst : α → List Bool}
    {raw' : β → List ℕ} {dst' : β → List Bool} {K L : Finset (Fin 3)}
    (p : TypedReader raw dst K) (q : TypedReader raw' dst' L) :
    TypedReader (fun x : α × β => raw x.1 ++ raw' x.2) (prodCode dst dst') (K ∪ L) := by
  intro emit
  let pp := (p (underQuote emit)).on (Prod.fst : α × β → α)
  let qq := (q emit).on (Prod.snd : α × β → β)
  let endQuote : Reader (fun _ : α × β => []) (fun _ => emit false) K := (Reader.literal _).reserve (Finset.empty_subset K)
  have hK : K ∪ K = K := Finset.union_self K
  let b := (pp.followed endQuote).followed qq
  exact (hK ▸ b).castCode (fun x => by simp)
    (fun x => by simp [prodCode,pairBits,flatMap_quote,List.append_assoc])

/-- A length-prefixed packet list becomes a CQF tagged list with a quoted frame for every
child payload and its own final false marker. -/
def typedList {α : Type} {raw : α → List ℕ} {dst : α → List Bool} {K : Finset (Fin 3)}
    (k : Fin 3) (counter : CountRoutine k) (p : TypedReader raw dst K)
    (hk : k ∉ K) (hp : ∀ a, 0 < (wire (raw a)).length) :
    TypedReader (fieldList raw) (listCode dst) (insert k K) := by
  intro emit
  let add (b : Bool) : Reader (fun _ : α => []) (fun _ => emit b) K :=
    (Reader.literal _).reserve (Finset.empty_subset K)
  have hK : K ∪ K ∪ K = K := by simp
  let child := (add true).followed (p (underQuote emit)) |>.followed (add false)
  let core := readMany k counter (hK ▸ child) hk (fun a => by simpa using hp a)
  let done_ : Reader (fun _ : List α => []) (fun _ => emit false) (insert k K) :=
    (Reader.literal _).reserve (Finset.empty_subset _)
  let total := core.followed done_
  have hKK : insert k K ∪ insert k K = insert k K := Finset.union_self _
  apply (hKK ▸ total).castCode
  · intro xs
    have hw («as» : List α) : wire («as».flatMap raw) = «as».flatMap (fun a => wire (raw a)) := by
      induction «as» with | nil => rfl | cons a «as» ih => simp [ih]
    simp [fieldList,hw]
  · intro xs
    induction xs with
    | nil => simp [listCode]
    | cons a xs ih => simp [listCode,pairBits,flatMap_quote,List.append_assoc] at ih ⊢; exact ih

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketBinaryCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram

def twice (k : Fin 3) : Program Register :=
  .seq (.push (.counter k) true) (.push (.counter k) true)

def doubleBack (k : Fin 3) : Program Register :=
  .loop .scratch (twice k) (twice k)

def digitStep (k : Fin 3) (b : Bool) : Program Register :=
  .seq (reverseMove (.counter k) .scratch)
    (.seq (doubleBack k) (if b then .push (.counter k) true else .skip))

/-- Consume the most-significant-first digit stack and build a unary count in slot `k`. -/
def countCode (k : Fin 3) : Program Register := .loop .digits (digitStep k false) (digitStep k true)

def work (base : Store Register) (k : Fin 3) (bits : List Bool) (n t : ℕ) : Store Register
  | .digits => bits
  | .scratch => List.replicate t true
  | .counter i => if i = k then List.replicate n true else base (.counter i)
  | r => base r

theorem write_count (base : Store Register) (k : Fin 3) (bits : List Bool) (n t m : ℕ) :
    Function.update (work base k bits n t) (.counter k) (List.replicate m true) = work base k bits m t := by
  funext r
  cases r <;> simp [Function.update,work]
  rename_i i
  split <;> simp_all

theorem write_scratch (base : Store Register) (k : Fin 3) (bits : List Bool) (n t m : ℕ) :
    Function.update (work base k bits n t) .scratch (List.replicate m true) = work base k bits n m := by
  funext r; cases r <;> simp [work, Function.update]

theorem write_digits (base : Store Register) (k : Fin 3) (a b : List Bool) (n t : ℕ) :
    Function.update (work base k a n t) .digits b = work base k b n t := by
  funext r; cases r <;> simp [work, Function.update]

theorem push_one (base : Store Register) (k : Fin 3) (bits : List Bool) (n t : ℕ) :
    Runs (.push (.counter k) true) (work base k bits n t) (work base k bits (n+1) t) 1 := by
  have a := Runs.push (work base k bits n t) (.counter k) true
  have h : true :: work base k bits n t (.counter k) = List.replicate (n+1) true := by
    simp [work,List.replicate_succ]
  rw [h, write_count] at a
  exact a

theorem doubleBack_runs (base : Store Register) (k : Fin 3) (bits : List Bool) (n t : ℕ) :
    Runs (doubleBack k) (work base k bits n t) (work base k bits (n+2*t) 0) (3*t+1) := by
  induction t generalizing n with
  | zero =>
    simpa only [doubleBack,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using
      (Runs.loop_nil (k := Register.scratch) (p := twice k) (q := twice k) (s := work base k bits n 0) rfl)
  | succ t ih =>
    have h := (push_one base k bits n t).seq (push_one base k bits (n+1) t)
    have step : Runs (twice k)
        (Function.update (work base k bits n (t+1)) .scratch (List.replicate t true))
        (work base k bits (n+2) t) 2 := by rw [write_scratch]; exact h
    have loop := Runs.loop_true (p := twice k) (q := twice k)
      (show work base k bits n (t+1) .scratch = true :: List.replicate t true by simp [work,List.replicate_succ])
      step (ih (n+2))
    rw [show n+2*(t+1) = n+2+2*t by omega, show 3*(t+1)+1 = (3*t+1)+2+1 by omega]
    exact loop

theorem digitStep_runs (base : Store Register) (k : Fin 3) (bits : List Bool) (n : ℕ) (b : Bool) :
    Runs (digitStep k b) (work base k bits n 0) (work base k bits (Nat.bit b n) 0) (5*n+3) := by
  have move := reverseMove_runs (Register.counter k) .scratch (by intro h; cases h) (work base k bits n 0)
  have src : work base k bits n 0 (.counter k) = List.replicate n true := by simp [work]
  rw [src, List.reverse_replicate, show work base k bits n 0 .scratch = [] from rfl, List.append_nil,
    show ([] : List Bool) = List.replicate 0 true from rfl, write_count, write_scratch, List.length_replicate] at move
  have back := doubleBack_runs base k bits 0 n
  rw [Nat.zero_add] at back
  cases b with
  | false =>
    have done := move.seq (back.seq (Runs.skip (work base k bits (2*n) 0)))
    rw [show 5*n+3 = (1+(3*n+1))+(2*n+1) by omega]
    exact done
  | true =>
    have done := move.seq (back.seq (push_one base k bits (2*n) 0))
    rw [show 5*n+3 = (1+(3*n+1))+(2*n+1) by omega]
    exact done

def value (n : ℕ) (bits : List Bool) : ℕ := bits.foldl (fun a b => Nat.bit b a) n

theorem value_ge (n : ℕ) (bits : List Bool) : n ≤ value n bits := by
  induction bits generalizing n with
  | nil => exact le_rfl
  | cons b bs ih =>
    exact (show n ≤ Nat.bit b n by cases b <;> simp [Nat.bit] <;> omega).trans (ih _)

theorem count_runs (base : Store Register) (k : Fin 3) (bits : List Bool) (n : ℕ) :
    ∃ c ≤ (5*value n bits+4)*bits.length+1,
      Runs (countCode k) (work base k bits n 0) (work base k [] (value n bits) 0) c := by
  induction bits generalizing n with
  | nil => exact ⟨1,by simp,Runs.loop_nil rfl⟩
  | cons b bs ih =>
    let v := value (Nat.bit b n) bs
    obtain ⟨c,hc,tail⟩ := ih (Nat.bit b n)
    have step := digitStep_runs base k bs n b
    rw [← write_digits base k (b::bs) bs n 0] at step
    have hn := value_ge n (b::bs)
    change n ≤ v at hn
    refine ⟨c+(5*n+3)+1,?_,?_⟩
    · change c+(5*n+3)+1 ≤ (5*v+4)*(bs.length+1)+1
      change c ≤ (5*v+4)*bs.length+1 at hc
      rw [Nat.mul_add,Nat.mul_one]
      omega
    · cases b
      · exact Runs.loop_false rfl step tail
      · exact Runs.loop_true rfl step tail

theorem value_bits (n : ℕ) : value 0 n.bits.reverse = n ∧ n.bits.length ≤ n := by
  induction n using Nat.binaryRec' with
  | zero => exact ⟨rfl,le_rfl⟩
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn]
    simp only [value,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_cons]
    constructor
    · exact congrArg (Nat.bit b) ih.1
    · cases b <;> simp [Nat.bit] at hn ⊢ <;> omega

/-- The decoder runs on the actual bank and returns exactly one unary token
per list element, within the clock expected by the nested packet reader. -/
theorem countCode_runs (k : Fin 3) (n : ℕ) (src out : List Bool) (ct : Fin 3 → List Bool) (hc : ct k = []) :
    ∃ c ≤ 20*(n+1)^2, Runs (countCode k) (Function.update (bank src out ct) .digits n.bits.reverse)
      (bank src out (Function.update ct k (List.replicate n true))) c := by
  obtain ⟨a,ha,run⟩ := count_runs (bank src out ct) k n.bits.reverse 0
  obtain ⟨hv,hl⟩ := value_bits n
  rw [hv, List.length_reverse] at ha
  rw [hv] at run
  have initial : Function.update (bank src out ct) .digits n.bits.reverse =
      work (bank src out ct) k n.bits.reverse 0 0 := by
    funext r; cases r <;> simp [work, bank, Function.update]
    rintro rfl
    exact hc
  have final : work (bank src out ct) k [] n 0 = bank src out (Function.update ct k (List.replicate n true)) := by
    funext r; cases r <;> simp [work, bank, Function.update]
  refine ⟨a,?_,initial.symm ▸ final ▸ run⟩
  exact ha.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left (5*n+4) hl) 1).trans (by nlinarith))

/-- The decoder supplies the count header for any of the three nesting levels. -/
def binaryCountRoutine (k : Fin 3) : CountRoutine k := ⟨countCode k,20,countCode_runs k⟩

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketReadTags
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram

theorem headF (p q : Program Register) {src out : List Bool} {ct : Fin 3 → List Bool}
    {s : Store Register} {c : ℕ} (r : Runs p (bank src out ct) s c) :
    Runs (.cases .input .skip p q) (bank (false :: src) out ct) s (c+1) := by
  apply Runs.cases_false (k := Register.input) (s := bank (false::src) out ct) (xs := src) rfl
  have he : Function.update (bank (false::src) out ct) .input src = bank src out ct := by
    funext k; cases k <;> rfl
  exact he.symm ▸ r

theorem headT (p q : Program Register) {src out : List Bool} {ct : Fin 3 → List Bool}
    {s : Store Register} {c : ℕ} (r : Runs q (bank src out ct) s c) :
    Runs (.cases .input .skip p q) (bank (true :: src) out ct) s (c+1) := by
  apply Runs.cases_true (k := Register.input) (s := bank (true::src) out ct) (xs := src) rfl
  have he : Function.update (bank (true::src) out ct) .input src = bank src out ct := by
    funext k; cases k <;> rfl
  exact he.symm ▸ r

/-- Literal trie for the marker, little-endian bits, and terminating marker of tags zero to three. -/
def tagDispatch (p : Fin 4 → Program Register) : Program Register :=
  let node (f t : Program Register) := Program.cases Register.input .skip f t
  let tt (r : Program Register) := node .skip (node .skip r)
  node .skip (node (node (node (tt (p 2)) .skip) (node (tt (p 3)) (p 1))) (p 0))

/-- Every tag consumes its entire serialized numeral and executes exactly its selected branch. -/
theorem tagDispatch_run (p : Fin 4 → Program Register) (i : Fin 4) (src out : List Bool)
    (ct : Fin 3 → List Bool) (s : Store Register) (c : ℕ) (r : Runs (p i) (bank src out ct) s c) :
    Runs (tagDispatch p) (bank (wire [i.val] ++ src) out ct) s (c+(wire [i.val]).length) := by
  fin_cases i
  · exact headT _ _ (headT _ _ r)
  · exact headT _ _ (headF _ _ (headT _ _ (headT _ _ r)))
  · exact headT _ _ (headF _ _ (headF _ _ (headF _ _ (headT _ _ (headT _ _ r)))))
  · exact headT _ _ (headF _ _ (headT _ _ (headF _ _ (headT _ _ (headT _ _ r)))))

theorem tag_cost (k : Fin 4) (n C c : ℕ) (hc : c ≤ C*(n+1)^2) :
    c+(wire [k.val]).length ≤ (C+1)*((wire [k.val]).length+n+1)^2 := by
  let t := (wire [k.val]).length
  have h₁ := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (show n+1 ≤ t+n+1 by omega) 2)
  have h₂ : t ≤ (t+n+1)^2 := by nlinarith only [Nat.zero_le ((t+n)^2),Nat.zero_le t,Nat.zero_le n]
  change c+t ≤ (C+1)*(t+n+1)^2
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Weaken a typed reader's clean-counter precondition for composition with other constructors. -/
def typedReserve {α : Type} {raw : α → List ℕ} {enc : α → List Bool} {K L : Finset (Fin 3)}
    (p : TypedReader raw enc K) (hk : K ⊆ L) : TypedReader raw enc L :=
  fun emit => (p emit).reserve hk

/-- Tagged sum of four literal packet payloads in the public constructor order. -/
def tagFields {α β γ δ : Type} (f : α → List ℕ) (g : β → List ℕ) (h : γ → List ℕ)
    (j : δ → List ℕ) : α ⊕ β ⊕ γ ⊕ δ → List ℕ :=
  Sum.elim (fun a => 0 :: f a) (Sum.elim (fun b => 1 :: g b) (Sum.elim (fun c => 2 :: h c) (fun d => 3 :: j d)))

def withPrefix {α : Type} {raw : α → List ℕ} {enc : α → List Bool} {K : Finset (Fin 3)}
    (p : TypedReader raw enc K) (bs : List Bool) (emit : Emit) :
    Reader (fun x => wire (raw x)) (fun x => (bs ++ enc x).flatMap emit) K := by
  let lit : Reader (fun _ : α => []) (fun _ => bs.flatMap emit) K :=
    (Reader.literal _).reserve (Finset.empty_subset K)
  let r := lit.followed (p emit)
  exact ((Finset.union_self K) ▸ r).castCode (fun _ => rfl) (fun _ => List.flatMap_append.symm)

/-- A fixed bit-stack switch decodes all four constructor tags and emits their exact nested
sum prefixes under the caller's quote depth. -/
def typedTagged4 {α β γ δ : Type} {K : Finset (Fin 3)}
    {fa : α → List ℕ} {fb : β → List ℕ} {fc : γ → List ℕ} {fd : δ → List ℕ}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool} {ed : δ → List Bool}
    (pa : TypedReader fa ea K) (pb : TypedReader fb eb K) (pc : TypedReader fc ec K) (pd : TypedReader fd ed K) :
    TypedReader (tagFields fa fb fc fd) (sumCode ea (sumCode eb (sumCode ec ed))) K := by
  intro emit
  let a := withPrefix pa [false] emit
  let b := withPrefix pb [true,false] emit
  let c := withPrefix pc [true,true,false] emit
  let d := withPrefix pd [true,true,true] emit
  let progs : Fin 4 → Program Register := ![a.program,b.program,c.program,d.program]
  let C := a.scale + b.scale + c.scale + d.scale
  refine ⟨tagDispatch progs,C+1,?_⟩
  intro x rest out ct hk
  have call {σ : Type} {raw : σ → List ℕ} {enc : σ → List Bool}
      (i : Fin 4) (p : Reader (fun x => wire (raw x)) enc K) (x : σ)
      (he : progs i = p.program) (hs : p.scale ≤ C) :
      ∃ u ≤ (C+1)*((wire (i.val::raw x)).length+1)^2,
        Runs (tagDispatch progs) (bank (wire (i.val::raw x) ++ rest) out ct)
          (bank rest ((enc x).reverse ++ out) ct) u := by
    obtain ⟨t,ht,hr⟩ := p.runs x rest out ct hk
    have hW : wire (i.val::raw x) = wire [i.val] ++ wire (raw x) := wire_append [i.val] _
    have hrun := tagDispatch_run progs i (wire (raw x) ++ rest) out ct _ t (he.symm ▸ hr)
    refine ⟨t+(wire [i.val]).length,?_,?_⟩
    · rw [hW,List.length_append]
      exact tag_cost i _ _ _ (ht.trans (Nat.mul_le_mul_right _ hs))
    · simpa only [hW,List.append_assoc] using hrun
  rcases x with x | (x | (x | x))
  · exact call 0 a x rfl (by dsimp only [C]; omega)
  · exact call 1 b x rfl (by dsimp only [C]; omega)
  · exact call 2 c x rfl (by dsimp only [C]; omega)
  · exact call 3 d x rfl (by dsimp only [C]; omega)

/-- Boolean table rows consume a literal zero or one numeral, and emit the actual Boolean bit. -/
def typedBoolean : TypedReader (fun b : Bool => [b.toNat]) Procedure.boolCode ∅ := by
  intro emit
  let f : Reader (fun _ : Unit => []) (fun _ => emit false) ∅ := Reader.literal _
  let t : Reader (fun _ : Unit => []) (fun _ => emit true) ∅ := Reader.literal _
  let ps : Fin 4 → Program Register := ![f.program,t.program,.skip,.skip]
  refine ⟨tagDispatch ps,f.scale+t.scale+7,?_⟩
  intro b rest out ct _
  cases b with
  | false =>
    obtain ⟨c,h,r⟩ := f.runs () rest out ct (by simp)
    have run := tagDispatch_run ps 0 rest out ct _ c r
    refine ⟨c+2,?_,?_⟩
    · change c ≤ f.scale*(0+1)^2 at h
      change c+2 ≤ (f.scale+t.scale+7)*(2+1)^2
      omega
    · simpa [Procedure.boolCode] using run
  | true =>
    obtain ⟨c,h,r⟩ := t.runs () rest out ct (by simp)
    have run := tagDispatch_run ps 1 rest out ct _ c r
    refine ⟨c+4,?_,?_⟩
    · change c ≤ t.scale*(0+1)^2 at h
      change c+4 ≤ (f.scale+t.scale+7)*(4+1)^2
      omega
    · simpa [Procedure.boolCode] using run

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProcessorEndpoint
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamSite.Endpoint TeamPrivateFragment TeamLocalClock TeamTapeHandoff
open BurstRAM (Word)
open RAMTape.PublicExprMachine

variable {Q Γ : Type} {p r k a m g w : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Only the instruction loop can contribute an endpoint field factor. -/
noncomputable def endpointFactor {P : TeamOpcode.Program p r k a} (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) : Endpoint.Label P Q m g → F
  | .loop _ q => loopFactor lib weights q
  | _ => 1

/-- Actual finite-control endpoint with its accumulator. -/
noncomputable def endpointCode (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a) :=
  FieldStack.productCode (Endpoint.code P lib) (endpointFactor lib weights)

def closing {P : TeamOpcode.Program p r k a} : Endpoint.Label P Q m g → Prop
  | .loop _ (.close ..) | .finish .. | .done .. | .invalid => True
  | _ => False

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileEmitFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.ProfileData

open ExactQuantumFactoring ExactQuantumFactoring.BitStackProgram

/-- Typed payload of the fourth public record constructor. -/
abbrev Data := ℕ × Port × ℕ × List ℕ × List Route

/-- Native product/list encoding after the profile tags have been consumed. -/
def code : Data → List Bool :=
  prodCode Nat.bits (prodCode Typed.port (prodCode Nat.bits (prodCode Typed.naturals (listCode Typed.route))))

/-- Physical wire-port triple, read from its existing encoding. -/
noncomputable def portFields : Procedure Typed.port (prodCode Nat.bits (prodCode Nat.bits Nat.bits)) Typed.portFields :=
  (Procedure.identity _).precompose Typed.portFields

/-- Route identifier, width, and the two physical ports. -/
noncomputable def routeFields : Procedure Typed.route (prodCode Nat.bits (prodCode Nat.bits (prodCode Typed.port Typed.port)))
    Typed.routeFields := (Procedure.identity _).precompose Typed.routeFields

variable {α : Type} {ea : α → List Bool} {d : α → Data}

/-- Number of original copies in the reported profile. -/
noncomputable def copies (p : Procedure ea code d) : Procedure ea Nat.bits (fun x => (d x).1) :=
  (Procedure.first ..).comp p

/-- Selector port. -/
noncomputable def selector (p : Procedure ea code d) : Procedure ea Typed.port (fun x => (d x).2.1) :=
  (Procedure.first ..).comp ((Procedure.second ..).comp p)

/-- Number of selector lanes, represented in binary. -/
noncomputable def width (p : Procedure ea code d) : Procedure ea Nat.bits (fun x => (d x).2.2.1) :=
  (Procedure.first ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp p))

/-- List of announced multiplicities in term order. -/
noncomputable def histogram (p : Procedure ea code d) : Procedure ea Typed.naturals (fun x => (d x).2.2.2.1) :=
  (Procedure.first ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp p)))

/-- Ordered physical route records. -/
noncomputable def routes (p : Procedure ea code d) : Procedure ea (listCode Typed.route) (fun x => (d x).2.2.2.2) :=
  (Procedure.second ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp p)))

/-- Recover a unary term count from the explicit histogram. -/
noncomputable def terms (p : Procedure ea code d) : Procedure ea unaryCode (fun x => (d x).2.2.2.1.length) :=
  (NativeAIG.Emission.listUnaryLength Nat.bits 0).comp (histogram p)

/-- Obtain the unary selector width bounded by the number of terms. -/
noncomputable def clippedWidth (p : Procedure ea code d) :
    Procedure ea unaryCode (fun x => min (d x).2.2.2.1.length (d x).2.2.1) :=
  Procedure.clippedUnary.comp ((terms p).pair (width p))

end CellSparse.Packet.Emit.ProfileData

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellEmitStatement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open CellMacro.Generator (serialized wire exprBits)
open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)

variable {α : Type} {ea : α → List Bool} {a b : α → NatExpr} {s t : α → Stmt}

/-- Emit a constant command or subprogram. -/
noncomputable def constStmt (ea : α → List Bool) (s : Stmt) : Statement ea (fun _ => s) :=
  constWord (serialized 8 s)

/-- Adjacent blocks are physically concatenated with no recursive sequence overhead. -/
noncomputable def seqStmt (p : Statement ea s) (q : Statement ea t) :
    Statement ea (fun x => .seq (s x) (t x)) :=
  (wordAppend p q).congrFun (fun x => by simp [serialized,wire,records_append])

/-- Emit a physical stack read with a computed sparse address. -/
noncomputable def readStmt (p : Address ea a) : Statement ea (fun x => .read (a x)) :=
  singleRecord (wordPrepend [false,false,true] (p 8))

/-- Emit the instruction that extracts one bit of a computed parameter. -/
noncomputable def bitStmt (p : Address ea a) (q : Address ea b) :
    Statement ea (fun x => .bit (a x) (b x)) :=
  singleRecord (wordPrepend [false,true] (wordAppend (framed (p 8)) (q 8)))

/-- Store a loop body once, with its dynamic iteration count in a separate binary field. -/
noncomputable def loopStmt (p : Address ea a) (q : Statement ea s) :
    Statement ea (fun x => .loop (a x) (s x)) :=
  singleRecord (wordPrepend [true,false] (wordAppend (framed (p 8)) q))

/-- Store both alternative sparse blocks and the native arithmetic equality test. -/
noncomputable def ifEqStmt (p : Address ea a) (q : Address ea b) (yes : Statement ea s)
    (no : Statement ea t) : Statement ea (fun x => .ifEq (a x) (b x) (s x) (t x)) :=
  let delta := addAddr (subAddr p q) (subAddr q p)
  singleRecord (wordPrepend [true,true] (wordAppend (framed (delta 8)) (wordAppend (framed yes) no)))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellEmitBoolean
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
variable {f : β → α} {a b : α → Term} {v i : α → NatExpr}

/-- Change the typed input source while retaining the physical temporary depth. -/
noncomputable def preBool (p : Boolean ea a) (q : Procedure eb ea f) : Boolean eb (fun x => a (f x)) :=
  p.comp ((q.comp (Procedure.first eb Nat.bits)).pair (Procedure.second eb Nat.bits))

/-- Print a dynamic Boolean literal, independent of the number of temporary bits. -/
noncomputable def literalBool {b : α → Bool} (p : Procedure ea Procedure.boolCode b) :
    Boolean ea (fun x => .lit (b x)) :=
  (Procedure.ofBool id (fun bit => CellMacro.Generator.serialized 8 (.fixed (.literal bit)))).comp
    (p.comp (Procedure.first ea Nat.bits))

/-- Read a physical assignment bank bit below the current temporary stack. -/
noncomputable def wireBool (p : Address ea v) : Boolean ea (fun x => .wire (v x)) :=
  readStmt (addAddr (litAddr (Procedure.second ea Nat.bits)) (preAddr p (Procedure.first ea Nat.bits)))

/-- Compute one Boolean digit of a parameter from two dynamically generated addresses. -/
noncomputable def paramBool (p : Address ea v) (q : Address ea i) :
    Boolean ea (fun x => .paramBit (v x) (i x)) :=
  bitStmt (preAddr p (Procedure.first ea Nat.bits)) (preAddr q (Procedure.first ea Nat.bits))

/-- Emit a second operand after the first operand has pushed one value. -/
noncomputable def nextTemp (p : Boolean ea a) :
    Statement (prodCode ea Nat.bits) (fun x => (a x.1).emit (x.2+1)) :=
  p.comp ((Procedure.first ea Nat.bits).pair (Procedure.successor.comp (Procedure.second ea Nat.bits)))

/-- Private compiler for negation. -/
noncomputable def notBool (p : Boolean ea a) : Boolean ea (fun x => .not (a x)) :=
  seqStmt p (constStmt _ flip)

/-- Private compiler for conjunction, retaining the concrete stack offset of the right operand. -/
noncomputable def andBool (p : Boolean ea a) (q : Boolean ea b) :
    Boolean ea (fun x => .and (a x) (b x)) :=
  seqStmt p (seqStmt (nextTemp q) (seqStmt (constStmt _ (.fixed .nand)) (seqStmt (constStmt _ flip) (constStmt _ .nil))))

/-- Private compiler for disjunction. -/
noncomputable def orBool (p : Boolean ea a) (q : Boolean ea b) :
    Boolean ea (fun x => .or (a x) (b x)) :=
  seqStmt p (seqStmt (constStmt _ flip) (seqStmt (nextTemp q)
    (seqStmt (constStmt _ flip) (seqStmt (constStmt _ (.fixed .nand)) (constStmt _ .nil)))))

/-- Compile an arbitrary fixed Boolean formula at a dynamic scratch depth. -/
noncomputable def constBool (ea : α → List Bool) : (a : Term) → Boolean ea (fun _ => a)
  | .lit b => constStmt _ (.fixed (.literal b))
  | .wire w => wireBool (constAddr ea w)
  | .paramBit x k => paramBool (constAddr ea x) (constAddr ea k)
  | .not x => notBool (constBool ea x)
  | .and x y => andBool (constBool ea x) (constBool ea y)
  | .or x y => orBool (constBool ea x) (constBool ea y)

/-- Equality and implication reuse the exact source Boolean formulas. -/
noncomputable def equalBool (p : Boolean ea a) (q : Boolean ea b) :
    Boolean ea (fun x => (a x).equal (b x)) :=
  orBool (andBool p q) (andBool (notBool p) (notBool q))

/-- Emit a conditional guard test on the same assignment bank. -/
noncomputable def impliesBool (p : Boolean ea a) (q : Boolean ea b) :
    Boolean ea (fun x => (a x).implies (b x)) := orBool (notBool p) q

noncomputable def startTerm (p : Boolean ea a) : Statement ea (fun x => (a x).emit 0) :=
  p.comp ((Procedure.identity ea).pair (Procedure.constant ea Nat.bits 0))

/-- Emit the complete Boolean test and consume its value with a guard. -/
noncomputable def guardBool (p : Boolean ea a) : Statement ea (fun x => (a x).guard) :=
  seqStmt (startTerm p) (constStmt _ (.fixed .guard))

/-- Emit the test and update the signed path parity with its value. -/
noncomputable def signBool (p : Boolean ea a) : Statement ea (fun x => (a x).sign) :=
  seqStmt (startTerm p) (constStmt _ (.fixed .sign))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrefixEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator

variable {α : Type} {ea : α → List Bool}

/-- Increment a native binary scalar while assembling the compact address tree. -/
noncomputable def prefixSucc {c : α → ℕ} (hc : Procedure ea Nat.bits c) :
    Procedure ea Nat.bits (fun x => c x+1) :=
  Procedure.binaryAdd.comp (hc.pair (Procedure.constant _ _ 1))

/-- Produce the physical row-major address expression of a single prefix flag. -/
noncomputable def prefixFlag {base cap : α → ℕ} {i k : α → NatExpr}
    (hb : Procedure ea Nat.bits base) (hc : Procedure ea Nat.bits cap) (hi : Address ea i) (hk : Address ea k) :
    Boolean ea (fun x => Prefix.flagTerm (base x) (cap x) (i x) (k x)) :=
  wireBool (addAddr (addAddr (litAddr hb) (mulAddr hi (litAddr (prefixSucc hc)))) hk)

/-- Serialize the bounded initialization loop for one flag rectangle. -/
noncomputable def prefixInit {base cap : α → ℕ} (hb : Procedure ea Nat.bits base) (hc : Procedure ea Nat.bits cap) :
    Statement ea (fun x => Prefix.initGen (base x) (cap x)) := by
  let k := constAddr ea (.index 0)
  let z := constAddr ea (.lit 0)
  let flag := prefixFlag hb hc z k
  exact loopStmt (litAddr (prefixSucc hc)) (ifEqStmt k z (guardBool flag) (guardBool (notBool flag)))

/-- Emit the exact NAND implementation of a transition, with the previous flag
supplied by the zero or positive candidate branch. -/
noncomputable def prefixTest {base cap : α → ℕ} {i k : α → NatExpr} {m prior : α → Term}
    (hb : Procedure ea Nat.bits base) (hc : Procedure ea Nat.bits cap)
    (hi : Address ea i) (hk : Address ea k) (hm : Boolean ea m) (hp : Boolean ea prior) :
    Boolean ea (fun x => Prefix.rowTest (base x) (cap x) (i x) (k x) (m x) (prior x)) :=
  equalBool (prefixFlag hb hc (addAddr hi (constAddr ea (.lit 1))) hk)
    (orBool (andBool (notBool hm) (prefixFlag hb hc hi hk)) (andBool hm hp))

/-- Emit the two candidate branches and their common loop. Caller-supplied
addresses and match terms are embedded under this candidate counter. -/
noncomputable def prefixStep {base cap : α → ℕ} {i : α → NatExpr} {m : α → Term}
    (hb : Procedure ea Nat.bits base) (hc : Procedure ea Nat.bits cap)
    (hi : Address ea (fun x => (i x).weaken)) (hm : Boolean ea (fun x => (m x).weaken)) :
    Statement ea (fun x => Prefix.stepGen (base x) (cap x) (i x) (m x)) := by
  let k := constAddr ea (.index 0)
  let z := constAddr ea (.lit 0)
  let pred := prefixFlag hb hc hi (subAddr k (constAddr ea (.lit 1)))
  let zero := guardBool (prefixTest hb hc hi k hm (constBool ea (.lit false)))
  let positive := guardBool (prefixTest hb hc hi k hm pred)
  exact loopStmt (litAddr (prefixSucc hc)) (ifEqStmt k z zero positive)

/-- Serialize the full copy loop and candidate loop without expanding either trip count. -/
noncomputable def prefixGenerator {base copies cap : α → ℕ} {m : α → NatExpr → Term}
    (hb : Procedure ea Nat.bits base) (hj : Procedure ea Nat.bits copies) (hc : Procedure ea Nat.bits cap)
    (hm : Boolean ea (fun x => (m x (.index 0)).weaken)) :
    Statement ea (fun x => Prefix.generator (base x) (copies x) (cap x) (m x)) :=
  seqStmt (prefixInit hb hc) (loopStmt (litAddr hj)
    (prefixStep (i := fun _ => .index 0) hb hc (constAddr ea (.index 1)) hm))

/-- Locally allocated flags use two bounded-loop descriptors irrespective of their number. -/
noncomputable def scopedFlags {n : α → ℕ} {s : α → Stmt} (hn : Procedure ea Nat.bits n) (hs : Statement ea s) :
    Statement ea (fun x => localFlags (n x) (s x)) :=
  seqStmt (loopStmt (litAddr hn) (constStmt ea (.fixed .guess))) (seqStmt hs (loopStmt (litAddr hn)
    (constStmt ea (.seq (.fixed (.literal false)) (.seq (.fixed .nand) (.fixed .guard))))))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileTermEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator
open ExactQuantumFactoring.BitStackProgram.Procedure (boolCode)

variable {α : Type} {ea : α → List Bool} {n : α → ℕ} {t : α → ℕ → Term}

/-- Form the indexed child input together with its live temporary-stack depth. -/
noncomputable def foldInput (ea : α → List Bool) :
    Procedure (prodCode (prodCode ea Nat.bits) Nat.bits) (prodCode (prodCode ea Nat.bits) Nat.bits)
      (fun x => ((x.1.1,x.2),x.1.2+x.2)) := by
  let env := Procedure.first (prodCode ea Nat.bits) Nat.bits
  let i := Procedure.second (prodCode ea Nat.bits) Nat.bits
  let tmp := (Procedure.second ea Nat.bits).comp env
  exact (((Procedure.first ea Nat.bits).comp env).pair i).pair (Procedure.binaryAdd.comp (tmp.pair i))

/-- Emit the left operand and the command fragment that precedes the right operand. -/
noncomputable def foldBefore (disj : Bool)
    (ht : Boolean (prodCode ea Nat.bits) (fun x => t x.1 x.2)) :
    Word (prodCode (prodCode ea Nat.bits) Nat.bits) (fun x =>
      serialized 8 ((t x.1.1 x.2).emit (x.1.2+x.2)) ++ TermFold.between 8 disj) :=
  wordAppend (ht.comp (foldInput ea)) (constWord (TermFold.between 8 disj))

/-- Count visits on the source input, dropping the temporary-stack depth. -/
noncomputable def foldVisits (hn : Procedure ea unaryCode n) :
    Procedure (prodCode ea Nat.bits) unaryCode (fun x => n x.1) :=
  hn.comp (Procedure.first ea Nat.bits)

/-- Emit the terminal bit at the center of the two passes. -/
noncomputable def foldMiddle {terminal : α → Bool} (hz : Procedure ea boolCode terminal) :
    Word (prodCode ea Nat.bits) (fun x => serialized 8 (.fixed (.literal (terminal x.1)))) :=
  (Procedure.ofBool id (fun b => serialized 8 (.fixed (.literal b)))).comp
    (hz.comp (Procedure.first ea Nat.bits))

/-- A right fold may end with a data-dependent bit, as required for the upper
digits of a selector word. -/
noncomputable def foldRange (disj : Bool) {terminal : α → Bool}
    (hn : Procedure ea unaryCode n) (hz : Procedure ea boolCode terminal)
    (ht : Boolean (prodCode ea Nat.bits) (fun x => t x.1 x.2)) :
    Boolean ea (fun x => ((List.range (n x)).map (t x)).foldr (TermFold.join disj)
      (.lit (terminal x))) := by
  let visits := foldVisits hn
  let left := flatRange (f := fun (x : α × ℕ) i => serialized 8 ((t x.1 i).emit (x.2+i)) ++
    TermFold.between 8 disj) visits (foldBefore disj ht)
  let right := flatRange (f := fun _ _ => TermFold.finish 8 disj) visits
    (constWord (TermFold.finish 8 disj))
  exact (wordAppend (wordAppend left (foldMiddle hz)) right).congrFun
    (fun x => (TermFold.emit_range 8 x.2 (n x.1) disj (terminal x.1) (t x.1)).symm)

/-- Compile the finite disjunction over all labels, carrying the exact scratch
offset for every operand. -/
noncomputable def anyRange (hn : Procedure ea unaryCode n)
    (ht : Boolean (prodCode ea Nat.bits) (fun x => t x.1 x.2)) :
    Boolean ea (fun x => Term.any ((List.range (n x)).map (t x))) :=
  foldRange true hn (Procedure.constant ea boolCode false) ht

/-- Compile the finite conjunction in the same operand order. -/
noncomputable def allRange (hn : Procedure ea unaryCode n)
    (ht : Boolean (prodCode ea Nat.bits) (fun x => t x.1 x.2)) :
    Boolean ea (fun x => Term.all ((List.range (n x)).map (t x))) :=
  foldRange false hn (Procedure.constant ea boolCode true) ht

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileWordEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure (boolCode)

/-- Count the digits in the canonical binary encoding. -/
noncomputable def digitCount : Procedure Nat.bits unaryCode Nat.size :=
  (Procedure.length.precompose Nat.bits).congrFun Nat.size_eq_bits_len

/-- Read a binary digit after clipping the index to the encoded length. -/
noncomputable def binaryDigit : Procedure (prodCode Nat.bits Nat.bits) boolCode
    (fun x => x.1.testBit x.2) := by
  let j := Procedure.first Nat.bits Nat.bits
  let i := Procedure.second Nat.bits Nat.bits
  let k := Procedure.clippedUnary.comp ((digitCount.comp j).pair i)
  refine (Procedure.testBit.comp (j.pair k)).congrFun ?_
  intro x
  change x.1.testBit (min x.1.size x.2) = x.1.testBit x.2
  by_cases hi : x.2 ≤ x.1.size
  · rw [min_eq_right hi]
  · rw [min_eq_left (by omega), Nat.testBit_lt_two_pow (Nat.size_le.mp (le_refl _)),
      Nat.testBit_lt_two_pow (Nat.size_le.mp (by omega))]

variable {α : Type} {ea : α → List Bool}

/-- Read the public digit at the current lane of the operand pass. -/
noncomputable def wordDigitFor {j : α → ℕ} (hj : Procedure ea Nat.bits j) :
    Procedure (prodCode ea Nat.bits) boolCode (fun x => (j x.1).testBit x.2) :=
  binaryDigit.comp ((hj.comp (Procedure.first ea Nat.bits)).pair (Procedure.second ea Nat.bits))

/-- Check the remaining high digits in one call after the operand pass. -/
noncomputable def wordTerminal {n j : α → ℕ} (hn : Procedure ea unaryCode n) (hj : Procedure ea Nat.bits j) :
    Procedure ea boolCode (fun x => decide ((j x).size ≤ n x)) :=
  Procedure.unaryLe.comp ((digitCount.comp hj).pair hn)

/-- Emit one wire comparison at the supplied temporary depth. -/
noncomputable def wordLaneTest {j : α → ℕ} {a : α → ℕ → NatExpr}
    (hj : Procedure ea Nat.bits j) (ha : Address (prodCode ea Nat.bits) (fun z => a z.1 z.2)) :
    Boolean (prodCode ea Nat.bits) (fun x => (Term.wire (a x.1 x.2)).equal (.lit ((j x.1).testBit x.2))) :=
  equalBool (wireBool ha) (literalBool (wordDigitFor hj))

/-- Print the word equality for a unary width, with a binary label and one
address supplied per original lane. -/
noncomputable def wordIsRange {n j : α → ℕ} {a : α → ℕ → NatExpr}
    (hn : Procedure ea unaryCode n) (hj : Procedure ea Nat.bits j)
    (ha : Address (prodCode ea Nat.bits) (fun z => a z.1 z.2)) :
    Boolean ea (fun x => wordIs ((List.range (n x)).map (a x)) (j x)) := by
  let code := foldRange (t := fun (x : α) i => (Term.wire (a x i)).equal (.lit ((j x).testBit i)))
    false hn (wordTerminal hn hj) (wordLaneTest hj ha)
  exact code.congrFun (fun x => congrArg (fun t : Term => CellMacro.Generator.serialized 8 (t.emit x.2))
    (TermFold.wordIs_range (n x.1) (j x.1) (a x.1)).symm)

end CellSparse.Packet.Emit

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

/-- Largest actual charge among the nine address layouts used by the fixed
depth-eight generator. -/
noncomputable def addrMeter (p : Address ea a) (x : α) : ℕ :=
  (Finset.range 9).sup (fun d => (p d).meter x)

/-- Size of a fixed address template at every possible arithmetic depth. -/
def layoutSize (e : NatExpr) : ℕ := (Finset.range 9).sup (fun d => (exprBits d e).length)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellScanCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open CellSparse RationalHitting.StackLanguage

/-- One local visit has space for the entire compact descriptor, the binary expression
procedures, and the lexical environment. -/
noncomputable def visitSize (d H M J S : ℕ) :=
  S + (visitClock d H).eval (visitWidth M M J) + H*(2*M.size+1) + M.size + 1

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryInputSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Generator

/-- Quantitative one-copy description and report bounds at local load scale `M`. -/
structure Directory.StaticBounds (D : Directory) (A M : ℕ) : Prop where
  /-- Wiring and profile descriptors. -/
  records : D.recordMass ≤ A*(M+1)^2
  /-- One-copy box table dimensions for one static sweep. -/
  boxes : D.boxMass ≤ A*(M+1)
  /-- Total binary digits reported for all gadget positions. -/
  digits : D.reportWidth ≤ A*(M+1)^2
  /-- Number of subtotal scans, one per reported position. -/
  reports : D.reportedCounts.length ≤ A*(M+1)

/-- A coefficient independent of the cell size absorbs the additional scans and their
binary-digit comparisons. -/
def directoryMassCoefficient (A : ℕ) : ℕ := A^2 + 2004*A + 1010

end CellSparse

namespace RoutingISA.CompactMachine

open CellSparse CellMacro.Generator CellDispatch

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryRuntime
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro CellMacro.Generator

/-- Elementary private steps after loading the compact program, including the reversal
that puts the emitted bytecode into the order expected by the interpreter. -/
noncomputable def generatedWork (s : Stmt) :=
  scanCost (jobs (clocks 8) 8 s []) + (2*work s []+1) + budget (s.expand [])

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellCQFTabulateCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → ℕ → β}

/-- An upper bound on the environment, index and stored-prefix sizes. -/
def tabSpan (ea : α → List Bool) (n : ℕ) (a : α) (L : ℕ) :=
  (ea a).length+n+(n+1)*(L+1)+1

theorem list_prefix {n L : ℕ} (a : α) (h : ∀ i < n, (eb (f a i)).length ≤ L) {i : ℕ} (hi : i ≤ n) :
    (listCode eb (((List.range i).map (f a)).reverse)).length ≤ 2*tabSpan ea n a L := by
  rw [listCode_length_rev]
  have hh := listCode_length_map_bound eb (f a) (List.range i) L
    (fun k hk => h k ((List.mem_range.mp hk).trans_le hi))
  rw [List.length_range] at hh
  have h' := Nat.mul_le_mul_right (L+1) hi
  dsimp [tabSpan]
  rw [Nat.succ_mul n (L+1)]
  rw [show 2*L+2=2*(L+1) by omega,Nat.mul_left_comm i 2] at hh
  omega

theorem iterated (i : ℕ) (a : α) :
    (tabStep f)^[i] (0,a,[]) = (i,a,((List.range i).map (f a)).reverse) := by
  simp only [tabStep_iterate,Nat.zero_add,List.append_nil,List.range_eq_range']

theorem iterate_tab_bound (p : Procedure (prodCode unaryCode ea) eb (fun x => f x.2 x.1))
    (q : Polynomial ℕ) (growth) (n : ℕ) (a : α) {L C : ℕ}
    (hL : ∀ i < n, (eb (f a i)).length ≤ L) (hC : ∀ i < n, p.cost (i,a) ≤ C) :
    ((tabStepP p).iterate q growth).cost (n,0,a,[]) ≤ 10^50*(n+1)*(C+tabSpan ea n a L) := by
  let S := tabSpan ea n a L
  have hs : (ea a).length+n+L+1 ≤ S := by
    dsimp [S,tabSpan]; rw [Nat.succ_mul]; omega
  have span (i : ℕ) (hi : i ≤ n) : (tabCode ea eb ((tabStep f)^[i] (0,a,[]))).length ≤ 5*S := by
    rw [iterated]
    have := list_prefix (ea := ea) a hL hi
    simp only [tabCode,prodCode,pairBits_length,unaryCode,List.length_replicate]
    change _ ≤ 2*S at this
    omega
  have step (i : ℕ) (hi : i < n) : (tabStepP p).cost ((tabStep f)^[i] (0,a,[])) ≤ 10^47*(C+S) := by
    rw [iterated]
    apply ((cost_le_meter ..).trans (meter_tabStepP ..)).trans
    have hlist := list_prefix (ea := ea) a hL hi.le
    change _ ≤ 2*S at hlist
    have hc := hC i hi
    have hl := hL i hi
    simp only [meter,prodCode,pairBits_length,unaryCode,List.length_replicate]
    omega
  have hh := cost_iterate (tabStepP p) q growth n (0,a,[]) span step
  have h₀ := span 0 (Nat.zero_le _)
  rw [Function.iterate_zero_apply] at h₀
  apply hh.trans
  have hs' : n+1 ≤ S := by omega
  have hu : 10^47*(C+S)+8*(5*S)+5 ≤ 10^49*(C+S) := by omega
  have hu' := Nat.mul_le_mul_left n hu
  change _ ≤ 10^50*(n+1)*(C+S)
  rw [Nat.mul_right_comm (10^50) (n+1) (C+S),Nat.mul_succ (10^50*(C+S)) n]
  rw [Nat.mul_comm n (10^49*(C+S)), Nat.mul_assoc (10^49) (C+S) n] at hu'
  rw [Nat.mul_assoc (10^50) (C+S) n]
  omega

noncomputable def tabOuter {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → ℕ → β}
    (p : Procedure (prodCode unaryCode ea) eb (fun x => f x.2 x.1)) (q : Polynomial ℕ) (growth) (d : β) :=
  let inputN := first unaryCode ea
  let inputA := second unaryCode ea
  let start := (constant (prodCode unaryCode ea) unaryCode 0).pair
    (inputA.pair (constant (prodCode unaryCode ea) (listCode eb) []))
  let rep := (tabStepP p).iterate q growth
  let result := ((second ea (listCode eb)).comp (second unaryCode (prodCode ea (listCode eb)))).comp
    (rep.comp (inputN.pair start))
  (listReverse eb d).comp result

set_option maxHeartbeats 2000000 in
theorem outer_bound (p : Procedure (prodCode unaryCode ea) eb (fun x => f x.2 x.1))
    (q : Polynomial ℕ) (growth) (d : β) (n : ℕ) (a : α) {L C : ℕ}
    (hL : ∀ i < n, (eb (f a i)).length ≤ L) (hC : ∀ i < n, p.cost (i,a) ≤ C) :
    (tabOuter p q growth d).meter (n,a) ≤
      10^75*((listReverse eb d).bound.eval 1+1)*(n+1)*(C+(tabSpan ea n a L)^2+1) := by
  let S := tabSpan ea n a L
  let R := (listReverse eb d).bound.eval 1
  let V := C+S^2+1
  let lc := listCode eb
  let enc := prodCode unaryCode ea
  let inpN := first unaryCode ea
  let inpA := second unaryCode ea
  let z := constant enc unaryCode 0
  let nil := constant enc lc []
  let pairA := inpA.pair nil
  let start := z.pair pairA
  let init := inpN.pair start
  let rep := (tabStepP p).iterate q growth
  let go := rep.comp init
  let get1 := second unaryCode (prodCode ea lc)
  let get2 := second ea lc
  let get := get2.comp get1
  let result := get.comp go
  let rev := listReverse eb d
  let out := ((List.range n).map (f a)).reverse
  have hspan : (ea a).length+n+1 ≤ S := by dsimp [S,tabSpan]; omega
  have hl := list_prefix (ea := ea) a hL (le_rfl : n ≤ n)
  change (lc out).length ≤ 2*S at hl
  have h₁ := meter_first unaryCode ea (n,a)
  have h₂ := meter_second unaryCode ea (n,a)
  have hz := meter_constant enc unaryCode 0 (n,a)
  have hn := meter_constant enc lc [] (n,a)
  have hp := meter_pair inpA nil (n,a)
  have hst := meter_pair z pairA (n,a)
  have hinit := meter_pair inpN start (n,a)
  have hiter := iterate_tab_bound p q growth n a hL hC
  have hgo := meter_comp rep init (n,a)
  have hfirst := meter_second unaryCode (prodCode ea lc) (n,a,out)
  have hsecond := meter_second ea lc (a,out)
  have hget := meter_comp get2 get1 (n,a,out)
  have hresult := meter_comp get go (n,a)
  have hrev := cost_listReverse eb d out
  have htop := meter_comp rev result (n,a)
  have his : rep.meter (n,0,a,[]) ≤ 10^50*(n+1)*(C+S)+12*S := by
    let e := prodCode unaryCode (tabCode ea eb)
    have he : (e (n,0,a,[])).length ≤ 5*S := by
      simp only [e,tabCode,prodCode,pairBits_length,unaryCode,List.length_replicate]
      change 2*n+(2*0+(2*(ea a).length+1+1)+1)+1 ≤ 5*S
      omega
    have hv : (tabCode ea eb ((tabStep f)^[n] (0,a,[]))).length ≤ 6*S := by
      rw [iterated]
      simp only [tabCode,prodCode,pairBits_length,unaryCode,List.length_replicate]
      change (listCode eb (((List.range n).map (f a)).reverse)).length ≤ 2*S at hl
      omega
    unfold meter
    apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hiter he) hv) 1).trans
    change 10^50*(n+1)*(C+S)+5*S+6*S+1 ≤ 10^50*(n+1)*(C+S)+12*S
    omega
  change inpN.meter (n,a) ≤ _ at h₁
  change inpA.meter (n,a) ≤ _ at h₂
  change z.meter (n,a) ≤ _ at hz
  change nil.meter (n,a) ≤ _ at hn
  change pairA.meter (n,a) ≤ _ at hp
  change start.meter (n,a) ≤ _ at hst
  change init.meter (n,a) ≤ _ at hinit
  change go.meter (n,a) ≤ 6*(init.meter (n,a)+rep.meter (n,0,a,[])) at hgo
  change get1.meter (n,a,out) ≤ _ at hfirst
  change get2.meter (a,out) ≤ _ at hsecond
  change get.meter (n,a,out) ≤ 6*(get1.meter (n,a,out)+get2.meter (a,out)) at hget
  have he : (tabStep f)^[n] (0,a,[]) = (n,a,out) := iterated ..
  change result.meter (n,a) ≤ 6*(go.meter (n,a)+get.meter ((tabStep f)^[n] (0,a,[]))) at hresult
  rw [he] at hresult
  change (rev.comp result).meter (n,a) ≤ 6*(result.meter (n,a)+rev.meter (((tabStep f)^[n] (0,a,[])).2.2)) at htop
  rw [he] at htop
  change (rev.comp result).meter (n,a) ≤ 6*(result.meter (n,a)+rev.meter out) at htop
  have hsmall : S ≤ V := by have h : S ≤ S^2 := Nat.le_self_pow (by decide) S; dsimp [V]; omega
  have hV : C+S ≤ V := by have h : S ≤ S^2 := Nat.le_self_pow (by decide) S; dsimp [V]; omega
  have hRV : rev.meter out ≤ 10*(R+1)*V := by
    have hsq : ((lc out).length+1)^2 ≤ (2*S+1)^2 := Nat.pow_le_pow_left (by omega) 2
    have : (2*S+1)^2 ≤ 9*V := by dsimp [V]; nlinarith only [Nat.zero_le C, Nat.zero_le (S^2), (Nat.le_self_pow (by decide : 2 ≠ 0) S)]
    have hh := hrev.trans (Nat.mul_le_mul_left R (hsq.trans this))
    unfold meter
    change rev.cost out + (lc out).length + (listCode eb out.reverse).length + 1 ≤ _
    rw [listCode_length_rev eb out]
    dsimp [lc] at hl
    change rev.cost out ≤ R*(9*V) at hh
    change (listCode eb out).length ≤ 2*S at hl
    change rev.cost out + (listCode eb out).length + (listCode eb out).length + 1 ≤ _
    have hp : 1 ≤ V := by dsimp [V]; omega
    nlinarith only [hh,hl,hsmall,Nat.zero_le (R*V),hp]
  have hgeom : (n+1)*(C+S) ≤ (R+1)*(n+1)*V := by
    calc _ ≤ (n+1)*V := Nat.mul_le_mul_left _ hV
         _ ≤ _ := Nat.mul_le_mul_right V (Nat.le_mul_of_pos_left _ (by omega))
  have hscale : V ≤ (R+1)*(n+1)*V := Nat.le_mul_of_pos_left _ (by positivity)
  have hscaleR : (R+1)*V ≤ (R+1)*(n+1)*V := Nat.mul_le_mul_right V (Nat.le_mul_of_pos_right _ (by omega))
  change (rev.comp result).meter (n,a) ≤ 10^75*(R+1)*(n+1)*V
  rw [Nat.mul_assoc (10^75) (R+1) (n+1), Nat.mul_assoc]
  simp only [enc,lc,prodCode,pairBits_length,unaryCode,List.length_replicate, show (listCode eb []).length = 1 by rfl] at h₁ h₂ hz hn hfirst hsecond
  change (listCode eb out).length ≤ 2*S at hl
  rw [Nat.mul_assoc] at his hRV
  clear hrev hiter
  omega

/-- Actual native tabulation time is polynomial in the table dimensions and
output widths, and linear in the actual bound on a single visited subroutine. -/
theorem cost_tabulate (d : β) (p : Procedure (prodCode unaryCode ea) eb (fun x => f x.2 x.1))
    (n : ℕ) (a : α) {L C : ℕ} (hL : ∀ i < n, (eb (f a i)).length ≤ L)
    (hC : ∀ i < n, p.cost (i,a) ≤ C) :
    (tabulate d p).cost (n,a) ≤ 10^75*((listReverse eb d).bound.eval 1+1)*(n+1)*(C+(tabSpan ea n a L)^2+1) := by
  apply (cost_le_meter ..).trans
  unfold tabulate
  rw [meter_congrFun]
  exact outer_bound p _ _ d n a hL hC

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  tabSpan
  cost_tabulate)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI.Computability.BorderVNP.CellCQFListMapCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B T : Type} (ea : A → List Bool) (eb : B → List Bool)

abbrev mapEnvCode := prodCode ea (listCode eb)

noncomputable abbrev mapIndex :=
  unaryToBits.comp (first unaryCode (mapEnvCode ea eb))

noncomputable abbrev mapEnv := second unaryCode (mapEnvCode ea eb)

noncomputable abbrev mapParam :=
  (first ea (listCode eb)).comp (mapEnv ea eb)

noncomputable abbrev mapList :=
  (second ea (listCode eb)).comp (mapEnv ea eb)

noncomputable abbrev mapGet (d : B) :=
  (listGet eb d).comp ((mapIndex ea eb).pair (mapList ea eb))

noncomputable abbrev mapArg (d : B) :=
  (mapParam ea eb).pair (mapGet ea eb d)

noncomputable abbrev mapIdxArg (d : B) :=
  (mapParam ea eb).pair ((mapIndex ea eb).pair (mapGet ea eb d))

noncomputable abbrev mapInput (d : B) :=
  ((NativeAIG.Emission.listUnaryLength eb d).comp (second ea (listCode eb))).pair
    (identity (mapEnvCode ea eb))

theorem map_arg_bounds (d : B) : ∃ K : ℕ, ∀ x : A × List B, ∀ i < x.2.length,
    (mapArg ea eb d).cost (i,x) ≤ K*((mapEnvCode ea eb x).length+1)^9 ∧
    (mapIdxArg ea eb d).cost (i,x) ≤ K*((mapEnvCode ea eb x).length+1)^9 := by
  let U := unaryToBits.bound.eval 1
  let G := (listGet eb d).bound.eval 1
  let K := 10^32 * (U + 4^9 * G + 1)
  refine ⟨K,fun x i hi => ?_⟩
  let s := (mapEnvCode ea eb x).length+1
  let r := s^9
  have hs : 0 < s := Nat.zero_lt_succ _
  have sr : s ≤ r := by simpa only [pow_one] using
    (Nat.pow_le_pow_right hs (show 1 ≤ 9 by decide))
  have s2 : s^2 ≤ r := Nat.pow_le_pow_right hs (by decide)
  have hbits : i.bits.length ≤ i := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hn := list_length_le_code eb x.2
  have henv : (mapEnvCode ea eb x).length = 2*(ea x.1).length + (listCode eb x.2).length + 1 := by
    simp only [mapEnvCode,prodCode,pairBits_length]
  have hi1 : i+1 ≤ s := by dsimp [s]; omega
  have hl : (listCode eb x.2).length+1 ≤ s := by dsimp [s]; omega
  have ha : (ea x.1).length+1 ≤ s := by dsimp [s]; omega
  have ht : (prodCode unaryCode (mapEnvCode ea eb) (i,x)).length+1 ≤ 4*s := by
    simp only [prodCode,pairBits_length,unaryCode,List.length_replicate]
    dsimp only [s] at hi1 ⊢
    omega
  have hb : (prodCode Nat.bits (listCode eb) (i,x.2)).length+1 ≤ 4*s := by
    simp only [prodCode,pairBits_length]; omega
  have hu := cost_unaryToBits i
  simp only [unaryCode,List.length_replicate] at hu
  have ui := hu.trans (Nat.mul_le_mul_left U ((Nat.pow_le_pow_left hi1 2).trans s2))
  have gi := (cost_listGet eb d (i,x.2)).trans
    (Nat.mul_le_mul_left G (Nat.pow_le_pow_left hb 9))
  rw [Nat.mul_pow] at gi
  have fi := cost_first unaryCode (mapEnvCode ea eb) (i,x)
  have ei := cost_second unaryCode (mapEnvCode ea eb) (i,x)
  have ax := cost_first ea (listCode eb) x
  have lx := cost_second ea (listCode eb) x
  have ci := cost_comp unaryToBits (first unaryCode (mapEnvCode ea eb)) (i,x)
  have ca := cost_comp (first ea (listCode eb)) (mapEnv ea eb) (i,x)
  have cl := cost_comp (second ea (listCode eb)) (mapEnv ea eb) (i,x)
  have cp := cost_pair (mapIndex ea eb) (mapList ea eb) (i,x)
  have cg := cost_comp (listGet eb d) ((mapIndex ea eb).pair (mapList ea eb)) (i,x)
  have cp' := cost_pair (mapIndex ea eb) (mapGet ea eb d) (i,x)
  have b := cost_pair (mapParam ea eb) (mapGet ea eb d) (i,x)
  have bi := cost_pair (mapParam ea eb) ((mapIndex ea eb).pair (mapGet ea eb d)) (i,x)
  change unaryToBits.cost i ≤ U*r at ui
  change (listGet eb d).cost (i,x.2) ≤ G*(4^9*r) at gi
  change (mapEnv ea eb).cost (i,x) ≤ _ at ei
  rw [Nat.mul_left_comm G (4^9) r] at gi
  change (mapIndex ea eb).cost (i,x) ≤ unaryToBits.cost i+(4*(unaryCode i).length+2)+_ at ci
  change (mapParam ea eb).cost (i,x) ≤ (first ea (listCode eb)).cost x+
    (4*(mapEnvCode ea eb x).length+2)+_ at ca
  change (mapList ea eb).cost (i,x) ≤ (second ea (listCode eb)).cost x+
    (4*(mapEnvCode ea eb x).length+2)+_ at cl
  change (mapGet ea eb d).cost (i,x) ≤ (listGet eb d).cost (i,x.2)+
    (4*(prodCode Nat.bits (listCode eb) (i,x.2)).length+2)+_ at cg
  change (first ea (listCode eb)).cost x ≤ 16*s at ax
  change (second ea (listCode eb)).cost x ≤ 64*s at lx
  change (mapArg ea eb d).cost (i,x) ≤ _ at b
  change (mapIdxArg ea eb d).cost (i,x) ≤ _ at bi
  change (mapArg ea eb d).cost (i,x) ≤ K*r ∧ (mapIdxArg ea eb d).cost (i,x) ≤ K*r
  have hr : 1 ≤ r := hs.trans_le sr
  have henv' : (mapEnvCode ea eb x).length+1 = s := rfl
  simp only [unaryCode,List.length_replicate] at ci
  simp only [K,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul] at *
  norm_num at gi ⊢
  omega

theorem map_input_bounds (d : B) : ∃ K : ℕ, ∀ x : A × List B,
    (mapInput ea eb d).cost x ≤ K*((mapEnvCode ea eb x).length+1)^2 := by
  let U := (NativeAIG.Emission.listUnaryLength eb d).bound.eval 1
  refine ⟨10^12*(U+1),fun x => ?_⟩
  let s := (mapEnvCode ea eb x).length+1
  have hl : (listCode eb x.2).length+1 ≤ s := by simp only [s,mapEnvCode,prodCode,pairBits_length]; omega
  have su : s ≤ s^2 := by simpa only [pow_one] using
    (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (show 1 ≤ 2 by decide))
  have hu := (cost_listUnaryLength eb d x.2).trans
    (Nat.mul_le_mul_left U (Nat.pow_le_pow_left hl 2))
  have hp := cost_second ea (listCode eb) x
  have hc := cost_comp (NativeAIG.Emission.listUnaryLength eb d) (second ea (listCode eb)) x
  have hi := cost_identity (mapEnvCode ea eb) x
  have h := cost_pair ((NativeAIG.Emission.listUnaryLength eb d).comp (second ea (listCode eb)))
    (identity (mapEnvCode ea eb)) x
  change (mapInput ea eb d).cost x ≤ 10^9*(_+_+(mapEnvCode ea eb x).length+1) at h
  change (second ea (listCode eb)).cost x ≤ 64*s at hp
  change _ ≤ (NativeAIG.Emission.listUnaryLength eb d).cost x.2+(4*(listCode eb x.2).length+2)+_ at hc
  change (mapInput ea eb d).cost x ≤ 10^12*(U+1)*s^2
  have hs : 0 < s := Nat.zero_lt_succ _
  have hs' : (mapEnvCode ea eb x).length+1=s := rfl
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul]
  norm_num
  omega

/-- The tabulation wrapper charges the current argument preparation, the selected
child and the encoded table prefix. The constant depends only on the fixed
preparation code, result encoder and fallback value. -/
theorem map_finish {D : Type} {ed : D → List Bool} {et : T → List Bool}
    {select : ℕ × (A × List B) → D} (arg : Procedure (prodCode unaryCode (mapEnvCode ea eb)) ed select)
    (d : B) (e : T) (H : ℕ)
    (hw : ∀ x : A × List B, ∀ i < x.2.length, (ed (select (i,x))).length ≤ 8*((mapEnvCode ea eb x).length+1))
    (hc : ∀ x : A × List B, ∀ i < x.2.length, arg.cost (i,x) ≤ H*((mapEnvCode ea eb x).length+1)^9) :
    ∃ K : ℕ, ∀ {f : D → T} (p : Procedure ed et f) (x : A × List B) {L C : ℕ},
    (∀ i < x.2.length, (et (f (select (i,x)))).length ≤ L) →
    (∀ i < x.2.length, p.cost (select (i,x)) ≤ C) →
    ((tabulate (f:=fun x i => f (select (i,x))) e (p.comp arg)).comp (mapInput ea eb d)).cost x ≤
      K*(x.2.length+1)*(C+((mapEnvCode ea eb x).length+1)^9+
        (tabSpan (mapEnvCode ea eb) x.2.length x L)^2+1) := by
  obtain ⟨I,hI⟩ := map_input_bounds ea eb d
  let M := 10^75*((listReverse et e).bound.eval 1+1)
  refine ⟨M*(H+35)+I+20,?_⟩
  intro f p x L C hL hC
  let s := (mapEnvCode ea eb x).length+1
  let n := x.2.length
  let span := tabSpan (mapEnvCode ea eb) n x L
  let V := C+s^9+span^2+1
  have hs : 0 < s := Nat.zero_lt_succ _
  have hsr : s ≤ s^9 := by simpa only [pow_one] using (Nat.pow_le_pow_right hs (show 1 ≤ 9 by decide))
  have hs2 : s^2 ≤ s^9 := Nat.pow_le_pow_right hs (by decide)
  have hn : n ≤ s := by
    have := list_length_le_code eb x.2
    simp only [n,s,mapEnvCode,prodCode,pairBits_length]; omega
  have hword : (prodCode unaryCode (mapEnvCode ea eb) (n,x)).length ≤ 4*s := by
    simp only [prodCode,pairBits_length,unaryCode,List.length_replicate]
    simp only [s,mapEnvCode,prodCode,pairBits_length] at hn ⊢; omega
  have hstep (i : ℕ) (hi : i < n) : (p.comp arg).cost (i,x) ≤ (H+34)*s^9+C := by
    have hp := cost_comp p arg (i,x)
    have hw' := hw x i hi
    have hc' := hc x i hi
    have hv := hC i hi
    change (ed (select (i,x))).length ≤ 8*s at hw'
    change arg.cost (i,x) ≤ H*s^9 at hc'
    rw [Nat.add_mul]
    omega
  have htab := cost_tabulate (f:=fun x i => f (select (i,x))) e (p.comp arg) n x hL hstep
  have hspan : (H+34)*s^9+C+span^2+1 ≤ (H+35)*V := by
    have hmono := Nat.mul_le_mul_left (H+34) (show s^9 ≤ V by dsimp [V]; omega)
    have hrest : C+span^2+1 ≤ V := by dsimp [V]; omega
    rw [show (H+35)*V=(H+34)*V+V by ring]
    omega
  have hb := htab.trans (Nat.mul_le_mul_left (M*(n+1)) hspan)
  let tab := tabulate (f:=fun x i => f (select (i,x))) e (p.comp arg)
  change tab.cost (n,x) ≤ M*(n+1)*((H+35)*V) at hb
  rw [show M*(n+1)*((H+35)*V)=(M*(H+35))*((n+1)*V) by ring] at hb
  have horig := cost_comp tab (mapInput ea eb d) x
  change (tab.comp (mapInput ea eb d)).cost x ≤ tab.cost (n,x)+
    (4*(prodCode unaryCode (mapEnvCode ea eb) (n,x)).length+2)+(mapInput ea eb d).cost x at horig
  have hVi : V ≤ (n+1)*V := by simpa using (Nat.mul_le_mul_right V (show 1 ≤ n+1 by omega))
  have hrV : s^9 ≤ V := by dsimp [V]; omega
  have him := (hI x).trans (Nat.mul_le_mul_left I ((hs2.trans hrV).trans hVi))
  change (tab.comp (mapInput ea eb d)).cost x ≤ (M*(H+35)+I+20)*(n+1)*V
  let Z := (n+1)*V
  rw [Nat.mul_assoc]
  change _ ≤ (M*(H+35)+I+20)*Z
  rw [Nat.add_mul (M*(H+35)+I) 20 Z, Nat.add_mul (M*(H+35)) I Z]
  change tab.cost (n,x) ≤ (M*(H+35))*Z at hb
  change (mapInput ea eb d).cost x ≤ I*Z at him
  change V ≤ Z at hVi
  omega

/-- Mapping a list with a common environment invokes the child once on each
actual list entry. A ninth power bounds indexed argument preparation, and a
quadratic term bounds manipulation of the partially constructed output table. -/
theorem cost_listMapWith (et : T → List Bool) (d : B) (e : T) :
    ∃ K : ℕ, ∀ {f : A → B → T} (p : Procedure (prodCode ea eb) et (fun y => f y.1 y.2))
      (x : A × List B) {L C : ℕ},
      (∀ b ∈ x.2, (et (f x.1 b)).length ≤ L) → (∀ b ∈ x.2, p.cost (x.1,b) ≤ C) →
      (listMapWith d e p).cost x ≤ K*(x.2.length+1)*
        (C+((prodCode ea (listCode eb) x).length+1)^9+
          (tabSpan (prodCode ea (listCode eb)) x.2.length x L)^2+1) := by
  obtain ⟨H,hH⟩ := map_arg_bounds ea eb d
  have hmem (x : A × List B) (i : ℕ) (hi : i < x.2.length) : (x.2.drop i).headD d ∈ x.2 := by
    rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem hi
  obtain ⟨K,hK⟩ := map_finish ea eb (et:=et) (mapArg ea eb d) d e H (by
    intro x i hi
    have := code_le_of_mem eb (hmem x i hi)
    change (prodCode ea eb (x.1,(x.2.drop i).headD d)).length ≤ _
    simp only [mapEnvCode,prodCode,pairBits_length]
    omega) (fun x i hi => (hH x i hi).1)
  refine ⟨K,?_⟩
  intro f p x L C hL hC
  unfold listMapWith
  rw [cost_congrFun]
  exact hK p x (fun i hi => hL _ (hmem x i hi)) (fun i hi => hC _ (hmem x i hi))

/-- The indexed list-map compiler passes the true binary position and the
corresponding encoded element to its child on each visited position. -/
theorem cost_listMapIdxWith (et : T → List Bool) (d : B) (e : T) :
    ∃ K : ℕ, ∀ {f : A → ℕ → B → T}
      (p : Procedure (prodCode ea (prodCode Nat.bits eb)) et (fun y => f y.1 y.2.1 y.2.2))
      (x : A × List B) {L C : ℕ},
      (∀ i : Fin x.2.length, (et (f x.1 i x.2[i])).length ≤ L) →
      (∀ i : Fin x.2.length, p.cost (x.1,i.val,x.2[i]) ≤ C) →
      (listMapIdxWith d e p).cost x ≤ K*(x.2.length+1)*
        (C+((prodCode ea (listCode eb) x).length+1)^9+
          (tabSpan (prodCode ea (listCode eb)) x.2.length x L)^2+1) := by
  obtain ⟨H,hH⟩ := map_arg_bounds ea eb d
  have hentry (x : A × List B) (i : ℕ) (hi : i < x.2.length) : (x.2.drop i).headD d = x.2[i] := by
    rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem hi,Option.getD_some]
  obtain ⟨K,hK⟩ := map_finish ea eb (et:=et) (mapIdxArg ea eb d) d e H (by
    intro x i hi
    have h := code_le_of_mem eb (List.getElem_mem hi)
    have hb : i.bits.length ≤ i := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    have hn := list_length_le_code eb x.2
    change (prodCode ea (prodCode Nat.bits eb) (x.1,i,(x.2.drop i).headD d)).length ≤ _
    rw [hentry x i hi]
    simp only [mapEnvCode,prodCode,pairBits_length]
    omega) (fun x i hi => (hH x i hi).2)
  refine ⟨K,?_⟩
  intro f p x L C hL hC
  unfold listMapIdxWith
  rw [cost_congrFun]
  apply hK p x
  · intro i hi
    change (et (f x.1 i ((x.2.drop i).headD d))).length ≤ L
    rw [hentry x i hi]
    exact hL ⟨i,hi⟩
  · intro i hi
    change p.cost (x.1,i,(x.2.drop i).headD d) ≤ _
    rw [hentry x i hi]
    exact hC ⟨i,hi⟩

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  cost_listMapWith
  cost_listMapIdxWith)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI.Computability.BorderVNP.CellEmitListCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B : Type} {ea : A → List Bool} {eb : B → List Bool}

def mapWork (x : A) (rows : List B) (C L : ℕ) :=
  C+((prodCode ea (listCode eb) (x,rows)).length+1)^9+
    (tabSpan (prodCode ea (listCode eb)) rows.length (x,rows) L)^2+1

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellEmitBoxes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- Stored field encodings for the three sections of a sparse directory. -/
abbrev boxesCode := listCode (listCode Typed.factor)
/-- Stored list of public records. -/
abbrev recordsCode := listCode Typed.record
/-- Stored reported subtotal bit addresses. -/
abbrev reportsCode := listCode Typed.naturals

/-- Recover the table directory from the complete typed packet. -/
noncomputable def getBoxes : Procedure Typed.directory boxesCode Directory.boxes :=
  (Procedure.first boxesCode (prodCode recordsCode reportsCode)).precompose
    (fun D : Directory => (D.boxes,D.records,D.reportedCounts))

/-- Recover the public record list. -/
noncomputable def getRecords : Procedure Typed.directory recordsCode Directory.records :=
  ((Procedure.first recordsCode reportsCode).comp (Procedure.second boxesCode (prodCode recordsCode reportsCode))).precompose
    (fun D : Directory => (D.boxes,D.records,D.reportedCounts))

/-- Recover the report vector. -/
noncomputable def getReports : Procedure Typed.directory reportsCode Directory.reportedCounts :=
  ((Procedure.second recordsCode reportsCode).comp (Procedure.second boxesCode (prodCode recordsCode reportsCode))).precompose
    (fun D : Directory => (D.boxes,D.records,D.reportedCounts))

/-- Identifier, base, multiplicity and stride of a site-box reference. -/
abbrev Ref := ℕ × ℕ × ℕ × ℕ

/-- Encoding of a public box reference. -/
abbrev refCode := prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits Nat.bits))

/-- A box reference or the empty list for another row kind. -/
def refOf : Record → List Ref
  | .box id base c stride => [(id,base,c,stride)]
  | _ => []

/-- A tagged native dispatcher extracts public box rows in order. -/
noncomputable def getRef : Procedure Typed.record (listCode refCode) refOf := by
  let once : Procedure refCode (listCode refCode) (fun x => [x]) :=
    (Procedure.listCons refCode).comp ((Procedure.identity refCode).pair (Procedure.constant _ _ []))
  let zero := prodCode Nat.bits (prodCode Nat.bits Typed.port)
  let equal := prodCode Nat.bits (prodCode Nat.bits (prodCode Typed.port Typed.port))
  let profile := prodCode Nat.bits (prodCode Typed.port (prodCode Nat.bits (prodCode Typed.naturals (listCode Typed.route))))
  let get := Procedure.casesSum (Procedure.constant zero (listCode refCode) ([] : List Ref))
    (Procedure.casesSum (Procedure.constant equal (listCode refCode) [])
      (Procedure.casesSum once (Procedure.constant profile (listCode refCode) [])))
  exact (get.precompose Typed.recordFields).congrFun (by intro r; cases r <;> rfl)

/-- Physical computation of the complete compact reference sequence. -/
noncomputable def getRefs : Procedure Typed.directory (listCode refCode) (fun D => D.records.flatMap refOf) :=
  ((Procedure.listFlatten refCode (0,0,0,0)).comp ((Procedure.listMap (.box 0 0 0 0) [] getRef).comp getRecords)).congrFun
    (fun _ => List.flatMap_def.symm)

/-- Internal encoding of one resolved box, preserving a single copy of its factor list. -/
def blockCode (b : BoxBlock) := prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits (listCode Typed.factor)))
  (b.base,b.copies,b.stride,b.factors)

def resolve (boxes : List (List Factor)) (r : Ref) : BoxBlock :=
  ⟨r.2.1,r.2.2.1,r.2.2.2,boxes.getD r.1 []⟩

theorem drop_headD {α : Type} (xs : List α) (i : ℕ) (d : α) :
    (xs.drop i).headD d = xs.getD i d := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih => cases i with
    | zero => rfl
    | succ i => exact ih i

noncomputable def resolveP :
    Procedure (prodCode boxesCode refCode) blockCode (fun x => resolve x.1 x.2) := by
  let boxes := Procedure.first boxesCode refCode
  let r := Procedure.second boxesCode refCode
  let id := (Procedure.first Nat.bits _).comp r
  let args := (Procedure.second Nat.bits _).comp r
  let base := (Procedure.first Nat.bits _).comp args
  let rest := (Procedure.second Nat.bits _).comp args
  let copies := (Procedure.first Nat.bits Nat.bits).comp rest
  let stride := (Procedure.second Nat.bits Nat.bits).comp rest
  let factors := (Procedure.listGet (listCode Typed.factor) []).comp (id.pair boxes)
  exact (base.pair (copies.pair (stride.pair factors))).result (by
    rintro ⟨tables,r⟩
    change prodCode _ _ (r.2.1,r.2.2.1,r.2.2.2,(tables.drop r.1).headD []) = _
    rw [drop_headD]
    rfl)

theorem blocks_eq (D : Directory) :
    (D.records.flatMap refOf).map (resolve D.boxes) = D.blocks := by
  rcases D with ⟨boxes,rs,counts⟩
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp [Directory.blocks,refOf,resolve] at ih ⊢ <;> exact ih

/-- The real stack compiler performs every private table lookup needed for the
compact repeated-site scan, even when several public references name one site. -/
noncomputable def getBlocks : Procedure Typed.directory (listCode blockCode) Directory.blocks :=
  (((Procedure.listMapWith (0,0,0,0) ⟨0,0,0,[]⟩ resolveP).comp (getBoxes.pair getRefs))).congrFun blocks_eq

/-- Read each of the four encoded fields of a resolved box. -/
def blockFields (b : BoxBlock) := (b.base,b.copies,b.stride,b.factors)

/-- Native access to a resolved base address. -/
noncomputable def blockBase : Procedure blockCode Nat.bits BoxBlock.base :=
  (Procedure.first Nat.bits _).precompose blockFields

/-- Native access to the repeated box multiplicity. -/
noncomputable def blockCopies : Procedure blockCode Nat.bits BoxBlock.copies :=
  ((Procedure.first Nat.bits _).comp (Procedure.second Nat.bits _)).precompose blockFields

/-- Native access to the stride between copies. -/
noncomputable def blockStride : Procedure blockCode Nat.bits BoxBlock.stride :=
  ((Procedure.first Nat.bits _).comp ((Procedure.second Nat.bits _).comp (Procedure.second Nat.bits _))).precompose blockFields

/-- Access the actual one-copy table descriptions. -/
noncomputable def blockFactors : Procedure blockCode (listCode Typed.factor) BoxBlock.factors :=
  ((Procedure.second Nat.bits _).comp ((Procedure.second Nat.bits _).comp (Procedure.second Nat.bits _))).precompose blockFields

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellEmitBoxCounts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- Number of original factor occurrences at one resolved box descriptor. -/
noncomputable def blockMultiplicity : Procedure blockCode Nat.bits (fun b => b.copies * b.factors.length) :=
  Procedure.binaryMul.comp (blockCopies.pair ((Procedure.listLength Typed.factor (.truth [] [])).comp blockFactors))

noncomputable def oneWeight :
    Procedure (prodCode emptyCode blockCode) Nat.bits
      (fun x : Unit × BoxBlock => x.2.copies*x.2.factors.length) :=
  blockMultiplicity.comp (Procedure.second emptyCode blockCode)

noncomputable def weights : Procedure Typed.directory Typed.naturals
    (fun d => d.blocks.map fun b => b.copies*b.factors.length) :=
  (Procedure.listMapWith (f := fun (_ : Unit) (b : BoxBlock) => b.copies*b.factors.length)
    (⟨0,0,0,[]⟩ : BoxBlock) 0 oneWeight).comp
    ((Procedure.constant Typed.directory emptyCode ()).pair getBlocks)

theorem fold_sum (xs : List ℕ) (n : ℕ) :
    xs.foldl (fun acc x => x+acc) n = xs.sum+n := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

theorem sum_length (xs : List ℕ) (n : ℕ) :
    (xs.sum+n).bits.length ≤ (listCode Nat.bits xs).length+n.bits.length := by
  induction xs generalizing n with
  | nil => simp [listCode]
  | cons x xs ih =>
    have h := ih (x+n)
    have hx := bits_length_add x n
    rw [listCode_length_cons]
    simpa only [List.sum_cons, Nat.add_right_comm x xs.sum n, Nat.add_comm (x+n) xs.sum] using
      (show (xs.sum+(x+n)).bits.length ≤ 2*x.bits.length+2+(listCode Nat.bits xs).length+n.bits.length by omega)

noncomputable def sumBinary : Procedure Typed.naturals Nat.bits List.sum := by
  let fold := Procedure.foldList 0 Procedure.binaryAdd Polynomial.X (by
    intro xs n i
    change ((xs.take i).foldl (fun acc x => x+acc) n).bits.length ≤ _
    rw [fold_sum,Polynomial.eval_X]
    exact (sum_length _ _).trans (Nat.add_le_add_right (listCode_length_take_le Nat.bits i xs) _))
  exact (fold.comp ((Procedure.identity Typed.naturals).pair (Procedure.constant _ Nat.bits 0))).congrFun
    (fun xs => by change xs.foldl _ 0 = _; rw [fold_sum,Nat.add_zero])

/-- The actual typed packet computes the total visit count without expanding any site copy. -/
noncomputable def getVisitCount : Procedure Typed.directory Nat.bits Directory.visitCount :=
  sumBinary.comp weights

noncomputable def takeWeights : Procedure (prodCode Typed.naturals Nat.bits) Typed.naturals
    (fun x => x.1.take x.2) := by
  let xs := Procedure.first Typed.naturals Nat.bits
  let i := Procedure.second Typed.naturals Nat.bits
  let n := (Procedure.listLength Nat.bits 0).comp xs
  let left := Procedure.binarySub.comp (n.pair i)
  let rev := Procedure.listReverse Nat.bits 0
  let keep := (Procedure.listDrop Nat.bits).comp (left.pair (rev.comp xs))
  apply (rev.comp keep).congrFun
  rintro ⟨l,j⟩
  change (l.reverse.drop (l.length-j)).reverse = l.take j
  rw [← List.rdrop_eq_reverse_drop_reverse, List.rdrop]
  by_cases h : j ≤ l.length
  · rw [Nat.sub_sub_self h]
  · rw [Nat.sub_eq_zero_of_le (by omega : l.length ≤ j),Nat.sub_zero,
      List.take_length,List.take_of_length_le (by omega)]

/-- Original global row number of the first factor in the indexed box. The input box index
may exceed the number of descriptors, in which case the full prefix sum is returned. -/
noncomputable def getBlockStart : Procedure (prodCode Typed.directory Nat.bits) Nat.bits
    (fun x => ((x.1.blocks.take x.2).map (fun b => b.copies*b.factors.length)).sum) := by
  let w := weights.comp (Procedure.first Typed.directory Nat.bits)
  let i := Procedure.second Typed.directory Nat.bits
  exact (sumBinary.comp (takeWeights.comp (w.pair i))).congrFun (fun x => by
    change (((x.1.blocks.map _).take x.2).sum) = _
    rw [List.map_take])

end CellSparse.Packet.Emit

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

abbrev natRaw (n : ℕ) : List ℕ := [n]

def natR : TypedReader natRaw Nat.bits ∅ := scalarReader

theorem wire_pos_cons (n : ℕ) (ns : List ℕ) : 0 < (wire (n::ns)).length := by simp

def portR : TypedReader port Typed.port ∅ := by
  let p := typedPair natR (typedPair natR natR)
  exact typedReserve (typedOn p Typed.portFields (src' := port) (dst' := Typed.port)
    (fun _ => rfl) (fun _ => rfl)) (by simp)

def routeR : TypedReader route Typed.route ∅ := by
  let p := typedPair natR (typedPair natR (typedPair portR portR))
  exact typedReserve (typedOn p Typed.routeFields (src' := route) (dst' := Typed.route)
    (fun _ => rfl) (fun _ => rfl)) (by simp)

abbrev inner : Finset (Fin 3) := {2}
abbrev mid : Finset (Fin 3) := {1,2}

def vectorR : TypedReader vector Typed.naturals inner := by
  let p := typedList 2 (binaryCountRoutine 2) natR (by simp) (fun n => wire_pos_cons n [])
  exact typedOn p id (fun xs => by simp [fieldList,vector]) (fun _ => rfl)

def boolVectorR : TypedReader (fun xs : List Bool => vector (xs.map Bool.toNat)) Typed.booleans inner := by
  let p := typedList 2 (binaryCountRoutine 2) typedBoolean (by simp) (fun b => wire_pos_cons _ [])
  exact typedOn p id (fun xs => by
    simp only [fieldList, vector, List.length_map, List.cons.injEq, true_and, id_eq]
    induction xs with | nil => rfl | cons b bs ih => simp [ih]) (fun _ => rfl)

def factorR : TypedReader factor Typed.factor inner := by
  let a := typedReserve (typedPair vectorR boolVectorR) (L := inner) (by simp)
  let c := typedReserve (typedPair vectorR vectorR) (L := inner) (by simp)
  let d := typedReserve (typedPair natR portR) (L := inner) (by simp)
  exact typedOn (typedTagged4 a a c d) Typed.factorFields
    (fun f => by cases f <;> simp [Typed.factorFields,tagFields,factor,natRaw])
    (fun _ => rfl)

def routesR : TypedReader (fieldList route) (listCode Typed.route) inner :=
  typedList 2 (binaryCountRoutine 2) routeR (by simp) (fun r => wire_pos_cons _ _)

def recordR : TypedReader record Typed.record inner := by
  let a := typedReserve (typedPair natR (typedPair natR portR)) (L := inner) (by simp)
  let b := typedReserve (typedPair natR (typedPair natR (typedPair portR portR))) (L := inner) (by simp)
  let c := typedReserve (typedPair natR (typedPair natR (typedPair natR natR))) (L := inner) (by simp)
  let d := typedReserve (typedPair natR (typedPair portR (typedPair natR (typedPair vectorR routesR))))
    (L := inner) (by simp)
  exact typedOn (typedTagged4 a b c d) Typed.recordFields
    (fun r => by cases r <;> simp [Typed.recordFields,tagFields,record,natRaw,List.append_assoc])
    (fun _ => rfl)

def boxR : TypedReader (fieldList factor) (listCode Typed.factor) mid :=
  typedList 1 (binaryCountRoutine 1) factorR (by decide) (fun f => by cases f <;> exact wire_pos_cons _ _)

def boxesR : TypedReader (fieldList (fieldList factor)) (listCode (listCode Typed.factor)) {0,1,2} :=
  typedList 0 (binaryCountRoutine 0) boxR (by decide) (fun fs => wire_pos_cons _ _)

def recordsR : TypedReader (fieldList record) (listCode Typed.record) mid :=
  typedList 1 (binaryCountRoutine 1) recordR (by decide) (fun r => by cases r <;> exact wire_pos_cons _ _)

def reportsR : TypedReader (fieldList vector) (listCode Typed.naturals) mid :=
  typedList 1 (binaryCountRoutine 1) vectorR (by decide) (fun ws => wire_pos_cons _ _)

def directoryFields (d : Directory) :=
  fieldList (fieldList factor) d.boxes ++ fieldList record d.records ++ fieldList vector d.reportedCounts

def directoryR : TypedReader directoryFields Typed.directory Finset.univ := by
  let p := typedPair boxesR (typedPair recordsR reportsR)
  exact typedReserve (typedOn p (fun d : Directory => (d.boxes,d.records,d.reportedCounts))
    (src' := directoryFields) (dst' := Typed.directory) (fun _ => by simp [directoryFields,List.append_assoc]) (fun _ => rfl))
    (Finset.subset_univ _)

/-- The full packet is read in its literal word order. The output is the canonical typed pair
of private-wire count and directory; all temporary counters are clear after the last field. -/
def packetReader : TypedReader (fun x : ℕ × Directory => words x.2 x.1) Typed.input Finset.univ :=
  typedReserve (typedOn (typedPair natR directoryR) id (src' := fun x : ℕ × Directory => words x.2 x.1)
    (dst' := Typed.input) (fun x => by simp [directoryFields,words,natRaw,List.append_assoc]) (fun _ => rfl))
    (Finset.subset_univ _)

def physicalReader : Reader (fun x : ℕ × Directory => bits x.2 x.1) Typed.input Finset.univ :=
  (packetReader (fun b => [b])).castCode (fun _ => rfl) (fun _ => by simp)

/-- Explicit quadratic-clock clean-stack decoder, using a single final output reversal. -/
noncomputable def decoder : Procedure (fun x : ℕ × Directory => bits x.2 x.1) Typed.input id where
  K := Register
  finiteK := inferInstance
  decideK := inferInstance
  input := .input
  output := .input
  program := .seq physicalReader.program (reverseMove .output .input)
  bound := Polynomial.C (3*physicalReader.scale+1)*(Polynomial.X+1)^2
  runs x := by
    let src := bits x.2 x.1
    let out := Typed.input x
    let ct : Fin 3 → List Bool := fun _ => []
    obtain ⟨c,hc,hr⟩ := physicalReader.runs x [] [] ct (fun _ _ => rfl)
    simp only [List.append_nil] at hr
    change Runs _ (bank src [] ct) (bank [] out.reverse ct) c at hr
    have hlen := hr.length_le .output
    change out.reverse.length ≤ 0+c at hlen
    simp only [List.length_reverse, Nat.zero_add] at hlen
    have hfinish := reverseMove_runs (Register.output) Register.input (by decide) (bank [] out.reverse ct)
    have h₀ : bank src [] ct = singletonStore Register.input src := by funext k; cases k <;> rfl
    have h₁ : Function.update (Function.update (bank [] out.reverse ct) Register.output []) Register.input
        (out.reverse.reverse ++ []) = singletonStore Register.input out := by
      rw [List.reverse_reverse,List.append_nil]
      funext k; cases k <;> rfl
    change Runs _ _ (Function.update (Function.update (bank [] out.reverse ct) Register.output []) Register.input
      (out.reverse.reverse ++ [])) (2*out.reverse.length+1) at hfinish
    rw [h₁,List.length_reverse] at hfinish
    rw [h₀] at hr
    refine ⟨2*out.length+1+c,?_,Runs.seq hr hfinish⟩
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one]
    change _ ≤ (3*physicalReader.scale+1)*(src.length+1)^2
    change c ≤ physicalReader.scale*(src.length+1)^2 at hc
    have hp := Nat.one_le_pow 2 (src.length+1) (by omega)
    rw [Nat.add_mul, Nat.one_mul,Nat.mul_assoc]
    omega

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProcessorRegions
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateFragment
open FieldStack (AllNext allNext_rename)
variable {Q Γ : Type} {p r k a m g : ℕ} {F : Type*} [Field F] [Fintype F]

def startupRegion {P : TeamOpcode.Program p r k a} : Processor.Label P Q m g → Prop
  | .block (.startup ..) => True
  | .block _ | .close .. | .sort .. | .reject => False
  | _ => True

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProcessorAccepted
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateFragment
open FieldStack (AllNext allNext_rename)

variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {F : Type*} [Field F] [Fintype F]

/-- After its live loop, a processor can only verify its frame and sorting fields. -/
def retired {P : TeamOpcode.Program p r k a} : Processor.Label P Q m g → Prop
  | .block (.finish ..) | .block (.done _) | .block .invalid | .close .. | .sort .. | .reject => True
  | _ => False

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactPacket

open CellMacro CellMacro.Generator CellSparse VPVNP.RAMTape VPVNP.BurstRAM
open RationalHitting.StackLanguage

def translatorPorts : IO → Port
  | .row => scratch | .env => row | .out => env

def generatorPorts : IO → Port
  | .row => env | .env => row | .out => out

/-- A fixed driver splits the packet from its external bank, invokes the private
translator, seeds the signed bytecode and expands the translated sparse directory. -/
noncomputable def driver (translate : Fragment IO) (d h : ℕ) : Fragment IO :=
  ((Fragment.split row scratch).seq ((translate.mount translatorPorts).seq
    (seed.seq ((generate d h).mount generatorPorts)))).hide

/-- Cost before the physical word decoder, final reversal and signed bytecode interpreter. -/
noncomputable def generationCost (d : ℕ) (metadata external : List Bool) (body : Stmt)
    (translatorCost : ℕ) :=
  2*(7*metadata.length+10) + translatorCost + (5*external.length+2) +
    scanCost (jobs (clocks d) d body [])

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATypedDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactPacket

open CellMacro CellMacro.Generator CellSparse CellDispatch VPVNP.BurstRAM
open CompactMachine (CellInput)

/-- Stack work on the typed packet, after substituting the actual private translator time. -/
noncomputable def allowance (w d : ℕ) (c : CellInput) (translatorCost : ℕ) :=
  let D := c.directory
  let k := c.privateWires
  let e := c.external
  let ops := c.stmt.expand []
  3*((CompactFrame.pack w (Packet.input D k e)).length*w) +
    generationCost d (Packet.bits D k) e (D.program k) translatorCost + (2*(stream ops).length+1) + budget ops

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileEmitAddress
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α : Type} {ea : α → List Bool}

/-- Encode one port's affine address from the three supplied binary fields. -/
noncomputable def portAddr {p : α → Port} {i k : α → NatExpr}
    (hp : Procedure ea Typed.port p) (hi : Address ea i) (hk : Address ea k) :
    Address ea (fun x => (p x).expr (i x) (k x)) := by
  let z := ProfileData.portFields.comp hp
  let b := (Procedure.first ..).comp z
  let strides := (Procedure.second ..).comp z
  let c := (Procedure.first ..).comp strides
  let l := (Procedure.second ..).comp strides
  exact addAddr (addAddr (litAddr b) (mulAddr hi (litAddr c))) (mulAddr hk (litAddr l))

/-- Prefix the affine port address by the number of locally allocated private flags. -/
noncomputable def shiftedPortAddr {off : α → ℕ} {p : α → Port} {i k : α → NatExpr}
    (ho : Procedure ea Nat.bits off) (hp : Procedure ea Typed.port p) (hi : Address ea i) (hk : Address ea k) :
    Address ea (fun x => Profile.portExpr (off x) (p x) (i x) (k x)) :=
  addAddr (litAddr ho) (portAddr hp hi hk)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellFactorEmitFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.FactorData

open ExactQuantumFactoring.BitStackProgram

abbrev B := prodCode Typed.naturals Typed.booleans
abbrev N := prodCode Typed.naturals Typed.naturals
abbrev U := prodCode Nat.bits Typed.port

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → Factor}

/-- Four real binary-tag branches retrieve a payload field or return its caller-supplied
default. The computational branch is selected by the typed factor's actual constructor. -/
noncomputable def fold {ba bb : List ℕ × List Bool → β} {bc : List ℕ × List ℕ → β} {bd : ℕ × Port → β}
    (p : Procedure ea Typed.factor f)
    (a : Procedure B eb ba) (b : Procedure B eb bb) (c : Procedure N eb bc) (d : Procedure U eb bd) :
    Procedure ea eb (fun x => Sum.elim ba (Sum.elim bb (Sum.elim bc bd)) (Typed.factorFields (f x))) := by
  let z := (Procedure.casesSum a (Procedure.casesSum b (Procedure.casesSum c d))).precompose Typed.factorFields
  exact z.comp p

/-- Evaluate a truth table on the four constructor tags. -/
def tag (a b c d : Bool) : Factor → Bool
  | .truth .. => a
  | .sign .. => b
  | .gadget .. => c
  | .unary .. => d

/-- Compile a constructor-tag predicate. -/
noncomputable def tagP (a b c d : Bool) (p : Procedure ea Typed.factor f) :
    Procedure ea Procedure.boolCode (fun x => tag a b c d (f x)) :=
  (fold p (Procedure.constant B Procedure.boolCode a) (Procedure.constant B Procedure.boolCode b) (Procedure.constant N Procedure.boolCode c)
    (Procedure.constant U Procedure.boolCode d)).congrFun (fun x => by cases f x <;> rfl)

/-- Wire numbers in a one-copy truth, sign, or gadget table. -/
def wires : Factor → List ℕ
  | .truth ws _ | .sign ws _ | .gadget ws _ => ws
  | .unary .. => []

/-- Retrieve the literal list of wire offsets from the selected constructor. -/
noncomputable def wiresP (p : Procedure ea Typed.factor f) :
    Procedure ea Typed.naturals (fun x => wires (f x)) :=
  (fold p (Procedure.first ..) (Procedure.first ..) (Procedure.first ..) (Procedure.constant U Typed.naturals []))
    |>.congrFun (fun x => by cases f x <;> rfl)

/-- The Boolean rows of a truth or sign table. -/
def boolRows : Factor → List Bool
  | .truth _ bs | .sign _ bs => bs
  | _ => []

/-- Retrieve the Boolean table without converting any row to a field element. -/
noncomputable def boolRowsP (p : Procedure ea Typed.factor f) :
    Procedure ea Typed.booleans (fun x => boolRows (f x)) :=
  (fold p (Procedure.second ..) (Procedure.second ..) (Procedure.constant N Typed.booleans [])
    (Procedure.constant U Typed.booleans [])).congrFun (fun x => by cases f x <;> rfl)

/-- Natural-number identifiers of a gadget table. -/
def ids : Factor → List ℕ
  | .gadget _ is => is
  | _ => []

/-- Retrieve all gadget position identifiers in table order. -/
noncomputable def idsP (p : Procedure ea Typed.factor f) : Procedure ea Typed.naturals (fun x => ids (f x)) :=
  (fold p (Procedure.constant B Typed.naturals []) (Procedure.constant B Typed.naturals [])
    (Procedure.second ..) (Procedure.constant U Typed.naturals [])).congrFun (fun x => by cases f x <;> rfl)

/-- The unary wire offset and reported use-bit port. -/
def unaryFields : Factor → ℕ × Port
  | .unary n p => (n,p)
  | _ => (0,⟨0,0,0⟩)

/-- Retrieve the two fields of the unary-use constructor. -/
noncomputable def unaryP (p : Procedure ea Typed.factor f) : Procedure ea U (fun x => unaryFields (f x)) :=
  (fold p (Procedure.constant B U (0,⟨0,0,0⟩)) (Procedure.constant B U (0,⟨0,0,0⟩))
    (Procedure.constant N U (0,⟨0,0,0⟩)) (Procedure.identity U)).congrFun (fun x => by cases f x <;> rfl)

/-- Physically recompute a shifted literal port base and preserve its two encoded strides. -/
noncomputable def shiftPort {aux : α → ℕ} {p : α → Port}
    (ha : Procedure ea Nat.bits aux) (hp : Procedure ea Typed.port p) :
    Procedure ea Typed.port (fun x => (p x).shift (aux x)) := by
  let v := ProfileData.portFields.comp hp
  let first := (Procedure.first ..).comp v
  let rest := (Procedure.second ..).comp v
  exact ((Procedure.binaryAdd.comp (ha.pair first)).pair rest).result (fun _ => rfl)

end CellSparse.Packet.Emit.FactorData

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellTableTermEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure (boolCode)

variable {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}

/-- Supply a binary ordinal and fetch the named entry from its original typed list. -/
noncomputable def withEntry (b : β) {items : α → List β}
    (hl : Procedure ea (listCode eb) items) :
    Procedure (prodCode ea Nat.bits) (prodCode ea eb)
      (fun x => (x.1, ((items x.1).drop x.2).headD b)) := by
  let env := Procedure.first ea Nat.bits
  let i := Procedure.second ea Nat.bits
  exact env.pair ((Procedure.listGet eb b).comp (i.pair (hl.comp env)))

/-- Emit a disjunction over the entries of an explicitly supplied typed list. -/
noncomputable def anyList (b : β) {items : α → List β} {t : α → β → Term}
    (hl : Procedure ea (listCode eb) items)
    (ht : Boolean (prodCode ea eb) (fun z => t z.1 z.2)) :
    Boolean ea (fun x => Term.any ((items x).map (t x))) := by
  let q := anyRange (t := fun x i => t x (((items x).drop i).headD b))
    ((NativeAIG.Emission.listUnaryLength eb b).comp hl) (preBool ht (withEntry b hl))
  exact q.congrFun (fun x => congrArg (fun l => CellMacro.Generator.serialized 8
    ((Term.any) l |>.emit x.2)) (map_range_getD (items x.1) b (t x.1)))

/-- Emit a test of a little-endian word whose addresses are given by explicit
wire entries, in their actual list order. -/
noncomputable def wordIsList (b : β) {items : α → List β} {a : α → β → NatExpr} {j : α → ℕ}
    (hl : Procedure ea (listCode eb) items) (hj : Procedure ea Nat.bits j)
    (ha : Address (prodCode ea eb) (fun z => a z.1 z.2)) :
    Boolean ea (fun x => wordIs ((items x).map (a x)) (j x)) := by
  let q := wordIsRange (a := fun x i => a x (((items x).drop i).headD b))
    ((NativeAIG.Emission.listUnaryLength eb b).comp hl) hj (preAddr ha (withEntry b hl))
  exact q.congrFun (fun x => congrArg (fun l => CellMacro.Generator.serialized 8
    ((fun l => wordIs l (j x.1)) l |>.emit x.2)) (map_range_getD (items x.1) b (a x.1)))

def selected {γ : Type} (test : γ → Bool) (rows : List γ) : List ℕ :=
  rows.zipIdx.filterMap fun r => if test r.1 then some r.2 else none

theorem selected_eq (test : γ → Bool) (rows : List γ) :
    (rows.mapIdx (fun i v => if test v then [i] else [])).flatten = selected test rows := by
  rw [List.mapIdx_eq_zipIdx_map,selected,List.filterMap_eq_flatMap_toList,List.flatMap_def]
  congr 1
  apply List.map_congr_left
  rintro ⟨v,i⟩ _
  change (if test v then [i] else []) = (if test v then some i else none).toList
  cases test v <;> rfl

noncomputable def selectedRows (c : γ) {rows : α → List γ} {test : α → γ → Bool}
    (hr : Procedure ea (listCode ec) rows)
    (ht : Procedure (prodCode ea ec) boolCode (fun z => test z.1 z.2)) :
    Procedure ea (listCode Nat.bits) (fun x => selected (test x) (rows x)) := by
  let context := prodCode ea (prodCode Nat.bits ec)
  let arg := Procedure.first ea (prodCode Nat.bits ec)
  let entry := Procedure.second ea (prodCode Nat.bits ec)
  let i := (Procedure.first Nat.bits ec).comp entry
  let v := (Procedure.second Nat.bits ec).comp entry
  let nil := Procedure.constant context (listCode Nat.bits) []
  let one := (Procedure.listCons Nat.bits).comp (i.pair nil)
  let item := Procedure.conditional (ht.comp (arg.pair v)) one nil
  let chunks := (Procedure.listMapIdxWith (f := fun x i v => if test x v then [i] else [])
    c [] item).comp ((Procedure.identity ea).pair hr)
  exact ((Procedure.listFlatten Nat.bits 0).comp chunks).congrFun
    (fun x => selected_eq (test x) (rows x))

/-- Print the source's complete row test, including its original row numbers,
filter predicate, binary word comparison, and left-to-right retained order. -/
noncomputable def rowTestList (defaultWire : β) (defaultRow : γ)
    {ws : α → List β} {rs : α → List γ} {addr : α → β → NatExpr} {test : α → γ → Bool}
    (hw : Procedure ea (listCode eb) ws) (hr : Procedure ea (listCode ec) rs)
    (ha : Address (prodCode ea eb) (fun z => addr z.1 z.2))
    (ht : Procedure (prodCode ea ec) boolCode (fun z => test z.1 z.2)) :
    Boolean ea (fun x => rowTest ((ws x).map (addr x)) (test x) (rs x)) := by
  let env := Procedure.first ea Nat.bits
  let j := Procedure.second ea Nat.bits
  let data := Procedure.first (prodCode ea Nat.bits) eb
  let wire := Procedure.second (prodCode ea Nat.bits) eb
  let lanes := preAddr ha ((env.comp data).pair wire)
  let testRow := wordIsList (a := fun (x : α × ℕ) b => addr x.1 b) defaultWire (hw.comp env) j lanes
  let code := anyList (t := fun (x : α) j => wordIs ((ws x).map (addr x)) j)
    0 (selectedRows defaultRow hr ht) testRow
  refine code.congrFun ?_
  intro x
  apply congrArg (fun ts => CellMacro.Generator.serialized 8 ((Term.any ts).emit x.2))
  rw [selected, List.map_filterMap]
  apply congrArg (fun f => (rs x.1).zipIdx.filterMap f)
  funext r
  cases test x.1 r.1 <;> rfl

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellFactorEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α γ : Type} {ea : α → List Bool} {ec : γ → List Bool}

noncomputable def ifBool {test : α → Bool} {yes no : α → Term}
    (ht : Procedure ea Procedure.boolCode test) (hy : Boolean ea yes) (hn : Boolean ea no) :
    Boolean ea (fun x => if test x then yes x else no x) := by
  let c := ht.comp (Procedure.first ea Nat.bits)
  exact (Procedure.conditional c hy hn).congrFun (fun x => by
    cases h : test x.1 <;> simp [h])

noncomputable def rowsBool (d : γ) {off : α → NatExpr} {ws : α → List ℕ}
    {rs : α → List γ} {test : α → γ → Bool}
    (ho : Address ea off) (hw : Procedure ea Typed.naturals ws) (hr : Procedure ea (listCode ec) rs)
    (ht : Procedure (prodCode ea ec) Procedure.boolCode (fun z => test z.1 z.2)) :
    Boolean ea (fun x => rowTest (tableWires (off x) (ws x)) (test x) (rs x)) := by
  let a := addAddr (preAddr ho (Procedure.first ea Nat.bits)) (litAddr (Procedure.second ea Nat.bits))
  exact rowTestList 0 d hw hr a ht

noncomputable def unaryPass {aux : α → ℕ} {f : α → Factor} {off copy : α → NatExpr}
    (ha : Procedure ea Nat.bits aux) (hf : Procedure ea Typed.factor f) (ho : Address ea off) (hc : Address ea copy) :
    Boolean ea (fun x =>
      (Term.wire (.add (off x) (.lit (FactorData.unaryFields (f x)).1))).equal
        (.wire (((FactorData.unaryFields (f x)).2.shift (aux x)).expr (copy x) (.lit 0)))) := by
  let u := FactorData.unaryP hf
  let n := (Procedure.first ..).comp u
  let p := FactorData.shiftPort ha ((Procedure.second ..).comp u)
  exact equalBool (wireBool (addAddr ho (litAddr n))) (wireBool (portAddr p hc (constAddr ea (.lit 0))))

/-- Print the presence/Boolean test of an actual table or shifted unary port. -/
noncomputable def factorPassBool {aux : α → ℕ} {f : α → Factor} {off copy : α → NatExpr}
    (ha : Procedure ea Nat.bits aux) (hf : Procedure ea Typed.factor f)
    (ho : Address ea off) (hc : Address ea copy) :
    Boolean ea (fun x => factorPass (off x) (copy x) ((f x).shift (aux x))) := by
  let ws := FactorData.wiresP hf
  let bs := FactorData.boolRowsP hf
  let ids := FactorData.idsP hf
  let truth := rowsBool (test := fun _ => (id : Bool → Bool)) false ho ws bs (Procedure.second ..)
  let signed := rowsBool (test := fun _ _ => true) false ho ws bs (Procedure.constant _ _ true)
  let gadget := rowsBool (test := fun _ _ => true) 0 ho ws ids (Procedure.constant _ _ true)
  let p := ifBool (FactorData.tagP true false false false hf) truth
    (ifBool (FactorData.tagP false true false false hf) signed
      (ifBool (FactorData.tagP false false true false hf) gadget (unaryPass ha hf ho hc)))
  exact p.congrFun (fun x => by cases h : f x.1 <;>
    simp only [h,FactorData.tag,FactorData.wires,FactorData.boolRows,FactorData.ids,FactorData.unaryFields,
      Factor.shift,factorPass,ite_true,ite_false,Bool.false_eq_true])

/-- Print the sign-toggle expression of the actual selected factor constructor. -/
noncomputable def factorSignBool {aux : α → ℕ} {f : α → Factor} {off : α → NatExpr}
    (hf : Procedure ea Typed.factor f) (ho : Address ea off) :
    Boolean ea (fun x => factorSign (off x) ((f x).shift (aux x))) := by
  let t := rowsBool (test := fun _ => (id : Bool → Bool)) false ho (FactorData.wiresP hf) (FactorData.boolRowsP hf)
    (Procedure.second ..)
  let p := ifBool (FactorData.tagP false true false false hf) t (constBool ea (.lit false))
  exact p.congrFun (fun x => by cases h : f x.1 <;> simp [h,FactorData.tag,FactorData.wires,
    FactorData.boolRows,Factor.shift,factorSign])

/-- Print the full signed table-factor instruction in its relocated private assignment bank. -/
noncomputable def factorBodyStmt {aux : α → ℕ} {f : α → Factor} {idx off copy : α → NatExpr}
    (ha : Procedure ea Nat.bits aux) (hf : Procedure ea Typed.factor f)
    (ho : Address ea off) (hc : Address ea copy) :
    Statement ea (fun x => factorBody (aux x) (f x) (idx x) (off x) (copy x)) := by
  let physical := addAddr (litAddr ha) ho
  exact seqStmt (guardBool (factorPassBool ha hf physical hc)) (signBool (factorSignBool (aux := aux) hf physical))

/-- Physically emit the range guard including comparison of each selected ID against the report length. -/
noncomputable def rangeBodyStmt {limit : α → ℕ} {f : α → Factor} {off : α → NatExpr}
    (hl : Procedure ea Nat.bits limit) (hf : Procedure ea Typed.factor f) (ho : Address ea off) :
    Statement ea (fun x => (rangeTerm (limit x) (off x) (f x)).guard) := by
  let test := Procedure.binaryLe.comp ((hl.comp (Procedure.first ea Nat.bits)).pair (Procedure.second ea Nat.bits))
  let t := rowsBool (test := fun x v => decide (limit x ≤ v)) 0 ho (FactorData.wiresP hf) (FactorData.idsP hf) test
  let p := ifBool (FactorData.tagP false false true false hf) (notBool t) (constBool ea (.lit true))
  apply guardBool
  exact p.congrFun (fun x => by cases h : f x.1 <;> simp [h,FactorData.tag,FactorData.wires,FactorData.ids,rangeTerm])

/-- Print the gadget selection bit using the original row IDs and an independently computed query ID. -/
noncomputable def factorSelectBool {id aux : α → ℕ} {f : α → Factor} {off : α → NatExpr}
    (hi : Procedure ea Nat.bits id) (hf : Procedure ea Typed.factor f) (ho : Address ea off) :
    Boolean ea (fun x => factorSelect (off x) (id x) ((f x).shift (aux x))) := by
  let test := Procedure.binaryEq.comp ((Procedure.second ea Nat.bits).pair (hi.comp (Procedure.first ea Nat.bits)))
  let t := rowsBool (test := fun x v => decide (v = id x)) 0 ho (FactorData.wiresP hf) (FactorData.idsP hf) test
  let p := ifBool (FactorData.tagP false false true false hf) t (constBool ea (.lit false))
  exact p.congrFun (fun x => by cases h : f x.1 <;> simp [h,FactorData.tag,FactorData.wires,FactorData.ids,Factor.shift,factorSelect])

theorem weaken_rows {β : Type} (off : NatExpr) (ws : List ℕ) (test : β → Bool) (rs : List β) :
    (rowTest (tableWires off ws) test rs).weaken = rowTest (tableWires off.weaken ws) test rs := by
  unfold rowTest
  generalize rs.zipIdx = zs
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    have hw : (tableWires off ws).map NatExpr.weaken = tableWires off.weaken ws := by
      simp [tableWires,List.map_map,Function.comp_def,NatExpr.weaken]
    simp only [Term.any] at ih ⊢
    cases ht : test z.1 <;> simp [ht,Term.weaken,ih,weaken_wordIs,hw]

theorem weaken_select (off : NatExpr) (id : ℕ) (f : Factor) :
    (factorSelect off id f).weaken = factorSelect off.weaken id f := by
  cases f with
  | gadget w r => exact weaken_rows off w (fun x => decide (x = id)) r
  | _ => rfl

/-- Emit the actual prefix transition for a repeated table occurrence. The row index and the
physical offset are supplied under the fresh candidate counter. -/
noncomputable def gadgetStepStmt {cap aux id : α → ℕ} {f : α → Factor} {idx off copy : α → NatExpr}
    (hc : Procedure ea Nat.bits cap) (ha : Procedure ea Nat.bits aux) (hi : Procedure ea Nat.bits id)
    (hf : Procedure ea Typed.factor f) (hj : Address ea (fun x => (idx x).weaken))
    (ho : Address ea (fun x => (off x).weaken)) :
    Statement ea (fun x => Gadget.stepBody (cap x) (aux x) (id x) (f x) (idx x) (off x) (copy x)) := by
  let a := addAddr (litAddr ha) ho
  let sel := factorSelectBool (aux := aux) hi hf a
  apply prefixStep (Procedure.constant _ _ 0) hc hj
  exact sel.congrFun (fun x => by dsimp only; rw [weaken_select]; rfl)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalFactor
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

/-- Fixed scalar arguments to one of the three site-factor passes. -/
abbrev Params := ℕ × ℕ × ℕ

/-- Starting occurrence, wire base, copy stride, and one-copy factor count. -/
abbrev BlockFields := ℕ × ℕ × ℕ × ℕ

/-- Local information supplied once to an actual one-factor call. -/
abbrev Input := (Params × BlockFields) × (ℕ × Factor)

/-- Three binary sweep parameters. -/
abbrev paramsCode := prodCode Nat.bits (prodCode Nat.bits Nat.bits)

/-- Binary scalar fields of a block. -/
abbrev fieldsCode := prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits Nat.bits))

/-- The actual tuple encoding on the private procedure's input port. -/
abbrev code := prodCode (prodCode paramsCode fieldsCode) (prodCode Nat.bits Typed.factor)

/-- Signed evaluation, gadget range validation, and gadget multiplicity prefix checking. -/
inductive Pass where
  | signed | range | gadget
  deriving DecidableEq

/-- Exact factor statement required by the original repeated-site scan. -/
def body : Pass → Params → FactorBody
  | .signed, _ => factorBody 0
  | .range, p => fun f _ off _ => (rangeTerm p.1 off f).guard
  | .gadget, p => Gadget.stepBody p.1 p.2.1 p.2.2

/-- Symbolic occurrence index with its counter at lexical index `k`. -/
def index (x : Input) (k : ℕ) : NatExpr :=
  .add (.add (.lit x.1.2.1) (.mul (.index k) (.lit x.1.2.2.2.2))) (.lit x.2.1)

/-- Symbolic block wire offset under the same loop counter. -/
def offset (x : Input) (k : ℕ) : NatExpr :=
  .add (.lit x.1.2.2.1) (.mul (.index k) (.lit x.1.2.2.2.1))

/-- One fully fixed table-printing procedure for each pass. It reads only the local input. -/
noncomputable def printer (mode : Pass) : Statement code (fun x =>
    body mode x.1.1 x.2.2 (index x 0) (offset x 0) (.index 0)) := by
  let ctx := Procedure.first (prodCode paramsCode fieldsCode) (prodCode Nat.bits Typed.factor)
  let params := (Procedure.first paramsCode fieldsCode).comp ctx
  let p₁ := (Procedure.first Nat.bits _).comp params
  let p₂₃ := (Procedure.second Nat.bits _).comp params
  let p₂ := (Procedure.first Nat.bits Nat.bits).comp p₂₃
  let p₃ := (Procedure.second Nat.bits Nat.bits).comp p₂₃
  let bf := (Procedure.second paramsCode fieldsCode).comp ctx
  let start := (Procedure.first Nat.bits _).comp bf
  let tail := (Procedure.second Nat.bits _).comp bf
  let base := (Procedure.first Nat.bits _).comp tail
  let sc := (Procedure.second Nat.bits _).comp tail
  let stride := (Procedure.first Nat.bits Nat.bits).comp sc
  let count := (Procedure.second Nat.bits Nat.bits).comp sc
  let item := Procedure.second (prodCode paramsCode fieldsCode) (prodCode Nat.bits Typed.factor)
  let ord := (Procedure.first Nat.bits Typed.factor).comp item
  let fac := (Procedure.second Nat.bits Typed.factor).comp item
  let loopIndex k := constAddr code (.index k)
  let i k := addAddr (addAddr (litAddr start) (mulAddr (loopIndex k) (litAddr count))) (litAddr ord)
  let o k := addAddr (litAddr base) (mulAddr (loopIndex k) (litAddr stride))
  cases mode with
  | signed => exact factorBodyStmt (idx := fun x => index x 0) (Procedure.constant code Nat.bits 0) fac (o 0) (loopIndex 0)
  | range => exact rangeBodyStmt p₁ fac (o 0)
  | gadget =>
    exact gadgetStepStmt (idx := fun x => index x 0) (off := fun x => offset x 0)
      (copy := fun _ => .index 0) p₁ p₂ p₃ fac (i 1) (o 1)

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellReportedWordEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring ExactQuantumFactoring.BitStackProgram

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool}

/-- Obtain the current ordinal and its original list element together with the source input. -/
noncomputable def withIndexedEntry (b : β) {items : α → List β} (hl : Procedure ea (listCode eb) items) :
    Procedure (prodCode ea Nat.bits) (prodCode ea (prodCode Nat.bits eb))
      (fun x => (x.1,x.2,((items x.1).drop x.2).headD b)) := by
  let arg := Procedure.first ea Nat.bits
  let i := Procedure.second ea Nat.bits
  let value := (Procedure.listGet eb b).comp (i.pair (hl.comp arg))
  exact arg.pair (i.pair value)

/-- Compile a conjunction whose operands read both the original list entry and
its binary position. -/
noncomputable def allIdxList (b : β) {items : α → List β} {t : α → ℕ → β → Term}
    (hl : Procedure ea (listCode eb) items)
    (ht : Boolean (prodCode ea (prodCode Nat.bits eb)) (fun z => t z.1 z.2.1 z.2.2)) :
    Boolean ea (fun x => Term.all ((items x).zipIdx.map fun z => t x z.2 z.1)) := by
  let step := preBool ht (withIndexedEntry b hl)
  let q := allRange (t := fun x i => t x i (((items x).drop i).headD b))
    ((NativeAIG.Emission.listUnaryLength eb b).comp hl) step
  refine q.congrFun fun x => congrArg (fun ts => CellMacro.Generator.serialized 8 ((Term.all ts).emit x.2)) ?_
  refine (map_range_getD_index (items x.1) b (t x.1)).trans ?_
  rw [List.mapIdx_eq_zipIdx_map]

/-- Emit the equality between the addressed input bit and the indicated bit of the candidate. -/
noncomputable def subtotalLane {off : α → ℕ} {k : α → NatExpr}
    (ho : Procedure ea Nat.bits off) (hk : Address ea k) :
    Boolean (prodCode ea (prodCode Nat.bits Nat.bits)) (fun z =>
      (Term.wire (.lit (off z.1+z.2.2))).equal (.paramBit (k z.1) (.lit z.2.1))) := by
  let env := Procedure.first ea (prodCode Nat.bits Nat.bits)
  let data := Procedure.second ea (prodCode Nat.bits Nat.bits)
  let i := (Procedure.first Nat.bits Nat.bits).comp data
  let bit := (Procedure.second Nat.bits Nat.bits).comp data
  let lhs := wireBool (litAddr (Procedure.binaryAdd.comp ((ho.comp env).pair bit)))
  let rhs := paramBool (preAddr hk env) (litAddr i)
  exact equalBool lhs rhs

/-- Print the exact generator that tests every supplied bit of a subtotal. -/
noncomputable def digitChecksBool {off : α → ℕ} {bits : α → List ℕ} {k : α → NatExpr}
    (ho : Procedure ea Nat.bits off) (hs : Procedure ea (listCode Nat.bits) bits) (hk : Address ea k) :
    Boolean ea (fun x => digitChecks (off x) (bits x) (k x)) := by
  exact allIdxList (t := fun x i p => (Term.wire (.lit (off x+p))).equal (.paramBit (k x) (.lit i)))
    0 hs (subtotalLane ho hk)

theorem mask_bits (n : ℕ) : (2^n-1).bits = unaryCode n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : 2^(n+1)-1 = Nat.bit true (2^n-1) := by
      have hp : 0 < 2^n := pow_pos (by decide) _
      rw [pow_succ, Nat.bit_true]
      dsimp only
      omega
    rw [h, Nat.bits_append_bit _ true (by simp), ih]
    rfl

noncomputable def fieldLimit {cap : α → ℕ} {bits : α → List ℕ}
    (hc : Procedure ea Nat.bits cap) (hs : Procedure ea (listCode Nat.bits) bits) :
    Procedure ea Nat.bits (fun x => min (cap x) (2^(bits x).length-1)) := by
  let width := (NativeAIG.Emission.listUnaryLength Nat.bits 0).comp hs
  let mask : Procedure ea Nat.bits (fun x => 2^(bits x).length-1) := width.result (fun x => (mask_bits _).symm)
  exact (Procedure.conditional (Procedure.binaryLe.comp (hc.pair mask)) hc mask).congrFun
    (fun x => by dsimp only [Function.comp_apply]; simp only [decide_eq_true_eq, min_def])

/-- Serialize the candidate loop, bounded binary subtotal guard, and the branch
rejecting an active flag for an out-of-range candidate. -/
noncomputable def finishCountStmt {base off cap : α → ℕ} {bits : α → List ℕ}
    (hBase : Procedure ea Nat.bits base) (hOff : Procedure ea Nat.bits off)
    (hCap : Procedure ea Nat.bits cap) (hBits : Procedure ea (listCode Nat.bits) bits) :
    Statement ea (fun x => finishCount (base x) (off x) (cap x) (bits x)) := by
  let k := constAddr ea (.index 0)
  let flag := prefixFlag hBase hCap (litAddr hCap) k
  let digits := digitChecksBool hOff hBits k
  let test := subAddr k (litAddr (fieldLimit hCap hBits))
  exact loopStmt (litAddr (prefixSucc hCap)) (ifEqStmt test (constAddr ea (.lit 0))
    (guardBool (impliesBool flag digits)) (guardBool (notBool flag)))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalFinish
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Finish

open ExactQuantumFactoring.BitStackProgram

/-- Prefix base, relocated-data offset, total occurrence count, and the original
little-endian wires of one binary subtotal. -/
abbrev Input := ℕ × ℕ × ℕ × List ℕ

/-- The actual four-field stack encoding of one terminal check. -/
abbrev code := prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits Typed.naturals))

/-- Fixed deterministic printer of the compact native subtotal statement. -/
noncomputable def printer : Statement code (fun x => finishCount x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let base := Procedure.first Nat.bits (prodCode Nat.bits (prodCode Nat.bits Typed.naturals))
  let rest := Procedure.second Nat.bits (prodCode Nat.bits (prodCode Nat.bits Typed.naturals))
  let off := (Procedure.first Nat.bits _).comp rest
  let pair := (Procedure.second Nat.bits (prodCode Nat.bits Typed.naturals)).comp rest
  let cap := (Procedure.first Nat.bits Typed.naturals).comp pair
  let bits := (Procedure.second Nat.bits Typed.naturals).comp pair
  exact finishCountStmt base off cap bits

/-- Gathering the local arguments and invoking the fixed printer emits exactly
the source check, including empty words and every candidate above the bit mask. -/
noncomputable def localStmt {A : Type} {ea : A → List Bool} {base off cap : A → ℕ} {bits : A → List ℕ}
    (hb : Procedure ea Nat.bits base) (ho : Procedure ea Nat.bits off)
    (hc : Procedure ea Nat.bits cap) (hs : Procedure ea Typed.naturals bits) :
    Statement ea (fun x => finishCount (base x) (off x) (cap x) (bits x)) :=
  (printer.comp (hb.pair (ho.pair (hc.pair hs)))).congrFun (fun _ => rfl)

end CellSparse.Packet.Emit.Finish

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProcessorFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape BurstRAM TeamSite TeamSiteEvents TeamSiteConsistency TeamTapeHandoff
open RAMTape.PublicExprMachine TeamLocalClock
open scoped BigOperators Classical

variable {Q Γ : Type} {p r k a m g n d e w teams : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Source field value of a processor block from its transmitted incoming state.
The halted branch reads no native events. -/
noncomputable def rowProduct (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (fuel : ℕ) (f : Frame w r) (es : List (TeamRAM.Event w)) : F :=
  match f with
  | .accepted _ => 1
  | .live word regs _ => if h : word.val < p then pathProduct P pub lib weights fuel ⟨⟨word.val,h⟩,regs⟩ es else 0

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProcessorTeamValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape UniversalMachine TeamSite TeamContraction TeamSiteConsistency TeamSiteEvents
open TeamSiteTraversal TeamTapeHandoff Filter
open scoped BigOperators Classical

variable {R teams t d link inner n p r k a e w m g : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F]
variable (M : Setup teams w p r k a e) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
variable (G : Wiring R teams t d link inner n (Wires.Edge teams r w e (w+1)))
variable (pin : Fin d → Bool) (ext : Exterior R teams link → Bool) (u : Fin (R+1))

/-- Source-side field value of the initialized, charged RAM. The source state
reconstructs each routine identifier before applying its returned field element. -/
noncomputable def nativeSum (fuel : ℕ) : F :=
  letI := Fintype.ofFinite M.Paths
  ∑ z : M.Paths, pathProduct M.program M.pub lib weights fuel M.start z.val

/-- Actual field leaves for passing, nonzero-signed rows at this physical layout. -/
def RowValues (fuel : ℕ) : Prop :=
  ∀ int j f, Reads (Wires.edgeEquiv int).1 M.first j f → ∀ es out,
    EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out →
    Writes (Wires.edgeEquiv int).1 j out → sorted M.width M.sorter M.input int j f es →
    (chunkSign (some false) es).isSome = true →
    (chunkBits es,rowProduct M.program M.pub lib weights fuel f es) ∈
      FieldReplay.leaves (code M.program lib weights) (FieldStack.productOutput (factor lib weights) terminal)
        (n^36) (Processor.start,Fintype.equivFin F 1)
        (StackCompiler.labeledInput Layout.input (G.input pin ext int u j))

variable {Edge : Type}

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileEmitRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α : Type} {ea : α → List Bool}

/-- Compute the size of all profile flag tables from binary copy and term counts. -/
noncomputable def profileAux {c n : α → ℕ} (hc : Procedure ea Nat.bits c) (hn : Procedure ea Nat.bits n) :
    Procedure ea Nat.bits (fun x => Profile.auxSize (c x) (n x)) :=
  Procedure.binaryMul.comp (hn.pair (Procedure.binaryMul.comp ((prefixSucc hc).pair (prefixSucc hc))))

/-- Compute the physical first slot of the table for one selected term. -/
noncomputable def profileTermBase {base c t : α → ℕ}
    (hb : Procedure ea Nat.bits base) (hc : Procedure ea Nat.bits c) (ht : Procedure ea Nat.bits t) :
    Procedure ea Nat.bits (fun x => Profile.termBase (base x) (c x) (t x)) :=
  Procedure.binaryAdd.comp (hb.pair (profileAux hc ht))

/-- Print the comparison between a dynamically supplied term and all selector bits of one copy. -/
noncomputable def profileSelect {off w t : α → ℕ} {p : α → Port} {i : α → NatExpr}
    (ho : Procedure ea Nat.bits off) (hp : Procedure ea Typed.port p) (hw : Procedure ea unaryCode w)
    (ht : Procedure ea Nat.bits t) (hi : Address ea i) :
    Boolean ea (fun x => Profile.selectTerm (off x) (p x) (w x) (t x) (i x)) := by
  let pull := Procedure.first ea Nat.bits
  exact wordIsRange (a := fun x k => Profile.portExpr (off x) (p x) (i x) (.lit k)) hw ht
    (shiftedPortAddr (ho.comp pull) (hp.comp pull) (preAddr hi pull) (litAddr (Procedure.second ea Nat.bits)))

/-- Serialize the single bounded-loop body checking each copy's selector range. -/
noncomputable def profileRange {off c w n : α → ℕ} {p : α → Port}
    (ho : Procedure ea Nat.bits off) (hc : Procedure ea Nat.bits c) (hp : Procedure ea Typed.port p)
    (hw : Procedure ea unaryCode w) (hn : Procedure ea unaryCode n) :
    Statement ea (fun x => Profile.rangeGen (off x) (c x) (p x) (w x) (n x)) := by
  let pull := Procedure.first ea Nat.bits
  let ht := Procedure.second ea Nat.bits
  let body := profileSelect (ho.comp pull) (hp.comp pull) (hw.comp pull) ht (constAddr (prodCode ea Nat.bits) (.index 0))
  exact loopStmt (litAddr hc) (guardBool (anyRange (t := fun x t => Profile.selectTerm (off x) (p x) (w x) t (.index 0)) hn body))

/-- Generate one term's prefix table and its final advertised-count check, including
the failing branch for an advertised count larger than the number of copies. -/
noncomputable def profileTerm {base off c w t adv : α → ℕ} {p : α → Port}
    (hb : Procedure ea Nat.bits base) (ho : Procedure ea Nat.bits off) (hc : Procedure ea Nat.bits c)
    (hp : Procedure ea Typed.port p) (hw : Procedure ea unaryCode w)
    (ht : Procedure ea Nat.bits t) (hadv : Procedure ea Nat.bits adv) :
    Statement ea (fun x => Profile.termGen (base x) (off x) (c x) (p x) (w x) (t x) (adv x)) := by
  let origin := profileTermBase hb hc ht
  let matched := profileSelect ho hp hw ht (constAddr ea (.index 1))
  have hm : Boolean ea (fun x => (Profile.selectTerm (off x) (p x) (w x) (t x) (.index 0)).weaken) :=
    matched.congrFun (fun x => congrArg (fun a : Term => CellMacro.Generator.serialized 8 (a.emit x.2))
      (Profile.weaken_selectTerm (off x.1) (p x.1) (w x.1) (t x.1) (.index 0)).symm)
  let table := prefixGenerator (m := fun x => Profile.selectTerm (off x) (p x) (w x) (t x)) origin hc hc hm
  let test := Procedure.binaryLe.comp (hadv.pair hc)
  let yes := guardBool (prefixFlag origin hc (litAddr hc) (litAddr hadv))
  let no := constStmt ea (Term.lit false).guard
  let finish := Procedure.conditional test yes no
  apply seqStmt table
  apply finish.congrFun
  intro x
  by_cases h : adv x ≤ c x <;> simp [h]

/-- Emit the triple-loop routing check for one supplied destination, preserving
the rank from the strictly earlier prefix and both original port strides. -/
noncomputable def profileRoute {base off c w n : α → ℕ} {p : α → Port} {r : α → Route}
    (hb : Procedure ea Nat.bits base) (ho : Procedure ea Nat.bits off) (hc : Procedure ea Nat.bits c)
    (hp : Procedure ea Typed.port p) (hw : Procedure ea unaryCode w)
    (hn : Procedure ea Nat.bits n) (hr : Procedure ea Typed.route r) :
    Statement ea (fun x => Profile.routeGen (base x) (off x) (c x) (p x) (w x) (n x) (r x)) := by
  let fields := ProfileData.routeFields.comp hr
  let term := (Procedure.first ..).comp fields
  let rest := (Procedure.second ..).comp fields
  let lanes := (Procedure.first ..).comp rest
  let ports := (Procedure.second ..).comp rest
  let original := (Procedure.first ..).comp ports
  let compact := (Procedure.second ..).comp ports
  let i := constAddr ea (.index 2)
  let k := constAddr ea (.index 1)
  let lane := constAddr ea (.index 0)
  let enabled := andBool (profileSelect ho hp hw term i) (prefixFlag (profileTermBase hb hc term) hc i k)
  let same := equalBool (wireBool (shiftedPortAddr ho original i lane)) (wireBool (shiftedPortAddr ho compact k lane))
  let oneLane := guardBool (orBool (notBool enabled) same)
  let range := guardBool (literalBool (Procedure.binaryLt.comp (term.pair hn)))
  exact seqStmt range (loopStmt (litAddr hc) (loopStmt (litAddr (prefixSucc hc)) (loopStmt (litAddr lanes) oneLane)))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring ExactQuantumFactoring.BitStackProgram

variable {α : Type} {ea : α → List Bool}

/-- Emit the complete locally scoped profile checker from its dynamic physical fields. -/
noncomputable def profileProgram {c w : α → ℕ} {p : α → Port} {h : α → List ℕ} {rs : α → List Route}
    (hc : Procedure ea Nat.bits c) (hp : Procedure ea Typed.port p) (hw : Procedure ea unaryCode w)
    (hh : Procedure ea Typed.naturals h) (hr : Procedure ea (listCode Typed.route) rs) :
    Statement ea (fun x => profileRow (c x) (p x) (w x) (h x) (rs x)) := by
  let n := (NativeAIG.Emission.listUnaryLength Nat.bits 0).comp hh
  let nbin := Procedure.unaryToBits.comp n
  let size := profileAux hc nbin
  let range := profileRange size hc hp hw n
  let zero := Procedure.constant ea Nat.bits 0
  let ctx := Procedure.first ea (prodCode Nat.bits Nat.bits)
  let pair := Procedure.second ea (prodCode Nat.bits Nat.bits)
  let idx := (Procedure.first ..).comp pair
  let adv := (Procedure.second ..).comp pair
  let term := profileTerm (zero.comp ctx) (size.comp ctx) (hc.comp ctx) (hp.comp ctx) (hw.comp ctx) idx adv
  let terms := sequenceMapIdx (f := fun x t a => Profile.termGen 0 (Profile.auxSize (c x) (h x).length)
    (c x) (p x) (w x) t a) 0 hh term
  let ctx' := Procedure.first ea Typed.route
  let route := profileRoute (zero.comp ctx') (size.comp ctx') (hc.comp ctx') (hp.comp ctx')
    (hw.comp ctx') (nbin.comp ctx') (Procedure.second ea Typed.route)
  let routes := sequenceMap (f := fun x r => Profile.routeGen 0 (Profile.auxSize (c x) (h x).length)
    (c x) (p x) (w x) (h x).length r) (⟨0,0,⟨0,0,0⟩,⟨0,0,0⟩⟩ : Route) hr route
  exact scopedFlags size (seqStmt range (seqStmt terms routes))

/-- On the ordinary binary packet encoding the emitted width is clipped to the available
histogram length; all genuine crossing profiles satisfy this bound. -/
noncomputable def profilePacket : Statement ProfileData.code (fun x =>
    profileRow x.1 x.2.1 (min x.2.2.2.1.length x.2.2.1) x.2.2.2.1 x.2.2.2.2) := by
  let p := Procedure.identity ProfileData.code
  exact profileProgram (ProfileData.copies p) (ProfileData.selector p) (ProfileData.clippedWidth p)
    (ProfileData.histogram p) (ProfileData.routes p)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellRecordEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure (boolCode)

/-- Source encoding for zero pinning. -/
abbrev zeroCode := prodCode Nat.bits (prodCode Nat.bits Typed.port)

/-- Source encoding for range equality. -/
abbrev equalCode := prodCode Nat.bits (prodCode Nat.bits (prodCode Typed.port Typed.port))

noncomputable def zeroPayload : Statement zeroCode (fun x => zeroRow x.1 x.2.1 x.2.2) := by
  let copies := Procedure.first Nat.bits (prodCode Nat.bits Typed.port)
  let rest := Procedure.second Nat.bits (prodCode Nat.bits Typed.port)
  let lanes := (Procedure.first ..).comp rest
  let port := (Procedure.second ..).comp rest
  let addr := portAddr port (constAddr zeroCode (.index 1)) (constAddr zeroCode (.index 0))
  exact loopStmt (litAddr copies) (loopStmt (litAddr lanes) (guardBool (notBool (wireBool addr))))

noncomputable def equalPayload : Statement equalCode (fun x => equalRow x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let copies := Procedure.first Nat.bits (prodCode Nat.bits (prodCode Typed.port Typed.port))
  let rest := Procedure.second Nat.bits (prodCode Nat.bits (prodCode Typed.port Typed.port))
  let lanes := (Procedure.first ..).comp rest
  let ports := (Procedure.second ..).comp rest
  let a := (Procedure.first ..).comp ports
  let b := (Procedure.second ..).comp ports
  let i := constAddr equalCode (.index 1)
  let k := constAddr equalCode (.index 0)
  let guard := guardBool (equalBool (wireBool (portAddr a i k)) (wireBool (portAddr b i k)))
  exact loopStmt (litAddr copies) (loopStmt (litAddr lanes) guard)

def isBox : Record → Bool
  | .box .. => true
  | _ => false

def boxId : Record → ℕ
  | .box i .. => i
  | _ => 0

noncomputable def getIsBox : Procedure Typed.record boolCode isBox := by
  let tag := Procedure.casesSum (Procedure.constant zeroCode boolCode false)
    (Procedure.casesSum (Procedure.constant equalCode boolCode false)
      (Procedure.casesSum (Procedure.constant refCode boolCode true) (Procedure.constant ProfileData.code boolCode false)))
  exact (tag.precompose Typed.recordFields).congrFun (by intro r; cases r <;> rfl)

noncomputable def getBoxId : Procedure Typed.record Nat.bits boxId := by
  let get := Procedure.casesSum (Procedure.constant zeroCode Nat.bits 0) (Procedure.casesSum
    (Procedure.constant equalCode Nat.bits 0) (Procedure.casesSum (Procedure.first Nat.bits (prodCode Nat.bits (prodCode Nat.bits Nat.bits)))
      (Procedure.constant ProfileData.code Nat.bits 0)))
  exact (get.precompose Typed.recordFields).congrFun (by intro r; cases r <;> rfl)

def fieldGuard (r : Record) : Stmt :=
  match r with
  | .box .. => .nil
  | _ => recordGuard [] r.clipProfile

noncomputable def fieldGuardP : Statement Typed.record fieldGuard := by
  let select := Procedure.casesSum zeroPayload (Procedure.casesSum equalPayload
    (Procedure.casesSum (constStmt refCode .nil) profilePacket))
  exact (select.precompose Typed.recordFields).congrFun (by intro r; cases r <;> rfl)

/-- The guard of one record needs only the scalar number of available boxes. -/
def countedGuard (n : ℕ) (r : Record) : Stmt :=
  match r with
  | .box i .. => (Term.lit (decide (i<n))).guard
  | _ => fieldGuard r

/-- The leaf serializer receives only a box count and one physical record. -/
noncomputable def smallGuard : Statement (prodCode Nat.bits Typed.record) (fun x => countedGuard x.1 x.2) := by
  let n := Procedure.first Nat.bits Typed.record
  let row := Procedure.second Nat.bits Typed.record
  let box := guardBool (literalBool (Procedure.binaryLt.comp ((getBoxId.comp row).pair n)))
  let fields := fieldGuardP.comp row
  let pick := Procedure.conditional (getIsBox.comp row) box fields
  exact pick.congrFun (by intro ⟨i,r⟩; cases r <;> rfl)

/-- The isolated leaf uses exactly the same box-presence condition as the original checker. -/
theorem countedGuard_eq (boxes : List (List Factor)) (r : Record) :
    countedGuard boxes.length r = recordGuard boxes r.clipProfile := by cases r <;> rfl

/-- Count the actual stored boxes once before traversing any public record. -/
noncomputable def getBoxCount : Procedure Typed.directory Nat.bits (fun d => d.boxes.length) :=
  (Procedure.listLength (listCode Typed.factor) []).comp getBoxes

/-- The fixed, deterministic record translator traverses the public list in its
actual order. It forwards one binary scalar and the current record to each leaf. -/
noncomputable def getRecordGuards : Statement Typed.directory (fun D => D.clipProfiles.recordGuards) := by
  let gather := getBoxCount.pair getRecords
  let rows := (Procedure.listMapWith (f := fun n r => CellMacro.Generator.serialized 8 (countedGuard n r))
    (.box 0 0 0 0) [] smallGuard).comp gather
  exact (Procedure.listJoinWords.comp rows).congrFun (fun x => by
    change (x.records.map (fun r => CellMacro.Generator.serialized 8 (countedGuard x.boxes.length r))).flatten = _
    simp only [countedGuard_eq,Directory.recordGuards,Directory.clipProfiles,serialized_sequence_list,
      List.flatMap_def,List.map_map]
    rfl)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBoxResolutionMeter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

set_option maxRecDepth 35000
set_option maxHeartbeats 5000000

/-- The source directory and its resolved one-copy descriptors are the largest words
handled by the compact reference and prefix computations. -/
def blockSpan (D : Directory) := (Typed.directory D).length + (listCode blockCode D.blocks).length

theorem weight_length (b : BoxBlock) : (b.copies*b.factors.length).bits.length ≤ (blockCode b).length := by
  have h := bits_length_mul b.copies b.factors.length
  have hs : b.factors.length.bits.length ≤ b.factors.length := by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hl := list_length_le_code Typed.factor b.factors
  simp only [blockCode,prodCode,pairBits_length]
  omega

theorem weights_le (bs : List BoxBlock) :
    (Typed.naturals (bs.map fun b => b.copies*b.factors.length)).length ≤ (listCode blockCode bs).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have := weight_length b
    simp only [Typed.naturals,List.map_cons,listCode_length_cons] at ih ⊢
    omega

end CellSparse.Packet.Emit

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

namespace Emit.Local

/-- The three sweep parameters, four block fields and factor ordinal fit in the numeric bound. -/
def ScalarFields (x : Input) (U : ℕ) : Prop :=
  x.1.1.1 ≤ U ∧ x.1.1.2.1 ≤ U ∧ x.1.1.2.2 ≤ U ∧
  x.1.2.1 ≤ U ∧ x.1.2.2.1 ≤ U ∧ x.1.2.2.2.1 ≤ U ∧ x.1.2.2.2.2 ≤ U ∧ x.2.1 ≤ U

end Emit.Local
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

/-- The emitted leaf's input consists of one count followed by one actual record. -/
def RowInputs (D : Directory) (H : ℕ) : Prop :=
  ∀ r ∈ D.records, (prodCode Nat.bits Typed.record (D.boxes.length,r)).length ≤ H

/-- The pointwise clock uses the input length for one record separately from
the encoded size of the complete directory. -/
noncomputable def recordScale (D : Directory) (H : ℕ) :=
  (Typed.directory D).length + H + smallGuard.bound.eval H + 4

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProcessorScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP BurstRAM UniversalMachine TeamContraction TeamContraction.ProcessorSlots TeamSite
open TeamSiteConsistency TeamSiteEvents TeamTapeHandoff TeamScales Filter
open scoped BigOperators Classical

/-- Number of freely supplied literal bits after the actual field program and its
physical register and handoff metadata. -/
noncomputable def freeWidth (physical : Program) (α : ℝ) (args regs teams w n : ℕ) :=
  literal α n - freeStartWith physical teams args regs w n

/-- The charged word geometry, exact length and free suffix of the true field literal. -/
structure Scale (physical : Program) (pc regs args : ℕ) (α ξ : ℝ) (teams n other w e : ℕ) : Prop where
  /-- Real RAM, sorter and chronological cutoff. -/
  baseline : Geometry teams n pc w (block ξ n) (width n (1/2)) (ticks ξ teams n) e
  /-- Decodability of virtual owners and layers. -/
  dimensions : 2+e+Nat.clog 2 teams ≤ n
  /-- Space for the widened memory records. -/
  widened : w+1 ≤ n
  /-- Size of the actual sorter-message slice. -/
  comparators : TeamTapeInputRoute.comparisonSize (Nat.clog 2 teams) e (w+1) ≤ n
  /-- At least half the literal remains available after the true field prefix. -/
  reserved : 2*freeStartWith physical teams args regs w n ≤ literal α n
  /-- Length of the true field literal. -/
  literalSize : entryLiteral physical (w+1) n (prefixCapacity teams args regs w n+1+freeWidth physical α args regs teams w n) = literal α n
  /-- Per-site input capacity. -/
  localInput : 2*literal α n+other*link ξ (other+1) n ≤ 3*block ξ n
  /-- The true word strides and the prescribed shared interior edges fit. -/
  fits : fitsWith physical regs args teams w (freeWidth physical α args regs teams w n) other (link ξ (other+1) n) n e

variable {pc reg k a m g teams n other w e : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F] {α ξ : ℝ}
variable (P : TeamOpcode.Program pc reg k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)

variable (geo : Scale (machine P lib weights) pc reg k α ξ teams n other w e)

/-- Install arbitrary data after the true field processor's fixed prefix. -/
noncomputable def Scale.data (publicWords : Fin (other+1) → Fin k → Word w)
    (registers : Fin (other+1) → Fin reg → Word w) (advice : Fin (other+1) → Fin teams → Bool)
    (free : Fin (other+1) → Fin teams → Fin (freeWidth (machine P lib weights) α k reg teams w n) → Bool) :
    SiteData other teams reg k w (freeWidth (machine P lib weights) α k reg teams w n) :=
  ⟨publicWords,⟨block ξ n,geo.baseline.blockWord⟩,⟨ticks ξ teams n,geo.baseline.tickWord⟩,
    ⟨width n (1/2),geo.baseline.capWord⟩,registers,advice,free⟩

/-- All legal fields of the exact fixed-width site geometry admit the field-valued
native execution and its physical path correspondence, with arbitrary constants. -/
def AtScale (hr : 0 < teams) : Prop :=
  ∀ (pub : Fin (other+1) → Fin k → Word w) (regs : Fin (other+1) → Fin reg → Word w)
    (advice : Fin (other+1) → Fin teams → Bool)
    (free : Fin (other+1) → Fin teams → Fin (freeWidth (machine P lib weights) α k reg teams w n) → Bool),
    (∀ j vs, vs.length ≤ width n (1/2) → (lib j).bounded (n^25+1) (vs : List (Word w))) →
    ∀ {d : ℕ} (u : Fin (other+1)) (pin : Fin d → Bool) (ext : Exterior other teams (link ξ (other+1) n) → Bool)
      (ib hb sb : ℕ),
      let S := Scale.data P lib weights geo pub regs advice free
      let G := wiringWith (machine P lib weights) P S d (link ξ (other+1) n) n e geo.fits
      let rows := (G.processorFields u pin ext ib hb sb).row
      ∃ own : ∀ j, (rows j).length ≤ 3*S.block.val,
        let M := geo.baseline.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩ (n^25) rows own
        FieldTeam.fieldValue G F pin ext u = nativeSum M lib weights (n^25+1) ∧
          SpellingBijection M G lib pin ext u ∧ CheckedDictionary M G lib pin u ext ∧ RowValues M lib weights G pin ext u (n^25+1)

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalScheduleMachineBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction TeamSite VPVNP BurstRAM
open RoutingISA CellSparse CellMacro CellMacro.Generator
universe u

/-- The manuscript's packed-word and native step allowances for each actual compact
packet at this length and batch count, with the separate physical translation clock. -/
def PacketBudgetAt (A B j n r : ℕ) : Prop :=
  ∀ M E w p t : ℕ, M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
    ∀ (D : Directory) (ext : List Bool), ext.length ≤ E →
    D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
    D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
    Packet.storedMass D ≤ A*(M+1)^2 → (∀ v ∈ Packet.words D p, v.size ≤ B*(logWidth r n+1)^j) →
    t ≤ B*(M+E+1)^96*(logWidth r n+1)^j →
    (CompactFrame.pack w (Packet.input D p ext)).length ≤ width n (1/2) ∧
    let s := D.program p
    let ops := (CompactMachine.withExternal ext s).expand []
    2*(3*((CompactFrame.pack w (Packet.input D p ext)).length*w)+
      CompactPacket.generationCost 8 (Packet.bits D p) ext s t+(2*(stream ops).length+1)+budget ops) ≤ n^25

/-- The actual finite-field installation and path/weight correspondence, at every exterior
team count, on the physical word and Batcher-sort geometry for this diagonal schedule. -/
def FieldBudgetAt (α τ : ℝ) (E : ℕ) {pc m g : ℕ} {Q Γ : Type} [Fintype Q]
    {F : Type u} [Field F] [Fintype F] (P : TeamOpcode.Program pc 64 32 8)
    (lib : Fin 8 → Macro Q Γ m g) (weights : FieldProcessor.Returns Q Γ F m 8) (n r : ℕ) : Prop :=
  ∀ hr : 0 < r, ∀ other : ℕ,
    ∃ geo : FieldProcessor.Scale (FieldProcessor.machine P lib weights) pc 64 32 α (τ/5) r n other
      ((logWidth r n)^(E+1)) (Wires.sortExponent (block (τ/5) n)),
      FieldProcessor.AtScale P lib weights geo hr

/-- A single admissible batch exponent simultaneously bounds the validator, word-width
logarithms, interior port count, and the actual installations over all finite fields. -/
structure MachineBudget (α τ : ℝ) (E d A B j : ℕ) (ω : ℝ) : Prop where
  packet : AdmissibleRange ω (PacketBudgetAt A B j)
  log : AdmissibleRange ω (fun n r => (logWidth r n : ℝ)^d ≤ (n : ℝ)^(τ/2000))
  ports : ∀ c : ℕ, AdmissibleRange ω (fun n r =>
    let w := (logWidth r n)^(E+1)
    c*Wires.innerWidth r 64 w (Wires.sortExponent (block (τ/5) n)) (w+1) ≤ n)
  field : ∀ {pc m g : ℕ} {Q Γ : Type} [Fintype Q] {F : Type u} [Field F] [Fintype F]
    (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → Macro Q Γ m g)
    (weights : FieldProcessor.Returns Q Γ F m 8), AdmissibleRange ω (FieldBudgetAt α τ E P lib weights)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalSweep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

/-- Sweep parameters, starting occurrence and a single resolved box. -/
abbrev BlockArg := Params × ℕ × BoxBlock

/-- Materialized block header, copy count and its one-copy list of factors. -/
abbrev BlockData := (Params × BlockFields) × (ℕ × List Factor)

/-- Encode the sweep parameters, starting occurrence and box for a single visit. -/
abbrev blockArgCode := prodCode paramsCode (prodCode Nat.bits blockCode)
/-- Encode the parameters and materialized block fields together with the copy count and
the factor list for one copy. -/
abbrev blockDataCode := prodCode (prodCode paramsCode fieldsCode) (prodCode Nat.bits (listCode Typed.factor))

/-- Compute the fields shared across the factors of one repeated box. -/
def prepare (b : BlockArg) : BlockData :=
  ((b.1,b.2.1,b.2.2.base,b.2.2.stride,b.2.2.factors.length),b.2.2.copies,b.2.2.factors)

/-- Actual procedure reading a box and computing its factor count once before the factor loop. -/
noncomputable def prepareBlock : Procedure blockArgCode blockDataCode prepare := by
  let p := Procedure.first paramsCode (prodCode Nat.bits blockCode)
  let tail := Procedure.second paramsCode (prodCode Nat.bits blockCode)
  let start := (Procedure.first Nat.bits blockCode).comp tail
  let box := (Procedure.second Nat.bits blockCode).comp tail
  let fs := blockFactors.comp box
  let count := (Procedure.listLength Typed.factor (.truth [] [])).comp fs
  let fields := start.pair ((blockBase.comp box).pair ((blockStride.comp box).pair count))
  exact (p.pair fields).pair ((blockCopies.comp box).pair fs)

/-- Project one short factor packet from an indexed traversal of the stored one-copy list. -/
noncomputable def itemPacket : Procedure (prodCode blockDataCode (prodCode Nat.bits Typed.factor)) code
    (fun x => (x.1.1,x.2)) := by
  let owner := Procedure.first blockDataCode (prodCode Nat.bits Typed.factor)
  let ctx := (Procedure.first (prodCode paramsCode fieldsCode) (prodCode Nat.bits (listCode Typed.factor))).comp owner
  exact ctx.pair (Procedure.second blockDataCode (prodCode Nat.bits Typed.factor))

/-- The precise command tree printed from prepared scalar fields and the list of factors. -/
def blockTree (mode : Pass) (b : BlockData) : Stmt :=
  .loop (.lit b.2.1) (sequence (b.2.2.zipIdx.map (fun fj =>
    body mode b.1.1 fj.1 (index (b.1,fj.2,fj.1) 0) (offset (b.1,fj.2,fj.1) 0) (.index 0))))

/-- Print one loop header and each stored factor's one-copy body. -/
noncomputable def blockPrinter (mode : Pass) : Statement blockDataCode (blockTree mode) := by
  let t := Procedure.second (prodCode paramsCode fieldsCode) (prodCode Nat.bits (listCode Typed.factor))
  let copies := (Procedure.first Nat.bits (listCode Typed.factor)).comp t
  let fs := (Procedure.second Nat.bits (listCode Typed.factor)).comp t
  let row := (printer mode).comp itemPacket
  let cmds := sequenceMapIdx (f := fun (b : BlockData) j f => body mode b.1.1 f
    (index (b.1,j,f) 0) (offset (b.1,j,f) 0) (.index 0)) (.truth [] []) fs row
  exact loopStmt (litAddr copies) cmds

/-- The prepared box printer emits precisely its original sparse fragment. -/
noncomputable def fragment (mode : Pass) : Statement blockArgCode (fun b =>
    b.2.2.fragment b.2.1 (body mode b.1)) := by
  have eq (b : BlockArg) : blockTree mode (prepare b) = b.2.2.fragment b.2.1 (body mode b.1) := rfl
  exact ((blockPrinter mode).comp prepareBlock).congrFun (fun x => congrArg (CellMacro.Generator.serialized 8) (eq x))

/-- Native box visit input. Its first part is the already prepared sweep parameter tuple. -/
abbrev SweepInput := Params × Directory

/-- Encode the fixed sweep parameters and the directory to traverse. -/
abbrev sweepCode := prodCode paramsCode Typed.directory
/-- Extend a sweep input with the index and contents of the box being visited. -/
abbrev visitCode := prodCode sweepCode (prodCode Nat.bits blockCode)

/-- Find the globally correct start of this particular block and transfer its local tuple. -/
noncomputable def visitPacket : Procedure visitCode blockArgCode (fun x =>
    (x.1.1,(((x.1.2.blocks).take x.2.1).map fun b => b.copies*b.factors.length).sum,x.2.2)) := by
  let owner := Procedure.first sweepCode (prodCode Nat.bits blockCode)
  let item := Procedure.second sweepCode (prodCode Nat.bits blockCode)
  let p := (Procedure.first paramsCode Typed.directory).comp owner
  let d := (Procedure.second paramsCode Typed.directory).comp owner
  let i := (Procedure.first Nat.bits blockCode).comp item
  let b := (Procedure.second Nat.bits blockCode).comp item
  let start := getBlockStart.comp (d.pair i)
  exact p.pair (start.pair b)

/-- Mathematical visit addressed by an indexed box row. -/
def visitTree (mode : Pass) (x : SweepInput) (j : ℕ) (b : BoxBlock) : Stmt :=
  b.fragment (((x.2.blocks.take j).map fun t => t.copies*t.factors.length).sum) (body mode x.1)

/-- Prepare and run this particular visited box. -/
noncomputable def visitStmt (mode : Pass) : Statement visitCode (fun x => visitTree mode x.1 x.2.1 x.2.2) :=
  ((fragment mode).comp visitPacket).congrFun (fun _ => rfl)

theorem visit_sequence (mode : Pass) (x : SweepInput) :
    sequence (x.2.blocks.zipIdx.map (fun bj => visitTree mode x bj.2 bj.1)) =
      sweep (body mode x.1) x.2.blocks 0 := by
  rw [OAI.Computability.BorderVNP.CellSparse.Packet.Emit.sweep_eq_sequence,List.mapIdx_eq_zipIdx_map]
  simp only [Nat.zero_add,visitTree]

/-- Sweep the boxes in public order, with fixed precomputed sweep parameters. -/
noncomputable def sweepPrinter (mode : Pass) : Statement sweepCode (fun x => sweep (body mode x.1) x.2.blocks 0) := by
  let blocks := getBlocks.comp (Procedure.second paramsCode Typed.directory)
  let out := sequenceMapIdx (f := visitTree mode) (⟨0,0,0,[]⟩ : BoxBlock) blocks (visitStmt mode)
  exact out.congrFun (fun x => congrArg (CellMacro.Generator.serialized 8) (visit_sequence mode x))

/-- Prepare parameters once from the caller and run the fixed local-packet sweep. -/
noncomputable def sweepStmt {α : Type} {ea : α → List Bool} {dir : α → Directory} {ps : α → Params}
    (mode : Pass) (hd : Procedure ea Typed.directory dir) (hp : Procedure ea paramsCode ps) :
    Statement ea (fun x => sweep (body mode (ps x)) (dir x).blocks 0) :=
  (sweepPrinter mode).comp (hp.pair hd)

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α : Type} {ea : α → List Bool}
variable {dir : α → Directory} {label : α → ℕ} {bits : α → List ℕ}

/-- Fixed binary scalar procedure for the local prefix rectangle size. -/
noncomputable def gadgetRectangle : Procedure Nat.bits Nat.bits (fun n => (n+1)*(n+1)) :=
  Procedure.binaryMul.comp ((prefixSucc (Procedure.identity Nat.bits)).pair
    (prefixSucc (Procedure.identity Nat.bits)))

/-- Fixed initialization printer on the binary cap alone. -/
noncomputable def gadgetInit : Statement Nat.bits (fun n => Prefix.initGen 0 n) :=
  prefixInit (Procedure.constant Nat.bits Nat.bits 0) (Procedure.identity Nat.bits)

noncomputable def rectangle {cap : α → ℕ} (hc : Procedure ea Nat.bits cap) :
    Procedure ea Nat.bits (fun x => (cap x+1)*(cap x+1)) :=
  gadgetRectangle.comp hc

/-- Emit the initialization, all globally indexed transitions, and the terminal
candidate test for one original reported subtotal. -/
noncomputable def gadgetCheckerStmt (hd : Procedure ea Typed.directory dir)
    (hi : Procedure ea Nat.bits label) (hs : Procedure ea Typed.naturals bits) :
    Statement ea (fun x => Gadget.checker (dir x) (label x) (bits x)) := by
  let cap := getVisitCount.comp hd
  let aux := rectangle cap
  let zero := Procedure.constant ea Nat.bits 0
  let sweep := Local.sweepStmt .gadget hd (cap.pair (aux.pair hi))
  exact seqStmt (gadgetInit.comp cap) (seqStmt sweep (Finish.localStmt zero aux cap hs))

/-- Emit one subtotal check inside its unique local flag rectangle. -/
noncomputable def gadgetRowStmt (hd : Procedure ea Typed.directory dir)
    (hi : Procedure ea Nat.bits label) (hs : Procedure ea Typed.naturals bits) :
    Statement ea (fun x => Gadget.row (dir x) (label x) (bits x)) :=
  scopedFlags (rectangle (getVisitCount.comp hd)) (gadgetCheckerStmt hd hi hs)

/-- Emit each report in the original list order, using its zero-based position
as the gadget identifier and its actual binary count wires. -/
noncomputable def subtotalGuardsStmt (hd : Procedure ea Typed.directory dir) :
    Statement ea (fun x => (dir x).subtotalGuards) := by
  let env := Procedure.first ea (prodCode Nat.bits Typed.naturals)
  let entry := Procedure.second ea (prodCode Nat.bits Typed.naturals)
  let i := (Procedure.first Nat.bits Typed.naturals).comp entry
  let wires := (Procedure.second Nat.bits Typed.naturals).comp entry
  let row := gadgetRowStmt (hd.comp env) i wires
  exact sequenceMapIdx (f := fun x i bs => Gadget.row (dir x) i bs) [] (getReports.comp hd) row

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrivateTranslate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- The compiler bounds a profile's selector width by the number of stored
terms. Every profile generated from a crossing decomposition satisfies this bound. -/
def checkedProgram (D : Directory) (k : ℕ) : Stmt :=
  .seq (.loop (.lit k) (.fixed .guess))
    (.seq D.clipProfiles.recordGuards (.seq (sweep (factorBody 0) D.blocks 0) D.countGuards))

/-- Real procedure constructing every signed site-box fragment in scan order. -/
noncomputable def factorSweep : Statement Typed.directory (fun D => sweep (factorBody 0) D.blocks 0) :=
  Local.sweepStmt .signed (Procedure.identity Typed.directory)
    (Procedure.constant Typed.directory Local.paramsCode (0,0,0))

/-- Real procedure that prints the gadget-identifier range check with the actual
number of reported positions. -/
noncomputable def rangeSweep : Statement Typed.directory Directory.rangeGuard := by
  let count := (Procedure.listLength Typed.naturals []).comp getReports
  exact Local.sweepStmt .range (Procedure.identity Typed.directory)
    (count.pair (Procedure.constant Typed.directory (prodCode Nat.bits Nat.bits) (0,0)))

/-- The private guessing prefix depends only on the binary wire-count field. -/
noncomputable def guessPrefix : Statement Nat.bits (fun k => .loop (.lit k) (.fixed .guess)) :=
  loopStmt (litAddr (Procedure.identity Nat.bits)) (constStmt Nat.bits (.fixed .guess))

/-- All physical validity and sign checks on the isolated typed directory. -/
noncomputable def checkStmt : Statement Typed.directory (fun D =>
    .seq D.clipProfiles.recordGuards (.seq (sweep (factorBody 0) D.blocks 0) D.countGuards)) :=
  seqStmt getRecordGuards (seqStmt factorSweep
    (seqStmt rangeSweep (subtotalGuardsStmt (Procedure.identity Typed.directory))))

/-- Native deterministic code constructs the complete compact validator on
the actual typed registers. All loop bounds and offsets depend on the data. -/
noncomputable def programStmt : Statement Typed.input (fun x => checkedProgram x.2 x.1) :=
  seqStmt (guessPrefix.comp (Procedure.first Nat.bits Typed.directory))
    (checkStmt.comp (Procedure.second Nat.bits Typed.directory))

/-- Full physical procedure, starting on the sparse wire packet itself. -/
noncomputable def compiler : Procedure (fun x : ℕ × Directory => bits x.2 x.1) id
    (fun x => CellMacro.Generator.serialized 8 (checkedProgram x.2 x.1)) :=
  programStmt.comp Native.decoder

end CellSparse.Packet.Emit

namespace CellPrivate

open CellSparse CellMacro.Generator ExactQuantumFactoring.BitStackProgram
open VPVNP.RAMTape

/-- One fixed finite stack procedure consumes the packet and returns the
chronological serialized program on the output register. -/
noncomputable def translate : Fragment IO :=
  (PrivateProcedure.call Packet.Emit.compiler IO.row).seq (Fragment.moveWord .row .out)

/-- Actual per-input private time, including both moves between clean stack banks. -/
noncomputable def translateClock (D : Directory) (k : ℕ) : ℕ :=
  Packet.Emit.compiler.cost (k,D) + 8*(Packet.bits D k).length +
    16*(serialized 8 (Packet.Emit.checkedProgram D k)).length + 18

end CellPrivate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalVisitMeter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

/-- Physical size of the prepared sweep parameters and its compact directory. -/
def sweepSpan (x : SweepInput) := (paramsCode x.1).length+blockSpan x.2

/-- The additional input of a particular indexed visit contains one ordinal and block. -/
def visitSpan (x : SweepInput × ℕ × BoxBlock) :=
  sweepSpan x.1+x.2.1.bits.length+(blockCode x.2.2).length

/-- The actual local packet used by the indexed visit. -/
def visit (x : SweepInput) (i : ℕ) (b : BoxBlock) : BlockArg :=
  (x.1,((x.2.blocks.take i).map fun z => z.copies*z.factors.length).sum,b)

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalBlockCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (serialized)

abbrev ctxCode := prodCode paramsCode fieldsCode
abbrev tailCode := prodCode Nat.bits (listCode Typed.factor)

noncomputable abbrev copiesP :=
  (Procedure.first Nat.bits (listCode Typed.factor)).comp (Procedure.second ctxCode tailCode)

noncomputable abbrev factorsP :=
  (Procedure.second Nat.bits (listCode Typed.factor)).comp (Procedure.second ctxCode tailCode)

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSubtotalInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator

/-- The actual native child invoked by the subtotal pass at one indexed report. -/
noncomputable def reportRow :
    Statement (prodCode Typed.directory (prodCode Nat.bits Typed.naturals))
      (fun x => Gadget.row x.1 x.2.1 x.2.2) := by
  let env := Procedure.first Typed.directory (prodCode Nat.bits Typed.naturals)
  let entry := Procedure.second Typed.directory (prodCode Nat.bits Typed.naturals)
  exact gadgetRowStmt ((Procedure.identity Typed.directory).comp env)
    ((Procedure.first Nat.bits Typed.naturals).comp entry) ((Procedure.second Nat.bits Typed.naturals).comp entry)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetRowCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open CellMacro.Generator ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure

variable {A : Type} {ea : A → List Bool} {dir : A → Directory} {label : A → ℕ} {bits : A → List ℕ}

/-- Total size of the fixed generator templates used to allocate and consume one
local prefix-count rectangle. -/
def scopedGlue : ℕ := layoutSize (.lit 0) + (serialized 8 (.fixed .guess)).length +
  (serialized 8 (.seq (.fixed (.literal false)) (.seq (.fixed .nand) (.fixed .guard)))).length+1

/-- All genuine child invocations of a reported row, measured on their actual
words. The count and rectangular-scratch routines are charged on one binary
number. The factor sweep and terminal printer each use their own localized input. -/
noncomputable def rowCharge (D : Directory) (i : ℕ) (bs : List ℕ) : ℕ :=
  let cap := D.visitCount
  let aux := (cap+1)*(cap+1)
  getVisitCount.meter D + gadgetRectangle.meter cap + gadgetInit.meter cap +
  (Local.sweepPrinter .gadget).meter ((cap,aux,i),D) + Finish.printer.meter (0,aux,cap,bs)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalSweepFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

namespace Local

/-- Numeric bounds for the three precomputed arguments of a sweep. -/
def ParamsBound (x : Params) (V : ℕ) : Prop := x.1 ≤ V ∧ x.2.1 ≤ V ∧ x.2.2 ≤ V

end Local
end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalSweepWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

/-- Bounds on the actual binary fields of the three prepared sweep parameters. -/
def ParamsWidth (x : Params) (W : ℕ) : Prop :=
  x.1.size+1 ≤ W ∧ x.2.1.size+1 ≤ W ∧ x.2.2.size+1 ≤ W

/-- Joint maximum of the raw scalar values and the three prepared parameters. -/
def visitMax (U : ℕ) (x : Params) : ℕ := max U (max x.1 (max x.2.1 x.2.2))

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalFragmentCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

/-- The local input passed to the factor at its original one-copy ordinal. -/
abbrev factorAt (b : BlockArg) (i : Fin b.2.2.factors.length) : Input :=
  ((prepare b).1,i.val,b.2.2.factors[i])

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSubtotalEmitCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator

noncomputable def reportSource := getReports.comp (Procedure.identity Typed.directory)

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

/-- The four data-dependent private passes, each on the isolated typed directory. -/
noncomputable def passMeters (D : Directory) : ℕ :=
  getRecordGuards.meter D + factorSweep.meter D + rangeSweep.meter D +
    (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D

end CellSparse.Packet.Emit

namespace CellPrivate

open CellSparse ExactQuantumFactoring.BitStackProgram

end CellPrivate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATypedNativeValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM CellMacro CellMacro.Generator CellSparse CellDispatch CompactMachine

/-- The fixed private driver on every raw typed cell input. -/
noncomputable def cellDriver : Fragment IO := CompactPacket.driver CellPrivate.translate 8 3

/-- The cost of the actual typed translator, physical packet read, generator and bytecode. -/
noncomputable def cellClock (w : ℕ) (c : CellInput) : ℕ :=
  2*CompactPacket.allowance w 8 c (CellPrivate.translateClock c.directory c.privateWires)

open Filter TeamScales

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSchedulePrivateBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales CellSparse RoutingISA CompactMachine
open scoped BigOperators
universe u

/-- The complete finite typed cell driver at this batch and processor length,
from original-format and scalar-width bounds on the supplied directory. -/
def PrivateCellBudgetAt (A T B j H R k n r : ℕ) : Prop :=
  ∀ M E w U : ℕ, M ≤ TeamScales.width n (1/5) → E ≤ TeamScales.width n (1/4) → 0 < w → w ≤ n →
    ∀ c : CellInput, c.external.length ≤ E → c.directory.StaticBounds A M →
    c.directory.CompactFields c.privateWires (4*(M+E+1)^3) →
    c.directory.records.length ≤ 4*(M+E+1)^3 → c.directory.reportedCounts.length ≤ 4*(M+E+1)^3 →
    Packet.storedMass c.directory ≤ A*(M+1)^2 → Packet.RawFields c.directory c.privateWires U →
    U.size+1 ≤ B*(logWidth r n+1)^j → (∀ rec ∈ c.directory.records, (Packet.record rec).length ≤ H) →
    (∀ fs ∈ c.directory.boxes, ∀ f ∈ fs, f.TableBound T) →
    (∀ bs ∈ c.directory.reportedCounts, bs.length ≤ R*(logWidth r n+1)^k) → c.directory.ProfileWidths →
    (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)).length ≤ TeamScales.width n (1/2) ∧
    TypedBatch.cellClock w c ≤ n^25 ∧
      ∑ o ∈ choices TypedBatch.cellDriver n (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)),
        o.2.value = c.weight

end Diagonal

end BorderVNP
end Computability
end OAI

end


