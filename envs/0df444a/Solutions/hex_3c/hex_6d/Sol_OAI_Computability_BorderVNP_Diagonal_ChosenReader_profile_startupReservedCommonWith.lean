-- Prove2me | solution 1 for OAI.Computability.BorderVNP.Diagonal.ChosenReader.profile_startupReservedCommonWith
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T21:28:49.015595+00:00
-- url     : https://prove2.me/submissions/25d1b9da-069b-4a3c-89cf-48fae00a50f4

import Mathlib
import Definitions.hex_3f.hex_f1.Def_BorderCalendar433D01
import Definitions.hex_1e.hex_40.Def_BorderCalendar433D02
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_13.hex_0a.Def_BorderPacket433D01
import Definitions.hex_50.hex_33.Def_BorderPacket433D02
import Definitions.hex_4a.hex_f9.Def_BorderPacket433D03
import Definitions.hex_29.hex_51.Def_BorderPhysical433D01
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Theorems.hex_2e.hex_4c.Thm_OAI_Computability_BorderVNP_PackedHistoryCircuit_profile_paths_table
import Theorems.hex_48.hex_df.Thm_OAI_Computability_BorderVNP_TeamContraction_JointHeader_packet_header_runCommonWith
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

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
-- OAI.Computability.BorderVNP.TransmissionBit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- Chronological trace costs add under sequential composition. -/
theorem cost_append (es fs : List (TeamRAM.Event w)) :
    traceCost (es ++ fs) = traceCost es + traceCost fs := VPVNP.RAMBuckets.cost_append ..

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryFrameEncoding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryFrameEncoding

open VPVNP VerifierNetwork

variable {σ τ : Type*} {o w : ℕ}

variable [Fintype σ]

private theorem selected_eval (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool)
    (i : Outputs o w) (x : τ → Bool) :
    (selected f pins i).eval x = f.eval (fun j => (pins j).elim x id) i :=
  CookCircuit.toTranscriptWith_eval _ _ _

private theorem cast_program {k l : ℕ} (h : k = l)
    (p : BooleanTranscript.Program τ k) (r s : Ref Bool τ k) :
    ((h ▸ (⟨p, r⟩ : BooleanTranscript.Circuit τ k) : BooleanTranscript.Circuit τ l).program) =
    ((h ▸ (⟨p, s⟩ : BooleanTranscript.Circuit τ k) : BooleanTranscript.Circuit τ l).program) := by
  cases h
  rfl

private theorem selected_program (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool)
    (i j : Outputs o w) : (selected f pins i).program = (selected f pins j).program := by
  unfold selected CookCircuit.toTranscriptWith
  apply cast_program

/-- The selected validity reference evaluates to the flag of the original frame. -/
theorem valid_eval (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool) (x : τ → Bool) :
    (compile f pins).valid.read id x ((compile f pins).program.run x) =
      f.eval (fun j => (pins j).elim x id) (.inr ()) := selected_eval f pins _ x

/-- Every bit reference reads its corresponding frame output from the same run. -/
theorem bit_eval (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool) (i : Fin o) (j : Fin w)
    (x : τ → Bool) :
    ((compile f pins).bit i j).read id x ((compile f pins).program.run x) =
      f.eval (fun a => (pins a).elim x id) (.inl (i, j)) := by
  change (selected f pins (.inl (i, j))).output.read id x
      ((selected f pins (.inr ())).program.run x) = _
  rw [selected_program f pins (.inr ()) (.inl (i, j))]
  exact selected_eval f pins _ x

end GeometryFrameEncoding

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- The exact advice length contains three words per gate and no table of
the verifier's values on different queries. -/
theorem adviceData_length (rs : List Row) : (adviceData (w := w) rs).length = 3*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [adviceData, Nat.mul_succ] at ih ⊢; omega

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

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

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMPayload
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- Literal length is independent of query values and private guesses. -/
theorem payload_length (base start : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) (src : Fin u → ℕ) :
    (payload w base start c src).length = 6+3*k+u := by
  simp [payload,headerWords,adviceData_length]; omega

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryOutputModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VPVNP.BurstRAM GeometryFrameEncoding DiagonalResidueRAM

variable {σ : Type*} {o b w u v : ℕ}

/-- On a compiled geometry frame this is exactly the validity flag of the original circuit. -/
theorem compiled_valid {τ : Type*} [Fintype σ] (f : VerifierNetwork.Frame σ (Outputs o b))
    (pins : σ → τ ⊕ Bool) (x : τ → Bool) :
    validBit (compile f pins) x = f.eval (fun j => (pins j).elim x id) (.inr ()) :=
  valid_eval f pins x

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionInputParser
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP UniversalMachine Diagonal.Layout RoutingISA.Pins

variable {R r t d link inner n a : ℕ} {Edge : Type}

/-- Enumerating the pinned literal tail restores the exact length fields and free bits. -/
theorem ofFn_cutTail (n size inner : ℕ) (free : Fin a → Bool) :
    List.ofFn (cutTail n size inner free) =
      TeamTapeInput.parameters (TeamTapeInput.digits n size) (TeamTapeInput.digits n inner)
        ++ List.ofFn free := by
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_append, TeamTapeInput.length_parameters, List.length_ofFn]; rfl
  · intros; simp [cutTail]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionHeaderFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {R d b w : ℕ}

/-- The canonical claim bank has exactly one field per team and coordinate. -/
theorem field_count (claims : Fin R → Fin d → ℕ) (b : ℕ) :
    (DiagonalTallyRAM.broadcast b claims).length = R*d := by simp [DiagonalTallyRAM.broadcast]

/-- Every canonical subtotal word has the public field width, including zero-width words. -/
theorem field_width (claims : Fin R → Fin d → ℕ) (b : ℕ) :
    ∀ xs ∈ DiagonalTallyRAM.broadcast b claims, xs.length = b := by
  intro xs h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact length_wordBits _

/-- Number of literal subtotal bits broadcast in row-major order. -/
theorem flat_length (claims : Fin R → Fin d → ℕ) (b : ℕ) :
    (DiagonalTallyRAM.broadcast b claims).flatten.length = R*d*b := by
  rw [List.length_flatten, List.map_eq_replicate_iff.mpr (field_width claims b),
    List.sum_replicate_nat, field_count]

/-- One mode bit, the auxiliary bit string, and the full common subtotal bank. -/
theorem evaluation_length (aux : List Bool) (b : ℕ) (claims : Fin R → Fin d → ℕ) :
    (evaluation aux b claims).length = 1+aux.length+R*d*b := by
  simp only [evaluation,spelling,List.length_cons,List.length_append,flat_length]; omega

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionInputEntry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP UniversalMachine BurstRAM RAMSerialization RAMTape TeamTapeInput

/-- Enumerating a site's startup tail gives the precise public parameters and advice bytes. -/
theorem ofFn_entryTail {a : ℕ} (w n start H : ℕ) (free : Fin a → Bool) :
    List.ofFn (entryTail w n start H free) = Entry.setupBits w n start H ++ List.ofFn free := by
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_append,length_setupBits,List.length_ofFn]
  · intros; simp [entryTail]

variable {R r a inner : ℕ} {Edge : Type}

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryGuardedFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork ParseBatchVerifier
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve : ℕ}

private theorem wired (order : S ≃ Fin active) (fit : active ≤ reserve)
    (x : σ → Bool) (word : Fin reserve → Bool) :
    (Frame.initial (inputPin order fit)).eval (Sum.elim x word) = Sum.elim x (readProfile order fit word) := by
  funext j; cases j <;> simp [inputPin,readProfile]

/-- Original output bits are read at the exact physical profile assignment. -/
theorem paddedFrame_state (f : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) (x : σ → Bool) (word : Fin reserve → Bool) (i : V) :
    (paddedFrame f order fit).eval (Sum.elim x word) (.inl i) =
      f.eval (Sum.elim x (readProfile order fit word)) (.inl i) := by
  simp [paddedFrame,padPost,wired]

/-- The gate guard rejects each malformed active assignment and every nonzero tail bit. -/
theorem paddedFrame_valid (f : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) (x : σ → Bool) (word : Fin reserve → Bool) :
    (paddedFrame f order fit).eval (Sum.elim x word) (.inr ()) = true ↔
      validProfile order fit (fun g => f.eval (Sum.elim x g) (.inr ()) = true) word := by
  let u := (f.subst (Frame.initial (inputPin order fit))).withInput.eval (Sum.elim x word)
  have hi : (Frame.initial (id : ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)) → _)).eval u = u := funext (Frame.initial_eval id u)
  rw [paddedFrame,Frame.subst_eval]
  change (padPost fit).eval u (.inr ()) = true ↔ _
  simp only [padPost,Frame.select_eval,Sum.elim_inr,Frame.withInput_eval_inr,Frame.step_eval,hi,padCheck,
    StatementCircuit.Expr.eval,Bool.and_eq_true,every_eval,Bool.not_eq_true',validProfile]
  have original : u (.inr (.inr ())) = f.eval (Sum.elim x (readProfile order fit word)) (.inr ()) := by simp [u,wired]
  rw [original]
  apply and_congr_right; intro _
  have bit (j : Fin (reserve-active)) : u (.inl (.inr (padPos fit j))) = word (padPos fit j) := by simp [u]
  simp only [bit]
  refine ⟨fun h i hi => ?_,fun h j => h _ (by dsimp [padPos]; omega)⟩
  have eq : padPos fit (⟨i.val-active,by have := i.isLt; omega⟩ : Fin (reserve-active)) = i := Fin.ext (by dsimp [padPos]; omega)
  simpa only [eq] using h (⟨i.val-active,by have := i.isLt; omega⟩ : Fin (reserve-active))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryGeometryTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork GeometryFrameEncoding Crossing

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve o b : ℕ}

omit [Fintype σ] in
/-- Semantic interpretation of this literal pin table. -/
theorem profilePins_eval (x : σ → Bool) (word : Fin reserve → Bool) :
    (fun i => (profilePins x i).elim (Sum.elim word Fin.elim0) id) = Sum.elim x word := by
  funext i; cases i <;> rfl

/-- Reading an emitted bit uses the true public pins and represented terminal state. -/
theorem exportRows_bit (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool) (word : Fin reserve → Bool) (p : Fin o × Fin b) :
    (exportRows history order fit emit).eval (Sum.elim x word) (.inl p) =
      emit.eval (Sum.elim (Sum.elim x word) (fun v => history.eval (Sum.elim x (readProfile order fit word)) (.inl v))) p := by
  simp only [exportRows,Frame.subst_eval,parallelFrame_eval_inl]
  congr 1
  funext i
  cases i <;> simp [paddedFrame_state]

/-- The complete row emitter preserves the canonical profile test. -/
theorem exportRows_valid (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool) (word : Fin reserve → Bool) :
    (exportRows history order fit emit).eval (Sum.elim x word) (.inr ()) = true ↔
      validProfile order fit (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word := by
  simp [exportRows,paddedFrame_valid]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSiteLiteral
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM TeamTapeHandoff
open Wires

variable {k reg w r : ℕ}

/-- Reading the pinned site-specific fields as one finite bit array recovers their original order. -/
theorem ofFn_payloadBits {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) :
    List.ofFn (payloadBits pub H limit burst start j e n advice free) =
      payload pub H limit burst start j e n advice free := by
  apply List.ext_getElem
  · rw [List.length_ofFn, payload_length]
  · intros; simp [payloadBits]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdviceRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdviceRate

open Filter TeamScales VPVNP TeamContraction

/-- Every serialized bit has a processor and an offset in its stripe. -/
theorem stripe_capacity (bits : ℕ) {r : ℕ} (hr : 1 ≤ r) : bits ≤ r*stripeWidth bits r :=
  (ceilDiv_le_iff_le_mul hr).mp (le_max_right ..)

end GeometryAdviceRate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionReferencePacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

variable {w d : ℕ}

private theorem packetPrefix_length (p : ReferencePacket w d) :
    ((p.entry ++ List.ofFn p.extension).flatMap wordBits).length = p.offset := by
  rw [OAI.Computability.BorderVNP.TeamTapeHandoff.wordData_length, List.length_append, List.length_ofFn, ReferencePacket.offset, Nat.mul_comm]

/-- The reference field occupies exactly the last `d` bits. -/
theorem ReferencePacket.bits_length (p : ReferencePacket w d) : p.bits.length = p.offset+d := by
  rw [ReferencePacket.bits,List.length_append,packetPrefix_length,List.length_ofFn]

variable {pc reg k routines m g R r a : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

end TeamContraction.ProcessorSlots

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

/-- The whole free suffix on the true literal, in its original order. -/
theorem literal_splitWith (physical : Program) (P : TeamOpcode.Program pc reg k routines)
    (S : SiteData R r reg k w a) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    ∃ pref : List Bool, pref.length = freeStartWith physical r k reg w n ∧ F.literal j = pref ++ List.ofFn (S.free u j) := by
  intro G F
  let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
  let interior := Wires.innerWidth r reg w e (w+1)
  let control := sitePrefix (S.publicWords u) S.block S.limit S.burst (S.start P u) j e n
  let first := programPrefix physical ++ TeamTapeInput.parameters (TeamTapeInput.digits n stride)
    (TeamTapeInput.digits n interior) ++ TeamTapeInput.Entry.setupBits (w+1) n (j.val*stride) (2^e)
  let cap := prefixCapacity r k reg w n
  refine ⟨first ++ control ++ List.replicate (cap-control.length) false ++ [S.advice u j],?_,?_⟩
  · have hc : control.length ≤ cap := sitePrefix_length_le ..
    simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,first,
      TeamTapeInput.length_parameters,length_setupBits,freeStartWith,FiniteBoot.offset,entryLiteral]
    dsimp only [cap] at *
    unfold cutWidth
    omega
  · change programPrefix physical ++ List.ofFn (cutTail n stride interior
      (entryTail (w+1) n (j.val*stride) (2^e) (S.siteBits P n e u j))) = _
    rw [ofFn_cutTail,ofFn_entryTail,SiteData.siteBits,ofFn_payloadBits]
    simp only [first,control,cap,payload,List.append_assoc]

/-- Read a supplied free bit on the same raw input that reaches the field
accumulator and its native row checker. -/
theorem literal_free_getWith (physical : Program) (P : TeamOpcode.Program pc reg k routines)
    (S : SiteData R r reg k w a) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (ibase hbase starbase : ℕ) (z : Fin a) :
    let G := wiringWith physical P S d link n e fit
    ((G.processorFields u pin ext ibase hbase starbase).literal j)[freeStartWith physical r k reg w n+z.val]? =
      some (S.free u j z) := by
  intro G
  obtain ⟨pref,hl,eq⟩ := literal_splitWith physical P S link n e fit u j pin ext ibase hbase starbase
  rw [eq,←hl,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  simp

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryTableReservation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryFrameEncoding.Table

open VPVNP BooleanTranscript VPVNP.BurstRAM DiagonalResidueRAM
open VPVNP.Ref (read_reindex)

variable {σ : Type*} {o b n : ℕ}

private theorem appendFalse_run (p : BooleanTranscript.Program σ n) (x : σ → Bool) (extra : ℕ) :
    (appendFalse p extra).run x ∘ Fin.castAdd extra = p.run x := by
  funext i
  induction extra with
  | zero => rfl
  | succ k ih =>
    simpa only [Function.comp_apply,appendFalse,BooleanTranscript.Program.run,← Fin.castSucc_castAdd,Fin.snoc_castSucc] using ih

/-- The reserved count equals the exact numerical ceiling whenever the
proved compilation bound fits that ceiling. -/
theorem reserve_size (t : Table σ o b) (ceiling : ℕ) (fit : t.size≤ceiling) :
    (t.reserve ceiling).size=ceiling := by change t.size+(ceiling-t.size)=_; omega

/-- The returning guard agrees on every input, including rejecting branches. -/
theorem reserve_valid (t : Table σ o b) (ceiling : ℕ) (x : σ → Bool) :
    GeometryOutput.validBit (t.reserve ceiling) x=GeometryOutput.validBit t x := by
  change (t.valid.reindex _).read id x ((appendFalse t.program _).run x) = t.valid.read id x (t.program.run x)
  rw [read_reindex,appendFalse_run]

/-- Every projected bit retains the value of its original reference. -/
theorem reserve_bit (t : Table σ o b) (ceiling : ℕ) (x : σ → Bool) (i : Fin o) (j : Fin b) :
    ((t.reserve ceiling).bit i j).read id x ((t.reserve ceiling).program.run x) =
      (t.bit i j).read id x (t.program.run x) := by
  change ((t.bit i j).reindex _).read id x ((appendFalse t.program _).run x) = _
  rw [read_reindex,appendFalse_run]

end GeometryFrameEncoding.Table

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

-- OAI.Computability.BorderVNP.TransmissionJointPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- The certificate charge counts six header words, three words per shared gate, one
word per public query address, 81 extension words, and one bit per reference position. -/
theorem ReferencePacket.certificate_charge {q v gates w d : ℕ} (base start : ℕ)
    (c : BooleanTranscript.Circuit (Fin q ⊕ Fin v) gates) (src : Fin q → ℕ)
    (extension : Fin 81 → Word w) (star : Fin d → Bool) :
    (ReferencePacket.ofCircuit base start c src extension star).bits.length =
      w*(6+3*gates+q+81)+d := by
  rw [ReferencePacket.bits_length, ReferencePacket.offset]
  change w*((DiagonalResidueRAM.payload w base start c src).length+81)+d = _
  rw [DiagonalResidueRAM.payload_length]

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPacketOperands
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- The concrete encoding of all required scalar values discharges the pure public-frame
premise of the boot/gather/install theorem. -/
theorem PacketOperands.packetFrame {w : ℕ} (B : PacketOperands) (other : Arg → Word w) (room : B.Fits w) :
    PacketFrame B.layout B.broadcast B.advice B.entryWords w (fun _ => 0) (operand (B.bank other)) := by
  have h (i : Arg) (x : ℕ) (claim : B.value w i.val = some x) (mem : x ∈ B.values w) :
      readings (B.bank other) i = x := read_claim B other i claim (room _ mem)
  constructor
  · unfold BroadcastFrame.At
    repeat' apply And.intro
    all_goals (apply h _ _ rfl; simp [PacketOperands.values,PacketOperands.broadcast])
  · constructor
    all_goals (apply h _ _ rfl; simp [PacketOperands.values])
  · unfold AdviceLayout.At
    repeat' apply And.intro
    all_goals (apply h _ _ rfl; simp [PacketOperands.values])
  · unfold ExtendedFrame.Loaded
    repeat' apply And.intro
    all_goals (apply h _ _ rfl; simp [PacketOperands.values])

variable {R r reg w a : ℕ}

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryPreparedInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader

/-- The ordinary boot and broadcast-copy postcondition supplies exactly these inputs. -/
theorem ProfileOperands.from_boot {w d : ℕ} {L : Pins.Layout} {P : Pins.ProcessorFields L} {f A rp pub bits bank mem}
    (h : BootHeaderState (w := w) (d := d) P f A rp pub bits bank mem) : ProfileOperands P f A rp pub bits mem :=
  ⟨h.input,h.frame,h.extension,h.header⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionStartupArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

namespace StartupArena

variable (A : StartupArena)

set_option maxHeartbeats 600000 in
/-- All scalar operands, both pin scans and both native advice/header copies fit
simultaneously, including the extension decoder's sentinel. Only the physical counts,
the source slot, and the ceiling of the single contiguous allocation enter the proof. -/
theorem fits {w d : ℕ} (u : Fin A.teams) (off : ℕ) (p : ReferencePacket w d)
    (three : 2 < A.teams) (procs : 0 < A.processors) (lit : 0 < A.literal) (link : 0 < A.link)
    (hdr : 0 < A.header) (block : A.header ≤ A.link*A.processors) (slot : off < A.literal)
    (packet : p.bits.length ≤ A.copied) (copies : A.copied ≤ A.processors) (ceiling : A.next < 2^w) :
    let B := A.operands u off p
    B.Fits w ∧ B.broadcast.Fits w B.frameBase ∧ B.advice.Fits B.broadcast w B.frameBase ∧
      ExtendedFrame.Fits w B.frameBase B.advice.dst B.entryWords ∧
      LoopFits w B.layout ∧ IdentityFits B.layout w ∧ B.layout.width ≤ B.layout.count := by
  intro B
  have hp : p.offset+d ≤ A.copied := p.bits_length ▸ packet
  have stack : A.frame+112+A.copied+A.header+2*A.count = A.next := by
    dsimp only [next,hbase,ibase,broadcastBase,dense]; omega
  have pos : 0 < w := by
    by_contra! hz
    have eq : w=0 := by omega
    rw [eq,pow_zero] at ceiling
    omega
  have entries : p.entry.length ≤ p.offset := (Nat.le_add_right p.entry.length 81).trans
    (Nat.le_mul_of_pos_left _ pos)
  have lstride : B.layout.stride = A.stride := by
    change A.literal+(A.teams-1)*A.link+A.literal = 2*A.literal+(A.teams-1)*A.link
    omega
  have input := Nat.le_mul_of_pos_left A.stride procs
  change A.stride ≤ A.frame at input
  have slit : A.literal ≤ A.stride := by dsimp [stride]; omega
  have teamlt : A.teams ≤ A.stride := by
    have m := Nat.le_mul_of_pos_right (A.teams-1) link
    dsimp [stride]; omega
  have linklt : A.link ≤ A.stride := by
    have h := Nat.le_mul_of_pos_left A.link (by omega : 0 < A.teams-1)
    dsimp [stride]; omega
  have procnt : A.processors ≤ A.count := Nat.le_mul_of_pos_right _ lit
  have dw : d ≤ A.count := by omega
  have slarge : A.frame+112+A.copied+A.header+2*A.count < 2^w := stack ▸ ceiling
  have ib : A.ibase = A.frame+112+A.copied+A.header := rfl
  have hb : A.hbase = A.frame+112+A.copied+A.header+A.count := rfl
  have strideFit : B.layout.processors*B.layout.stride = A.frame := by rw [lstride]; rfl
  refine ⟨?_,?_,?_,?_,?_,?_,dw⟩
  · intro x hx
    change x ∈ [A.frame,u.val,A.teams,A.processors,A.literal,A.link,A.header,A.ibase,A.hbase,d,
      A.dense+p.offset,A.broadcastBase,off,A.copied,A.dense,p.entry.length,w] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    have own := u.isLt
    have hw : w < 2^w := Nat.lt_two_pow_self
    rcases hx with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> subst x <;>
      first | omega | (dsimp only [dense,broadcastBase]; omega)
  · exact ⟨three,u.isLt,procs,link,hdr,block,le_rfl,by change A.frame+31 ≤ A.frame+112+A.copied; omega,
      by change A.frame+112+A.copied+A.header < 2^w; omega⟩
  · refine ⟨slot,copies,by change A.frame+112+A.copied ≤ 2^w; omega,?_,?_⟩
    · intro x hx
      change x < A.frame at hx
      change ¬ (A.frame+112 ≤ x ∧ _); omega
    · intro j hj
      change ¬ (A.frame+112 ≤ A.frame+j ∧ _); omega
  · refine ⟨by change A.frame+112 < 2^w; omega,le_rfl,?_⟩
    change A.frame+112+p.entry.length*w+81*w < 2^w
    have e : p.entry.length*w+81*w = p.offset := by unfold ReferencePacket.offset; ring
    omega
  · refine ⟨lit, fun x hx => (livePinAddress_lt B.layout hx).trans_le ?_, ?_, ?_⟩
    · rw [strideFit]; omega
    · intro x hx
      change x < A.count at hx
      change A.ibase+x < 2^w
      omega
    · intro x hx _
      change x < A.count at hx
      change A.hbase+x < 2^w
      omega
  · refine ⟨lit,?_,?_⟩
    · intro i hi
      exact (livePinAddress_lt B.layout (show i < B.layout.count from hi.trans_le dw)).trans_le (by rw [strideFit]; omega)
    · intro i hi
      change i < d at hi
      change A.frame+112+p.offset+i < 2^w
      omega

end StartupArena
end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionChosenArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Pins
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines m g a link n e : ℕ} {Q Γ : Type} [Fintype Q]

variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (P : TeamOpcode.Program pc reg 32 routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData teams r reg 32 W a) (fit : Fits P lib r W a teams link n e)

/-- Serializing a chosen reader at arbitrary addresses always has the same exact length. -/
theorem ChosenReader.packetAt_length (loc : ReaderPlacement W) :
    (reader.packetAt loc).bits.length = reader.packetBitCount := by
  unfold ChosenReader.packetAt ChosenReader.nativePacket ChosenReader.packetBitCount
  exact ReferencePacket.certificate_charge _ _ _ _ _ _

variable (valuation entry totals : Fin (teams+1) → ℕ) (extension : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)

variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionChosenPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Pins
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}

local notation "h" => pairedTableParameters (k+1) s
local notation "indexWidth" => (h+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a)

section Operands
variable (places : Fin (teams+1) → ReaderPlacement W) (fit : fitsWith physical reg 32 r W a teams link n e)

variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)

local notation "start" => freeStartWith physical r 32 reg W n

local notation "operands" => reader.siteOperandsWith physical P S places fit

variable {Q Γ : Type} [Fintype Q] {m g : ℕ} (lib : Fin routines → TeamSite.Macro Q Γ m g)

end Operands

variable (fit : fitsWith physical reg 32 r W a teams link n e)

variable (valuation entry totals : Fin (teams+1) → ℕ) (extension : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)

local notation "arena" => reader.startupArenaWith (n := n) (reg := reg) physical a link L.header
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "off" => adviceOffsetWith physical r 32 reg W n
local notation "operands" => reader.siteOperandsWith physical P S place fit L.header

/-- The allocator's tuple is the ordinary operand bank actually encoded on each processor. -/
theorem ChosenReader.siteOperands_arenaWith (u : Fin (teams+1)) :
    operands u = (arena).operands u off (reader.packetAt (place u)) := by
  let A := arena
  let G := wiringWith physical P S indexWidth link n e fit
  let p := reader.packetAt (place u)
  change operandsAtSite G u A.ibase A.hbase (A.dense+p.offset) A.frame L.header A.broadcastBase
    ⟨off,p.bits.length,A.dense⟩ p = A.operands u off p
  rw [show p.bits.length = A.copied from reader.packetAt_length (place u)]
  rfl

/-- The nonempty broadcast fits into an actual unordered block and the chosen packet
fits on its physical processors. The single allocation ceiling now bounds all addresses
used by the broadcast, advice decoder, pin substitution, and identity checker. -/
theorem ChosenReader.arena_fitsWith (u : Fin (teams+1)) (hdr : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^W) :
    let B := operands u
    let p := reader.packetAt (place u)
    B.Fits W ∧ B.broadcast.Fits W B.frameBase ∧ B.advice.Fits B.broadcast W B.frameBase ∧
      ExtendedFrame.Fits W B.frameBase B.advice.dst p.entry.length ∧
      LoopFits W B.layout ∧ IdentityFits B.layout W ∧ B.layout.width ≤ B.layout.count := by
  have three := L.three
  let edge : Routing.Block (teams+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have block : L.header ≤ link*r := by
    have load := L.fits edge
    rw [Nat.mul_comm]; omega
  have procs : 0 < r := Nat.pos_of_mul_pos_left (hdr.trans_le block)
  have peers : 0 < link := Nat.pos_of_mul_pos_right (hdr.trans_le block)
  have slot : off < (arena).literal := by
    change _ < entryLiteral _ (W+1) n (prefixCapacity r 32 reg W n+1+a)
    unfold adviceOffsetWith entryLiteral
    omega
  intro B p
  have all := (arena).fits u off p three procs (Nat.zero_le _ |>.trans_lt slot) peers hdr block slot
    (reader.packetAt_length (place u)).le copies ceiling
  dsimp only [B]
  rw [reader.siteOperands_arenaWith physical P S fit valuation entry totals extension L u]
  exact all

variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)

local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot geom bootBits geomBits strings L.header

set_option maxRecDepth 3500 in
/-- On the actual signed site, arbitrary nonheader wires are allowed during the initial packet and header copy. -/
theorem ChosenReader.arena_header_startupCommonWith (bits : List Bool) (length : bits.length = L.header)
    (wire : Exterior teams r link → Bool)
    (common : ∀ b, (L.exteriorEquiv wire).broadcast b = JointHeader.headerBits bits length) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot geom) (hdr : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^W) :
    let T := sites
    let B := operands u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let ext := wire
    let F := G.processorFields u pin ext B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    ∃ es z mz, Runs pub mac JointHeader.bootHeader bank initial es z mz ∧
      traceCost es ≤ jointBudget p.bits.length W+f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      JointHeader.BootHeaderState F f B.advice p pub bits z mz ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  have bounds := reader.arena_fitsWith physical P S fit valuation entry totals extension L u hdr copies ceiling
  intro T B p pub G ext F f initial
  have scalar := B.packetFrame (S.publicWords u) bounds.1
  have base : (pub 0).val = B.frameBase := B.frameBase_word (S.publicWords u) bounds.1
  obtain ⟨es,z,mz,run,cost,events,post⟩ := JointHeader.packet_header_runCommonWith physical P T
    (fun v => reader.packetAt (place v)) link n e fit u pin L bits length wire common
    B.layout.ibase B.layout.hbase B.layout.starbase B.broadcastBase pub mac bank B.advice
    scalar (base.symm ▸ bounds.2.1) (base.symm ▸ bounds.2.2.1) (base.symm ▸ bounds.2.2.2.1)
    rfl le_rfl rfl (base.symm ▸ Nat.le_add_right _ _) (Or.inl (by
      change (arena).dense+(reader.packetAt (place u)).bits.length ≤ (arena).dense+reader.packetBitCount
      rw [reader.packetAt_length]))
  exact ⟨es,z,mz,run,cost,events,post,joint_image_with physical P (S.withOperands operands)
    D (fun v => reader.packetAt (place v)) boot geom bootBits geomBits strings fit
    u pin ext B.layout.ibase B.layout.hbase B.layout.starbase regions⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryReservedExecute
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader GeometryAdvice GeometryFrameEncoding
open VerifierNetwork DiagonalResidueRAM

variable {reserve o b w : ℕ}

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active : ℕ}
    (hist : Frame (σ ⊕ S) (V ⊕ Unit)) (ord : S ≃ Fin active) (fit : active≤reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)

/-- The original lowered table has the recursive guard and the emitter's
actual numerical outputs on the given broadcast. -/
theorem geometry_semantics (word : Fin reserve → Bool) :
    let t := geometryTable hist ord fit emit x
    (GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true ↔ validProfile ord fit
      (fun g => hist.eval (Sum.elim x g) (.inr ())=true) word) ∧
      nativeTableWords t word=emittedWords hist ord fit emit x word := by
  intro t
  constructor
  · change GeometryOutput.validBit (GeometryFrameEncoding.compile _ _) _=true ↔ _
    rw [GeometryOutput.compiled_valid,profilePins_eval]
    exact exportRows_valid hist ord fit emit x word
  · funext i
    unfold nativeTableWords
    apply congrArg ParseBatchSort.value
    funext j
    exact (bit_eval (exportRows hist ord fit emit) (profilePins x) i j (Sum.elim word Fin.elim0)).trans
      ((profilePins_eval x word).symm ▸ exportRows_bit hist ord fit emit x word (i,j))

/-- The reserved table retains the actual geometry guard and the true original
emitter words for every possible physical broadcast. -/
theorem reserved_semantics (ceiling : ℕ) (word : Fin reserve → Bool) :
    let t := reservedGeometryTable hist ord fit emit x ceiling
    (GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true ↔ validProfile ord fit
      (fun g => hist.eval (Sum.elim x g) (.inr ())=true) word) ∧
      nativeTableWords t word=emittedWords hist ord fit emit x word := by
  intro t
  obtain ⟨guard,rows⟩ := geometry_semantics hist ord fit emit x word
  constructor
  · rw [show GeometryOutput.validBit t (Sum.elim word Fin.elim0)=_ from (geometryTable hist ord fit emit x).reserve_valid ..]
    exact guard
  · apply Eq.trans _ rows
    funext i
    unfold nativeTableWords
    apply congrArg ParseBatchSort.value
    exact funext fun j => (geometryTable hist ord fit emit x).reserve_bit ceiling _ i j

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryBootPaths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots JointHeader DiagonalResidueRAM

/-- The physical startup, copy, positive branch-word probe and conditional jump extend the
actual returning evaluation paths bijectively. They leave the returned words intact and add
their own measured number of ticks plus the two dispatch instructions. -/
theorem ProfilePaths.with_startup {w o k time dest : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {bank : Bank w} {mem : Memory w} {body : Code} {ok : Prop} {words : Fin o → ℕ} {resident : (Fin k → Bool) → Memory w → Prop}
    (f : BroadcastFrame) {trace ready saved} (boot : Runs pub mac bootHeader bank mem trace ready saved)
    (stable : f.Stable (readings ready)) (mode : (saved f.dst).val ≠ 0)
    (inside : ProfilePaths body k pub mac (Function.update ready 10 (saved f.dst)) saved ok time dest words resident) :
    ProfilePaths (withStartup body) k pub mac bank mem ok (traceCost trace+2+time) dest words resident := by
  obtain ⟨u,mu,pre,header,events,start,read⟩ := Runs.seq_iff.mp boot
  let dispatch := dispatchPrefix f saved pre header
  have effects := dispatchPrefix_effects f start read
  have code : selected f body saved = body := ite_eq_right mode
  have eqv : ∃ e : Returns (selected f body saved) pub mac (Function.update ready 10 (saved f.dst)) saved ≃
      Returns (withStartup body) pub mac bank mem, ∀ z, (e z).val = (dispatch++z.val.1,z.val.2) :=
    ⟨startupReturnEquiv f body start read stable, startupReturnEquiv_val f body start read stable⟩
  rw [code] at eqv
  obtain ⟨ext,added⟩ := eqv
  have timeD : traceCost dispatch ≤ traceCost trace+2 := by
    rw [events,Transmission.cost_append,start.deterministic_cost (by decide),read.deterministic_cost (by decide)]
    exact effects.1.cost
  have bitsD : dispatch.flatMap TeamRAM.Event.choices = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (effects.1.choices e he))
  refine ⟨ext.nonempty_congr.symm.trans inside.passes,?_,?_⟩
  · intro accepted
    obtain ⟨E,eff⟩ := inside.outputs accepted
    refine ⟨E.trans ext,fun g => ?_⟩
    simp only [Equiv.trans_apply,added,List.flatMap_append,bitsD,List.nil_append,Transmission.cost_append]
    have sign : signedWeight (dispatch++(E g).val.1) = 1 := by
      have plus : signedWeight dispatch = 1 := effects.2
      simpa only [signedWeight,List.map_append,List.prod_append,one_mul] using congrArg₂ (·*·) plus (eff g).2.2.1
    exact ⟨(eff g).1,Nat.add_le_add timeD (eff g).2.1,sign,(eff g).2.2.2⟩
  · intro path g choices
    obtain ⟨z,rfl⟩ := ext.surjective path
    rw [added,List.flatMap_append,bitsD,List.nil_append] at choices
    rw [added]; exact inside.memory z g choices

/-- Enlarge a verified runtime bound while retaining the same complete history equivalence. -/
theorem ProfilePaths.mono {w o k time later dest : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {bank : Bank w} {mem : Memory w} {body : Code} {ok : Prop} {words : Fin o → ℕ} {resident : (Fin k → Bool) → Memory w → Prop}
    (p : ProfilePaths body k pub mac bank mem ok time dest words resident) (h : time ≤ later) :
    ProfilePaths body k pub mac bank mem ok later dest words resident := by
  refine ⟨p.passes,fun good => ?_,p.memory⟩
  obtain ⟨E,hr⟩ := p.outputs good
  exact ⟨E,fun g => ⟨(hr g).1,((hr g).2.1).trans h,(hr g).2.2⟩⟩

/-- Project the physical resident-memory assertion to a form used by the subsequent stages. -/
theorem ProfilePaths.map_memory {w o k time dest : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {bank : Bank w} {mem : Memory w} {body : Code} {ok : Prop} {words : Fin o → ℕ}
    {source target : (Fin k → Bool) → Memory w → Prop}
    (p : ProfilePaths body k pub mac bank mem ok time dest words source) (h : ∀ g m, source g m → target g m) :
    ProfilePaths body k pub mac bank mem ok time dest words target :=
  ⟨p.passes,p.outputs,fun z g bits => h g _ (p.memory z g bits)⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryChosenTableGeometry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots VerifierNetwork
open RoutingISA RoutingISA.Pins GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a) (fit : fitsWith physical reg 32 r W a teams link n e)
variable (valuation entry totals : Fin (teams+1) → ℕ) (old : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)
variable {reserve o b gap : ℕ} (table : Table (Fin reserve ⊕ Fin 0) o b)
local notation "arena" => reader.startupArenaWith (n := n) (reg := reg) physical a link L.header
local notation "fresh" => StartupArena.next arena + gap
local notation "off" => StartupArena.literal arena/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size table) o b*W) r
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extWords" => fun u : Fin (teams+1) => Allocation.fields (old u) fresh reserve (Table.size table) o b off ell
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extWords u)
local notation "geometryBits" => fun _ : Fin (teams+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w := W)
  fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
variable (D : Packing.Directory.Layout) (boot : GeometryAdvice.Stripe) (bootBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot st bootBits geometryBits strings L.header
variable {claimsDim : ℕ} (word : Fin reserve → Bool) (decl : List Bool) (countBits extra : ℕ)
variable (claims : Fin (teams+1) → Fin claimsDim → ℕ)
local notation "hdr" => JointHeader.padded (JointHeader.evaluation (List.ofFn word++decl) countBits claims) extra

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
/-- The real profile interpreter accepts exactly the checked words on any common-header exterior, before route verification. -/
theorem ChosenReader.profile_startupTableCommonWith (length : (hdr).length = L.header)
    (wire : Exterior teams r link → Bool)
    (common : ∀ b, (L.exteriorEquiv wire).broadcast b = JointHeader.headerBits hdr length) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copies : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve (table).size o b W < 2^W) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let exterior := wire
    let F := G.processorFields u pin exterior B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let ok := GeometryOutput.validBit table (Sum.elim word Fin.elim0)=true
    ProfilePaths (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial ok
      (jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
        GeometryAdviceRate.ticks (table).size reserve o b W))
      (Allocation.dest fresh reserve (table).size o b) (nativeTableWords table word)
      (fun guess after => ∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
        JointHeader.BootHeaderState F f B.advice p pub hdr z saved ∧
        ∀ i < (arena).next, after i = Pins.preparedMemory B.layout (Pins.extendGuess guess) saved B.layout.count i) := by
  intro T B p pub G exterior F f initial ok
  have hdrLen : 1+reserve ≤ L.header := by
    rw [← length]; simp only [JointHeader.padded,List.length_append,JointHeader.evaluation_length,
      List.length_ofFn,List.length_replicate]; omega
  have positive : 0 < L.header := by omega
  have ceiling : (arena).next < 2^W := by
    apply lt_of_le_of_lt _ endFits
    unfold Allocation.stop Allocation.packed Allocation.dense Allocation.dest Allocation.temp; omega
  have fitsAll := reader.arena_fitsWith physical P S fit valuation entry totals extWords L u positive copies ceiling
  obtain ⟨tr,z,mz,run,tc,_,post,image⟩ := reader.arena_header_startupCommonWith physical P S fit valuation entry totals extWords
    L D boot st bootBits geometryBits strings hdr length wire common u pin mac bank regions positive copies ceiling
  have frame : (pub 0).val = (arena).frame := B.frameBase_word (S.publicWords u) fitsAll.1
  have original : B = (arena).operands u (adviceOffsetWith physical r 32 reg W n) p :=
    reader.siteOperands_arenaWith physical P S fit valuation entry totals extWords L u
  have clear := arena_pin_clear arena u (adviceOffsetWith physical r 32 reg W n) p
  rw [← original] at clear
  have cinput : PinClear B.layout 0 F.header.length := F.header_length ▸ clear.1
  have cframe : PinClear B.layout (pub 0).val 112 := frame ▸ clear.2.1
  have chdr : PinClear B.layout f.dst (hdr).length := length ▸ clear.2.2
  have before : f.dst+1+reserve ≤ (arena).next := by
    change (arena).broadcastBase+1+reserve ≤ (arena).next
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase
    change _ ≤ (arena).broadcastBase+L.header+(arena).count+(arena).count; omega
  have literal : (arena).literal = D.literal := by
    rw [← regions.literal]
    change entryLiteral _ (W+1) n (prefixCapacity r 32 reg W n+1+a) = entryLiteral _ (W+1) n (prefixCapacity r 32 reg W n+1)+a
    simp only [entryLiteral,Nat.add_assoc]
  have hw : 0 < W := by
    have one : 1 < 2^W := (by omega : 1 ≤ B.frameBase+112).trans_lt fitsAll.2.2.2.1.frameBound
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero] at one; omega
  have alloc : ProfileAllocation F f p pub D start a u.val boot (bootBits u) strings table
      fresh off ell (old u) := by
    refine ⟨image,rfl,?_,?_,before.trans (Nat.le_add_right _ _),width,?_,?_,?_,endFits⟩
    · rw [frame]; exact fitsAll.2.1
    · rw [frame]; exact Nat.le_add_right _ _
    · exact lt_of_lt_of_le (by decide : 0 < 1) (le_max_left ..)
    · have bounded := regions.geomEnd.trans (Nat.sub_le ..)
      exact bounded.trans_eq literal.symm
    · exact GeometryAdviceRate.stripe_capacity _ fitsAll.2.1.procs
  have mode : (mz f.dst).val ≠ 0 := by
    have core : JointHeader.FlatAt mz f.dst
        (JointHeader.spelling (List.ofFn word++decl) (DiagonalTallyRAM.broadcast countBits claims)) := post.header.left
    have zero := core ⟨0,by simp [JointHeader.spelling]⟩
    have one : mz f.dst = DiagonalResidueRAM.word W 1 := by simpa [JointHeader.spelling] using zero
    rw [one,DiagonalResidueRAM.word_val _ _ (Nat.one_lt_two_pow hw.ne')]; decide
  have inside := profile_paths_table table F f B.advice p pub mac (Function.update z 10 (mz f.dst)) mz
    word decl countBits extra claims (ProfileOperands.from_boot post) D start a u.val boot (bootBits u) strings
    fresh off ell (old u) alloc cinput cframe chdr fitsAll.2.2.2.2.2.2 fitsAll.2.2.2.2.1
  exact ((inside.with_startup f run post.registers mode).mono
    (Nat.add_le_add_right (Nat.add_le_add_right tc _) _)).map_memory (fun _ _ mem =>
      ⟨tr,z,mz,run,post,fun i hi => mem i (hi.trans_le (Nat.le_add_right _ _))⟩)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryChosenReservedGeometry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots VerifierNetwork
open RoutingISA RoutingISA.Pins GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a) (fit : fitsWith physical reg 32 r W a teams link n e)
variable (valuation entry totals : Fin (teams+1) → ℕ) (old : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)
variable {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V] {active reserve o b gap : ℕ}
variable (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fits : active ≤ reserve)
variable (emit : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : X → Bool)
variable (gateCeiling : ℕ) (gateFit : (geometryTable history order fits emit x).size ≤ gateCeiling)
local notation "arena" => reader.startupArenaWith (n := n) (reg := reg) physical a link L.header
local notation "fresh" => StartupArena.next arena + gap
local notation "table" => reservedGeometryTable history order fits emit x gateCeiling
local notation "off" => StartupArena.literal arena/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size table) o b*W) r
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extWords" => fun u : Fin (teams+1) => Allocation.fields (old u) fresh reserve (Table.size table) o b off ell
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extWords u)
local notation "geometryBits" => fun _ : Fin (teams+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w := W)
  fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
variable (D : Packing.Directory.Layout) (boot : GeometryAdvice.Stripe) (bootBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot st bootBits geometryBits strings L.header
variable {claimsDim : ℕ} (word : Fin reserve → Bool) (decl : List Bool) (countBits extra : ℕ)
variable (claims : Fin (teams+1) → Fin claimsDim → ℕ)
local notation "hdr" => JointHeader.padded (JointHeader.evaluation (List.ofFn word++decl) countBits claims) extra

private theorem profilePaths_eq {w count size : ℕ} {body : Code} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {bank : Bank w} {mem : Memory w}
    {resident : (Fin count → Bool) → Memory w → Prop} {p q : Prop} {t t' d d' : ℕ} {f g : Fin size → ℕ}
    (run : ProfilePaths body count pub mac bank mem p t d f resident)
    (guard : p ↔ q) (clock : t=t') (base : d=d') (words : f=g) :
    ProfilePaths body count pub mac bank mem q t' d' g resident := by
  rw [← propext guard,← clock,← base,← words]
  exact run

include gateFit in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
/-- On any exterior carrying this common broadcast, the native pin and geometry
reader returns exactly at the accepted padded words. The other wires are arbitrary. -/
theorem ChosenReader.reductionHelperf053596b46ec (length : (hdr).length = L.header)
    (wire : Exterior teams r link → Bool)
    (common : ∀ b, (L.exteriorEquiv wire).broadcast b = JointHeader.headerBits hdr length) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copies : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let exterior := wire
    let F := G.processorFields u pin exterior B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let ok := validProfile order fits (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    ProfilePaths (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial ok
      (jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
        GeometryAdviceRate.ticks gateCeiling reserve o b W))
      (Allocation.dest fresh reserve gateCeiling o b) (emittedWords history order fits emit x word)
      (fun guess after => ∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
        JointHeader.BootHeaderState F f B.advice p pub hdr z saved ∧
        ∀ i < (arena).next, after i = Pins.preparedMemory B.layout (Pins.extendGuess guess) saved B.layout.count i) := by
  intro T B p pub G exterior F f initial ok
  have size : (table).size=gateCeiling := (geometryTable history order fits emit x).reserve_size gateCeiling gateFit
  have endFits' : Allocation.stop fresh reserve (table).size o b W < 2^W := by rw [size]; exact endFits
  have run := reader.profile_startupTableCommonWith physical P S fit valuation entry totals old L table
    D boot bootBits strings word decl countBits extra claims length wire common u pin mac bank regions copies width endFits'
  obtain ⟨guard,rows⟩ := reserved_semantics history order fits emit x gateCeiling word
  change (GeometryOutput.validBit table (Sum.elim word Fin.elim0)=true ↔ ok) at guard
  exact profilePaths_eq run guard
    (congrArg (fun k => jointBudget p.bits.length W+f.readTicks+2+
      ((pinSetup.slots+17*B.layout.count+1)+GeometryAdviceRate.ticks k reserve o b W)) size)
    (congrArg (fun k => Allocation.dest fresh reserve k o b) size) rows

end Diagonal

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
open OAI.Computability.BorderVNP.Diagonal
open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots VerifierNetwork
open RoutingISA RoutingISA.Pins GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open scoped Classical
variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a) (fit : fitsWith physical reg 32 r W a teams link n e)
variable (valuation entry totals : Fin (teams+1) → ℕ) (old : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)
variable {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V] {active reserve o b gap : ℕ}
variable (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fits : active ≤ reserve)
variable (emit : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : X → Bool)
variable (gateCeiling : ℕ) (gateFit : (geometryTable history order fits emit x).size ≤ gateCeiling)
local notation "arena" => reader.startupArenaWith (n := n) (reg := reg) physical a link L.header
local notation "fresh" => StartupArena.next arena + gap
local notation "table" => reservedGeometryTable history order fits emit x gateCeiling
local notation "off" => StartupArena.literal arena/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size table) o b*W) r
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extWords" => fun u : Fin (teams+1) => Allocation.fields (old u) fresh reserve (Table.size table) o b off ell
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extWords u)
local notation "geometryBits" => fun _ : Fin (teams+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w := W)
  fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
variable (D : Packing.Directory.Layout) (boot : GeometryAdvice.Stripe) (bootBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot st bootBits geometryBits strings L.header
variable {claimsDim : ℕ} (word : Fin reserve → Bool) (decl : List Bool) (countBits extra : ℕ)
variable (claims : Fin (teams+1) → Fin claimsDim → ℕ)
local notation "hdr" => JointHeader.padded (JointHeader.evaluation (List.ofFn word++decl) countBits claims) extra
include gateFit in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
theorem solution (length : (hdr).length = L.header)
    (wire : Exterior teams r link → Bool)
    (common : ∀ b, (L.exteriorEquiv wire).broadcast b = JointHeader.headerBits hdr length) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copies : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let exterior := wire
    let F := G.processorFields u pin exterior B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let ok := validProfile order fits (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    ProfilePaths (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial ok
      (jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
        GeometryAdviceRate.ticks gateCeiling reserve o b W))
      (Allocation.dest fresh reserve gateCeiling o b) (emittedWords history order fits emit x word)
      (fun guess after => ∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
        JointHeader.BootHeaderState F f B.advice p pub hdr z saved ∧
        ∀ i < (arena).next, after i = Pins.preparedMemory B.layout (Pins.extendGuess guess) saved B.layout.count i) := by
  first
  | exact @OAI.Computability.BorderVNP.Diagonal.ChosenReader.reductionHelperf053596b46ec
  | apply OAI.Computability.BorderVNP.Diagonal.ChosenReader.reductionHelperf053596b46ec <;> assumption
end
