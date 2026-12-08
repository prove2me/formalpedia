-- Prove2me | Definitions.hex_3c.hex_06.Def_BorderPrefix433D06
-- name    : BorderPrefix433D06
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T21:41:34.73188+00:00
-- url     : https://prove2.me/theorems/3c0647c6-3504-5c69-800b-4f176e1594ec
-- title:
--   Site advice and the signed writer frame
-- statement:
--   The joint packet and native header specify the site advice, owned banks and writer frame used to prepare the shared route. Adapted from OpenAI's Lean development under Apache 2.0 for the field-general stretch theorem.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/RoutingISASignedPrepWriterFrame.lean

import Mathlib
import Definitions.hex_17.hex_d5.Def_BorderPrefix433D05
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
-- OAI.Computability.BorderVNP.TransmissionPinsComplete
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

/-- Section 11's substituted-index choices are in bijection with all returns of the
physical native fragment. Each return has positive sign, uses precisely its bit string,
fits the stated clock, and produces the specified copy of the live and substituted pins. -/
theorem preparePins_exact {w : ℕ} (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (hwidth : L.width ≤ L.count) (fits : LoopFits w L) :
    ∃ E : (Fin L.guessWidth → Bool) ≃ Return pub macros s m, ∀ b,
      (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
      traceCost (E b).val.1 ≤ pinSetup.slots + 17*L.count + 1 ∧
      (∀ e ∈ (E b).val.1, e.sign = .plus) ∧ Ready L L.count (E b).val.2.1 ∧
      (E b).val.2.2 = preparedMemory L (extendGuess b) m L.count := by
  have complete (b : Fin L.guessWidth → Bool) : ∃ z : Return pub macros s m,
      z.val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
      traceCost z.val.1 ≤ pinSetup.slots + 17*L.count + 1 ∧
      (∀ e ∈ z.val.1, e.sign = .plus) ∧ Ready L L.count z.val.2.1 ∧
      z.val.2.2 = preparedMemory L (extendGuess b) m L.count := by
    obtain ⟨es,t,r,ct,bits,hr⟩ := preparePins_run L pub macros m s (extendGuess b) frame hframe
      ht hs hc hwidth fits
    refine ⟨⟨⟨es,t,_⟩,r⟩, ?_, ct, preparePins_positive r, hr, rfl⟩
    change es.flatMap TeamRAM.Event.choices = _
    rw [bits]
    apply congrArg List.ofFn
    funext i
    exact dite_eq_left i.isLt
  choose run effects using complete
  exact ⟨returnEquiv run (fun b => (effects b).1), effects⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISARealization
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Natural-word room for the reachable label and mean tables, including separation
of the output label array from all cache writes. -/
structure Frame.Fitted (p : Frame) (w z : ℕ) (rows : ℕ → List Incident) (m : ℕ → ℕ) : Prop where
  /-- Number of legal labels. -/
  alphabet : p.Z = z+1
  /-- Last counted bin ordinal fits in a word. -/
  count : p.Z^2+p.Z < 2^w
  /-- Addresses of the final chosen labels. -/
  labels : ∀ c < p.cells, p.labels+c < 2^w
  /-- The label array is disjoint from the conditional-mean cache. -/
  distinct : ∀ c < p.cells, ∀ i < p.Z^2+p.Z, p.labels+c ≠ p.cacheAddr i
  /-- All candidate queries are safe on the natural prefix image. -/
  trials : ∀ c < p.cells, ∀ v : Fin (z+1),
    PassRoom p w c v.val (p.prefix z rows m c) (rows c) false
  /-- Updating the winning cache preserves its own incident input arrays. -/
  commits : ∀ c < p.cells, let t := p.prefix z rows m c
    PassRoom p w c (p.winner z c t (rows c)).val t (rows c) true

theorem commit_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (p : Frame) (c v : ℕ) (s : Bank w) (m : Memory w) (rows : List Incident)
    (h : p.registers s) (hc : (s 1).val = c) (hv : (s 2).val = v)
    (room : PassRoom p w c v (readings m) rows true) :
    ∃ tr t mt, Runs pub macros commit s m tr t mt ∧ traceCost tr ≤ p.passTicks rows ∧
      p.registers t ∧ readings mt = (p.bins c v (readings m) rows).image (readings m) (p.Z^2+p.Z) := by
  obtain ⟨tr,t,mt,run,cost,_,_,mem⟩ := framePass_run pub macros true p c v s m rows h hc hv
    room.room room.same room.fit
  exact ⟨_,_,_,run,cost,p.registers_run h run (by decide),mem⟩

theorem readings_update {w : ℕ} (m : Memory w) (k : ℕ) (v : Word w) :
    readings (Function.update m k v) = Function.update (readings m) k v.val := by
  funext j
  by_cases eq : j = k <;> simp [readings,eq]

theorem assignment {w z : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (p : Frame) (rows : ℕ → List Incident) (m₀ : ℕ → ℕ) (fit : p.Fitted w z rows m₀) :
    let pref := p.prefix z rows m₀
    let score := fun c (v : Fin (z+1)) => p.score c (pref c) (rows c) v.val
    AssignmentPass pub macros candidate commit p.cells p.labels
      (fun c => p.passTicks (rows c)+1) (fun c => p.passTicks (rows c)) score p.registers
      (fun c m => readings m = pref c) (fun c m => readings m = p.updated z c (pref c) (rows c)) := by
  intro pref score
  refine ⟨fun s h => ⟨h 19 (by decide), h 20 (by decide), h 21 (by decide)⟩,?_,fit.labels,?_,
    by decide,?_,?_⟩
  · intro s h k hk u
    apply p.registers_update h
    rcases hk with rfl|rfl|rfl <;> decide
  · intro c hc m image
    refine ⟨fun s h => ⟨(h.1 0 (by decide)).trans fit.alphabet, h.1 20 (by decide),h.1 23 (by decide)⟩,
      ?_,?_,?_⟩
    · intro s hs k hk u
      have off : k ∉ params := by rcases hk with rfl|rfl|rfl <;> decide
      have ne : (1 : Reg) ≠ k := by rcases hk with rfl|rfl|rfl <;> decide
      exact ⟨p.registers_update hs.1 off u,by rw [Function.update_of_ne ne]; exact hs.2⟩
    · intro k hk
      rcases hk with rfl|rfl|rfl <;> decide
    · intro v s hs hv
      obtain ⟨tr,t,run,cost,ht,cell,result⟩ := candidate_run pub macros p c v s m (rows c)
        hs.1 hs.2 hv (image ▸ fit.trials c hc v)
      rw [image] at result
      exact ⟨_,_,run,cost,⟨ht,cell⟩,result⟩
  · intro c hc s m hs cell image hv
    let v := p.winner z c (pref c) (rows c)
    change (s 2).val = v.val at hv
    obtain ⟨tr,t,mt,run,cost,ht,mem⟩ := commit_run pub macros p c v s m (rows c) hs cell hv
      (image ▸ fit.commits c hc)
    refine ⟨_,_,_,run,cost,ht,by simpa only [image,Frame.updated,v] using mem,?_⟩
    intro j hj
    apply Fin.ext
    change readings mt (p.labels+j) = readings m (p.labels+j)
    rw [mem]
    exact PassBins.image_off _ _ _ _ (fun i hi => fit.distinct j (hj.trans hc) i hi)
  · intro c _ m after v hv
    rw [readings_update,after,hv]
    rfl

/-- The actual native table returns the complete memory image, including the same first
minimizer as the unbounded natural calculation for each visited cell. The upper bound
counts the linked visits, arithmetic, all trials and commits, and frame reads. -/
theorem program_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (z : ℕ) (rows : ℕ → List Incident) (s : Bank w) (m : Memory w)
    (hf : (pub 0).val+56 < 2^w)
    (fit : (Frame.decode (pub 0).val (readings m)).Fitted w z rows (readings m)) :
    let p := Frame.decode (pub 0).val (readings m)
    let pref := p.prefix z rows (readings m)
    ∃ tr t mt, Runs pub macros program s m tr t mt ∧
      traceCost tr ≤ assignmentTicks setup.slots z p.cells (fun c => (rows c).length) ∧
      (t 1).val = p.cells ∧ readings mt = pref p.cells ∧
      ∀ c < p.cells, (mt (p.labels+c)).val = (p.winner z c (pref c) (rows c)).val := by
  intro p pref
  obtain ⟨gs,b,load,setupCost,params,zero⟩ := setup_run pub macros s m hf fit.count
  have ctx := assignment pub macros p rows (readings m) fit
  obtain ⟨fs,t,mt,run,cost,_,cells,mem,labels⟩ := assign_run ctx (c := 0) (Nat.zero_le _)
    b m params zero rfl (fun _ hj => (Nat.not_lt_zero _ hj).elim)
  refine ⟨_,t,mt,load.seq run,?_,cells,mem,labels⟩
  unfold assignmentTicks
  apply (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add setupCost ?_)
  have hz : p.Z = z+1 := fit.alphabet
  simpa only [Frame.passTicks,hz,scoreTicks,commitTicks,Nat.add_assoc] using cost

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABroadcastProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

theorem copy_agrees_iff {w : ℕ} (f : BroadcastFrame) {base : ℕ}
    (fit : f.Fits w base) (m : ℕ → ℕ) (mt : Memory w)
    (image : readings mt = f.copied m f.header) :
    (∀ v < f.teams, v ≠ f.team → ∀ j < f.header, mt (f.addr v j) = mt (f.dst+j)) ↔ f.Agrees m := by
  have eq (v : ℕ) (hv : v < f.teams) (hd : v ≠ f.team) (j : ℕ) (hj : j < f.header) :
      mt (f.addr v j) = mt (f.dst+j) ↔ m (f.addr v j) = m (f.addr f.partner j) := by
    have before : f.addr v j < f.dst :=
      (f.addr_lt_input fit hv hd (hj.trans_le fit.cap)).trans_le
        (fit.input.trans (by have := fit.frame; omega))
    rw [←Fin.val_inj]
    change readings mt (f.addr v j) = readings mt (f.dst+j) ↔ _
    rw [image, f.copied_before m f.header _ before, f.copied_at m hj]
  exact ⟨fun h v hv hd j hj ↦ (eq v hv hd j hj).mp (h v hv hd j hj),
    fun h v hv hd j hj ↦ (eq v hv hd j hj).mpr (h v hv hd j hj)⟩

/-- On actual Boolean input words, the native broadcast checker returns exactly
when the physical prefixes agree. Its returned scratch memory contains the
reference prefix and preserves all words outside that interval. -/
theorem readBroadcast_test {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings m)) :
    TestRun pub macros readBroadcast s m f.readTicks (f.Agrees (readings m))
      (fun z ↦ f.Stable z.reg ∧ z.mem = f.copied (readings m) f.header) := by
  obtain ⟨es,t,first,cost,stable⟩ := headerSetup_run f pub macros s m image fit
  have setup : BoundedRun pub macros headerSetup s m headerSetup.slots
      (fun z ↦ f.Stable z.reg ∧ z.mem = readings m) := ⟨es,t,m,first,cost,stable,rfl⟩
  let P (z : NatState) := f.Stable z.reg ∧ z.mem = f.copied (readings m) f.header
  have compare (u : Bank w) (mu : Memory w) (hp : P (.ofWords u mu)) :
      TestRun pub macros compareHeaders u mu (2+f.teams*(6+f.header*(compareHeaderBit.slots+1)))
        (f.Agrees (readings m)) P := by
    obtain ⟨st,hm⟩ := hp
    change readings mu = f.copied (readings m) f.header at hm
    have img : f.At (readings pub) (readings mu) := hm ▸ f.copied_image fit image _
    have same := copy_agrees_iff f fit (readings m) mu hm
    constructor
    · intro h
      obtain ⟨fs,z,run,cap,kept,_⟩ := compareHeaders_run f img fit st (same.mpr h) (macros := macros)
      exact ⟨fs,z,mu,run,cap,kept,hm⟩
    · intro fs z mz run
      obtain ⟨rfl,st',_,agree⟩ := compareHeaders_sound f img fit st run
      exact ⟨same.mp agree,st',hm⟩
  have tail (u : Bank w) (mu : Memory w) (hp : f.Stable (readings u) ∧ readings mu = readings m) :
      TestRun pub macros (.seq copyHeader compareHeaders) u mu
        ((2+f.header*(copyHeaderBit.slots+1))+(2+f.teams*(6+f.header*(compareHeaderBit.slots+1))))
        (True ∧ f.Agrees (readings m)) P := by
    obtain ⟨st,hm⟩ := hp
    have same : mu = m := funext fun j ↦ Fin.ext (congrFun hm j)
    subst mu
    exact ((copyHeader_run f pub macros u m image fit bits st).asTest (by decide)).seq compare
  exact ((setup.asTest (by decide)).seq tail).mono le_rfl (by simp) (fun _ h ↦ h)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelDirectoryProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- Initialization and choice use only deterministic team instructions. -/
theorem directoryProgram_deterministic : directoryProgram.deterministic = true := by decide

/-- The constants in the initialization bound count actual row slots and both loop ends. -/
theorem initTicks_eq (l : Layout) : initTicks l = setup.slots + (Phase.clear.ticks l +
    (Phase.cable.ticks l + (Phase.delivery.ticks l + (Phase.cableBins.ticks l + Phase.dataBins.ticks l)))) := by
  change initTicks l = 53 + (l.cells*6+2+(l.cableCount*40+2+(l.deliveryCount*13+2+
    (l.labels*l.labels*4+2+(l.labels*5+2)))))
  unfold initTicks
  ring

/-- From the original frame, with arbitrary starting registers, the combined
native execution returns the chooser's full memory image and the winning label
word at every cell. Its tick count includes both initialization and all scans. -/
theorem directoryProgram_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (z : ℕ) (s : Bank w) (m : Memory w) :
    let before := readings m
    let l := layout (pub 0).val before
    let p := LabelTrial.Frame.decode (pub 0).val before
    let rows := directoryRows l before
    let initial := (image l before).mem
    let pref := p.prefix z rows initial
    (pub 0).val+56 < l.heads → (pub 0).val+56 < 2^w →
    Allocated l → Endpoints l before → Fits l w before → p.Fitted w z rows initial →
    ∃ tr t mt, Runs pub macros directoryProgram s m tr t mt ∧
      traceCost tr ≤ initTicks l + LabelTrial.assignmentTicks LabelTrial.setup.slots z l.cells
        (fun c => (rows c).length) ∧
      (t 1).val = l.cells ∧ readings mt = pref l.cells ∧
      ∀ c < l.cells, (mt (p.labels+c)).val = (p.winner z c (pref c) (rows c)).val := by
  intro before l p rows initial pref frame hf al ep fit chooser
  have hz : l.labels*l.labels < 2^w := by
    have count := chooser.count
    change l.labels^2+l.labels < 2^w at count
    rw [pow_two] at count
    omega
  obtain ⟨es,u,mu,build,bc,ready⟩ := program_runs pub macros s m hf hz (room_of_fits l before w al ep fit)
  have mem : readings mu = initial := ready.2.2.2
  have untouched := (image_view l before al ep).input
  have field (k : ℕ) (hk : k ≤ 56) : readings mu ((pub 0).val+k) = before ((pub 0).val+k) := by
    rw [mem]; exact untouched _ (by omega)
  have eq : LabelTrial.Frame.decode (pub 0).val (readings mu) = p := by
    dsimp only [p,LabelTrial.Frame.decode]
    simp only [field _ (by decide : 56 ≤ 56),field _ (by decide : 11 ≤ 56),
      field _ (by decide : 48 ≤ 56),field _ (by decide : 49 ≤ 56),field _ (by decide : 50 ≤ 56),
      field _ (by decide : 51 ≤ 56),field _ (by decide : 52 ≤ 56),field _ (by decide : 53 ≤ 56)]
  obtain ⟨fs,t,mt,choose,fc,endCell,table,win⟩ := LabelTrial.program_run pub macros z rows u mu hf
    (by rw [eq,mem]; exact chooser)
  rw [eq] at fc endCell table win
  rw [mem] at table win
  refine ⟨es++fs,t,mt,build.seq choose,?_,endCell,table,win⟩
  rw [initTicks_eq]
  exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add bc fc)

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelTrialTables
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube Cube.MeanChoice Cube.LabelIndex Finset
open scoped BigOperators

/-- The two outputs of the native incident scan are the semantic before and after subtotals
of the sparse traffic tables, with both types of bins in their actual public order. -/
theorem Frame.incident_tables {z : ℕ} (p : Frame) (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before)
    (m : ℕ → ℕ) (c : Fin l.cells) (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (v : Fin (z+1))
    (hz : p.Z = z+1) (prior : ∀ o, o ∈ s ↔ o < c)
    (read : ∀ o : Fin l.cells, o < c → m (p.labels+o.val) = (x o).val)
    (demand : m (p.demands+c.val) = sumWidth
      (fun i => if (deliveryAt l before i).1 = c.val then (deliveryAt l before i).2 else 0) l.deliveryCount)
    (j : MeanChoice.Bins z) :
    p.incident c.val v.val (binOrdinal z j).val m (incidents (cableAt l before) c.val l.cableCount) =
      (incidentSum (fromTables l before ep) c s x j,
       incidentSum (fromTables l before ep) c (insert c s) (Function.update x c v) j) := by
  rcases j with ⟨u,t⟩|u
  · obtain ⟨hi,hu,ht⟩ := binOrdinal_cable_decode u t
    simp only [Frame.incident,Frame.query,hz,hi,ite_true,hu,ht]
    exact cable_subtotals l before ep m c s x v u t p.labels p.nodes prior read
  · obtain ⟨hi,hu⟩ := binOrdinal_data_decode u
    have hc := (prior c).not.mpr (lt_irrefl c)
    simp only [Frame.incident,hz,not_lt.mpr hi,ite_false,hu,demand,data_subtotal,factor,hc,
      mem_insert_self,Function.update_self,mul_one]
    by_cases h : v = u
    · simp only [h,ite_true]
    · have ne : v.val ≠ u.val := fun hv => h (Fin.ext hv)
      simp only [h,ne,ite_false,ite_true,mul_zero]

/-- A complete pass returns the exact natural score used to choose this cell's next label. -/
theorem Frame.score_tables {z : ℕ} (p : Frame) (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before)
    (m : ℕ → ℕ) (c : Fin l.cells) (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (v : Fin (z+1))
    (hz : p.Z = z+1) (prior : ∀ o, o ∈ s ↔ o < c)
    (read : ∀ o : Fin l.cells, o < c → m (p.labels+o.val) = (x o).val)
    (demand : m (p.demands+c.val) = sumWidth
      (fun i => if (deliveryAt l before i).1 = c.val then (deliveryAt l before i).2 else 0) l.deliveryCount)
    (means : ∀ j, m (p.cacheAddr (binOrdinal z j).val) = cache (fromTables l before ep) s x j) :
    p.score c.val m (incidents (cableAt l before) c.val l.cableCount) v.val = scoreNat (fromTables l before ep) s x c v := by
  rw [Frame.score,hz]
  apply pass_score_eq _ _ _ _ _ _ _ means
  intro j; exact congrArg Prod.snd (p.incident_tables l before ep m c s x v hz prior read demand j)

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelStageCache
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube Cube.MeanChoice Cube.LabelIndex Finset

/-- Memory readback for the assigned prefix and the current conditional means. -/
structure StageView (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before) (labelBase z k : ℕ)
    (initial current : ℕ → ℕ) : Prop where
  /-- Every label word below the native cursor is the corresponding selected label. -/
  labels : ∀ c : Fin l.cells, c.val < k → current (labelBase+c.val) = (stage (fromTables l before ep) z k c).val
  /-- Every cache word is the scaled conditional mean on exactly that prefix of cells. -/
  means : ∀ j, current ((l.trialFrame labelBase).cacheAddr (binOrdinal z j).val) =
    cache (fromTables l before ep) (cellsBefore l.cells k) (stage (fromTables l before ep) z k) j
  /-- Heads, linked rows, and per-cell demands retain their initialized values. -/
  inputs : ∀ a, l.heads ≤ a → a < l.cableMean → current a = initial a

theorem first_stage {l : Layout} {before : ℕ → ℕ} (ep : Endpoints l before)
    (a : Acc) (view : View l before a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (labelBase z : ℕ) (hz : l.labels = z+1) : StageView l before ep labelBase z 0 a.mem a.mem := by
  constructor
  · intro c hc; omega
  · have empty : cellsBefore l.cells 0 = ∅ := by simp [cellsBefore]
    intro j
    rw [empty]
    rcases j with ⟨u,t⟩|u
    · obtain ⟨hi,_,_⟩ := binOrdinal_cable_decode u t
      rw [empty_cable_cache]
      change a.mem (if _ < l.labels^2 then l.cableMean+_ else l.dataMean+_) = _
      rw [hz,ite_eq_left hi]
      exact (view.pairs _ (by simpa [hz,pow_two] using hi)).trans view.cableTotal
    · obtain ⟨hi,hu⟩ := binOrdinal_data_decode u
      rw [empty_data_cache]
      change a.mem (if _ < l.labels^2 then l.cableMean+_ else l.dataMean+_) = _
      simp only [Layout.trialFrame,hz,not_lt.mpr hi,ite_false,hu]
      rw [view.bins u.val (by rw [hz]; exact u.isLt),view.dataTotal,hz]
  · exact fun _ _ _ => rfl

/-- The full prefix of the physical scoring and commit table agrees with the ascending
semantic minimizer after every stage, on both the chosen labels and the scaled mean cache. -/
theorem stage_cache (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before) (al : Allocated l)
    (a : Acc) (view : View l before a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (labelBase z : ℕ) (hz : l.labels = z+1) (separate : labelBase+l.cells ≤ l.heads)
    (k : ℕ) (hk : k ≤ l.cells) :
    StageView l before ep labelBase z k a.mem ((l.trialFrame labelBase).prefix z
      (fun c => incidents (cableAt l before) c l.cableCount) a.mem k) := by
  let p := l.trialFrame labelBase
  let es := fun c => incidents (cableAt l before) c l.cableCount
  let rows := fromTables l before ep
  have seg : p.cables+p.Z^2 ≤ p.data := by simpa only [p,Layout.trialFrame,pow_two] using al.cableMean
  induction k with
  | zero => exact first_stage ep a view labelBase z hz
  | succ k ih =>
    have ok : k < l.cells := hk
    let c : Fin l.cells := ⟨k,ok⟩
    let old := p.prefix z es a.mem k
    let s := cellsBefore l.cells k
    let x := stage rows z k
    let v := firstMinimum (scoreNat rows s x c)
    let pass := p.bins c.val v.val old (es k)
    let mid := pass.image old (p.Z^2+p.Z)
    have oldView : StageView l before ep labelBase z k a.mem old := ih ok.le
    have prior (o : Fin l.cells) : o ∈ s ↔ o < c := by simp [s,cellsBefore,Fin.lt_def,c]
    have read (o : Fin l.cells) (h : o < c) : old (p.labels+o.val) = (x o).val := oldView.labels o h
    have he := al.heads
    have hn := al.nodes
    have hd := al.data
    have demand : old (p.demands+c.val) = sumWidth
        (fun i => if (deliveryAt l before i).1 = c.val then (deliveryAt l before i).2 else 0) l.deliveryCount :=
      (oldView.inputs _ (by change l.heads ≤ l.data+k; omega) (by change l.data+k < l.cableMean; omega)).trans
        (view.data k ok)
    have chosen : p.winner z k old (es k) = v := congrArg firstMinimum (funext fun u =>
      p.score_tables l before ep old c s x u hz prior read demand oldView.means)
    have incident (j) := p.incident_tables l before ep old c s x v hz prior read demand j
    have off (addr : ℕ) (h : addr < l.cableMean) : mid addr = old addr := by
      apply pass.image_off
      intro j _ eq
      have low := p.cacheAddr_lower seg j
      change p.cables ≤ p.cacheAddr j at low
      change addr = p.cacheAddr j at eq
      change addr < p.cables at h; omega
    have writes : p.prefix z es a.mem (k+1) = Function.update mid (labelBase+k) v.val := by
      change Function.update (p.updated z k old (es k)) (labelBase+k) (p.winner z k old (es k)).val = _
      rw [Frame.updated,chosen]
    have semantic : stage rows z (k+1) = Function.update x c v := by rw [stage,dite_eq_left ok]
    have fixed : cellsBefore l.cells (k+1) = insert c s := cellsBefore_succ ok
    change StageView l before ep labelBase z (k+1) a.mem (p.prefix z es a.mem (k+1))
    rw [writes]
    constructor
    · intro o h
      change Function.update mid (labelBase+k) v.val (labelBase+o.val) = (stage rows z (k+1) o).val
      rw [semantic]
      by_cases same : o = c
      · subst o; simp [c]
      · have hn : o.val ≠ k := fun hv => same (Fin.ext hv)
        rw [Function.update_of_ne (show labelBase+o.val ≠ labelBase+k by omega),Function.update_of_ne same,
          off _ (by omega)]
        exact oldView.labels o (by omega)
    · intro j
      change Function.update mid (labelBase+k) v.val (p.cacheAddr (binOrdinal z j).val) =
        cache rows (cellsBefore l.cells (k+1)) (stage rows z (k+1)) j
      have low := p.cacheAddr_lower seg (binOrdinal z j).val
      change l.cableMean ≤ _ at low
      rw [Function.update_of_ne (show p.cacheAddr (binOrdinal z j).val ≠ labelBase+k by omega),semantic,fixed]
      change pass.image old (p.Z^2+p.Z) (pass.addr (binOrdinal z j).val) = _
      rw [show p.Z = z+1 from hz]
      exact commit_image_cache rows s x c v pass old oldView.means
        (fun b => congrArg Prod.fst (incident b)) (fun b => congrArg Prod.snd (incident b))
        (fun _ _ eq => p.cacheAddr_injective seg eq) j
    · intro addr h₁ h₂
      rw [Function.update_of_ne (show addr ≠ labelBase+k by omega),off addr h₂]
      exact oldView.inputs addr h₁ h₂

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.LabelIndexChooserSpace
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

/-- Completed cell decisions alter only cache words and the labels already assigned. -/
theorem Frame.prefix_off (p : Frame) (z : ℕ) (rows : ℕ → List Incident) (m : ℕ → ℕ) (c a : ℕ)
    (cache : ∀ i < p.Z^2+p.Z, a ≠ p.cacheAddr i) (lab : ∀ j < c, a ≠ p.labels+j) :
    p.prefix z rows m c a = m a := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Frame.prefix,Function.update_of_ne (lab c (Nat.lt_succ_self _))]
    unfold Frame.updated
    rw [PassBins.image_off _ _ _ a cache]
    exact ih fun j hj => lab j (Nat.lt_succ_of_lt hj)

theorem sums_congr (q : Query) (m n : ℕ → ℕ) (es : List Incident)
    (labels : ∀ e ∈ es, m (q.labels+e.other) = n (q.labels+e.other)) : q.sums m es = q.sums n es := by
  have eq : es.map (q.weights m) = es.map (q.weights n) := List.map_congr_left fun e he =>
    by simp only [Query.weights,labels e he]
  simpa only [Query.sums,List.map_map,Function.comp_def] using congrArg (fun xs : List (ℕ×ℕ) =>
    ((xs.map Prod.fst).sum,(xs.map Prod.snd).sum)) eq

/-- Numerators are functions only of the incident endpoint labels and the cell's own demand. -/
theorem Frame.incident_congr (p : Frame) (c v i : ℕ) (m n : ℕ → ℕ) (es : List Incident)
    (labs : ∀ e ∈ es, m (p.labels+e.other) = n (p.labels+e.other))
    (data : m (p.demands+c) = n (p.demands+c)) :
    p.incident c v i m es = p.incident c v i n es := by
  unfold incident
  split
  · exact sums_congr _ m n es labs
  · rw [data]

end RoutingISA.LabelTrial

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- A cache word always belongs to one of the two allocated bin segments. -/
theorem cache_between (l : Layout) (al : Allocated l) (lab i : ℕ) (hi : i < l.labels^2+l.labels) :
    l.cableMean ≤ (l.trialFrame lab).cacheAddr i ∧ (l.trialFrame lab).cacheAddr i < l.dataMean+l.labels := by
  have sep := al.cableMean
  rw [← pow_two] at sep
  change l.cableMean ≤ (if i < l.labels^2 then l.cableMean+i else l.dataMean+(i-l.labels^2)) ∧ _
  dsimp only [Layout.trialFrame,Frame.cacheAddr]
  split <;> omega

/-- The output label array can be placed before the heads or after the final cache. -/
def LabelSegment (l : Layout) (lab : ℕ) : Prop :=
  lab+l.cells ≤ l.heads ∨ l.dataMean+l.labels ≤ lab

/-- The endpoint label of any real cell is outside the whole bin cache. -/
theorem LabelSegment.off_cache {l : Layout} {lab : ℕ} (placement : LabelSegment l lab)
    (al : Allocated l) {c i : ℕ} (hc : c < l.cells) (hi : i < l.labels^2+l.labels) :
    lab+c ≠ (l.trialFrame lab).cacheAddr i := by
  have bounds := cache_between l al lab i hi
  have heads := al.heads
  have nodes := al.nodes
  have data := al.data
  unfold LabelSegment at placement
  omega

/-- Words between the heads and the first cache survive every completed cell. -/
theorem prefix_directory {l : Layout} (al : Allocated l) {lab : ℕ} (placement : LabelSegment l lab)
    (z : ℕ) (rows : ℕ → List Incident) (m : ℕ → ℕ) (c a : ℕ) (hc : c ≤ l.cells)
    (lo : l.heads ≤ a) (hi : a < l.cableMean) :
    (l.trialFrame lab).prefix z rows m c a = m a := by
  apply Frame.prefix_off
  · intro i h
    have bounds := cache_between l al lab i h
    omega
  · intro j hj
    change a ≠ lab+j
    have sep := al.cableMean
    unfold LabelSegment at placement
    omega

/-- Public word bounds for the source directory and its cable and demand sums. -/
structure ChooserSpace (l : Layout) (m : ℕ → ℕ) (lab w : ℕ) : Prop where
  /-- The final cache segment fits in the word address space. -/
  endAddr : l.dataMean+l.labels ≤ 2^w
  /-- All label words fit in the same address space. -/
  labelAddr : lab+l.cells ≤ 2^w
  /-- All cable subtotals, scaled by the common denominator, fit. -/
  cableCap : sumWidth (Cable.width ∘ cableAt l m) l.cableCount*l.labels^2 < 2^w
  /-- All scaled demand subtotals fit. -/
  dataCap : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*l.labels^2 < 2^w

/-- Native scan guards and numerators on a partially written bin pass agree with those on
the current prefix. The addresses come from the initialized sparse directory. -/
theorem indexed_pass_space {l : Layout} {m : ℕ → ℕ} {a : Acc}
    (view : View l m a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (al : Allocated l) (ep : Endpoints l m) {lab w : ℕ} (placement : LabelSegment l lab)
    (space : ChooserSpace l m lab w) (z c v i : ℕ) (commit : Bool)
    (hz : 0 < l.labels) (hc : c < l.cells) (hi : i < l.labels^2+l.labels) :
    let p := l.trialFrame lab
    let rows := fun j => incidents (cableAt l m) j l.cableCount
    let t := p.prefix z rows a.mem c
    let cur := (p.bins c v t (rows c)).memory commit t i
    p.room w c v i cur (rows c) ∧ p.incident c v i cur (rows c) = p.incident c v i t (rows c) := by
  intro p rows t cur
  have untouched (x : ℕ) (off : ∀ j < i, x ≠ p.cacheAddr j) : cur x = t x := by
    cases commit with
    | false => rfl
    | true => exact (p.bins c v t (rows c)).image_off t i x off
  have prev (x : ℕ) (lo : l.heads ≤ x) (high : x < l.cableMean) : cur x = a.mem x := by
    rw [untouched x (fun j hj eq => by have hlow : l.cableMean ≤ p.cacheAddr j := (cache_between l al lab j (hj.trans hi)).1; omega)]
    exact prefix_directory al placement z rows a.mem c x hc.le lo high
  have heads := al.heads
  have nodes := al.nodes
  have data := al.data
  have de := untouched (l.data+c) (fun j hj eq => by
    have hlow : l.cableMean ≤ p.cacheAddr j := (cache_between l al lab j (hj.trans hi)).1; omega)
  refine ⟨frame_room view al ep cur lab w c v i hz hc hi (prev _ (by omega) (by omega))
    (fun x lo high => prev x (by omega) (by omega)) (prev _ (by omega) (by omega))
    space.endAddr space.labelAddr space.cableCap space.dataCap, p.incident_congr c v i cur t (rows c) ?_ de⟩
  intro e he
  have hb := (incidents_bounded l m ep c le_rfl).1 e he
  exact untouched _ (fun j hj => placement.off_cache al hb (hj.trans hi))

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.LabelIndexChooserFit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial MeanChoice

/-- At each trial the old cache and both incident subtotals are the scaled means for
the original traffic table. The pinned set and label map can vary with the cell. -/
def IndexedBinMeans (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (lab z : ℕ) (initial : ℕ → ℕ) : Prop :=
  ∀ (c : Fin l.cells) (v : Fin (z+1)),
    let p := l.trialFrame lab
    let rows := fun j => incidents (cableAt l m) j l.cableCount
    let t := p.prefix z rows initial c.val
    let b := p.bins c.val v.val t (rows c.val)
    let traffic := fromTables l m ep
    ∃ (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)),
      (∀ j, t (b.addr (binOrdinal z j).val) = cache traffic s x j) ∧
      (∀ j, b.before (binOrdinal z j).val = incidentSum traffic c s x j) ∧
      (∀ j, b.after (binOrdinal z j).val =
        incidentSum traffic c (insert c s) (Function.update x c v) j)

/-- All native cell and bin passes fit the allocated address space and selected word
width. The hypotheses bound only the public layout, raw volumes and mathematical means. -/
theorem indexed_frame_fitted {l : Layout} {m : ℕ → ℕ} {a : Acc}
    (view : View l m a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (al : Allocated l) (ep : Endpoints l m) {lab w z : ℕ} (placement : LabelSegment l lab)
    (space : ChooserSpace l m lab w) (hz : l.labels = z+1)
    (count : l.labels^2+l.labels < 2^w)
    (cacheCap : totalWidth (fromTables l m ep)*(z+1)^2 < 2^w)
    (scoreCap : 2*(z+1)^6*(totalWidth (fromTables l m ep))^2 < 2^w)
    (model : IndexedBinMeans l m ep lab z a.mem) :
    (l.trialFrame lab).Fitted w z (fun j => incidents (cableAt l m) j l.cableCount) a.mem := by
  let p := l.trialFrame lab
  let rows j := incidents (cableAt l m) j l.cableCount
  have labels := space.labelAddr
  have sep : p.cables+p.Z^2 ≤ p.data := by simpa only [p,Layout.trialFrame,pow_two] using al.cableMean
  have both (c : Fin l.cells) (v : Fin (z+1)) (change : Bool) :
      PassRoom p w c.val v.val (p.prefix z rows a.mem c.val) (rows c.val) change := by
    have src (i : ℕ) (hi : i < p.Z^2+p.Z) :=
      indexed_pass_space view al ep placement space z c.val v.val i change
        (hz ▸ Nat.zero_lt_succ _) c.isLt hi
    refine ⟨fun i hi => (src i hi).1,fun i hi => (src i hi).2,?_⟩
    intro i hi
    let t := p.prefix z rows a.mem c.val
    let b := p.bins c.val v.val t (rows c.val)
    obtain ⟨s,x,means,old,new⟩ := model c v
    have small : i < (z+1)^2+(z+1) := by simpa only [p,Layout.trialFrame,hz] using hi
    cases change
    · exact trial_fits (fromTables l m ep) s x c v b t means new 0
        (by simpa only [Nat.zero_add] using scoreCap) i small
    · exact commit_fits (fromTables l m ep) s x c v b t means old new cacheCap i 0 small
        fun j hj eq => (Nat.ne_of_gt hj) (p.cacheAddr_injective sep eq)
  refine ⟨hz,count,fun c hc => ?_,fun _ hc _ hi => placement.off_cache al hc hi,?_,?_⟩
  · change lab+c < 2^w
    change c < l.cells at hc
    omega
  · intro c hc v
    exact both ⟨c,hc⟩ v false
  · intro c hc
    exact both ⟨c,hc⟩ (p.winner z c (p.prefix z rows a.mem c) (rows c)) true

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeMeanPhysicalTables
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open MeanChoice LabelIndex Crossing Finset

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)
variable {A : Type*} [Fintype A] (recv : A → Cell) (dataWidth : A → ℕ)

/-- A native label scan starts with the cache decoded from the original traffic tables. -/
def tableCodes (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (z : ℕ) : Fin l.cells → Fin (z+1) :=
  scanNat (fromTables l m ep) (List.finRange l.cells) ∅ (fun _ => 0) (cache (fromTables l m ep) ∅ (fun _ => 0))

/-- Visiting the actual cells in increasing public ordinal order yields their original
physical packing codes, including sparse arrays and absorbed edges. -/
theorem tableCodes_eq_meanPackedCodes (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (cells : Cell ≃ Fin l.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount} {dataOrd : A ↪ Fin l.deliveryCount}
    (p : RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd)) (z : ℕ) :
    tableCodes l m ep z = meanPackedCodes N cell recv dataWidth ((List.finRange l.cells).map cells.symm) z ∘ cells.symm := by
  let cs := (List.finRange l.cells).map cells.symm
  have order : cs.map cells = List.finRange l.cells := by simp [cs,List.map_map,Function.comp_def]
  have h := p.scan cs ∅ (fun _ => (0 : Fin (z+1)))
  rw [order,map_empty] at h
  have hf := scanNat_eq_follow (crossSrc N cell) (crossDst N cell) recv (crossWidth N cell) dataWidth
    (fun e => e.property) cs ∅ (fun _ => (0 : Fin (z+1)))
  change tableCodes l m ep z = (scanNat (networkRows N cell recv dataWidth) cs ∅ (fun _ => 0)
    (cache (networkRows N cell recv dataWidth) ∅ (fun _ => 0))) ∘ cells.symm at h
  rw [hf] at h
  exact h

/-- Decoding an output symbol from the physical arrays produces the same product label
used for the directed packet bins. -/
theorem decoded_tableCodes (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (cells : Cell ≃ Fin l.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount} {dataOrd : A ↪ Fin l.deliveryCount}
    (p : RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd))
    (n d : ℕ) (hd : 0 < d) (c : Cell) :
    decodeProduct n d hd (tableCodes l m ep (d^(n+1)-1) (cells c)) =
      meanPackedLabel N cell recv dataWidth ((List.finRange l.cells).map cells.symm) n d hd c := by
  rw [tableCodes_eq_meanPackedCodes N cell recv dataWidth l m ep cells p]
  simp [meanPackedLabel]

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelStageScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube Cube.MeanChoice

variable {n : ℕ} {I : Type*} [Fintype I]

/-- The forward ordinal loop and the list-based recursive sparse scan have the same
result at their normal end, including the case of an empty set of cells. -/
theorem stage_eq_scanNat (rows : I → Traffic (Fin n)) (z : ℕ) :
    stage rows z n = scanNat rows (List.finRange n) ∅ (fun _ => 0) (cache rows ∅ (fun _ => 0)) := by
  let rest (k : ℕ) := scanNat rows ((List.finRange n).drop k) (cellsBefore n k)
    (stage rows z k) (cache rows (cellsBefore n k) (stage rows z k))
  have step (k : ℕ) (h : k < n) : rest k = rest (k+1) := by
    let c : Fin n := ⟨k,h⟩
    have split : (List.finRange n).drop k = c :: (List.finRange n).drop (k+1) := by
      have len : k < (List.finRange n).length := by simpa using h
      have front : (List.finRange n)[k] = c := List.getElem_finRange len
      exact (List.cons_getElem_drop_succ (h := len)).symm.trans
        (congrArg (fun a => a :: (List.finRange n).drop (k+1)) front)
    have fresh : c ∉ cellsBefore n k := by simp [c,cellsBefore]
    dsimp only [rest]
    rw [split,scanNat,ite_eq_right fresh,stage,dite_eq_left h,cellsBefore_succ h]
    simp only [scoreNat,commit_cache]
    rfl
  have all (k : ℕ) (h : k ≤ n) : rest 0 = rest k := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (step k (by omega))
  have h := all n le_rfl
  have done : (List.finRange n).drop n = [] := List.drop_eq_nil_iff.mpr (by simp)
  simpa [rest,done,cellsBefore,scanNat,stage] using h.symm

/-- Applied to the actual decoded traffic arrays, the last native ordinal stage is the
input used by the physical balanced-label calculation. -/
theorem stage_tables (l : Cube.LabelIndex.Layout) (m : ℕ → ℕ) (ep : Cube.LabelIndex.Endpoints l m) (z : ℕ) :
    stage (Cube.LabelIndex.fromTables l m ep) z l.cells = Cube.Physical.tableCodes l m ep z :=
  stage_eq_scanNat _ _

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeSharedRowsEmission
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The final count, all genuine shared records, and the retained prefix and outside contents. -/
structure Layout.Emitted (l : Layout) (before after : ℕ → ℕ) : Prop where
  /-- Count of data records and of all distinct symbol pairs together. -/
  count : after (l.frame+13) = l.dataCount+l.groups.choose 2
  /-- All seven words as actually consumed by the transmission scheduler. -/
  rows : ∀ t < l.groups, ∀ s < t, ∀ j : Fin 7,
    after (l.address (l.rowIndex s t)+j.val) = l.row before s t j
  /-- Addresses outside the shared suffix retain their values, except the count field itself. -/
  outside : ∀ x, x ≠ l.frame+13 →
    (x < l.address l.dataCount ∨ l.address (l.dataCount+l.groups.choose 2) ≤ x) → after x = before x

theorem run_commit {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) (hf : (pub 0).val = l.frame)
    (bank : Bank w) (m : Memory w) (out : OuterState l before l.groups (.ofWords bank m)) :
    BoundedRun pub macros commit bank m commit.slots (fun z => l.Emitted before z.mem) := by
  have hp : readings pub 0 = l.frame := hf
  have hc : (bank 15).val = l.dataCount+l.groups.choose 2 := by
    change (NatState.ofWords bank m).reg 15 = _
    simpa only [Layout.rowIndex,Nat.add_zero] using out.cursor
  have addr : l.frame+13 < 2^w := by have := fit.headers.1; omega
  have safe : commit.fixedSafe w (readings pub) (.ofWords bank m) := by
    simp (config := {decide := true}) [commit,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
      Code.evalNat,addressOpFits,hp,addr]
    omega
  apply (commit.runFixed pub macros bank m safe).mono le_rfl
  rintro z rfl
  have written : (commit.fixedEval (readings pub) (.ofWords bank m)).mem =
      Function.update (readings m) (l.frame+13) (l.dataCount+l.groups.choose 2) := by
    simp (config := {decide := true}) [commit,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,readings,hf,hc]
  rw [written]
  refine ⟨Function.update_self ..,?_,?_⟩
  · intro t ht s hs j
    have lo : l.dataCount ≤ l.rowIndex s t := by dsimp [Layout.rowIndex]; omega
    have hi := l.index_lt hs ht
    have hsep := fit.separate t ht s hs (l.frame+13) (by simp)
    have distinct : l.address (l.rowIndex s t)+j.val ≠ l.frame+13 := by
      dsimp [Layout.address] at *
      have := j.isLt
      omega
    rw [Function.update_of_ne distinct]
    exact out.image.rows t ht s hs (by simpa only [Layout.rowIndex,Nat.add_zero] using hi) j
  · intro x hx ho
    rw [Function.update_of_ne hx]
    apply out.image.outside
    simpa only [Layout.rowIndex,Nat.add_zero] using ho

/-- The complete fixed program appends every distinct-symbol pair once and records the new count.
The measured native clock is independent of the number of packets and the number of bits. -/
theorem run_program {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (bank : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub macros program bank m (budget l.groups) (fun z => l.Emitted (readings m) z.mem) := by
  apply (run_setup pub macros l bank m fit hf fields).seq
  intro u mu hu
  have hm : readings mu = readings m := hu.2
  apply (run_pass pub macros l u mu (hm.symm ▸ fit) hu.1).seq
  intro v mv hv
  apply run_commit pub macros l (readings m) fit hf v mv
  rw [← hm]
  exact hv

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelNative
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA RoutingISA.LabelTrial VPVNP.BurstRAM

/-- The three quantities used by the physical bin pass are exactly the old mean
and old and new incident subtotals on the assigned prefix. -/
theorem indexed_means (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (al : Allocated l)
    (lab z : ℕ) (hz : l.labels = z+1) (sep : lab+l.cells ≤ l.heads) :
    IndexedBinMeans l m ep lab z (image l m).mem := by
  intro c v p rows t b traffic
  let s := cellsBefore l.cells c.val
  let x := stage traffic z c.val
  have view := image_view l m al ep
  have old := stage_cache l m ep al (image l m) view lab z hz sep c.val c.isLt.le
  have prior (o : Fin l.cells) : o ∈ s ↔ o < c := by
    change o ∈ cellsBefore l.cells c.val ↔ o.val < c.val
    simp only [cellsBefore,Finset.mem_filter,Finset.mem_univ,true_and]
  have demand : t (p.demands+c.val) = sumWidth
      (fun i => if (deliveryAt l m i).1 = c.val then (deliveryAt l m i).2 else 0) l.deliveryCount := by
    have ah := al.heads
    have an := al.nodes
    have ad := al.data
    exact (old.inputs _ (show l.heads ≤ l.data+c.val by omega)
      (show l.data+c.val < l.cableMean by have := c.isLt; omega)).trans (view.data c.val c.isLt)
  have weights (j) := p.incident_tables l m ep t c s x v hz prior (fun o ho => old.labels o ho) demand j
  exact ⟨s,x,old.means,fun j => congrArg Prod.fst (weights j),fun j => congrArg Prod.snd (weights j)⟩

/-- Every native probe and arithmetic operation on the reachable tables is justified by
the initial public allocation and a single polynomial envelope on the input widths. -/
theorem fitted_tables (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (al : Allocated l)
    (lab z w : ℕ) (hz : l.labels = z+1) (sep : lab+l.cells ≤ l.heads)
    (addresses : l.dataMean+l.labels ≤ 2^w) (cap : wordEnvelope l.labels (inputWidth l m) < 2^w) :
    (l.trialFrame lab).Fitted w z (directoryRows l m) (image l m).mem := by
  obtain ⟨count,cab,dat,means,score⟩ := wordCaps l m ep w cap
  have ah := al.heads
  have an := al.nodes
  have ad := al.data
  have ac := al.cableMean
  have space : ChooserSpace l m lab w := ⟨addresses,by omega,cab,dat⟩
  rw [hz] at means score
  exact indexed_frame_fitted (image_view l m al ep) al ep (Or.inl sep) space hz count means score
    (indexed_means l m ep al lab z hz sep)

/-- Execute the deterministic public §8.1 chooser on the actual compressed arrays.
Every output word equals its least-minimizer code, including in empty or singleton
cell layouts. The trace bound includes index construction, every bin trial and commit,
and the cost of addressing each output. Words below both the heads and the label array
retain their original values. -/
theorem native_table_codes {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (z : ℕ) (s : Bank w) (m : Memory w) :
    let before := readings m
    let base := (pub 0).val
    let l := layout base before
    let lab := before (base+48)
    ∀ (ep : Endpoints l before), Allocated l → l.labels = z+1 → lab+l.cells ≤ l.heads →
    base+56 < l.heads → l.dataMean+l.labels ≤ 2^w →
    wordEnvelope l.labels (inputWidth l before) < 2^w →
    ∃ tr t mt, Runs pub macros directoryProgram s m tr t mt ∧ traceCost tr ≤ directoryTicks l z before ∧
      (t 1).val = l.cells ∧
      (∀ c : Fin l.cells, (mt (lab+c.val)).val = (Physical.tableCodes l before ep z c).val) ∧
      ∀ addr < lab, mt addr = m addr := by
  intro before base l lab ep al hz sep frame addresses cap
  have fit := Fits.of_envelope l before ep w (hz ▸ Nat.zero_lt_succ _) addresses cap
  have chooser := fitted_tables l before ep al lab z w hz sep addresses cap
  have ah := al.heads
  have an := al.nodes
  have ad := al.data
  have ac := al.cableMean
  have hf : base+56 < 2^w := by omega
  obtain ⟨tr,t,mt,run,cost,done,mem,_⟩ := directoryProgram_run pub macros z s m frame hf al ep fit chooser
  let rows := directoryRows l before
  let p := l.trialFrame lab
  let init := (image l before).mem
  change readings mt = p.prefix z rows init l.cells at mem
  have view := image_view l before al ep
  have last := stage_cache l before ep al _ view lab z hz sep l.cells le_rfl
  refine ⟨_,_,_,run,cost,done,?_,?_⟩
  · intro c
    change readings mt (lab+c.val) = _
    rw [mem,← stage_tables l before ep z]
    exact last.labels c c.isLt
  · intro addr h
    apply Fin.ext
    change readings mt addr = before addr
    rw [mem]
    have sepCache : p.cables+p.Z^2 ≤ p.data := by simpa only [p,Layout.trialFrame,pow_two] using ac
    rw [p.prefix_off z rows init l.cells addr]
    · exact view.input _ (by omega)
    · intro i _ eq
      have low := p.cacheAddr_lower sepCache i
      change l.cableMean ≤ p.cacheAddr i at low
      omega
    · intro j _; change addr ≠ lab+j; omega

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeDirectedIntervalNative
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open Physical Crossing MeanChoice RoutingISA VPVNP.BurstRAM

theorem cable_unchanged {t : LabelIndex.Layout} {before after : ℕ → ℕ} {lab : ℕ}
    (keep : ∀ a < lab, after a = before a) (low : t.cables + t.cableCount * 3 ≤ lab)
    {i : ℕ} (hi : i < t.cableCount) :
    LabelIndex.cableAt t after i = LabelIndex.cableAt t before i := by
  dsimp only [LabelIndex.cableAt]
  rw [keep _ (by omega), keep _ (by omega), keep _ (by omega)]

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {C : Type} [Fintype C] [DecidableEq C]
variable {A : Type*} [Fintype A]

/-- Address and width bounds for the interval pass follow from the incoming cable endpoints,
the assigned label range, and the public ordering of the scratch intervals. -/
theorem chooser_interval_fits (t : LabelIndex.Layout) (before after : ℕ → ℕ)
    (base lab widths ordinals w : ℕ) (ep : LabelIndex.Endpoints t before)
    (keep : ∀ a < lab, after a = before a)
    (codes : ∀ i : Fin t.cells, after (lab+i.val) < t.labels) (positive : 0 < t.labels)
    (cab : t.cables + t.cableCount*3 ≤ lab) (frame : base+58 < lab)
    (lo : lab+t.cells ≤ widths) (sep : widths+t.labels^2 ≤ ordinals)
    (space : ordinals+t.cableCount ≤ 2^w)
    (cap : LabelIndex.wordEnvelope t.labels (LabelIndex.inputWidth t before) < 2^w) :
    (chooserLayout t base lab widths ordinals).Fits w after := by
  let l := chooserLayout t base lab widths ordinals
  have sq := (LabelIndex.wordCaps t before ep w cap).1
  have cols (i : ℕ) (hi : i < t.cableCount) :
      l.src after i = (LabelIndex.cableAt t before i).src ∧
      l.dst after i = (LabelIndex.cableAt t before i).dst ∧
      l.width after i = (LabelIndex.cableAt t before i).width := by
    have c := cable_unchanged keep cab hi
    simpa only [l,chooserLayout,Layout.src,Layout.dst,Layout.width,LabelIndex.cableAt,Nat.mul_comm 3]
      using And.intro (congrArg LabelIndex.Cable.src c)
        (And.intro (congrArg LabelIndex.Cable.dst c) (congrArg LabelIndex.Cable.width c))
  have names (i : ℕ) (hi : i < t.cableCount) :
      l.src after i < t.cells ∧ l.dst after i < t.cells := by
    rw [(cols i hi).1, (cols i hi).2.1]
    exact ep.cables i hi
  change l.Fits w after
  refine ⟨?_,?_,?_,?_,?_,?_,space,?_,?_,?_⟩
  · change base+58 < 2^w; omega
  · change t.cableCount < 2^w; omega
  · change t.labels^2 < 2^w; omega
  · change t.cables+3*t.cableCount ≤ 2^w; omega
  · intro i hi c hc
    change lab+c < 2^w ∧ after (lab+c) < t.labels
    have hn := names i hi
    have hc' : c < t.cells := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hc; omega
    exact ⟨by omega,codes ⟨c,hc'⟩⟩
  · change widths+t.labels^2 ≤ 2^w; omega
  · intro k hk i hi
    change k < t.labels^2 at hk
    change widths+k ≠ ordinals+i; omega
  · intro i hi a ha
    change i < t.cableCount at hi
    have hn := names i hi
    change a ∈ [t.cables+3*i,t.cables+3*i+1,t.cables+3*i+2,lab+l.src after i,lab+l.dst after i] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    change ¬(widths ≤ a ∧ a < widths+t.labels^2) ∧ ¬(ordinals ≤ a ∧ a < ordinals+t.cableCount)
    omega
  · intro i hi k
    have scaled := (LabelIndex.wordCaps t before ep w cap).2.1
    have cableWidth := (Nat.le_mul_of_pos_right _ (pow_pos positive 2)).trans_lt scaled
    let f (j : ℕ) := if l.src after j ≠ l.dst after j ∧ l.key after j = k then l.width after j else 0
    have le := LabelIndex.sumWidth_le (f := f) (g := LabelIndex.Cable.width ∘ LabelIndex.cableAt t before)
      hi (fun j hj => by dsimp [f]; split <;> simp [(cols j hj).2.2])
    apply lt_of_le_of_lt _ (le.trans_lt cableWidth)
    rw [LabelIndex.sumWidth_eq_fin,Fin.sum_univ_eq_sum_range]
    rfl

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupWeightCheckedSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

theorem loads_sum (r : ℕ) (ws : ℕ → ℕ) (k : ℕ) :
    (∑ j, TeamNative.loads r ws k j) = ∑ i ∈ Finset.range k, ws i := by
  induction k with
  | zero => simp [TeamNative.loads]
  | succ k ih =>
    let j := TeamNative.owner r ws k
    let x := TeamNative.loads r ws k
    change (∑ i, Function.update x j (x j + ws k) i) = _
    rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
      Finset.sum_range_succ, ← ih]
    have h := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)
    change x j + ws k + ∑ u ∈ Finset.univ.erase j, x u = (∑ u, x u)+ws k
    omega

/-- The sum of the actual team-total words counts every group charge exactly once. -/
theorem ScheduleResult.aggregate {l : Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    (result : ScheduleResult l teams orig mem) :
    (∑ i ∈ Finset.range (teams.r+1), mem (teams.totals+i)) =
      ∑ i ∈ Finset.range l.groups, l.weight orig i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [result.totals, loads_sum]

/-- The native checks on the physical arrays agree with the mathematical group weights. -/
theorem ScheduleResult.passes_iff {l : Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    (result : ScheduleResult l teams orig mem) (X₀ : ℕ) :
    let budget : TeamBudget.Layout := ⟨teams.r+1,X₀,teams.totals⟩
    budget.Passes mem ↔
      (∀ j, TeamNative.loads teams.r (l.weight orig) l.groups j ≤ budget.teamLimit) ∧
        (∑ i ∈ Finset.range l.groups, l.weight orig i) ≤ budget.totalLimit := by
  dsimp only [TeamBudget.Layout.Passes, TeamBudget.Layout.prefix]
  rw [result.aggregate]
  apply and_congr_left
  intro _
  exact ⟨fun h j => result.totals j ▸ h j.val j.isLt, fun h i hi => result.totals ⟨i,hi⟩ ▸ h ⟨i,hi⟩⟩

/-- From the verified schedule execution, the physical capacity test returns
exactly when the computed allocation obeys the per-team and aggregate bounds. -/
theorem checked_test {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (teams : TeamNative.Layout) (s : Bank w) (m : Memory w) (X₀ : ℕ)
    (hs : BoundedRun pub macros schedule s m (ticks l+TeamNative.assignmentTicks teams)
      (fun z => ScheduleResult l teams (readings m) z.mem))
    (budget : TeamBudget.Layout) (hb : budget = ⟨teams.r+1,X₀,teams.totals⟩)
    (fields : budget.Fields (readings pub 0) (readings m)) (fit : budget.Fits (readings pub 0) w)
    (separate : ∀ f ∈ ([1,31,76] : List ℕ),
      (∀ i < l.groups, readings pub 0+f ≠ l.weights+i) ∧
      (∀ j : Fin (teams.r+1), readings pub 0+f ≠ teams.totals+j.val) ∧
      (∀ i < l.groups, readings pub 0+f ≠ teams.owners+i)) :
    TestRun pub macros checkedSchedule s m
      (ticks l+TeamNative.assignmentTicks teams+(TeamBudget.setup.slots+budget.teams*(TeamBudget.row.slots+1)+1))
      ((∀ j, TeamNative.loads teams.r (l.weight (readings m)) l.groups j ≤ budget.teamLimit) ∧
        (∑ i ∈ Finset.range l.groups, l.weight (readings m) i) ≤ budget.totalLimit)
      (fun z => ScheduleResult l teams (readings m) z.mem) := by
  subst budget
  let cap : TeamBudget.Layout := ⟨teams.r+1,X₀,teams.totals⟩
  let ok := (∀ j, TeamNative.loads teams.r (l.weight (readings m)) l.groups j ≤ cap.teamLimit) ∧
    (∑ i ∈ Finset.range l.groups, l.weight (readings m) i) ≤ cap.totalLimit
  have stage (u : Bank w) (mu : Memory w) (hr : ScheduleResult l teams (readings m) (readings mu)) :
      TestRun pub macros TeamBudget.check u mu
        (TeamBudget.setup.slots+cap.teams*(TeamBudget.row.slots+1)+1) ok
        (fun z => ScheduleResult l teams (readings m) z.mem) := by
    have keep (f : ℕ) (hf : f ∈ ([1,31,76] : List ℕ)) :
        readings mu (readings pub 0+f) = readings m (readings pub 0+f) :=
      hr.other _ (separate f hf).1 (separate f hf).2.1 (separate f hf).2.2
    have fs : cap.Fields (readings pub 0) (readings mu) :=
      ⟨(keep 1 (by decide)).trans fields.teams,
       (keep 31 (by decide)).trans fields.X₀,(keep 76 (by decide)).trans fields.totals⟩
    apply (TeamBudget.check_test pub macros cap u mu fs fit).mono le_rfl (hr.passes_iff X₀)
    intro z hz
    rw [hz]
    exact hr
  exact ((hs.asTest schedule_deterministic).seq stage).mono le_rfl (Iff.of_eq (true_and ok)) (fun _ h => h)

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionHeaderNative
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {L : WireLayout (R+1) r link}

/-- Read and compare the common bit list from the actual processor fields after
startup. No populated routing-table assumption is needed before these instructions. -/
theorem native_copy (L : WireLayout (R+1) r link) (G : Wiring R r t d link inner n Edge)
    (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (bits : List Bool)
    (length : bits.length = L.header) (common : ∀ k, (L.exteriorEquiv ext).broadcast k = headerBits bits length)
    (ibase hbase starbase dst : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hw : 0 < w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (image : (G.transferFrame u L.header dst).At (readings pub) (readings m))
    (fit : (G.transferFrame u L.header dst).Fits w (pub 0).val) :
    let f := G.transferFrame u L.header dst
    BoundedRun pub mac readBroadcast s m f.readTicks (fun z =>
      f.Stable z.reg ∧ z.mem = f.copied (readings m) L.header ∧
      ∀ j : Fin bits.length, z.mem (dst+j.val) = bits[j.val].toNat) := by
  intro f
  have h := f.partner_spec L.three
  let partner : Fin (R+1) := ⟨f.partner,h.2⟩
  have hp : u ≠ partner := fun he => h.1 (congrArg Fin.val he.symm)
  have read (v : Fin (R+1)) (hv : u ≠ v) (i : Fin L.header) :
      readings m (f.addr v i) = (headerBits bits length i).toNat := by
    have got := G.read_message_header L u v hv pin ext ibase hbase starbase m physical hw i
    rw [common] at got
    exact got
  have agree : f.Agrees (readings m) := by
    intro v hv hd j hj
    exact (read ⟨v,hv⟩ (fun he => hd (congrArg Fin.val he.symm)) ⟨j,hj⟩).trans (read partner hp ⟨j,hj⟩).symm
  have source : f.ReferenceBits (readings m) := fun i hi => (read partner hp ⟨i,hi⟩).trans_lt (Bool.toNat_lt _)
  apply ((readBroadcast_test f pub mac s m image fit source).complete agree).mono le_rfl
  rintro z ⟨stable,stored⟩
  refine ⟨stable,stored,?_⟩
  intro j
  have bound : j.val < L.header := length ▸ j.isLt
  change z.mem (f.dst+j.val) = _
  rw [stored,f.copied_at (readings m) (show j.val < f.header from bound)]
  exact read partner hp ⟨j.val,bound⟩

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSiteAdvice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA RoutingISA.Pins

variable {p reg k routines m g R r w a : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- The actual word loaded from the common literal offset encodes this processor's chosen
advice bit, including at the first owner and at sites with a second virtual block. -/
theorem literal_adviceWith (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    TeamTapeInputEmit.headerWord w (F.literal j) (adviceOffsetWith physical r k reg w n) =
      TeamTapeInputEmit.word w (S.advice u j).toNat := by
  intro G F
  let pr := physical
  let stride := entryStride pr (w+1) n (prefixCapacity r k reg w n+1+a) R link
  let interior := Wires.innerWidth r reg w e (w+1)
  let first := programPrefix pr ++ TeamTapeInput.parameters (TeamTapeInput.digits n stride)
    (TeamTapeInput.digits n interior) ++ TeamTapeInput.Entry.setupBits (w+1) n (j.val*stride) (2^e)
  let last := payload (S.publicWords u) S.block S.limit S.burst
    (S.start P u) j e n (S.advice u j) (S.free u j)
  have split : F.literal j = first ++ last := by
    change programPrefix pr ++ List.ofFn (cutTail n stride interior
      (entryTail (w+1) n (j.val*stride) (2^e) (S.siteBits P n e u j))) = _
    rw [ofFn_cutTail,ofFn_entryTail,SiteData.siteBits,ofFn_payloadBits]
    simp only [first,last,List.append_assoc]
  have length : adviceOffsetWith physical r k reg w n = first.length + prefixCapacity r k reg w n := by
    simp [first,adviceOffsetWith,pr,cutWidth,length_setupBits,TeamTapeInput.length_parameters,Nat.add_assoc]
  have bit : last[prefixCapacity r k reg w n]? = some (S.advice u j) := payload_advice ..
  simp only [TeamTapeInputEmit.headerWord, split, length, List.getElem?_append_right (by omega :
    first.length ≤ first.length+prefixCapacity r k reg w n), Nat.add_sub_cancel_left,bit,Option.getD_some]

/-- After the real native gather, all addressed words of the copied packet have the
actual assigned literal bits; outside the packet the original memory is retained. -/
theorem gather_adviceWith (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (mem : Memory w)
    (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiringWith physical P S d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    f.At (readings pub) (readings mem) → Frame L (readings pub) (readings mem) → F.ContainsInput mem →
    A.At (readings pub) (readings mem) → f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    A.offset = adviceOffsetWith physical r k reg w n →
    TestRun pub mac readLiteralAdvice s mem (literalAdviceSetup.slots+A.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = A.copied f (readings mem) A.count ∧
        ∀ i : Fin r, i.val < A.count → z.mem (A.dst+i.val) = (TeamTapeInputEmit.word w (S.advice u i).toNat).val) := by
  intro G L F broadcast pins input «fields» frameRoom room off
  have lit : f.literal = L.literal := broadcast.2.2.2.1.symm.trans pins.literal
  have literal : A.offset < L.literal := lit ▸ room.literal
  have result := readLiteralAdvice_processorFields mac s F broadcast pins input «fields» frameRoom room
  apply result.mono le_rfl Iff.rfl
  rintro z ⟨image,_,copied⟩
  refine ⟨image, fun i hi => ?_⟩
  let j : Fin L.literal := ⟨A.offset,literal⟩
  have loaded := copied i hi j rfl
  have bit := literal_adviceWith physical P S d link n e fit u i pin ext ibase hbase starbase
  change z.mem (A.dst+i.val) = (TeamTapeInputEmit.headerWord w (F.literal i) A.offset).val at loaded
  rw [off] at loaded
  exact loaded.trans (congrArg Fin.val bit)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderDecodeStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits Cube.SelectorRead Finset

theorem staticKeep {l : Layout} {r t : Reg → ℕ} (old : Static l r)
    (keep : ∀ j, core j → t j = r j) : Static l t := by
  obtain ⟨a,b,c,d,e,f,g,h,i,k,p⟩ := old
  exact ⟨(keep 20 (by simp [core])).trans a,(keep 21 (by simp [core])).trans b,
    (keep 22 (by simp [core])).trans c,(keep 25 (by simp [core])).trans d,
    (keep 28 (by simp [core])).trans e,(keep 29 (by simp [core])).trans f,
    (keep 30 (by simp [core])).trans g,(keep 31 (by simp [core])).trans h,
    (keep 32 (by simp [core])).trans i,(keep 33 (by simp [core])).trans k,
    (keep 34 (by simp [core])).trans p⟩

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Registers ready to store the next dense value; the compact cursor already
points at the following actual field. -/
structure WriteState (l : Layout) (old : ℕ → ℕ) (k : ℕ) (z : NatState) : Prop where
  fixed : Static l z.reg
  cursor : z.reg 23 = k
  compact : z.reg 24 = l.start (k+1)
  bits : z.reg 41 = l.rw
  bound : z.reg 42 = l.cap+1
  value : z.reg 43 = l.value old k
  memory : z.mem = l.image old k

theorem classify_run (l : Layout) (old : ℕ → ℕ) (k : ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hk : k < l.entries) (hs : State l old k (.ofWords s m)) :
    BoundedRun pub mac classify s m classify.slots (fun z => State l old k z ∧
      z.reg 36 = k/l.a/l.d ∧ z.reg 37 = k/l.a%l.d) := by
  have hd : 0 < l.d := by
    by_contra! zero
    have eq : l.d = 0 := by omega
    simp [Layout.entries,eq] at hk
  have c : readings s 23 = k := hs.cursor
  have a : readings s 32 = l.a := hs.fixed.a
  have d : readings s 28 = l.d := hs.fixed.d
  have safe : classify.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [classify,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,
      a,d,hd,room.dimension]
  obtain ⟨es,t,r,cost,eq⟩ := classify.runReadOnly pub mac m s safe
  have keep (j : Reg) (ne : j ≠ 35 ∧ j ≠ 36 ∧ j ≠ 37) : readings t j = readings s j := by
    simpa [classify,Code.block,Code.evalNat,ne.1,ne.2.1,ne.2.2] using congrFun eq j
  have low (j : Reg) (h : core j) : readings t j = readings s j := by
    apply keep
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨es,t,m,r,cost,⟨staticKeep hs.fixed low,(keep 23 (by decide)).trans hs.cursor,
    (keep 24 (by decide)).trans hs.compact,(keep 41 (by decide)).trans hs.bits,
    (keep 42 (by decide)).trans hs.bound,hs.memory⟩,?_,?_⟩
  · simpa (config := {decide := true}) [classify,Code.block,Code.evalNat,addressOp,a,d,c,NatState.ofWords] using congrFun eq 36
  · simpa (config := {decide := true}) [classify,Code.block,Code.evalNat,addressOp,a,d,c,NatState.ofWords] using congrFun eq 37

theorem write_run (l : Layout) (old : ℕ → ℕ) (k : ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hk : k < l.entries) (hs : WriteState l old k (.ofWords s m)) :
    BoundedRun pub mac writeValue s m writeValue.slots (State l old (k+1)) := by
  let z := NatState.ofWords s m
  have h23 : z.reg 23 = k := hs.cursor
  have h30 : z.reg 30 = l.dense := hs.fixed.dense
  have h25 : z.reg 25 = 1 := hs.fixed.one
  have a : l.dense+k < 2^w := by have := room.denseEnd; omega
  have i : k+1 < 2^w := by have := room.count; omega
  have safe : writeValue.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [writeValue,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,Code.evalNat,
      addressOpFits,h23,h25,h30,i,a]
  apply (writeValue.runFixed pub mac s m safe).mono le_rfl
  intro t ht
  rw [ht]
  change State l old (k+1) (writeValue.fixedEval (readings pub) z)
  have kept (j : Reg) (hj : j ≠ 23 ∧ j ≠ 27) : (writeValue.fixedEval (readings pub) z).reg j = z.reg j := by
    simp [writeValue,Code.block,Code.fixedEval,Code.evalNat,hj.1,hj.2]
  have low (j : Reg) (hj : core j) := kept j (by rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have h43 : z.reg 43 = l.value old k := hs.value
  have hm : z.mem = l.image old k := hs.memory
  refine ⟨staticKeep hs.fixed low,?_,(kept 24 (by decide)).trans hs.compact,
    (kept 41 (by decide)).trans hs.bits,(kept 42 (by decide)).trans hs.bound,?_⟩
  · simp (config := {decide := true}) [writeValue,Code.block,Code.fixedEval,Code.evalNat,addressOp,h23,h25]
  · simp (config := {decide := true}) [writeValue,Code.block,Code.fixedEval,Code.evalNat,addressOp,h23,h30,h43,hm,l.image_step]

theorem branch {x y : Reg} {yes no : Code} {s : Bank w} {m : Memory w} {T : ℕ} {ok : Prop} {P : NatState → Prop}
    (checked : TestRun pub mac (if s x < s y then yes else no) s m T ok P) :
    TestRun pub mac (.ifLt x y yes no) s m (T+1) ok P := by
  refine ⟨fun good => ?_,?_⟩
  · obtain ⟨es,t,mt,r,cost,post⟩ := checked.complete good
    exact ⟨_,t,mt,.ifLt r,show 1+traceCost es ≤ T+1 by omega,post⟩
  · intro es t mt r
    cases r with
    | atom atomic _ _ => cases atomic
    | ifLt sub => exact checked.sound sub

theorem choose_run (l : Layout) (old : ℕ → ℕ) (k : ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hk : k < l.entries) (hs : State l old k (.ofWords s m))
    (low : readings s 36 = k/l.a/l.d) (high : readings s 37 = k/l.a%l.d) :
    TestRun pub mac fieldValue s m
      (Cube.SelectorRead.init.slots+l.rw*(Cube.SelectorRead.step.slots+1)+1+(requireLt 43 42).slots+1+1)
      (upper l.d l.a k → Cube.SelectorRead.Valid old (l.start k) l.rw (l.cap+1)) (WriteState l old k) := by
  let readCost := Cube.SelectorRead.init.slots+l.rw*(Cube.SelectorRead.step.slots+1)+1+(requireLt 43 42).slots
  have cond : s 37 < s 36 ↔ ¬upper l.d l.a k := by
    change readings s 37 < readings s 36 ↔ ¬_ ≤ _
    rw [high,low]; omega
  change TestRun pub mac (.ifLt 37 36 (.constant 43 0) (.seq reader (.binary .add 24 24 21))) s m
    (readCost+1+1) _ _
  apply branch
  by_cases h : upper l.d l.a k
  · rw [ite_eq_right (fun g => cond.mp g h)]
    have lo : l.source ≤ l.start k := by dsimp [Layout.start,fieldStart]; omega
    have finish : l.start k+l.rw ≤ l.start l.entries := by
      simpa only [l.start_succ k,ite_eq_left h] using l.start_mono (show k+1 ≤ l.entries from hk)
    have roomRead : l.start k+l.rw ≤ 2^w := finish.trans room.stream.le
    have hm : readings m = l.image old k := hs.memory
    have same (j : ℕ) (hj : j < l.rw) : readings m (l.start k+j) = old (l.start k+j) := by
      rw [hm]
      apply room.input old hk.le <;> omega
    have ⟨value,valid⟩ := decoded_congr (readings m) old (l.start k) l.rw (l.cap+1) same
    have rd := reader_run (pub := pub) (mac := mac) s m (l.start k) l.rw (l.cap+1)
      hs.compact hs.bits hs.bound room.small room.rowWidth roomRead
    have bump (t : Bank w) (mt : Memory w) (hr : (NatState.ofWords t mt).mem = readings m ∧
        (NatState.ofWords t mt).reg 43 = (decoded (readings m) (l.start k) l.rw).val ∧
        ∀ j, ¬Scratch j → (NatState.ofWords t mt).reg j = readings s j) :
        TestRun pub mac (.binary .add 24 24 21) t mt 1 True (WriteState l old k) := by
      have keep (j : Reg) (hj : ¬Scratch j) : readings t j = readings s j := hr.2.2 j hj
      have ht24 : readings t 24 = l.start k := (keep 24 (by simp [Scratch])).trans hs.compact
      have ht21 : readings t 21 = l.rw := (keep 21 (by simp [Scratch])).trans hs.fixed.rw
      let c := Code.binary .add 24 24 21
      have safe : c.safeReadOnly w (readings pub) (readings mt) (readings t) := by
        change readings t 24 + readings t 21 < 2^w; rw [ht24,ht21]; exact finish.trans_lt room.stream
      obtain ⟨es,u,r,cost,eq⟩ := c.runReadOnly pub mac mt t safe
      have untouched (j : Reg) (hj : j ≠ 24) : readings u j = readings t j := by simpa [c,Code.evalNat,hj] using congrFun eq j
      have stable (j : Reg) (hj : core j) : readings u j = readings s j := by
        rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact (untouched _ (by decide)).trans (keep _ (by simp [Scratch]))
      have hs43 : readings t 43 = (decoded old (l.start k) l.rw).val := hr.2.1.trans (congrArg Fin.val value)
      have run : BoundedRun pub mac c t mt 1 (WriteState l old k) := by
        refine ⟨es,u,mt,r,cost,staticKeep hs.fixed stable,
          (untouched 23 (by decide)).trans ((keep 23 (by simp [Scratch])).trans hs.cursor),?_,
          (untouched 41 (by decide)).trans ((keep 41 (by simp [Scratch])).trans hs.bits),
          (untouched 42 (by decide)).trans ((keep 42 (by simp [Scratch])).trans hs.bound),?_,hr.1.trans hm⟩
        · simpa [NatState.ofWords,c,Code.evalNat,addressOp,ht24,ht21,l.start_succ,h] using congrFun eq 24
        · simpa only [Layout.value,ite_eq_left h,NatState.ofWords] using (untouched 43 (by decide)).trans hs43
      exact run.asTest rfl
    apply (rd.seq bump).mono le_rfl ?_ (fun _ hp => hp)
    simp only [and_true,h,true_implies,valid]
  · rw [ite_eq_left (cond.mpr h)]
    let c := Code.constant 43 0
    obtain ⟨es,t,r,cost,eq⟩ := c.runReadOnly pub mac m s (show (0 : Word 8).val < 2^w from Nat.two_pow_pos _)
    have keep (j : Reg) (hj : j ≠ 43) : readings t j = readings s j := by simpa [c,Code.evalNat,hj] using congrFun eq j
    have core' (j : Reg) (hj : core j) : readings t j = readings s j := by
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact keep _ (by decide)
    have run : BoundedRun pub mac c s m 1 (WriteState l old k) := by
      refine ⟨es,t,m,r,cost,staticKeep hs.fixed core',(keep 23 (by decide)).trans hs.cursor,
        ?_,(keep 41 (by decide)).trans hs.bits,(keep 42 (by decide)).trans hs.bound,?_,hs.memory⟩
      · simpa only [l.start_succ k,ite_eq_right h,Nat.add_zero,NatState.ofWords] using (keep 24 (by decide)).trans hs.compact
      · simpa [c,Code.evalNat,Layout.value,h,NatState.ofWords] using congrFun eq 43
    exact (run.asTest rfl).mono (by omega) (by simp [h]) (fun _ hp => hp)

/-- Every returning dense iteration consumes exactly the prescribed input bits and
stores the prescribed value; malformed upper fields have no returning path. -/
theorem step_test (l : Layout) (old : ℕ → ℕ) (k : ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hk : k < l.entries) (hs : State l old k (.ofWords s m)) :
    TestRun pub mac step s m (entryCost l.rw)
      (upper l.d l.a k → Cube.SelectorRead.Valid old (l.start k) l.rw (l.cap+1))
      (State l old (k+1)) := by
  have first := (classify_run (pub := pub) (mac := mac) l old k s m room hk hs).asTest (by decide)
  apply (first.seq fun t mt hp => (choose_run l old k t mt room hk hp.1 hp.2.1 hp.2.2).seq
    (fun u mu hz => (write_run l old k u mu room hk hz).asTest (by decide))).mono
  · simp [entryCost,Nat.add_assoc]
  · simp
  · exact fun _ hp => hp

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderDecodeFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits

/-- Meaning of the static words read by the compact header program. The source
starts one word past the branch bit and the specified number of epoch bits. -/
structure AtFrame (l : Layout) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Frame 63 supplies the secondary header pointer. -/
  header : frameField pub mem 63 = l.header
  /-- Frame 59 supplies the grouping alphabet. -/
  d : frameField pub mem 59 = l.d
  /-- Actual common-header bit location after the epoch words. -/
  source : frameField pub mem 25 + 1 + mem (l.header+9) = l.source
  /-- Static claimed table base. -/
  dense : mem (l.header+1) = l.dense
  /-- Static dense table length. -/
  entries : mem (l.header+2) = l.entries
  /-- Static totals table base. -/
  totals : mem (l.header+3) = l.totals
  /-- Direction count. -/
  dimension : mem (l.header+4) = l.a
  /-- Width of the coordinate field. -/
  cw : mem (l.header+10) = l.cw
  /-- Width of each subtotal field. -/
  rw : mem (l.header+11) = l.rw
  /-- Public cap of every subtotal. -/
  cap : mem (l.header+12) = l.cap

/-- State at the first coordinate bit, before any external header field is decoded. -/
structure Initial (l : Layout) (old : ℕ → ℕ) (z : NatState) : Prop where
  /-- All persistent dimensions and pointers are loaded from the physical frames. -/
  fixed : Static l z.reg
  /-- Initially no dense field is processed. -/
  cursor : z.reg 23 = 0
  /-- Source points at the first coordinate bit. -/
  source : z.reg 24 = l.source
  /-- The reader is set to the exact coordinate field width. -/
  width : z.reg 41 = l.cw
  /-- Coordinate limit is the physical direction count. -/
  bound : z.reg 42 = l.a
  /-- Setup reads only the physical memory. -/
  memory : z.mem = old

theorem primarySafe {w : ℕ} (d : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (reg : Reg → ℕ)
    (h : p 0+f.val < 2^w) : (readFrame d 62 63 f).safeReadOnly w p m reg := by
  simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,h]
  omega

/-- Actual frame traversal leaves a fully initialized coordinate decoder and public
column-aggregation registers. The shared memory is retained byte for byte. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (frame : AtFrame l (readings pub) (readings m)) (room : Fits l w)
    (primary : readings pub 0 + 63 < 2^w) (header : l.header+12 < 2^w) :
    BoundedRun pub mac setup s m setup.slots (Initial l (readings m)) := by
  let p := readings pub
  let mem := readings m
  let reg := readings s
  have pr (d : Reg) (f : Word 8) (hf : f.val ≤ 63) (t : Reg → ℕ) :=
    primarySafe (w := w) d f p mem t (by change readings pub 0+_ < _; omega)
  have sec (d : Reg) (f : Word 8) (hf : f.val ≤ 12) (t : Reg → ℕ) :=
    CubeLengths.fieldSafe d f p mem t primary (by change frameField (readings pub) (readings m) 63+f.val < _
                                                  rw [frame.header]; omega)
  have p59 := pr 28 59 (by decide)
  have p63 := pr 22 63 (by decide)
  have p25 := pr 24 25 (by decide)
  have f2 := sec 29 2 (by decide)
  have f1 := sec 30 1 (by decide)
  have f3 := sec 31 3 (by decide)
  have f4 := sec 32 4 (by decide)
  have f12 := sec 34 12 (by decide)
  have f10 := sec 20 10 (by decide)
  have f11 := sec 21 11 (by decide)
  have f9 := sec 62 9 (by decide)
  obtain ⟨ptr,alphabet,source,dense,entries,totals,a,cw,rw,cap⟩ := frame
  change frameField p mem 63 = l.header at ptr
  change frameField p mem 59 = l.d at alphabet
  change frameField p mem 25 + 1 + mem (l.header+9) = l.source at source
  change mem (l.header+1) = l.dense at dense
  change mem (l.header+2) = l.entries at entries
  change mem (l.header+3) = l.totals at totals
  change mem (l.header+4) = l.a at a
  change mem (l.header+10) = l.cw at cw
  change mem (l.header+11) = l.rw at rw
  change mem (l.header+12) = l.cap at cap
  have lo : l.source ≤ l.start l.entries := by dsimp [Layout.start,fieldStart]; omega
  have sourceFit : l.source < 2^w := lo.trans_lt room.stream
  have start1 : frameField p mem 25 + 1 < 2^w := by omega
  have square : l.d*l.d < 2^w :=
    (Nat.le_mul_of_pos_right (l.d*l.d) room.dimension).trans_lt room.count
  have five : 5 < 2^w := by omega
  have one : 1 < 2^w := by omega
  have head5 : l.header+5 < 2^w := room.coordinate
  have safe : setup.safeReadOnly w p mem reg := by
    simp (config := {decide := true}) [setup,Code.block,Code.safeReadOnly,p59,p63,p25,f2,f1,f3,f4,f12,f10,f11,f9,
      CubeLengths.fieldValue,readFrameFixed,Code.evalNat,addressOpFits,addressOp,alphabet,ptr,source,sourceFit,start1,square,five,one,head5]
  obtain ⟨es,t,r,cost,eq⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨es,t,m,r,cost,?_⟩
  change Initial l mem ⟨readings t,mem⟩
  rw [eq]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,rfl⟩ <;>
    simp (config := {decide := true}) [setup,Code.block,Code.evalNat,readFrameFixed,CubeLengths.fieldValue,addressOp,
      ptr,alphabet,source,dense,entries,totals,a,cw,rw,cap,p,mem]

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderDecode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits Cube.SelectorRead Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

theorem begin_run (l : Layout) (old : ℕ → ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hs : Initial l old (.ofWords s m))
    (rank : readings s 43 = (decoded old l.source l.cw).val) :
    BoundedRun pub mac beginRows s m beginRows.slots (State l old 0) := by
  let z := NatState.ofWords s m
  have v20 : z.reg 20 = l.cw := hs.fixed.cw
  have v21 : z.reg 21 = l.rw := hs.fixed.rw
  have v22 : z.reg 22 = l.header+5 := hs.fixed.chosen
  have v23 : z.reg 23 = 0 := hs.cursor
  have v24 : z.reg 24 = l.source := hs.source
  have v25 : z.reg 25 = 1 := hs.fixed.one
  have v34 : z.reg 34 = l.cap := hs.fixed.cap
  have v43 : z.reg 43 = (decoded old l.source l.cw).val := rank
  have hm : z.mem = old := hs.memory
  have end0 : l.source+l.cw = l.start 0 := by simp [Layout.start,fieldStart,fieldsBefore]
  have small : l.source+l.cw < 2^w := end0 ▸ (l.start_mono (Nat.zero_le _)).trans_lt room.stream
  have safe : beginRows.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [beginRows,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
      Code.evalNat,addressOpFits,v20,v24,v25,v34,small,room.bound]
  apply (beginRows.runFixed pub mac s m safe).mono le_rfl
  rintro t ht
  rw [ht]
  change State l old 0 (beginRows.fixedEval (readings pub) z)
  have keep (j : Reg) (hj : j ≠ 24 ∧ j ≠ 41 ∧ j ≠ 42) :
      (beginRows.fixedEval (readings pub) z).reg j = z.reg j := by
    simp [beginRows,Code.block,Code.fixedEval,Code.evalNat,hj.1,hj.2.1,hj.2.2]
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩ := hs.fixed
  refine ⟨⟨(keep 20 (by decide)).trans a,(keep 21 (by decide)).trans b,(keep 22 (by decide)).trans c,
    (keep 25 (by decide)).trans d,(keep 28 (by decide)).trans e,(keep 29 (by decide)).trans f,
    (keep 30 (by decide)).trans g,(keep 31 (by decide)).trans h,(keep 32 (by decide)).trans i,
    (keep 33 (by decide)).trans j,(keep 34 (by decide)).trans k⟩,(keep 23 (by decide)).trans v23,?_,?_,?_,?_⟩
  · simp (config := {decide := true}) [beginRows,Code.block,Code.fixedEval,Code.evalNat,addressOp,v24,v20,end0]
  · simp (config := {decide := true}) [beginRows,Code.block,Code.fixedEval,Code.evalNat,v21]
  · simp (config := {decide := true}) [beginRows,Code.block,Code.fixedEval,Code.evalNat,addressOp,v25,v34]
  · funext x
    by_cases hx : x = l.header+5 <;>
      simp [beginRows,Code.block,Code.fixedEval,Code.evalNat,Layout.image,v22,v43,hm,hx]

theorem coordinate_run (l : Layout) (old : ℕ → ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hs : Initial l old (.ofWords s m)) :
    TestRun pub mac reader s m (Cube.SelectorRead.init.slots+l.cw*(Cube.SelectorRead.step.slots+1)+1+(requireLt 43 42).slots)
      (Cube.SelectorRead.Valid old l.source l.cw l.a)
      (fun z => Initial l old z ∧ z.reg 43 = (decoded old l.source l.cw).val) := by
  have end0 : l.source+l.cw = l.start 0 := by simp [Layout.start,fieldStart,fieldsBefore]
  have fit := (end0 ▸ (l.start_mono (Nat.zero_le _)).trans room.stream.le : l.source+l.cw ≤ 2^w)
  have hm : readings m = old := hs.memory
  apply (reader_run (pub := pub) (mac := mac) s m l.source l.cw l.a hs.source hs.width hs.bound
    room.small room.coordWidth fit).mono le_rfl (by rw [hm]) ?_
  rintro z ⟨mem,rank,keep⟩
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩ := hs.fixed
  refine ⟨⟨⟨(keep 20 (by simp [Scratch])).trans a,(keep 21 (by simp [Scratch])).trans b,
    (keep 22 (by simp [Scratch])).trans c,(keep 25 (by simp [Scratch])).trans d,(keep 28 (by simp [Scratch])).trans e,
    (keep 29 (by simp [Scratch])).trans f,(keep 30 (by simp [Scratch])).trans g,(keep 31 (by simp [Scratch])).trans h,
    (keep 32 (by simp [Scratch])).trans i,(keep 33 (by simp [Scratch])).trans j,(keep 34 (by simp [Scratch])).trans k⟩,
    (keep 23 (by simp [Scratch])).trans hs.cursor,(keep 24 (by simp [Scratch])).trans hs.source,
    (keep 41 (by simp [Scratch])).trans hs.width,(keep 42 (by simp [Scratch])).trans hs.bound,
    mem.trans hm⟩,hm ▸ rank⟩

/-- Exact native decoding of every compact field, including rejection of spare
binary codes. The declared table and coordinate are the only changed words. -/
theorem decode_run (l : Layout) (s : Bank w) (m : Memory w) (room : Fits l w)
    (frame : AtFrame l (readings pub) (readings m)) (primary : readings pub 0+63 < 2^w) (header : l.header+12 < 2^w) :
    TestRun pub mac decode s m (cost l) (Valid l (readings m)) (State l (readings m) l.entries) := by
  let old := readings m
  let first := (setup_run pub mac s m l frame room primary header).asTest (by decide)
  let good k := upper l.d l.a k → Cube.SelectorRead.Valid old (l.start k) l.rw (l.cap+1)
  have loop (t : Bank w) (mt : Memory w) (hs : State l old 0 (.ofWords t mt)) :=
    test_counted_loop (pub := pub) (macros := mac) 23 29 step l.entries (fun _ => entryCost l.rw) good (State l old)
      (fun _ _ hz => ⟨hz.cursor,hz.fixed.count⟩)
      (fun k hk u mu hz => step_test l old k u mu room hk hz) 0 (Nat.zero_le _) t mt hs
  apply (first.seq fun t mt hz => (coordinate_run l old t mt room hz).seq fun u mu hp =>
    ((begin_run l old u mu room hp.1 hp.2).asTest (by decide)).seq loop).mono
  · simp [cost]
  · simp [Valid,good,old]
  · exact fun _ hp => hp

/-- Complete output image of the decoded coordinate, dense claim, and derived totals. -/
def Layout.finalImage (l : Layout) (mem : ℕ → ℕ) :=
  HeaderTotals.image (l.image mem l.entries) l.dense l.totals l.a (l.d*l.d) l.a

/-- The whole decoder including totals returns exactly on valid compact words. It
computes every total in native word operations, bounded by the public cap. -/
theorem program_run (l : Layout) (s : Bank w) (m : Memory w) (room : Fits l w)
    (frame : AtFrame l (readings pub) (readings m)) (primary : readings pub 0+63 < 2^w) (header : l.header+12 < 2^w)
    (totalsRoom : l.totals+l.a ≤ 2^w) (different : l.dense+l.entries ≤ l.totals ∨ l.totals+l.a ≤ l.dense)
    (sumRoom : l.d*l.d*l.cap < 2^w) :
    TestRun pub mac program s m (cost l + HeaderTotals.cost l.a (l.d*l.d)) (Valid l (readings m))
      (fun z => z.mem = l.finalImage (readings m)) := by
  let old := readings m
  have dec := decode_run (pub := pub) (mac := mac) l s m room frame primary header
  have strengthened : TestRun pub mac decode s m (cost l) (Valid l old)
      (fun z => State l old l.entries z ∧ Valid l old) := by
    exact ⟨fun ok => (dec.complete ok).mono le_rfl (fun _ hp => ⟨hp,ok⟩),
      fun r => ⟨(dec.sound r).1,(dec.sound r).2,(dec.sound r).1⟩⟩
  apply (strengthened.seq (b := HeaderTotals.program) (cb := HeaderTotals.cost l.a (l.d*l.d))
    (ob := True) (Q := fun z => z.mem = l.finalImage old) ?_).mono le_rfl (by simp [old]) (fun _ hp => hp)
  rintro t mt ⟨hs,valid⟩
  have hm : readings mt = l.image old l.entries := hs.memory
  have bounded (j : ℕ) (hj : j < l.a) (k : ℕ) (hk : k < l.d*l.d) :
      readings mt (l.dense+k*l.a+j) ≤ l.cap := by
    have key : k*l.a+j < l.entries := by
      calc _ < (k+1)*l.a := by rw [Nat.add_mul]; omega
           _ ≤ _ := Nat.mul_le_mul_right _ hk
    rw [hm]
    have inside : l.dense ≤ l.dense+k*l.a+j ∧ l.dense+k*l.a+j < l.dense+l.entries := by omega
    simp only [Layout.image,ite_eq_left inside,show l.dense+k*l.a+j-l.dense = k*l.a+j by omega,Layout.value]
    split
    · exact Nat.le_of_lt_succ ((valid.2 _ key ‹_›).2)
    · exact Nat.zero_le _
  apply ((HeaderTotals.run pub mac t mt l.dense l.totals l.a (l.d*l.d) l.cap hs.fixed.dense hs.fixed.totals
    hs.fixed.a hs.fixed.rows (by have := room.small; omega) room.denseEnd totalsRoom different sumRoom bounded).asTest (by decide)).mono
    le_rfl Iff.rfl
  intro z hz
  simpa only [hm,Layout.finalImage] using hz

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderDecodeReadout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open Cube.SelectorRead Finset

/-- A visited dense entry is exactly its decoded upper value or lower zero. -/
theorem Layout.imageEntry (l : Layout) (old : ℕ → ℕ) {k : ℕ} (hk : k < l.entries) :
    l.image old l.entries (l.dense+k) = l.value old k := by
  simp [Layout.image,hk]

/-- The compact decoder stores the precise coordinate word at the secondary
header's fifth offset. -/
theorem Layout.finalCoordinate (l : Layout) (old : ℕ → ℕ)
    (dense : l.header+5 < l.dense ∨ l.dense+l.entries ≤ l.header+5)
    (totals : l.header+5 < l.totals ∨ l.totals+l.a ≤ l.header+5) :
    l.finalImage old (l.header+5) = (decoded old l.source l.cw).val := by
  simp only [Layout.finalImage,HeaderTotals.image,Layout.image,
    ite_eq_right (show ¬(l.totals ≤ l.header+5 ∧ l.header+5 < l.totals+l.a) by omega),
    ite_eq_right (show ¬(l.dense ≤ l.header+5 ∧ l.header+5 < l.dense+l.entries) by omega),ite_true]

/-- The subsequent column pass preserves each decoded dense word. -/
theorem Layout.finalEntry (l : Layout) (old : ℕ → ℕ) {k : ℕ} (hk : k < l.entries)
    (separate : l.dense+l.entries ≤ l.totals ∨ l.totals+l.a ≤ l.dense) :
    l.finalImage old (l.dense+k) = l.value old k := by
  simp only [Layout.finalImage,HeaderTotals.image,
    ite_eq_right (show ¬(l.totals ≤ l.dense+k ∧ l.dense+k < l.totals+l.a) by omega),l.imageEntry old hk]

/-- Each public total is the exact natural sum of the dense decoded values in its column. -/
theorem Layout.finalTotal (l : Layout) (old : ℕ → ℕ) {j : ℕ} (hj : j < l.a) :
    l.finalImage old (l.totals+j) = ∑ k ∈ range (l.d*l.d), l.value old (k*l.a+j) := by
  simp only [Layout.finalImage,HeaderTotals.image,ite_eq_left (show l.totals ≤ l.totals+j ∧ l.totals+j < l.totals+l.a by omega),
    Nat.add_sub_cancel_left,HeaderTotals.sumAt]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [Nat.add_assoc]
  apply l.imageEntry
  calc k*l.a+j < (k+1)*l.a := by rw [Nat.add_mul]; omega
       _ ≤ _ := Nat.mul_le_mul_right l.a hk

/-- Every word outside the coordinate cell, dense claimed rows, and totals is
preserved, including the actual-row table in a disjoint allocation. -/
theorem Layout.finalOutside (l : Layout) (old : ℕ → ℕ) {x : ℕ} (coordinate : x ≠ l.header+5)
    (dense : x < l.dense ∨ l.dense+l.entries ≤ x) (totals : x < l.totals ∨ l.totals+l.a ≤ x) :
    l.finalImage old x = old x := by
  simp only [Layout.finalImage,HeaderTotals.image,Layout.image,
    ite_eq_right (show ¬(l.totals ≤ x ∧ x < l.totals+l.a) by omega),
    ite_eq_right (show ¬(l.dense ≤ x ∧ x < l.dense+l.entries) by omega),ite_eq_right coordinate]

end RoutingISA.HeaderDecode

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

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

set_option maxRecDepth 3500 in
/-- Starting in the actual RAM initialized by the contracted processor tapes, the three
native fragments install the public scalar frame, preserve the original processor inputs,
deliver the packed residue certificate, and keep the true reference H* available.
Only the specified scalar operands and numeric memory bounds are assumed at entry. -/
theorem jointPacket_run_coreWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    ∃ es t mt, Runs pub mac Evaluator.unitStartup s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w ∧ (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      F.ContainsInput mt ∧ PacketFrame L f A p.entry.length w (readings pub) (readings mt) ∧
      (∀ i : Fin 81, mt ((pub 0).val+31+i.val) = p.extension i) ∧
      DiagonalTallyBits.WordsAt mt A.dst (p.entry.map wordBits) ∧
      (∀ i : Fin d, mt (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
      ∀ i : Fin 31, mt ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1)) := by
  intro G L F p initial scalar physicalRoom adviceRoom frameRoom offset count star
  let mb := bootMemory pub initial 31
  obtain ⟨bs,b,boot,bc⟩ := bootFrame_run pub mac s initial (by have := frameRoom.frameBound; omega)
  have bootFields : PacketFrame L f A p.entry.length w (readings pub) (readings mb) :=
    scalar.congr (boot_field pub initial)
  have inputRoom : F.header.length ≤ (pub 0).val := by
    rw [F.header_length, scalar.input_extent]
    exact physicalRoom.input
  have bootInput : F.ContainsInput mb := (F.containsInput_initial w).boot pub 31 inputRoom
  have gather := gather_adviceWith physical P (S.withPacket pack) d link n e fit u pin ext ibase hbase starbase pub mac b mb f A
    bootFields.broadcast bootFields.pins bootInput bootFields.advice physicalRoom adviceRoom offset
  obtain ⟨gs,z,mz,gatherRun,gc,image,readSite⟩ := gather.complete trivial
  change readings mz = A.copied f (readings mb) A.count at image
  have gatheredFields : PacketFrame L f A p.entry.length w (readings pub) (readings mz) := by
    apply bootFields.congr
    intro i hi
    exact (congrFun image _).trans (A.copied_outside f (readings mb) (adviceRoom.frameDisjoint i hi))
  have gatheredInput : F.ContainsInput mz := by
    intro j hj
    apply Fin.ext
    exact (congrFun image j).trans ((A.copied_outside f (readings mb)
      (adviceRoom.sourceDisjoint j (by rwa [← scalar.input_extent,←F.header_length]))).trans
        (congrArg Fin.val (bootInput j hj)))
  have procs : f.processors = r := bootFields.broadcast.2.2.1.symm.trans bootFields.pins.processors
  have all (i : ℕ) (hi : i < p.bits.length) : (mz (A.dst+i)).val = (p.bits[i]?.getD false).toNat := by
    have hi' := hi.trans_le count
    let j : Fin r := ⟨i,procs ▸ hi'.trans_le adviceRoom.count⟩
    have h := readSite j hi'
    change (mz (A.dst+i)).val = (TeamTapeInputEmit.word w (p.bits[i]?.getD false).toNat).val at h
    have small : (p.bits[i]?.getD false).toNat < 2^w :=
      (Bool.toNat_le _).trans_lt (by have := frameRoom.frameBound; omega)
    exact h.trans (Nat.mod_eq_of_lt small)
  obtain ⟨entryBits,extBits,refBits⟩ := p.word_banks mz A.dst all
  obtain ⟨is,y,install,ic,_⟩ := ExtendedFrame.install_run pub mac z mz A.dst p.entry.length p.extension
    gatheredFields.extension frameRoom extBits
  let mt := ExtendedFrame.installed mz (pub 0).val p.extension
  have outside (j : ℕ) (h : j < (pub 0).val+31 ∨ (pub 0).val+112 ≤ j) : mt j = mz j :=
    ExtendedFrame.installed_outside mz (pub 0).val p.extension j h
  have run : Runs pub mac Evaluator.unitStartup s initial (bs++(gs++is)) y mt := boot.seq (gatherRun.seq install)
  refine ⟨_,_,_,run,?_,run.unsigned_events (by decide),?_,?_,ExtendedFrame.installed_at mz (pub 0).val p.extension,?_,?_,?_⟩
  · rw [show traceCost (bs++(gs++is)) = traceCost bs + traceCost (gs++is) from RAMBuckets.cost_append ..,
      show traceCost (gs++is) = traceCost gs + traceCost is from RAMBuckets.cost_append ..]
    unfold jointBudget
    omega
  · intro j hj
    exact (outside j (.inl (by omega))).trans (gatheredInput j hj)
  · apply gatheredFields.congr
    intro i hi
    exact congrArg Fin.val (outside ((pub 0).val+i) (.inl (by omega)))
  · apply DiagonalTallyBits.words_congr mz mt A.dst w _ entryBits
    · intro bs h
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      exact length_wordBits x
    · intro j hj _
      exact outside j (.inr (frameRoom.separate.trans hj))
  · intro i
    rw [star,outside _ (.inr (by have := frameRoom.separate; omega))]
    apply Fin.ext
    exact (refBits i).trans (Nat.mod_eq_of_lt ((Bool.toNat_le _).trans_lt
      (by have := frameRoom.frameBound; omega))).symm
  · intro i
    rw [outside _ (.inl (Nat.add_lt_add_left i.isLt _))]
    apply Fin.ext
    have gatherKept := (congrFun image ((pub 0).val+i.val)).trans
      (A.copied_outside f (readings mb) (adviceRoom.frameDisjoint i.val i.isLt))
    have orig := boot_field pub initial i.val i.isLt
    simpa only [frameField,zero_add,operand,readings] using gatherKept.trans orig

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionRouteFactory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Transmission Packing.Directory Function

variable {w : ℕ}

/-- The incoming data and shared descriptors provide fitted routes and final-writer
facts at every genuine scheduler image and returning history. -/
structure WrittenPlacement (tab : TableLayout) (row : ℕ → TableRow) (before : Memory w)
    (pub : Arg → Word w) (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → ℕ)
    (origin stride : ℕ) (pins : Pins.Layout) : Prop where
  /-- Positive native word width. -/
  word : 0 < w
  /-- The populated data prefix precedes the end of the combined scheduler table. -/
  count : (d.directory pp lp).length ≤ tab.count
  /-- At least one processor supplies a data field. -/
  positive : 0 < d.processors
  /-- Physical input dimensions read by the data writer. -/
  dimensions : d.processors = pins.processors ∧ d.literal = pins.literal
  /-- Both arrays of actual data sources precede the cell banks. -/
  sourceRoom : pins.processors*pins.stride ≤ origin ∧ pins.ibase+pins.count ≤ origin
  /-- The final scheduler interval precedes all destination banks. -/
  after : tab.ordinals+tab.count ≤ origin
  /-- Full word room for all reached stores and sender reads. -/
  route : ∀ mt, tab.Image row (readings before) (readings mt) → RouteRanges tab pub mt
  /-- Actual raw source, destination, and width columns before the first transfer. -/
  columns : ∀ mt : Memory w, tab.Image row (readings before) (readings mt) →
    DataColumns (tableRange tab mt) d pp lp owner origin stride ∧ SourceColumns (tableRange tab mt) d pp lp pins
  /-- Appended symbol-pair rows have the native shared tag. -/
  sharedTag : ∀ mt : Memory w, tab.Image row (readings before) (readings mt) → ∀ i,
    (d.directory pp lp).length ≤ i → i < tab.count → (tableRange tab mt i).kind = 0
  /-- Every reached store of the installed table avoids the complete lower region. -/
  protects : ∀ mt : Memory w, tab.Image row (readings before) (readings mt) → ∀ i < tab.count, ∀ self a,
    a < tab.readExtent pins → (tableRange tab mt i).protectsCell self a
  /-- Data columns and actual final destinations at every native return. -/
  placed : ∀ h : TeamHistory w, h.rows = tableRange tab h.initial → h.count = tab.count →
    tab.Image row (readings before) (readings h.initial) → PlacedImage h d pp lp owner origin stride pins (tab.readExtent pins)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterTransmissionViews
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open DiagonalResidueRAM BorderVNP.Cube BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
local notation "Delivery" => ReturnedDelivery G pin ext L D pp lp owner origin stride H pins

/-- Read the bit digits at the given addresses of an actual team history. -/
def receivedWord (m : Memory w) (base width : ℕ) : List Bool :=
  List.ofFn fun j : Fin width => decide ((m (base+j.val)).val = 1)

@[simp] theorem receivedWord_length (m : Memory w) (base width : ℕ) :
    (receivedWord m base width).length = width := List.length_ofFn

/-- Actual per-team images of the emitted shared records immediately before the
common scheduler, together with the scheduler's record base and count. -/
structure SharedWriters (f : Delivery) (g : SharedRows.Layout) (src : Fin (R+1) → ℕ → ℕ) : Prop where
  emitted : ∀ u, g.Emitted (src u) (f.before u)
  fitted : ∀ u, g.Fits w (src u)
  records : f.table.records = g.records
  count : f.table.count = g.dataCount+g.groups.choose 2
  room : g.banks+g.stride*g.groups^2 ≤ 2^w

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderInstallGeometry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM PackedHistoryCircuit TeamContraction.ProcessorSlots

/-- All addressed frame words for dynamic decoding after static installation.
The grouping coordinate still occupies the initial zero field. -/
theorem Inputs.decoder_at (l : Inputs) (n bits broadcast : ℕ) (p : Arg → ℕ) (mem : ℕ → ℕ)
    (load : l.Loaded p mem) (start : frameField p mem 25 = broadcast)
    (separate : p 0 + 112 ≤ l.header) :
    HeaderDecode.AtFrame (l.decoder broadcast) p (l.image n bits mem) := by
  have frame (k : ℕ) (hk : k < 112) :
      frameField p (l.image n bits mem) k = frameField p mem k := by
    simp [frameField,Inputs.image,show ¬(l.header ≤ p 0+k ∧ p 0+k < l.header+13) by omega]
  have cell (k : ℕ) (hk : k < 13) :
      l.image n bits mem (l.header+k) = l.value n bits k := by
    simp [Inputs.image,hk]
  exact ⟨(frame 63 (by decide)).trans load.header,(frame 59 (by decide)).trans load.d,
    by change frameField p (l.image n bits mem) 25 + 1 + l.image n bits mem (l.header+9) = broadcast+1+l.profile
       rw [frame 25 (by decide),start,cell 9 (by decide)]; rfl,
    cell 1 (by decide),cell 2 (by decide),cell 3 (by decide),cell 4 (by decide),
    cell 10 (by decide),cell 11 (by decide),cell 12 (by decide)⟩

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterTransmissionPayload
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
local notation "Delivery" => ReturnedDelivery G pin ext L D pp lp owner origin stride H pins
variable {a q blocks K h b s : ℕ}

/-- The physical declaration and owner words in the actual shared writer's
input memory. One team suffices because the common scheduler agrees on rows. -/
structure SymbolFrame (g : SharedRows.Layout) (mem : ℕ → ℕ) (blocks K h : ℕ)
    (decl : LengthDeclaration a q) (group : Fin q → Fin (R+1)) : Prop
    extends SharedRows.DeclarationFields g mem blocks K h decl where
  /-- The owner word for every group is the one read by the emitter. -/
  owners : ∀ x : Fin q, mem (g.owners+x.val) = (group x).val

/-- One raw word per strict unordered pair, read from its lower group's actual
returned memory using the physical scheduler's original width and address. -/
def ReturnedDelivery.receivedRows (f : Delivery) (g : SharedRows.Layout)
    (group : Fin q → Fin (R+1)) (p : Symbols q) : List Bool :=
  receivedWord (H (group p.val.1)).history.val.2.2 (g.view p.val.1 p.val.2)
    (f.row (g.rowIndex p.val.1 p.val.2)).width

variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
variable {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterTransmissionRealization
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w}
variable {before : Fin (R+1) → Memory w} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}

/-- Genuine inputs to the route, including both descriptor writers' placement,
the actual physical processor words and the already made pin substitutions. -/
structure SharedRoutePrepared (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link) (D : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (origin stride : ℕ) (tab : TableLayout)
    (row : ℕ → TableRow) (pub : Fin (R+1) → Arg → Word w) (before : Fin (R+1) → Memory w)
    (dst ib hb sb : Fin (R+1) → ℕ) (guess : Fin (R+1) → ℕ → Bool) : Prop where
  teams : R+1 = tab.teams
  widths : L.width = tableWidth tab row teams
  allocated : tab.Allocated w
  ordered : tab.Ordered
  rowFit : tab.RowsFit w row
  base : ∀ u, (pub u 0).val = tab.frame
  fields : ∀ u, tab.frameFields (readings (before u))
  records : ∀ u, tab.recordsMatch row (readings (before u))
  frame : ∀ u, (G.transferFrame u L.header (dst u)).At (readings (pub u)) (readings (before u))
  fit : ∀ u, (G.transferFrame u L.header (dst u)).Fits w (pub u 0).val
  capacity : ∀ u x y, L.header+legLoad allocated.teamCount (tab.widthMatrix row) x y+
    legLoad allocated.teamCount (tab.widthMatrix row) y x ≤ (G.transferFrame u L.header (dst u)).capacity
  physical : ∀ u, (G.processorFields u pin ext (ib u) (hb u) (sb u)).ContainsInput (before u)
  inputBefore : ∀ u, (G.processorFields u pin ext (ib u) (hb u) (sb u)).header.length ≤ tab.records
  written : ∀ u, WrittenPlacement tab row (before u) (pub u) D pp lp (fun c => (owner c).val)
    origin stride (G.pinLayout u (ib u) (hb u) (sb u))
  substituted : ∀ u, Pins.SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (guess u) (before u)
  subBefore : ∀ u, ib u+(G.pinLayout u (ib u) (hb u) (sb u)).count ≤ tab.records

variable {a q blocks K h : ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowDecoderRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Physical CubeHeaderInstall TeamContraction.JointHeader

/-- The decoder stops after the coordinate and the genuine upper-triangle
fields, exactly at the end of the declaration portion of the common header. -/
theorem decoderEnd_eq (stat : Inputs) (n saved : ℕ) (decl : Broadcast n stat.d stat.cap)
    (axes : stat.a = n+1) :
    (stat.decoder saved).start (stat.decoder saved).entries =
      saved+1+stat.profile+(DeclarationBits.spelling decl).length := by
  simp [HeaderDecode.Layout.start,HeaderDecode.Layout.entries,Inputs.decoder,
    DeclarationBits.fieldStart,axes,DeclarationBits.fieldsBefore_last,DeclarationBits.spelling_length,
    DeclarationBits.length,Nat.add_assoc]

/-- Static installation and the addressed extent of the common copy supply
every decoder width, counter, and disjointness condition. -/
theorem decoderFits_of_copy (stat : Inputs) (w n bits frame saved : ℕ)
    (geometry : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast n stat.d stat.cap)
    (axes : stat.a = n+1) (profile : stat.profile = geometry.length)
    (extent : saved+(padded (TeamContraction.JointHeader.spelling
      (geometry++DeclarationBits.spelling decl) claims) pad).length ≤ stat.header)
    (fit : stat.Fits w n bits frame) : HeaderDecode.Fits (stat.decoder saved) w := by
  have finish : (stat.decoder saved).start (stat.decoder saved).entries ≤ stat.header := by
    rw [decoderEnd_eq stat n saved decl axes,profile]
    simp [TeamContraction.JointHeader.padded,TeamContraction.JointHeader.spelling] at extent
    omega
  have bank := fit.bank
  change stat.header+13+2*stat.entries+stat.a < 2^w at bank
  refine ⟨by omega,fit.cap,Nat.clog_le_of_le_pow (by change stat.a ≤ 2^w; omega),
    Nat.clog_le_of_le_pow fit.cap.le,by change 0 < stat.a; omega,?_,?_,?_,?_,?_,?_,?_⟩
  · change stat.entries < 2^w
    omega
  · change stat.header+13+stat.entries+stat.entries ≤ 2^w
    omega
  · change stat.header+5 < 2^w
    omega
  · omega
  · left
    change stat.header+5 < stat.header+13+stat.entries
    omega
  · left
    change _ ≤ stat.header+13+stat.entries
    omega
  · right
    change _ ≤ stat.header+5
    omega

/-- An arbitrary column of legal claims fits before the native checker knows
whether those claims agree with the selectors. Each ordered pair view reserves
at least the declaration cap in the actual arena. -/
theorem columnSum_room (a : CubeArena.Layout) (w : ℕ) (high : a.stop < 2^w) :
    a.header.d*a.header.d*a.header.cap < 2^w := by
  have width : a.header.cap ≤ a.pairStride := by unfold CubeArena.Layout.pairStride; omega
  have h := Nat.mul_le_mul_left (a.header.d^2) width
  have ⟨_,_,_,_,eq,le⟩ := a.separated
  rw [pow_two] at h eq
  omega

/-- The packet bank covers all partial packet counts, even when a genuine
two-symbol choice is impossible. Ordered pair reservations cover the complete
selector prefix and exclusive declaration bound. -/
theorem staticFits_of_arena (a : CubeArena.Layout) (w frame : ℕ)
    (primary : frame+112 ≤ a.header.header) (alphabet : 0 < a.header.d)
    (stride : 0 < Cube.Tally.bankWidth a.n a.b a.h a.K a.s) (high : a.stop < 2^w) :
    a.header.Fits w a.n (Cube.Tally.selectorWidth a.n a.K a.h) frame := by
  let sq := a.header.d*a.header.d
  have sqpos : 0 < sq := Nat.mul_pos alphabet alphabet
  have ⟨_,_,_,_,views,cell⟩ := a.separated
  rw [pow_two] at views
  have viewsFit : sq*a.pairStride < 2^w := by dsimp [sq]; omega
  have pairPos : 0 < a.pairStride := by unfold CubeArena.Layout.pairStride; omega
  have pairFit : a.pairStride < 2^w :=
    (Nat.le_mul_of_pos_left a.pairStride sqpos).trans_lt viewsFit
  have ⟨bank,space,powers⟩ := arenaExtents a
  have stopFit : a.packetEnd < 2^w := by
    change a.packetEnd+8+a.h ≤ a.powerBase at space
    omega
  have bankFit := bank.trans_lt stopFit
  refine ⟨?_,bankFit,(Nat.le_mul_of_pos_right sq pairPos).trans_lt viewsFit,?_,?_,?_⟩
  · unfold Inputs.packetBase at bankFit
    omega
  · have ch : a.header.d.choose 2 ≤ sq := by
      simpa only [sq,pow_two] using Nat.choose_le_pow a.header.d 2
    have power := (Nat.pow_le_pow_left ch a.n).trans (Nat.pow_le_pow_right sqpos (Nat.le_succ a.n))
    have cap : max 1 ((a.header.d.choose 2)^a.n) ≤ sq^(a.n+1) :=
      max_le (pow_pos sqpos _) power
    have room := (Nat.mul_le_mul_left (2*a.header.blocks) cap).trans
      (Nat.le_mul_of_pos_right _ stride)
    have endEq : a.packetEnd = a.header.packetBase+
        (2*a.header.blocks*sq^(a.n+1))*Cube.Tally.bankWidth a.n a.b a.h a.K a.s := by
      unfold CubeArena.Layout.packetEnd bankStop
      dsimp only [sq]
      ring
    omega
  · unfold CubeArena.Layout.pairStride at pairFit
    omega
  · unfold CubeArena.Layout.pairStride at pairFit
    omega

/-- The singleton bank bounds the physical block width and the public mean
array reserves one entry per product label. Thus both scalar operands of the
power/header boot fit whenever the actual arena fits. -/
theorem bootScalars_of_arena (a : CubeArena.Layout) (w : ℕ)
    (alphabet : 0 < a.header.d) (blocks : 0 < a.header.blocks) (high : a.stop < 2^w) :
    a.h*a.b < 2^w ∧ a.header.d^(a.n+1) < 2^w := by
  have labels : 0 < a.alphabet := pow_pos alphabet _
  have payload := (Nat.le_mul_of_pos_left (a.h*a.b) blocks).trans
    (Nat.le_mul_of_pos_left _ (pow_pos labels 2))
  have ⟨_,_,vertex,publicLe,views,cells⟩ := a.separated
  have single : a.alphabet^2*(a.header.blocks*(a.h*a.b)) ≤ a.vertexBase :=
    Nat.le_add_left _ _
  have counts := (arenaExtents a).2.2
  have table : a.alphabet ≤ a.powerBase := by
    unfold CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase CubeArena.Layout.widthBase
    omega
  change _ ∧ a.alphabet < 2^w
  omega

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterTransmissionRoutedDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.Assignment.Routed

open Physical Physical.NativeAssignments

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Team]
variable (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
variable (code : Team ↪ ℕ) (layouts : Team → TeamRowPrepare.Layout) (packetBase singleBase : Team → ℕ)

/-- Chronological private word consumed by the native row dispatcher for this team. -/
def dispatchWord (q : NativeAssignments.Routed (b := b) (s := s) owners) (t : Team) : List Bool :=
  TeamRows.choices (layouts t) (TeamRows.wordOwner (code ∘ owners q.1))
    ((bankData q.2 (packetBase t) (singleBase t)).privateTapeAt (layouts t))

/-- Literal observation of an execution at the common transmission and all private callback tapes. -/
def Realizes (q : NativeAssignments.Routed (b := b) (s := s) owners) (z : Words n d Team) : Prop :=
  trueDeclaration b s q.1 = z.declaration ∧
    sharedWords (trueDeclaration b s q.1) (physicalShared owners q) = z.shared ∧
    dispatchWord owners code layouts packetBase singleBase q = z.tapes

end Cube.Scatter.Assignment.Routed

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteDataFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube LocalRow VPVNP.BurstRAM CubeHeaderInstall

/-- The checked scheduler supplies the selected coordinate and divisor, labels,
cell count, group count and owner array. The two output pointers and the three
control-directory words are the other reads of the following native writers. -/
theorem Layout.writer_fields (a : Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    {R w X : ℕ} {orig scheduled : ℕ → ℕ}
    (checked : GroupWeights.CheckedFrame (weightLayout a frame axis.val) (teamLayout a R) orig w X)
    (out : GroupWeights.ScheduleResult (weightLayout a frame axis.val) (teamLayout a R) orig scheduled)
    (frameLow : frame+112 ≤ a.header.header)
    (host : scheduled (frame+72)=a.hostDirectory) (pair : scheduled (frame+91)=a.pairDirectory)
    (controlsAt : scheduled (frame+92)=controls) (banks : scheduled (controls+9)=a.cellBank)
    (stride : scheduled (controls+10)=a.cellStride) :
    (a.cellWriter frame controls axis).Fields scheduled ∧ (a.pairWriter frame).Fields scheduled := by
  obtain ⟨head,_,_,_,_,_,_,_⟩ := a.writer_order
  obtain ⟨_,_,_,_,_,_,pw,gw,gt,tot,_⟩ := a.group_order
  have keep (x : ℕ) (hx : x < a.groupWeights) : scheduled x = orig x := by
    apply out.other
    · change ∀ j < a.header.d, x ≠ a.groupWeights+j; omega
    · change ∀ j : Fin (R+1), x ≠ a.teamTotals+j.val; omega
    · change ∀ j < a.header.d, x ≠ a.ownerBase+j; omega
  have primary (k : ℕ) (hk : k < 112) := keep (frame+k) (by omega)
  have secondary (k : ℕ) (hk : k < 13) := keep (a.header.header+k) (by omega)
  have power := keep (a.powerBase+axis.val) (by have := axis.isLt; omega)
  have f := checked.fields
  constructor
  · exact ⟨(primary 11 (by decide)).trans f.cells,(primary 74 (by decide)).trans checked.frame.groupCount,
      (primary 48 (by decide)).trans f.labels,(primary 77 (by decide)).trans checked.frame.ownerBase,host,
      (primary 62 (by decide)).trans f.powers,(primary 63 (by decide)).trans f.header,controlsAt,
      (secondary 5 (by decide)).trans f.axis,power.trans f.place,banks,stride⟩
  · exact ⟨(primary 56 (by decide)).trans f.alphabet,(primary 59 (by decide)).trans f.groups,
      (primary 60 (by decide)).trans f.axes,(primary 63 (by decide)).trans f.header,
      (secondary 7 (by decide)).trans f.blocks,pair⟩

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamOwnedReturnedAssignment
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical Physical.NativeAssignments Scatter Scatter.Assignment Padding.Banks HostAddress
open RoutingISA RoutingISA.Owned DiagonalResidueRAM VPVNP.BurstRAM

/-- Complete native owned-group returns at all teams of a single execution. -/
structure Returns (Team : Type*) (ar : CubeArena.Layout) (w : ℕ) where
  /-- Physical public input registers of each team. -/
  pub : Team → Arg → Word w
  /-- Instruction-table macro environment of each original run. -/
  macros : Team → TeamOpcode.Macros w 8
  /-- Register bank after installation and before ownership scanning. -/
  initialRegs : Team → Bank w
  /-- Physical memory before each ownership traversal. -/
  input : Team → Memory w
  /-- Chronological native events emitted by the original machines. -/
  events : Team → List (TeamRAM.Event w)
  /-- Register banks returned by the original traversals. -/
  finalRegs : Team → Bank w
  /-- Returned physical memories containing vertex and endpoint banks. -/
  output : Team → Memory w
  path : ∀ t, Runs (pub t) (macros t) (ownedGroups ar.n ar.b ar.h ar.K ar.s)
    (initialRegs t) (input t) (events t) (finalRegs t) (output t)

variable {Team : Type*} [DecidableEq Team] {w : ℕ} (ar : CubeArena.Layout)
variable (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Team)
variable (code : Team ↪ ℕ) (F : Returns Team ar w)

/-- Chronological private bits of the original returning machine, including every local choice. -/
def Returns.tape (t : Team) : List Bool := (F.events t).flatMap TeamRAM.Event.choices

/-- The actual scanner at one team for the common declared coordinate. -/
def Returns.layout (decl : LengthDeclaration ar.n ar.header.d) (t : Team) : TeamRowPrepare.Layout :=
  ar.scanner (readings (F.pub t) 0) (code t) decl.1.val ar.rowSelectorBits

/-- A complete record of what all returned machines observed. -/
def Returns.observed (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool) :
    Routed.Words ar.n ar.header.d Team := ⟨decl,raw,F.tape ar⟩

/-- Real state and input-bank consequences for the one recovered assignment,
including actual vertex counts, protected inputs, and every owned vertex read. -/
structure Recovered (decl : LengthDeclaration ar.n ar.header.d) (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) :
    Prop where
  traces : ∀ t, TraceOK (F.events t)
    (Routed.dispatchWord owners code (F.layout ar code decl) (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) q t)
    (F.events t).length
  costs : ∀ t, traceCost (F.events t) ≤ 4+(ticks (F.layout ar code decl t) (wordOwner (code ∘ owners q.1))
    (physicalCostAt (F.layout ar code decl t) ar.header.blocks ar.b ar.h ar.K ar.s (chosen ar.b ar.s q.1))+11)
  completion : ∀ t, PhysicalCompletion (l := F.layout ar code decl t)
    (bankData q.2 ar.header.packetBase ar.singleBank) (code ∘ owners q.1) ar.powerBase ar.vertexBase
    (F.input t) (fun _ _ => True) (F.finalRegs t) (F.output t)
  endBanks : EndBanks (chosen ar.b ar.s q.1) (owners q.1) (fun _ => ar.header.packetBase) (fun _ => ar.singleBank)
    (fun t => readings (F.output t)) (fun x => lookup q.2 (.inl x)) (demands q.2) ar.K ar.s

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterSharedArenaEmission
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.TeamContraction
open Transmission CubeLengths

/-- The same post-data memory supplies the actual source fields, the genuine
size/disjointness bounds, and the emitted seven words of every compact strict
row. Each returning shared-emitter execution has the specified image. -/
theorem Layout.shared_emission (a : Layout) {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (bank : Bank w) (team : ℕ) (axis : Fin (a.n+1)) (owner : Fin a.header.d → ℕ)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ)
    (m₀ m₁ m₂ : Memory w) (cells : CellBanks.Layout) (pairs : PairDirectory.Layout)
    (seed : a.ScannerWords (pub 0).val team axis.val owner (readings pub) (readings m₀) rows)
    (cellWords : readings m₁ = cells.written (readings m₀) cells.cells)
    (pairWords : PairDirectory.Image pairs (readings m₁) pairs.count (readings m₂))
    (frameLow : (pub 0).val+112 ≤ a.header.header) (axes : a.header.a = a.n+1)
    (cellDir : cells.dest = a.hostDirectory) (pairDir : pairs.table = a.pairDirectory)
    (cap : ∀ p j, rows p j ≤ a.header.cap) (high : a.stop < 2^w) :
    let data := DataWriter.layout (readings pub) (readings m₂)
    let m := DataWriter.publish data pub m₂
    let g := a.sharedRows (pub 0).val axis.val data.count
    data.output = a.records → data.count+a.header.d.choose 2 ≤ a.maxRows →
      g.Fits w (readings m) ∧ g.Fields (readings m) ∧
        TestRun pub mac SharedRows.program bank m (SharedRows.budget a.header.d) True
          (fun z => g.Emitted (readings m) z.mem) := by
  intro data m g output space
  have table : StoredRows (readings m) (a.header.header+13+a.header.entries) rows := by
    intro x y j
    let k := entryOrder a.header.d (a.n+1) ((x,y),j)
    have key : k.val < a.header.d*a.header.d*(a.n+1) := k.isLt
    have below := a.declaration_before_schedule axes
    have low : a.header.header+13+a.header.entries+k.val < a.pairDirectory := by
      have ow := below.trans ((min_le_right ..).trans (min_le_right ..))
      unfold Layout.pairDirectory; omega
    have other : a.header.header+13+a.header.entries+k.val ≠ (pub 0).val+13 := by omega
    exact (OAI.Computability.BorderVNP.TeamContraction.public_image_word a (readings m₀) pub cells pairs data m₁ m₂ cellWords pairWords cellDir pairDir output _ low other).trans
      (seed.table x y j)
  have fits := a.shared_fits w (pub 0).val data.count axis (readings m) rows table cap frameLow axes space high
  have count : data.count < 2^w := by
    have hc := fits.countFit
    change data.count+a.header.d.choose 2 < _ at hc; omega
  have fields := a.shared_fields pub team axis.val owner rows m₀ m₁ m₂ cells pairs seed cellWords pairWords
    frameLow cellDir pairDir output count
  exact ⟨fits,fields,(SharedRows.run_program pub mac g bank m fits rfl fields).asTest (by decide)⟩

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterReturnedOwnedFamily
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
open TeamRows Scatter.Assignment DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

/-- The fitted physical inputs and consecutive returns from transmission, installation,
and the owned traversal. The last installer registers and memory are the actual
entry state of the runs recorded in `F`. -/
structure OwnedHandoff (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins)
    (g : SharedRows.Layout) (src : Fin (R+1) → ℕ → ℕ) (ar : CubeArena.Layout)
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (template : Frame) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)
    (F : TeamRows.Returns (Fin (R+1)) ar w) : Prop where
  /-- The public argument bank is the one used by the completed transmission. -/
  pub : ∀ u, F.pub u = (H u).pub
  /-- The macro bank stays fixed between the two native stages. -/
  macros : ∀ u, F.macros u = (H u).macros
  /-- The row-view bank base and spacing agree with the scanner's allocation. -/
  banks : g.banks = ar.pairBase
  /-- The physical stride at every directed view. -/
  spacing : g.stride = ar.pairStride
  /-- Fitted arithmetic and scratch allocation of each team. -/
  room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)
  /-- The table checked by the actual returned delivery is the scanner's table. -/
  table : ∀ u, f.table = ar.table (readings (H u).pub 0) count
  /-- The returned primary frame is the physical shared writer's primary frame. -/
  frame : ∀ u, g.frame = readings (H u).pub 0
  /-- The shared writer's source contains the advertised declaration and owner words. -/
  source : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
    (readings (H u).pub) (src u) decl.2
  /-- Constant table entries and their physical placement fit the word width. -/
  fits : ∀ u, CubeConstants.Fits (CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s)
    w (readings (H u).pub 0) (CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s) id
  /-- Actual received memory contains the constant installer fields. -/
  fields : ∀ u, CubeConstants.Fields (CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s)
    (readings (H u).pub 0) (CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s)
    (readings (H u).history.val.2.2)
  /-- The actual installer path starts at the route's returned registers and RAM,
  and ends at the owned scanner's input registers and RAM. -/
  install : ∀ u, ∃ es, Runs (H u).pub (H u).macros (CubeConstants.install id)
    (H u).history.val.2.1 (H u).history.val.2.2 es (F.initialRegs u) (F.input u)

variable (ar : CubeArena.Layout) (decl : LengthDeclaration ar.n ar.header.d)
variable {Cell Data : Type*} [Fintype Data]
variable (label : Cell → Label (ar.n+1) ar.header.d) (recv : Data → Cell) (dataWidth : Data → ℕ)

variable (group : Fin ar.header.d → Fin (R+1))
variable (F : TeamRows.Returns (Fin (R+1)) ar w)
variable (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))

/-- A single assignment spells all original shared and private observations,
has their actual owner allocation and tape lengths, and satisfies the physical
trace, cost and endpoint conclusions for the original returning states. -/
structure ObservedOwned (raw : Symbols ar.header.d → List Bool)
    (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) : Prop where
  /-- The recovered selectors use the scheduler's original owner function. -/
  allocation : owners q.1 = group
  /-- Exact lengths of the original private tapes. -/
  lengths : ∀ u, (F.tape ar u).length = (teamPrivateKeys ar.b ar.s q.1 decl.1 group u).length
  /-- Exact raw common rows and chronological native choices. -/
  observed : Routed.Realizes owners Fin.valEmbedding (F.layout ar Fin.valEmbedding decl)
    (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) q (F.observed ar decl raw)
  /-- The original returns provide the decoded endpoint banks and full traversal conclusions. -/
  recovered : TeamRows.Recovered ar owners Fin.valEmbedding F decl q

variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteScheduledWriters
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open BorderVNP.Cube RoutingISA.Transmission VPVNP.BurstRAM

/-- The native schedule preceding the two transmission writers, through the installation of the pair directory. -/
def beforeWriters (n bits : ℕ) : List Code := [LabelIndex.directoryProgram, NativeIntervals.prepare, CubePowers.install,
  CubeHeaderInstall.install n bits, HeaderDecode.program, CubeLengths.minimum, GroupWeights.checkedSchedule,
  CellBanks.install, PairDirectory.directory]

variable {w n bits : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}

/-- A decomposition of the actual signed schedule at the two writer entry states. -/
structure WriterHistory (n bits : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (es : List (TeamRAM.Event w)) (t : Bank w) (mt : Memory w) where
  /-- Registers on entering the data-demand writer. -/
  dataRegs : Bank w
  /-- RAM after installation of the receiving-cell and label-pair directories. -/
  dataInput : Memory w
  /-- Registers after publishing the data prefix. -/
  sharedRegs : Bank w
  /-- RAM containing the seven-word data records before appending shared rows. -/
  sharedInput : Memory w
  /-- Events through the final pair-directory installation. -/
  prefixTrace : List (TeamRAM.Event w)
  /-- Events that lower and publish the data-demand prefix. -/
  dataTrace : List (TeamRAM.Event w)
  /-- Events that append the strict-pair records and publish the total count. -/
  sharedTrace : List (TeamRAM.Event w)
  prefixRun : Runs pub mac (.block (beforeWriters n bits)) r m prefixTrace dataRegs dataInput
  dataRun : Runs pub mac DataWriter.program dataRegs dataInput dataTrace sharedRegs sharedInput
  sharedRun : Runs pub mac SharedRows.program sharedRegs sharedInput sharedTrace t mt
  chronological : es = prefixTrace ++ (dataTrace ++ sharedTrace)

/-- Any real return of the entire scheduling program decomposes at these actual boundaries. -/
theorem scheduleGroups_writerHistory (run : Runs pub mac (scheduleGroups n bits) r m es t mt) :
    Nonempty (WriterHistory n bits pub mac r m es t mt) := by
  change Runs pub mac (.block ((beforeWriters n bits) ++ [DataWriter.program,SharedRows.program])) r m es t mt at run
  obtain ⟨u,mu,fs,gs,et,prefixRun,tail⟩ := Runs.seq_iff.mp
    ((Runs.block_append_iff (List.cons_ne_nil _ _ : beforeWriters n bits ≠ []) (by decide : [DataWriter.program,SharedRows.program] ≠ [])).mp run)
  obtain ⟨v,mv,ds,ss,ts,dataRun,sharedRun⟩ := Runs.seq_iff.mp tail
  exact ⟨⟨u,mu,v,mv,fs,ds,ss,prefixRun,dataRun,sharedRun,ts ▸ et⟩⟩

/-- Conversely these native returns give the return of the entire public schedule with its exact trace. -/
theorem WriterHistory.runs (H : WriterHistory n bits pub mac r m es t mt) : Runs pub mac (scheduleGroups n bits) r m es t mt := by
  rw [H.chronological]
  apply (Runs.block_append_iff (List.cons_ne_nil _ _ : beforeWriters n bits ≠ []) (by decide : [DataWriter.program,SharedRows.program] ≠ [])).mpr
  exact H.prefixRun.seq (H.dataRun.seq H.sharedRun)

/-- The native data compiler's address and width constraints on its genuine input image. -/
structure DataReady (pub : Arg → Word w) (m : Memory w) : Prop where
  frame : (pub 0).val+72 < 2^w
  teams : 0 < (DataWriter.layout (readings pub) (readings m)).pins.teams
  stride : (DataWriter.layout (readings pub) (readings m)).pins.stride < 2^w
  output : let d := DataWriter.layout (readings pub) (readings m)
           d.output+d.count*7 < 2^w
  separate : DataWriter.Separate (DataWriter.layout (readings pub) (readings m)) (readings m)
  rows : let d := DataWriter.layout (readings pub) (readings m)
         ∀ i < d.count, DataWriter.RowFits w d (readings m) i

/-- The actual compiler return is the complete seven-word record prefix, plus its published row count. -/
theorem WriterHistory.dataImage (H : WriterHistory n bits pub mac r m es t mt) (ok : DataReady pub H.dataInput) :
    H.sharedInput = DataWriter.publish (DataWriter.layout (readings pub) (readings H.dataInput)) pub H.dataInput := by
  obtain ⟨_,_,run,_⟩ := DataWriter.program_runs pub mac H.dataRegs H.dataInput ok.frame ok.teams ok.stride ok.output ok.separate ok.rows
  exact (H.dataRun.unique_of_deterministic (by decide) run).2.2

/-- The real completed schedule contains the shared suffix written directly after the populated data prefix. -/
theorem WriterHistory.emitted (H : WriterHistory n bits pub mac r m es t mt) (ok : DataReady pub H.dataInput)
    (g : SharedRows.Layout) (base : (pub 0).val = g.frame)
    (fit : g.Fits w (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings H.dataInput)) pub H.dataInput)))
    (fields : g.Fields (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings H.dataInput)) pub H.dataInput))) :
    g.Emitted (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings H.dataInput)) pub H.dataInput)) (readings mt) := by
  have eqn := H.dataImage ok
  rw [← eqn] at fit fields ⊢
  exact (((SharedRows.run_program pub mac g H.sharedRegs H.sharedInput fit base fields).asTest (by decide)).sound H.sharedRun).2

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteDirectoryPass
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube VPVNP.BurstRAM LocalRow

variable (ar : Layout) (frame controls : ℕ) (axis : Fin (ar.n+1)) (R : ℕ)
local notation "banks" => ar.cellWriter frame controls axis
local notation "pairs" => ar.pairWriter frame
local notation "wl" => LocalRow.weightLayout ar frame axis.val
local notation "tl" => LocalRow.teamLayout ar R

/-- Select the first least-loaded physical team for the grouping digit of this cell's real label. -/
def Layout.receivingOwner (input : ℕ → ℕ) (c : ℕ) : Fin (R+1) :=
  TeamNative.owner R ((wl).weight input) ((wl).symbol input c)

/-- The postcondition of the two native directory stages, with all raw demand and pin words retained. -/
structure DirectoryImage (input scheduled after : ℕ → ℕ) : Prop where
  /-- The three-word label-pair directory, including all of its outside words. -/
  pairRows : PairDirectory.Image pairs ((banks).written scheduled (banks).cells) (pairs).count after
  /-- The physical owner and bank address for every placed cell. -/
  hostRows : ∀ c < ar.cells, after (ar.hostDirectory+c*2) = (ar.receivingOwner frame axis R input c).val ∧
    after (ar.hostDirectory+c*2+1) = ar.cellBank+c*ar.cellStride
  /-- All words below the secondary header remain as they were at the grouping exit. -/
  beforeHeader : ∀ j < ar.header.header, after j=scheduled j

theorem Layout.pair_fields_after_cells (m : ℕ → ℕ)
    (old : (pairs).Fields m) (low : frame+112 ≤ ar.header.header) : (pairs).Fields ((banks).written m (banks).cells) := by
  obtain ⟨head,lab,grp,own,pair,host,rec,stop⟩ := ar.writer_order
  have earlier (j : ℕ) (h : j < ar.hostDirectory) :=
    (banks).written_outside m (banks).cells j (Or.inl h)
  constructor <;> first | exact (earlier _ (by change frame+56 < _; omega)).trans old.alphabet |
    exact (earlier _ (by change frame+59 < _; omega)).trans old.symbols |
    exact (earlier _ (by change frame+60 < _; omega)).trans old.axes |
    exact (earlier _ (by change frame+63 < _; omega)).trans old.header |
    exact (earlier _ (by change ar.header.header+7 < _; omega)).trans old.blocks |
    exact (earlier _ (by change frame+91 < _; omega)).trans old.table

/-- The group assignment's stored owners and actual chosen label words determine every receiving-team lookup. -/
theorem Layout.receivingOwner_eq (input scheduled : ℕ → ℕ)
    (res : GroupWeights.ScheduleResult wl tl input scheduled) (pos : 0 < ar.header.d)
    (c : ℕ) (hc : c < ar.cells) : (banks).owner scheduled c = (ar.receivingOwner frame axis R input c).val := by
  obtain ⟨_,lab,grp,_,_,_,_,_⟩ := ar.writer_order
  have ts : ar.groupWeights ≤ ar.teamTotals := Nat.le_add_right ..
  have keep := res.other (ar.publicBase+c)
    (fun _ _ => by change _ ≠ ar.groupWeights+_; omega)
    (fun _ => by change _ ≠ ar.teamTotals+_; omega)
    (fun _ _ => by change _ ≠ ar.ownerBase+_; omega)
  change scheduled (ar.ownerBase+(scheduled (ar.publicBase+c)/ar.header.d^axis.val)%ar.header.d) = _
  rw [keep]
  exact res.owners ((wl).symbol input c) (Nat.mod_lt _ pos)

/-- A true run of the cell-bank installer and the pair writer. Its cost is linear in the
number of cells plus the number of ordered label pairs times their dimension. -/
theorem Layout.directoryPass_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (input : ℕ → ℕ) (res : GroupWeights.ScheduleResult wl tl input (readings m))
    (base : (pub 0).val = frame) (cf : (banks).Fields (readings m)) (pf : (pairs).Fields (readings m))
    (two : 2 ≤ ar.header.d) (bank : 0 < Cube.Tally.bankWidth ar.n ar.b ar.h ar.K ar.s)
    (low : frame+112 ≤ ar.header.header) (ctl : controls+10 < ar.header.header) (room : ar.stop < 2^w) :
    BoundedRun pub mac (.seq CellBanks.install PairDirectory.directory) s m
      ((CellBanks.setup.slots+ar.cells*15+1)+(30+(pairs).count*(24+27*(ar.n+1))))
      (fun z => DirectoryImage ar frame controls axis R input (readings m) z.mem) := by
  have pos : 0 < ar.header.d := by omega
  have pairFit := ar.pairWriter_fits frame two bank low room
  have first := CellBanks.install_run pub mac banks s m base cf (ar.cellWriter_fits frame controls axis pos low ctl room)
  apply first.seq
  intro t mt hm
  change readings mt = (banks).written (readings m) (banks).cells at hm
  have fs := ar.pair_fields_after_cells frame controls axis (readings m) pf low
  rw [← hm] at fs
  obtain ⟨es,u,mu,run,_,_⟩ := PairDirectory.run_directory pub mac pairs t mt pairFit base fs
  obtain ⟨cost,im⟩ := PairDirectory.directory_image_of_run pub mac pairs pairFit base fs run
  have image := im.image
  change PairDirectory.Image pairs (readings mt) (pairs).count (readings mu) at image
  rw [hm] at image
  refine ⟨es,u,mu,run,cost,image,?_,?_⟩
  · intro c hc
    have h := (banks).written_at (readings m) (i:=(banks).cells) (c:=c) hc
    have start : (pairs).table+3*(pairs).count = ar.hostDirectory := by
      change ar.pairDirectory+3*(ar.alphabet*ar.alphabet) = ar.pairDirectory+3*ar.alphabet^2
      rw [pow_two]
    have word₀ := image.outside (ar.hostDirectory+c*2) (.inr (by omega))
    have word₁ := image.outside (ar.hostDirectory+c*2+1) (.inr (by omega))
    rw [Nat.mul_comm c 2] at word₀ word₁ ⊢
    exact ⟨word₀.trans (h.1.trans (ar.receivingOwner_eq frame controls axis R input _ res pos c hc)),word₁.trans h.2⟩
  · intro j hj
    obtain ⟨hh,lab,grp,own,pair,_,_,_⟩ := ar.writer_order
    exact (image.outside j (.inl (by change j < ar.pairDirectory; omega))).trans
      ((banks).written_outside _ _ j (.inl (by change j < ar.hostDirectory; omega)))

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteNativePlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM RoutingISA.Transmission BorderVNP.Cube BorderVNP.TeamContraction
open Packing.Directory BorderVNP.Cube.Physical

variable {w R n bits q a blocks K h : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}

/-- The decoded populated demand prefix and true receiving bank of each record at the actual data-writer entry. -/
structure DemandInput (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (pub : Arg → Word w) (m : Memory w) : Prop where
  ready : DataReady pub m
  records : (DataWriter.layout (readings pub) (readings m)).output = ar.records
  count : (D.directory pp lp).length = (DataWriter.layout (readings pub) (readings m)).count
  raw : ∀ i : Fin (D.directory pp lp).length, DataWriter.demandAt (readings m)
    ((DataWriter.layout (readings pub) (readings m)).input+i.val*7) = (D.directory pp lp)[i.val]
  cells : ∀ i : Fin (D.directory pp lp).length, let emit := DataWriter.layout (readings pub) (readings m)
    let c := (D.directory pp lp)[i.val].cell
    readings m (emit.owners+c*2) = (owner c).val ∧ readings m (emit.owners+c*2+1) = ar.cellBank+c*ar.cellStride

variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → Fin (R+1)} {g : SharedRows.Layout} {decl : LengthDeclaration a q}
variable {group : Fin q → Fin (R+1)} {frame : ℕ}

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedPrepOwned
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment
open TeamContraction TeamRows Padding.Banks

variable {w R : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool)
    (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
    (bank : Fin (R+1) → Bank w) (mem : Fin (R+1) → Memory w)

set_option quotPrecheck false in
local notation "Layout" => fun u : Fin (R+1) => ar.scanner (readings (pub u) 0) u.val decl.1.val ar.rowSelectorBits

/-- Actual owned-group histories starting after the cube constants have been installed. -/
abbrev OwnedRuns := ∀ u : Fin (R+1), Evaluator.Returns (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s)
  (pub u) (mac u) (bank u) (mem u)

/-- The joint scan, its physical bank outputs, and each team's original chronological trace. -/
def ownedHistory (z : OwnedRuns ar pub mac bank mem) : TeamRows.Returns (Fin (R+1)) ar w :=
  ⟨pub,mac,bank,mem,fun u => (z u).val.1,fun u => (z u).val.2.1,fun u => (z u).val.2.2,fun u => (z u).property⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeBootPinStart
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit BorderVNP.Cube CellMacro.Generator JointHeader Routing
open scoped Classical

section Boot

variable {R r t d link inner n w : ℕ} {Edge : Type}
    (gen : Fragment IO) (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w)
    (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (u : Fin (R+1))

local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
local notation3 (prettyPrint := false) "ad" => args u
local notation3 (prettyPrint := false) "loc" => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "f" => G.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "F" => G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase

variable {gen G pub reg args pin ext u}
variable (B : BootedPinStart gen G pub reg args pin ext u)

variable {dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ)

variable (gen G pub reg args pin ext u)

/-- Construct the actual pre-call state from the executed packet boot. Reads
the mode bit from its copied word and preserves the same returned registers,
memory, and authentic pin guesses for subsequent history decoding. -/
theorem bootedPinStart_of_header {packet : ReferencePacket w d} {offset : ℕ} (tail : List Bool)
    (ready : (ad).Fitted G u packet (pub u) offset) (loops : LoopFits w loc)
    (tag : modeTag (w := w) G args pin ext u ≠ 0) (trace : List (TeamRAM.Event w))
    (out : Bank w) (mem : Memory w)
    (run : Runs (pub u) mac bootHeader (reg u) (processorMemory F w) trace out mem)
    (paid : traceCost trace ≤ jointBudget (ad).advice.count w+(f).readTicks)
    (header : BootHeaderState F f (ad).advice packet (pub u) (true::tail) out mem) :
    ∃ B : BootedPinStart gen G pub reg args pin ext u,
      B.used ≤ jointBudget (ad).advice.count w+(f).readTicks+2 ∧
      B.trace=trace ∧ B.out=out ∧ B.memory=mem := by
  have front := ready.physical.frame
  have endAddr := ready.physical.out
  change (pub u 0).val+31 ≤ (args u).dst at front
  change (args u).dst+(args u).header < 2^w at endAddr
  have regFit : readings (pub u) 0+24 < 2^w := by change (pub u 0).val+24 < 2^w; omega
  have one : 1 < 2^w := by change (pub u 0).val+24 < 2^w at regFit; omega
  have bit := header.header ⟨0,by simp⟩
  change mem ((f).dst+0) = DiagonalResidueRAM.word w 1 at bit
  have positive : (mem (f).dst).val ≠ 0 := by
    rw [Nat.add_zero] at bit
    rw [bit]
    change 1 % 2^w ≠ 0
    rw [Nat.mod_eq_of_lt one]
    decide
  obtain ⟨stride,count,width,_⟩ := ready.pinRoom
  obtain ⟨pins,outputs⟩ := preparePins_exact loc (pub u) (install gen n mac) mem (Function.update out 10 (mem (f).dst))
    header.frame.pins regFit (show 0 < (loc).teams by change 0 < R+1; omega) stride count width loops
  exact ⟨⟨trace,out,mem,run,header.registers,positive,tag,by change (pub u 0).val+24 < 2^w at regFit; omega,
    pins,outputs⟩,Nat.add_le_add_right paid 2,rfl,rfl,rfl⟩

end Boot

section Installed

variable {dim box lanes selectors symbols R r w d link n ec a : ℕ}

end Installed

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointBootedSupport
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit BorderVNP.Cube CellMacro.Generator JointHeader Routing
open scoped Classical BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))

/-- At every positive shared exterior the header observed on the fixed physical
block starts with the evaluation bit. Every other block supplies these same
digits, including on exteriors which later fail a route or directory check. -/
theorem positive_common_boot_header (hw : 0 < w) (size : ∀ i, (args i).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
    (ext : Exterior R r link → Bool) (positive : PositiveExterior G args pin w ext) :
    ∃ tail : List Bool, observed L ext fixed=true::tail ∧
      ∃ length : (true::tail).length=L.header,
        ∀ b, (L.exteriorEquiv ext).broadcast b = headerBits (true::tail) length := by
  obtain ⟨equal,tag,_⟩ := observed_positive G args pin ext L hw size base fit (fun u => (positive u).2) (positive 0).1 fixed
  cases shape : observed L ext fixed with
  | nil => simp [shape] at tag
  | cons v tail =>
    have on : v=true := Option.some.inj (show some v=some true by simpa only [shape,List.head?_cons] using tag)
    subst v
    have length := (congrArg List.length shape).symm.trans (observed_length ..)
    refine ⟨tail,rfl,length,fun b => (equal b).trans ?_⟩
    have digits := observed_bits L ext fixed
    let get := fun s : {l : List Bool // l.length=L.header} => headerBits s.val s.property
    exact digits.symm.trans (congrArg get (Subtype.ext shape : (⟨_,observed_length L ext fixed⟩ : {l : List Bool // l.length=L.header}) = ⟨_,length⟩))

section Installed

variable {dim box lanes selectors symbols a ec : ℕ}

end Installed

namespace BootedPinStart

variable {dim box lanes selectors symbols : ℕ} {gen : Fragment IO}
    (id : TableEntry dim box lanes selectors symbols → ℕ)
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

variable (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (x : {ext // PositiveExterior G args pin w ext ∧
        PinStart.preCallSupport (fun z u => (B z u).start) id ext}) (u : Fin (R+1)),
      let boot := B ⟨x.val,x.property.1⟩ u
      PositiveContinuation id gen n (pub u) (TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n))
        boot.start.bank boot.memory boot.pins boot.used limit)

end BootedPinStart
end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedPrepWriterFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally TeamContraction

variable {n K h w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s t : Bank w} {m mt : Memory w}
    (epoch : Returns epochPlacement pub mac s m)
    (directory : Returns Packing.Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
    {es : List (TeamRAM.Event w)}
    (W : WriterHistory n (selectorWidth n K h) pub mac directory.val.2.1 directory.val.2.2 es t mt)

/-- The signed pre-route return on the chronological public stages. -/
def returnedSchedule : Returns (schedule n K h) pub mac s m :=
  ⟨(epoch.val.1++(directory.val.1++es),t,mt),epoch.property.seq (directory.property.seq W.runs)⟩

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally SharedRows PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (wire : WireLayout (R+1) r link) (ar : CubeArena.Layout) (D : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (frame : ℕ) (header : List Bool) (len : header.length=wire.header)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)

local notation "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "BF" u => G.transferFrame u wire.header (dst u)

variable (pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w) (mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior wire header → Fin (R+1) → Bank w) (mem : HeaderExterior wire header → Fin (R+1) → Memory w)
    (epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u))
    (published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2)
    (endReg : HeaderExterior wire header → Fin (R+1) → Bank w) (out : HeaderExterior wire header → Fin (R+1) → Memory w)
    (events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w))
    (W : ∀ x u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u))

end TeamContraction

end BorderVNP
end Computability
end OAI

end


