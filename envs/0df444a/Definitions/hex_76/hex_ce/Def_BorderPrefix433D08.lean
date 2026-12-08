-- Prove2me | Definitions.hex_76.hex_ce.Def_BorderPrefix433D08
-- name    : BorderPrefix433D08
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T21:48:57.717758+00:00
-- url     : https://prove2.me/theorems/76cef3c1-ada1-598d-8f80-48e5b24e2286
-- title:
--   Writer receipts, declaration images and profile clocks
-- statement:
--   These data specify a signed writer run, its receipt, the image of a pinned declaration and the clock used to charge that profile. Adapted from OpenAI's Lean development under Apache 2.0 for the field-general stretch theorem.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalSignedWriterReceipt.lean

import Mathlib
import Definitions.hex_75.hex_1c.Def_BorderPrefix433D07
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
-- OAI.Computability.BorderVNP.CubeTeamOwnedPublicPrefix
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader

theorem sequenceWithRun {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {a b : Code} {r : Bank w} {m : Memory w} {ca cb : ℕ} {oa ob : Prop} {P Q : NatState → Prop}
    (first : TestRun pub mac a r m ca oa P)
    (next : ∀ es u mu, Runs pub mac a r m es u mu → P (.ofWords u mu) → TestRun pub mac b u mu cb ob Q) :
    TestRun pub mac (.seq a b) r m (ca+cb) (oa ∧ ob) Q := by
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨es,u,mu,ra,wa,pa⟩ := first.complete p
    obtain ⟨fs,v,mv,rb,wb,pb⟩ := (next es u mu ra pa).complete q
    exact ⟨_,v,mv,ra.seq rb,(by rw [traceCost,VPVNP.RAMBuckets.cost_append]; exact Nat.add_le_add wa wb),pb⟩
  · intro es u mu run
    obtain ⟨v,mv,fs,gs,_,ra,rb⟩ := Runs.seq_iff.mp run
    have ha := first.sound ra
    have hb := (next fs v mv ra ha.2).sound rb
    exact ⟨⟨ha.1,hb.1⟩,hb.2⟩

theorem joinBlocks {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (a b : List Code) (ha : a ≠ []) (hb : b ≠ []) {r : Bank w} {m : Memory w}
    {ticks : ℕ} {ok : Prop} {P : NatState → Prop}
    (ret : TestRun pub mac (.seq (.block a) (.block b)) r m ticks ok P) :
    TestRun pub mac (.block (a++b)) r m ticks ok P := by
  constructor
  · intro passed
    obtain ⟨es,t,mt,run,cost,p⟩ := ret.complete passed
    exact ⟨es,t,mt,(Runs.block_append_iff ha hb).mpr run,cost,p⟩
  · intro es t mt run
    exact ret.sound ((Runs.block_append_iff ha hb).mp run)

/-- Actual seven-stage prefix of the evaluator's public group scheduler. -/
def groupPrefix (n width : ℕ) : Code := .block [LabelIndex.directoryProgram,NativeIntervals.prepare,
  CubePowers.install,install n width,HeaderDecode.program,CubeLengths.minimum,GroupWeights.checkedSchedule]

/-- The two numerical acceptance conditions of the native checked group assignment. -/
def capacities (wl : GroupWeights.Layout) (tl : TeamNative.Layout) (X : ℕ) (input : ℕ → ℕ) : Prop :=
  let budget : TeamBudget.Layout := ⟨tl.r+1,X,tl.totals⟩
  (∀ j, TeamNative.loads tl.r (wl.weight input) wl.groups j ≤ budget.teamLimit) ∧
    (∑ j ∈ Finset.range wl.groups, wl.weight input j) ≤ budget.totalLimit

/-- Reached RAM after the real label and interval phase determines the entire
scheduler input. All further successful returns have the true checked owner
and declaration arrays. The three success predicates use the actual parsed
fields, least-minimizer convention and load budget. -/
theorem groupPrefix_pinned {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ)
    (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap) :
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s
    let labelTicks := labelPrefixCost (pub 0).val (readings m)
    BootPins pub f ext raw m → a.header = physical → (pub 0).val+112 ≤ a.header.header →
      f.dst+raw.length ≤ a.header.header → 0 < a.header.d → 0 < a.header.blocks →
      0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits (pub 0).val w (readings m) →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r m tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ BootPins pub f ext raw selected ∧
        ∀ (wl : GroupWeights.Layout) (tl : TeamNative.Layout) (X : ℕ),
        let input := powerHeaderImage a f.dst (readings selected)
        let groupNo := fun g : Fin a.header.d => (TeamNative.owner tl.r (wl.weight input) g.val).val
        let rows := fun p j => readCode (a.header.cap+1) (decl.2 p j)
        readings pub 0 = wl.frame → GroupWeights.CheckedFrame wl tl input w X →
          (∑ k ∈ Finset.range wl.groups, wl.weight input k) < 2^w → wl.groups = a.header.d →
          wl.weights = a.groupWeights → tl.totals = a.teamTotals → tl.owners = a.ownerBase →
          TestRun pub mac (groupPrefix a.n (selectorWidth a.n a.K a.h)) r m
            ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
              (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
                (TeamBudget.setup.slots+(tl.r+1)*(TeamBudget.row.slots+1)+1))))
            (declarationInRange decl ∧ declaredMinimum decl ∧ capacities wl tl X input)
            (fun z => GroupWeights.ScheduleResult wl tl input z.mem ∧
              a.ScannerWords (readings pub 0) f.team (readCode (a.n+1) decl.1) groupNo (readings pub) z.mem rows ∧
              ∀ x < a.header.header, z.mem x = readings m x) := by
  intro raw physical ext labelTicks pins phys primary copied alphabet blocks stride high fitted
  obtain ⟨es,t,mt,label,cost,belowLabel,atLabel,first⟩ := labelBoot_pinned pub f a old fresh gates outputs width off ell
    mac r m G claims pad decl pins phys primary copied alphabet blocks stride high fitted
  refine ⟨es,t,mt,label,cost,atLabel,?_⟩
  intro wl tl X input groupNo rows base frame sumFit groups weights totals owners
  let firstFive := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
    install a.n (selectorWidth a.n a.K a.h),HeaderDecode.program]
  let finalTwo := [CubeLengths.minimum,GroupWeights.checkedSchedule]
  have axes : a.header.a = a.n+1 := by rw [phys]; rfl
  have labelsFit : a.alphabet < 2^w := by
    have ch := LocalRow.arenaExtents a
    have above : a.alphabet ≤ a.packetEnd := by
      have low : a.header.d ≤ a.header.d*a.header.d := Nat.le_mul_of_pos_right _ alphabet
      have cells := Nat.pow_le_pow_left low (a.n+1)
      have raw : (a.header.d*a.header.d)^(a.n+1) ≤ (a.header.d*a.header.d)^(a.n+1)*2*a.header.blocks*
          bankWidth a.n a.b a.h a.K a.s := by
        calc _ ≤ _*2 := by omega
             _ ≤ _*a.header.blocks := Nat.le_mul_of_pos_right _ blocks
             _ ≤ _*bankWidth a.n a.b a.h a.K a.s := Nat.le_mul_of_pos_right _ stride
      exact cells.trans (raw.trans (Nat.le_add_left _ _))
    have en : a.packetEnd+8+a.h ≤ a.powerBase := ch.2.1
    omega
  change TestRun pub mac (.block (firstFive++finalTwo)) r m _ _ _
  apply joinBlocks firstFive finalTwo (by simp [firstFive]) (by simp [finalTwo])
  apply first.seq
  intro bootRegs bootMem decoded
  have guard := DecodedRows.minimum_run pub mac a f.dst decl (readings mt) bootRegs bootMem decoded axes primary high
  apply sequenceWithRun guard
  intro fs minRegs minMem minimum kept
  have image : readings minMem = input := kept.1.trans decoded.1
  have actual := a.checkedScanner_test pub f old fresh G.length gates outputs width off ell atLabel decl
    decoded minimum wl tl X base (image ▸ frame) (image ▸ sumFit) groups weights totals owners axes
    primary alphabet high labelsFit
  have classified := actual
  rw [image] at classified
  apply classified.mono le_rfl Iff.rfl
  rintro z ⟨schedule,words⟩
  refine ⟨schedule,words,?_⟩
  intro x hx
  have hb := header_le_publicBase a
  have hp := a.source_order.1
  have wg : a.powerBase ≤ a.groupWeights := Nat.le_add_right _ _
  have tt : a.groupWeights ≤ a.teamTotals := Nat.le_add_right _ _
  have ow : a.teamTotals ≤ a.ownerBase := Nat.le_add_right _ _
  have final := schedule.other x (fun j _ => by rw [weights]; omega)
    (fun j => by rw [totals]; omega) (fun j _ => by rw [owners]; omega)
  rw [final]
  change headerImage a.header a.n _ _ (CubePowers.image a.header.d a.powerBase (a.n+1) (readings mt)) x = _
  rw [headerImage_outside _ _ _ _ _ _ (.inl hx)]
  have skip : ¬ a.powerBase ≤ x := by omega
  simp only [CubePowers.image,skip,false_and,ite_false]
  exact belowLabel x (hx.trans_le hb)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowGroupPrefix
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader Finset

/-- From the physical primary words and copied declaration, execute label selection,
directed intervals, powers, the static and dynamic header, the first-minimum test and
checked group assignment. Surplus declaration codes reject before any group arithmetic. -/
theorem groupPrefix_of_arena {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (m : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap)
    (r X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s
    let labelTicks := labelPrefixCost frame (readings m)
    let wl := weightLayout a frame (readCode (a.n+1) decl.1)
    let tl := teamLayout a r
    BootPins pub f ext raw m → a.header = physical → frame+112 ≤ a.header.header →
      f.dst+raw.length ≤ a.header.header → 0 < a.header.d → 0 < a.header.blocks →
      0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w → LabelPrefixFits frame w (readings m) →
      readings m (frame+11) = a.cells → f.teams = r+1 → a.teams = r+1 → (old 0).val = X →
      1000000 < 2^w → 1000000*X*(r+1) < 2^w →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ BootPins pub f ext raw selected ∧
        (∀ x < a.publicBase, readings selected x = readings m x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let groupNo := fun g : Fin a.header.d => (TeamNative.owner r (wl.weight input) g.val).val
        let rows := fun p j => readCode (a.header.cap+1) (decl.2 p j)
        (declarationInRange decl → (∑ i ∈ range a.header.d, wl.weight input i) < 2^w) →
          TestRun pub mac (groupPrefix a.n (selectorWidth a.n a.K a.h)) reg m
            ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
              (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
                (TeamBudget.setup.slots+(r+1)*(TeamBudget.row.slots+1)+1))))
            (declarationInRange decl ∧ declaredMinimum decl ∧ capacities wl tl X input)
            (fun z => GroupWeights.ScheduleResult wl tl input z.mem ∧
              a.ScannerWords (readings pub 0) f.team (readCode (a.n+1) decl.1) groupNo (readings pub) z.mem rows ∧
              ∀ x < a.header.header, z.mem x = readings m x) := by
  intro frame raw physical ext labelTicks wl tl pins eq primary extent alpha blocks stride high fitted count teams reserved budget million scaled
  obtain ⟨es,mid,selected,run,cost,atLabel,groups⟩ := groupPrefix_pinned pub f a old fresh gates outputs width off ell
    mac reg m G claims pad decl pins eq primary extent alpha blocks stride high fitted
  obtain ⟨low,cell⟩ := labelPrefix_preserved pub mac fitted run
  have limit := pins.arenaOperand a old fresh G.length gates outputs width off ell (k := 48)
    (value := a.publicBase) rfl (by have := a.separated; omega)
  change readings m (frame+48) = a.publicBase at limit
  refine ⟨es,mid,selected,run,cost,atLabel,fun x h => low x (limit ▸ h),?_⟩
  intro input groupNo rows mass
  by_cases valid : declarationInRange decl
  · have assigned := checkedFrame_of_pins pub f a old fresh gates outputs width off ell mac mid selected
      G claims pad decl r X atLabel eq primary extent (cell.trans count) teams reserved budget
      alpha blocks stride high million scaled valid (mass valid)
    exact groups wl tl X rfl assigned (mass valid) rfl rfl rfl rfl
  · obtain ⟨_,_,_,_,_,_,_,first⟩ := labelBoot_pinned pub f a old fresh gates outputs width off ell
      mac reg m G claims pad decl pins eq primary extent alpha blocks stride high fitted
    refine ⟨fun h => (valid h.1).elim,?_⟩
    intro fs u mu path
    let initial := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
      install a.n (selectorWidth a.n a.K a.h),HeaderDecode.program]
    let remaining := [CubeLengths.minimum,GroupWeights.checkedSchedule]
    change Runs pub mac (.block (initial++remaining)) reg m fs u mu at path
    obtain ⟨_,_,_,_,_,early,_⟩ := Runs.seq_iff.mp
      ((Runs.block_append_iff (by simp [initial]) (by simp [remaining])).mp path)
    exact (valid (first.sound early).1).elim

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRoutePreparedEntry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open BorderVNP.Cube CubeHeaderInstall LocalRow CubeArena VPVNP.BurstRAM Transmission Packing.Directory

variable {w R X ticks width : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {s : Bank w} {m : Memory w} {ok : Prop}

/-- All five remaining operands for the cell and pair writers, measured at the raw directory publication. -/
structure DirectoryPointers (a : CubeArena.Layout) (frame controls : ℕ) (m : ℕ → ℕ) : Prop where
  host : m (frame+72)=a.hostDirectory
  pair : m (frame+91)=a.pairDirectory
  controlsAt : m (frame+92)=controls
  bank : m (controls+9)=a.cellBank
  stride : m (controls+10)=a.cellStride

/-- The two actual fixed public operands are read from the joint boot extension. The control
pointer and its two target words are supplied by the published geometry output. -/
theorem DirectoryPointers.of_boot (a : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh profile gates outputs bits off ell controls : ℕ) {f : BroadcastFrame} {raw : List Bool}
    (h : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs bits off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw m)
    (control : readings m ((pub 0).val+92)=controls ∧ readings m (controls+9)=a.cellBank ∧
      readings m (controls+10)=a.cellStride) (room : a.stop < 2^w) :
    DirectoryPointers a (pub 0).val controls (readings m) := by
  obtain ⟨_,_,_,_,pair,host,rec,stop⟩ := a.writer_order
  exact ⟨h.arenaOperand a old fresh profile gates outputs bits off ell rfl (by omega),
    h.arenaOperand a old fresh profile gates outputs bits off ell rfl (by omega),control.1,control.2.1,control.2.2⟩

/-- The two native directory runs preserve the reached schedule and its exact relation
to the original raw rows, including the physical receiving teams and absolute cell addresses. -/
structure NativeEntry (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1)) (R : ℕ)
    (input original after : ℕ → ℕ) : Prop where
  /-- Actual owner and label-pair images of an intermediate team schedule. -/
  image : ∃ scheduled, GroupWeights.ScheduleResult (weightLayout a frame axis.val) (teamLayout a R) input scheduled ∧
    DirectoryImage a frame controls axis R input scheduled after
  /-- Every protected raw demand and public scalar word comes from the original memory. -/
  low : ∀ j < a.header.header, after j=original j

/-- Both intermediate word memories of the physical directory installers, retaining
the verified property of the checked schedule's returned memory. -/
def DirectorySources (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    (P : (ℕ → ℕ) → Prop) (w : ℕ) (after : ℕ → ℕ) : Prop :=
  let banks := a.cellWriter frame controls axis
  let pairs := a.pairWriter frame
  ∃ scheduled cells : Memory w, P (readings scheduled) ∧
    readings cells=banks.written (readings scheduled) banks.cells ∧
    PairDirectory.Image pairs (readings cells) pairs.count after

/-- Compose the actual seven-stage checked grouping program with the two directory programs.
The nine-stage code is exactly the prefix executed by the signed evaluator. -/
theorem beforeWriters_test (a : CubeArena.Layout) (controls : ℕ) (axis : Fin (a.n+1)) (input : ℕ → ℕ) (P : (ℕ → ℕ) → Prop)
    (checked : GroupWeights.CheckedFrame (weightLayout a (pub 0).val axis.val) (teamLayout a R) input w X)
    (first : TestRun pub mac (groupPrefix a.n width) s m ticks ok (fun z =>
      GroupWeights.ScheduleResult (weightLayout a (pub 0).val axis.val) (teamLayout a R) input z.mem ∧
      P z.mem ∧ ∀ x < a.header.header, z.mem x=readings m x))
    (pointers : DirectoryPointers a (pub 0).val controls (readings m))
    (two : 2 ≤ a.header.d) (bank : 0 < Cube.Tally.bankWidth a.n a.b a.h a.K a.s)
    (low : (pub 0).val+112 ≤ a.header.header) (ctl : controls+10 < a.header.header) (room : a.stop < 2^w) :
    TestRun pub mac (.block (beforeWriters a.n width)) s m
      (ticks+((CellBanks.setup.slots+a.cells*15+1)+(30+(a.pairWriter (pub 0).val).count*(24+27*(a.n+1)))))
      ok (fun z => NativeEntry a (pub 0).val controls axis R input (readings m) z.mem ∧
        DirectorySources a (pub 0).val controls axis P w z.mem) := by
  let codes := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,CubeHeaderInstall.install a.n width,
    HeaderDecode.program,CubeLengths.minimum,GroupWeights.checkedSchedule]
  let tail := [CellBanks.install,PairDirectory.directory]
  let post := fun z : NatState => NativeEntry a (pub 0).val controls axis R input (readings m) z.mem
    ∧ DirectorySources a (pub 0).val controls axis P w z.mem
  have combined := first.seq (b:=Code.block tail) (ob:=True) (Q:=post) (fun t mt hs => by
    obtain ⟨schedule,property,keep⟩ := hs
    have fs := a.writer_fields (pub 0).val controls axis checked schedule low
      ((keep _ (by omega)).trans pointers.host) ((keep _ (by omega)).trans pointers.pair)
      ((keep _ (by omega)).trans pointers.controlsAt) ((keep _ (by omega)).trans pointers.bank)
      ((keep _ ctl).trans pointers.stride)
    have written := a.directoryPass_run (pub 0).val controls axis R pub mac t mt input schedule rfl fs.1 fs.2 two bank low ctl room
    obtain ⟨es,u,mu,run,cost,img⟩ := written
    obtain ⟨c,mc,_,_,_,rc,rp⟩ := Runs.seq_iff.mp run
    have cell := ((CellBanks.install_run pub mac (a.cellWriter (pub 0).val controls axis) t mt rfl fs.1
      (a.cellWriter_fits (pub 0).val controls axis (by omega) low ctl room)).asTest (by decide)).sound rc
    have im := img.pairRows
    have cm := cell.2
    change readings mc = _ at cm
    rw [← cm] at im
    have bounded : BoundedRun pub mac (.block tail) t mt _ post :=
      ⟨es,u,mu,run,cost,⟨⟨readings mt,schedule,img⟩,fun j hj => (img.beforeHeader j hj).trans (keep j hj)⟩,
        mt,mc,property,cm,im⟩
    exact bounded.asTest (by decide))
  change TestRun pub mac (.block (codes++tail)) s m _ ok post
  constructor
  · intro good
    obtain ⟨es,t,mt,run,cost,out⟩ := combined.complete ⟨good,trivial⟩
    exact ⟨es,t,mt,(Runs.block_append_iff (by simp [codes]) (by simp [tail])).mpr run,cost,out⟩
  · intro es t mt run
    obtain ⟨h,out⟩ := combined.sound ((Runs.block_append_iff (by simp) (by simp [tail])).mp run)
    exact ⟨h.1,out⟩

/-- The actual input state of any returning nine-stage prefix satisfies the native data compiler's
complete arithmetic and column specification. The same statement applies to the forward return. -/
theorem NativeEntry.demand (a : CubeArena.Layout) (controls : ℕ) (axis : Fin (a.n+1)) (input : ℕ → ℕ)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (L : Pins.Layout) (slotted entry : Memory w) (base : ℕ)
    (native : NativeEntry a (pub 0).val controls axis R input
      (readings (Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp))) (readings entry))
    (pinFrame : Pins.Frame L (readings pub) (readings slotted))
    (pointers : readings slotted ((pub 0).val+8) = base ∧ readings slotted ((pub 0).val+12) = a.records ∧
      readings slotted ((pub 0).val+72) = a.hostDirectory)
    (low : (pub 0).val+112 ≤ base) (endRaw : base+(D.directory pp lp).length*7 ≤ a.header.header)
    (sameTeams : D.teams=L.teams) (fields : 0<D.fields) (tails : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (rows : (D.directory pp lp).length ≤ a.maxRows) (room : a.stop < 2^w)
    (teams : 0 < L.teams) (processors : D.processors = L.processors) (literal : D.literal = L.literal)
    (inputLow : L.processors*L.stride ≤ a.pairBase) (sub : L.ibase+L.count ≤ a.pairBase)
    {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {widths : I → ℕ}
    (place : BankPlacement D pp lp I cell id widths) (bound : D.DestinationBounds)
    (fitBank : ∀ c, DataSlabs.size cell widths c ≤ a.cellStride) :
    DemandInput a D pp lp (a.receivingOwner (pub 0).val axis R input) pub entry ∧
    (DataWriter.layout (readings pub) (readings entry)).pins=L := by
  obtain ⟨_,_,actual⟩ := native.image
  exact DemandInput.of_publication a L slotted entry base _ pinFrame pointers native.low actual.hostRows low endRaw
    sameTeams fields tails rows room teams processors literal inputLow sub place bound fitBank

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRoutePinnedEntry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeArena CubeHeaderInstall TeamContraction.JointHeader

/-- The actual header controls all nine public stages. Their success criterion includes
the binary declaration range, the first minimizing coordinate and the genuine team capacities.
Every successful return contains the physical owner words and retains the raw source directory. -/
theorem beforeWriters_pinned {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap)
    (R X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) decl.1
    let axis := Fin.ofNat (a.n+1) index
    let wl := weightLayout a frame index
    let tl := teamLayout a R
    let labelTicks := labelPrefixCost frame (readings m)
    let ticks := ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame
    BootPins pub f ext raw m → a.header = physical → frame+112 ≤ a.header.header →
      f.dst+raw.length ≤ a.header.header → 2 ≤ a.header.d → 0 < a.header.blocks →
      0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w → LabelPrefixFits frame w (readings m) →
      readings m (frame+11) = a.cells → f.teams = R+1 → a.teams = R+1 → (old 0).val = X →
      1000000 < 2^w → 1000000*X*(R+1) < 2^w → controls+10 < a.header.header →
      readings m (frame+92)=controls ∧ readings m (controls+9)=a.cellBank ∧ readings m (controls+10)=a.cellStride →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) s m tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ (∀ x < a.publicBase, readings selected x = readings m x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let groupNo := fun g : Fin a.header.d => (TeamNative.owner R (wl.weight input) g.val).val
        let rows := fun p j => readCode (a.header.cap+1) (decl.2 p j)
        (declarationInRange decl → (∑ i ∈ Finset.range a.header.d, wl.weight input i) < 2^w) →
        TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) s m ticks
          (declarationInRange decl ∧ declaredMinimum decl ∧ capacities wl tl X input)
          (fun z => NativeEntry a frame controls axis R input (readings m) z.mem ∧
            DirectorySources a frame controls axis (fun mem => a.ScannerWords frame f.team index groupNo (readings pub) mem rows) w z.mem) := by
  intro frame raw physical ext index axis wl tl labelTicks ticks pins shape primary extent two blocks bank room fit cells teams reserved budget million scaled ctl controlWords
  have alpha : 0 < a.header.d := by omega
  obtain ⟨tr,mid,selected,run,cost,atLabel,kept,first⟩ := groupPrefix_of_arena pub f a old fresh gates outputs width off ell mac s m G claims pad decl R X
    pins shape primary extent alpha blocks bank room fit cells teams reserved budget million scaled
  refine ⟨tr,mid,selected,run,cost,kept,?_⟩
  intro input groupNo rows mass
  have group := first mass
  by_cases valid : declarationInRange decl
  · have high : a.header.header ≤ a.publicBase := header_le_publicBase a
    have cellCount := (kept (frame+11) (by omega)).trans cells
    have checked := checkedFrame_of_pins pub f a old fresh gates outputs width off ell mac mid selected G claims pad decl R X
      atLabel shape primary extent cellCount teams reserved budget alpha blocks bank room million scaled valid (mass valid)
    have idx : axis.val = index := Nat.mod_eq_of_lt valid.1
    have cf : GroupWeights.CheckedFrame (weightLayout a frame axis.val) tl input w X := by
      rw [idx]; exact checked
    apply beforeWriters_test a controls axis input _ cf _ (DirectoryPointers.of_boot a old fresh G.length gates outputs width off ell controls pins controlWords room)
      two bank primary ctl room
    exact group.mono le_rfl Iff.rfl (fun _ z => ⟨by rw [idx]; exact z.1,z.2⟩)
  · refine ⟨fun h => (valid h.1).elim,?_⟩
    intro es t mt path
    let core := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
      install a.n (selectorWidth a.n a.K a.h),HeaderDecode.program,CubeLengths.minimum,GroupWeights.checkedSchedule]
    change Runs pub mac (.block (core++[CellBanks.install,PairDirectory.directory])) s m es t mt at path
    obtain ⟨_,_,_,_,_,early,_⟩ := Runs.seq_iff.mp ((Runs.block_append_iff (by simp [core]) (by simp)).mp path)
    exact (valid (group.sound early).1.1).elim

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteEmitterInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical TeamContraction Transmission Packing.Directory

variable {w R : ℕ}

variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pub : Arg → Word w} {slotted data : Memory w} {base controls team : ℕ}
variable {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
variable {owner : ℕ → Fin (R+1)} {pins : Pins.Layout} {input : ℕ → ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}

local notation "rawLen" => List.length (D.directory pp lp)
local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "shared" => ar.sharedRows (Fin.val (pub 0)) (Fin.val (Prod.fst decl)) (List.length (D.directory pp lp))

/-- Complete data and shared writer inputs at an actual prefix return. -/
structure PreparedEmission (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (pins : Pins.Layout) (pub : Arg → Word w) (m : Memory w) : Prop where
  demand : DemandInput ar D pp lp owner pub m
  pinLayout : (DataWriter.layout (readings pub) (readings m)).pins = pins
  sharedFields : let emit := DataWriter.layout (readings pub) (readings m)
                 (ar.sharedRows (pub 0).val decl.1.val (D.directory pp lp).length).Fields
                   (readings (DataWriter.publish emit pub m))
  sharedFit : let emit := DataWriter.layout (readings pub) (readings m)
              (ar.sharedRows (pub 0).val decl.1.val (D.directory pp lp).length).Fits w
                (readings (DataWriter.publish emit pub m))
  symbols : let emit := DataWriter.layout (readings pub) (readings m)
            SymbolFrame (ar.sharedRows (pub 0).val decl.1.val (D.directory pp lp).length)
              (readings (DataWriter.publish emit pub m)) ar.header.blocks ar.K ar.h decl group

/-- The actual prefix image supplies every operand of both subsequent writers. Equality of
receiving owners is only required on the genuinely populated cells. -/
theorem SlottedWriter.emission (P : SlottedWriter ar D pp lp pins pub slotted base cell id width)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (native : NativeEntry ar (pub 0).val controls decl.1 R input (readings initialRAM) (readings data))
    (sources : DirectorySources ar (pub 0).val controls decl.1 (fun m => ar.ScannerWords (pub 0).val team decl.1.val
      (fun x => (group x).val) (readings pub) m decl.2) w (readings data))
    (cells : ∀ c < ar.cells, ar.receivingOwner (pub 0).val decl.1 R input c = owner c)
    (low : (pub 0).val+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1)
    (cap : ∀ p j, decl.2 p j ≤ ar.header.cap)
    (rows : rawLen+ar.header.d.choose 2 ≤ ar.maxRows) (fit : ar.stop < 2^w) :
    PreparedEmission ar D pp lp owner decl group pins pub data := by
  obtain ⟨dem,pk⟩ := native.demand ar controls decl.1 input D pp lp pins slotted data base P.pinFrame P.pointers
    P.rawStart P.rawEnd P.teams P.fields P.tailRoom ((Nat.le_add_right ..).trans rows) fit P.active P.processors
    P.literal P.tapeRoom P.substituteRoom P.placement P.destinations P.slabs
  have finalDem : DemandInput ar D pp lp owner pub data := by
    refine ⟨dem.ready,dem.records,dem.count,dem.raw,?_⟩
    intro i
    have bound := BankPlacement.populated_cell_lt P.placement P.destinations i
    simpa only [cells _ bound] using dem.cells i
  obtain ⟨ms,mc,scanner,bank,pair⟩ := sources
  let banks := ar.cellWriter (pub 0).val controls decl.1
  let pairs := ar.pairWriter (pub 0).val
  let emit := DataWriter.layout (readings pub) (readings data)
  have out : emit.output = ar.records := dem.records
  have count : emit.count = rawLen := dem.count.symm
  obtain ⟨ok,fields,_⟩ := ar.shared_emission pub mac reg team decl.1 (fun x => (group x).val) decl.2 ms mc data banks pairs
    scanner bank pair low axes rfl rfl cap fit out (count.symm ▸ rows)
  have continued := scanner.transfer axes low (out := readings (DataWriter.publish emit pub data))
    (fun x hx ne => OAI.Computability.BorderVNP.TeamContraction.public_image_word ar (readings ms) pub banks pairs emit mc data bank pair rfl rfl out x hx ne)
  have sy : SymbolFrame shared (readings (DataWriter.publish emit pub data)) ar.header.blocks ar.K ar.h decl group :=
    ⟨⟨rfl,rfl,rfl,continued.table,ar.rowSelectorBits_eq⟩,continued.owners⟩
  exact ⟨finalDem,pk,by simpa only [← count] using fields,by simpa only [← count] using ok,sy⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteCompleteSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical TeamContraction Transmission

variable {w R : ℕ} {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r : Bank w} {slotted : Memory w}
variable {base controls team ticks : ℕ} {decl : LengthDeclaration ar.n ar.header.d} {ok : Prop}
variable {group : Fin ar.header.d → Fin (R+1)} {owner : ℕ → Fin (R+1)} {pins : Pins.Layout} {input : ℕ → ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}

local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "entries" => List.length (D.directory pp lp)
local notation "g" => ar.sharedRows (Fin.val (pub 0)) (Fin.val (Prod.fst decl)) (List.length (D.directory pp lp))
local notation "selectorBits" => Tally.selectorWidth ar.n ar.K ar.h

/-- The state properties discharged by the true first nine native passes. -/
def WriterSources (ar : CubeArena.Layout) (frame controls team R : ℕ) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (args : Arg → ℕ) (input orig m : ℕ → ℕ) (w : ℕ) : Prop :=
  NativeEntry ar frame controls decl.1 R input orig m ∧
    DirectorySources ar frame controls decl.1
      (fun z => ar.ScannerWords frame team decl.1.val (fun x => (group x).val) args z decl.2) w m

/-- The actual shared writer and the true source inventory retained by a normal native return. -/
structure ReturnedWriters (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (pins : Pins.Layout) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r t : Bank w}
    {m mt : Memory w} {es : List (TeamRAM.Event w)}
    (H : WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) pub mac r m es t mt) : Prop where
  emission : PreparedEmission ar D pp lp owner decl group pins pub H.dataInput
  low : ∀ x < ar.header.header, H.dataInput x = m x
  written : (ar.sharedRows (pub 0).val decl.1.val (D.directory pp lp).length).Emitted
    (readings H.sharedInput) (readings mt)

/-- Successful native executions are exactly those admitted by the real prefix. Both directions
use the slotted input, decoded group/cell/label-pair directories and physically computed writer addresses. -/
theorem SlottedWriter.complete_schedule (P : SlottedWriter ar D pp lp pins pub slotted base cell id width)
    (first : TestRun pub mac (.block (beforeWriters ar.n selectorBits)) r initialRAM ticks ok (fun z =>
      WriterSources ar (pub 0).val controls team R decl group (readings pub) input (readings initialRAM) z.mem w))
    (cells : ∀ c < ar.cells, ar.receivingOwner (pub 0).val decl.1 R input c = owner c)
    (low : (pub 0).val+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1)
    (cap : ok → ∀ p j, decl.2 p j ≤ ar.header.cap)
    (rows : entries+ar.header.d.choose 2 ≤ ar.maxRows) (fit : ar.stop < 2^w) :
    (ok → ∃ es t mt, ∃ H : WriterHistory ar.n selectorBits pub mac r initialRAM es t mt,
      ReturnedWriters ar D pp lp owner decl group pins H ∧
      traceCost es ≤ ticks + (DataWriter.setup.slots+entries*(DataWriter.step.slots+1)+5+SharedRows.budget ar.header.d)) ∧
    (∀ {es t mt}, Runs pub mac (scheduleGroups ar.n selectorBits) r initialRAM es t mt → ok ∧
      ∃ H : WriterHistory ar.n selectorBits pub mac r initialRAM es t mt, ReturnedWriters ar D pp lp owner decl group pins H) := by
  have cert {dataReg : Bank w} {data : Memory w} (pass : ok)
      (entry : WriterSources ar (pub 0).val controls team R decl group (readings pub) input (readings initialRAM) (readings data) w) :=
    P.emission mac dataReg entry.1 entry.2 cells low axes (cap pass) rows fit
  constructor
  · intro pass
    obtain ⟨ps,u,mu,rs,cost,entry⟩ := first.complete pass
    have out := cert (dataReg := u) pass entry
    let emit := DataWriter.layout (readings pub) (readings mu)
    let sharedInput := DataWriter.publish emit pub mu
    have rd := out.demand.ready
    obtain ⟨ds,v,dataRun,dataTicks⟩ := DataWriter.program_runs pub mac u mu rd.frame rd.teams rd.stride rd.output rd.separate rd.rows
    obtain ⟨ss,t,mt,sharedRun,sharedTicks,emitted⟩ :=
      SharedRows.run_program pub mac g v sharedInput out.sharedFit rfl out.sharedFields
    let H := WriterHistory.mk (n := ar.n) (bits := selectorBits) u mu v sharedInput ps ds ss rs dataRun sharedRun rfl
    have kept (x : ℕ) (hx : x < ar.header.header) : mu x = initialRAM x := Fin.ext (entry.1.low x hx)
    refine ⟨ps++(ds++ss),t,mt,H,⟨out,kept,emitted⟩,?_⟩
    rw [cost_append,cost_append]
    have count : emit.count = entries := out.demand.count.symm
    change traceCost ds ≤ DataWriter.setup.slots+emit.count*(DataWriter.step.slots+1)+5 at dataTicks
    rw [count] at dataTicks
    change traceCost ss ≤ SharedRows.budget ar.header.d at sharedTicks
    omega
  · intro es t mt run
    obtain ⟨H⟩ := scheduleGroups_writerHistory run
    obtain ⟨pass,entry⟩ := first.sound H.prefixRun
    have out := cert (dataReg := H.dataRegs) pass entry
    have shared := H.emitted out.demand.ready g rfl out.sharedFit out.sharedFields
    rw [← H.dataImage out.demand.ready] at shared
    exact ⟨pass,H,out,fun x hx => Fin.ext (entry.1.low x hx),shared⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRoutePinnedSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeArena CubeHeaderInstall TeamContraction.JointHeader Transmission

variable {w R : ℕ}

/-- The exact success criterion, clock and written row inventory for the native schedule at one team. -/
def PublicSchedule (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (pins : Pins.Layout) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (reg : Bank w) (m : Memory w)
    (ticks : ℕ) (pass : Prop) : Prop :=
  (pass → ∃ es t mt, ∃ H : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg m es t mt,
    ReturnedWriters ar D pp lp owner decl group pins H ∧ traceCost es ≤ ticks) ∧
  (∀ {es t mt}, Runs pub mac (scheduleGroups ar.n (selectorWidth ar.n ar.K ar.h)) reg m es t mt → pass ∧
    ∃ H : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg m es t mt,
      ReturnedWriters ar D pp lp owner decl group pins H)

variable {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {widths : I → ℕ}
local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "num" => List.length (D.directory pp lp)

/-- Execute the complete signed group schedule on the real raw directory publication.
The native decisions are precisely the decoded range, least coordinate and actual team capacities. -/
theorem SlottedWriter.pinned_schedule_with_sources (P : SlottedWriter a D pp lp pins pub slotted base cell id widths)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (rawDecl : Broadcast a.n a.header.d a.header.cap) (R X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) rawDecl.1
    let axis := Fin.ofNat (a.n+1) index
    let decl : LengthDeclaration a.n a.header.d := (axis,fun p j => readCode (a.header.cap+1) (rawDecl.2 p j))
    let wl := weightLayout a frame index
    let tl := teamLayout a R
    let labelTicks := labelPrefixCost frame (readings initialRAM)
    let ticks := ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame
    BootPins pub f ext raw initialRAM → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      2 ≤ a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings initialRAM) → readings initialRAM (frame+11)=a.cells → f.teams=R+1 → a.teams=R+1 →
      (old 0).val=X → 1000000 < 2^w → 1000000*X*(R+1) < 2^w → controls+10 < a.header.header →
      readings initialRAM (frame+92)=controls ∧ readings initialRAM (controls+9)=a.cellBank ∧
        readings initialRAM (controls+10)=a.cellStride →
      num+a.header.d.choose 2 ≤ a.maxRows →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg initialRAM tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ (∀ x < a.publicBase, readings selected x=readings initialRAM x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let group := fun j : Fin a.header.d => TeamNative.owner R (wl.weight input) j.val
        let owner := a.receivingOwner frame axis R input
        let pass := declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ capacities wl tl X input
        (declarationInRange rawDecl → (∑ i ∈ Finset.range a.header.d, wl.weight input i) < 2^w) →
          TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) reg initialRAM ticks pass
            (fun z => WriterSources a frame controls f.team R decl group (readings pub) input (readings initialRAM) z.mem w) ∧
          PublicSchedule a D pp lp owner decl group pins pub mac reg initialRAM (ticks+writerTicks num a.header.d) pass := by
  intro frame raw physical ext index axis decl wl tl labelTicks ticks boot shape low copied two blocks bank fit dirFit
    cellNum teams reserved budget million scaled control pointers rows
  obtain ⟨tr,mid,selected,run,cost,kept,test⟩ := beforeWriters_pinned pub f a old fresh gates outputs width off ell controls
    mac reg initialRAM G claims pad rawDecl R X boot shape low copied two blocks bank fit dirFit cellNum teams reserved budget
    million scaled control pointers
  refine ⟨tr,mid,selected,run,cost,kept,?_⟩
  intro input group owner pass mass
  let Q := fun z : NatState => WriterSources a frame controls f.team R decl group (readings pub) input (readings initialRAM) z.mem w
  have before : TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) reg initialRAM ticks pass Q := by
    by_cases good : declarationInRange rawDecl
    · have ix : axis.val = index := Nat.mod_eq_of_lt good.1
      exact (test mass).mono le_rfl Iff.rfl (fun z h => ⟨h.1,by simpa only [Q,decl,ix] using h.2⟩)
    · exact ⟨fun passed => (good passed.1).elim,fun path => (good ((test mass).sound path).1.1).elim⟩
  have axes : a.header.a = a.n+1 := by rw [shape]; rfl
  exact ⟨before,P.complete_schedule before (fun _ _ => rfl) low axes
    (fun passed p j => Nat.lt_succ_iff.mp (passed.1.2 p j)) rows fit⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteAllDeclarations
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeArena CubeHeaderInstall TeamContraction.JointHeader Transmission

variable {w : ℕ}
variable {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {widths : I → ℕ}
local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "num" => List.length (D.directory pp lp)

/-- The native eleven-pass schedule succeeds exactly when the raw range, least coordinate and
physical load guards hold. All histogram words fit prior to the guards from the concrete geometry
and literal source room, including at incorrect row declarations. -/
theorem SlottedWriter.raw_schedule (P : SlottedWriter a D pp lp pins pub slotted base cell id widths)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (rawDecl : Broadcast a.n a.header.d a.header.cap) (R X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) rawDecl.1
    let axis := Fin.ofNat (a.n+1) index
    let decl : LengthDeclaration a.n a.header.d := (axis,fun p j => readCode (a.header.cap+1) (rawDecl.2 p j))
    let wl := weightLayout a frame index
    let tl := teamLayout a R
    let labelTicks := labelPrefixCost frame (readings initialRAM)
    let ticks := ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame
    BootPins pub f ext raw initialRAM → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      2 ≤ a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings initialRAM) → readings initialRAM (frame+11)=a.cells → f.teams=R+1 → a.teams=R+1 →
      (old 0).val=X → 1000000 < 2^w → 1000000*X*(R+1) < 2^w → controls+10 < a.header.header →
      readings initialRAM (frame+92)=controls ∧ readings initialRAM (controls+9)=a.cellBank ∧
        readings initialRAM (controls+10)=a.cellStride →
      0 < D.processors → 0 < D.block → D.fields ≤ 2 →
      1000000*(a.stop+3*D.teams*(D.processors*D.literal))+2*a.stop < 2^w →
      num+a.header.d.choose 2 ≤ a.maxRows →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg initialRAM tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ (∀ x < a.publicBase, readings selected x=readings initialRAM x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let group := fun j : Fin a.header.d => TeamNative.owner R (wl.weight input) j.val
        let owner := a.receivingOwner frame axis R input
        let pass := declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ capacities wl tl X input
        TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) reg initialRAM ticks pass
          (fun z => WriterSources a frame controls f.team R decl group (readings pub) input (readings initialRAM) z.mem w) ∧
        PublicSchedule a D pp lp owner decl group pins pub mac reg initialRAM (ticks+writerTicks num a.header.d) pass := by
  intro frame raw physical ext index axis decl wl tl labelTicks ticks boot shape low copied two blocks bank fit
    dirFit cellNum teams reserved budget million scaled control pointers processors block fields rawRoom rows
  obtain ⟨tr,mid,selected,run,cost,keep,finish⟩ := P.pinned_schedule_with_sources f old fresh gates outputs
    width off ell controls mac reg G claims pad rawDecl R X boot shape low copied two blocks bank fit dirFit cellNum
    teams reserved budget million scaled control pointers rows
  have mass := P.raw_histogram_room f old fresh gates outputs width off ell mac reg G claims pad rawDecl boot shape
    low copied (by omega) blocks bank fit dirFit cellNum processors block fields rawRoom run
  exact ⟨tr,mid,selected,run,cost,keep,finish mass⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteCanonicalWriters
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical Transmission Packing.Directory

variable {w R : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout}
variable {pp lp pp' lp' : ℕ → ℕ × ℕ} {owner owner' : ℕ → Fin (R+1)}
variable {decl : LengthDeclaration a.n a.header.d} {group group' : Fin a.header.d → Fin (R+1)}
variable {pins : Pins.Layout} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}
variable {H : WriterHistory a.n (Tally.selectorWidth a.n a.K a.h) pub mac r m es t mt}

/-- Receipts use only the genuine compacted delivery rows, the physical cells and the
greedy symbol owners. They transport to a common representative across all teams. -/
theorem ReturnedWriters.congr_tables (src : ReturnedWriters a D pp lp owner decl group pins H)
    (directory : D.directory pp lp = D.directory pp' lp')
    {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (placement : BankPlacement D pp' lp' I cell id width) (bounds : D.DestinationBounds)
    (same : ∀ c < a.cells, owner c = owner' c) (symbols : group = group') :
    ReturnedWriters a D pp' lp' owner' decl group' pins H := by
  subst group'
  have demand := DemandInput.congr_owner a R (src.emission.demand.congr_directory directory) placement bounds same
  have size := congrArg List.length directory
  refine ⟨⟨demand,src.emission.pinLayout,?_,?_,?_⟩,src.low,?_⟩
  · simpa only [← size] using src.emission.sharedFields
  · simpa only [← size] using src.emission.sharedFit
  · simpa only [← size] using src.emission.symbols
  · simpa only [← size] using src.written

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedAdmittedWriters
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing Packing TeamContraction CubeHeaderInstall VPVNP.BurstRAM
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Tally LocalRow JointHeader

variable {w R X : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w}
  {ar : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout}
  {slotted : Memory w} {base : ℕ} {I : Type*} [Fintype I] {cell : I → Fin ar.cells}
  {id : I ↪ ℕ} {widths : I → ℕ} (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
  (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
  (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)

local notation3 (prettyPrint := false) "published" => Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "ix" => readCode (ar.n+1) word.1
local notation3 (prettyPrint := false) "axis" => Fin.ofNat (ar.n+1) ix
local notation3 (prettyPrint := false) "dec" => Prod.mk axis (fun p j => readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "wl" => weightLayout ar (pub 0).val ix
local notation3 (prettyPrint := false) "tl" => teamLayout ar R
local notation3 (prettyPrint := false) "initial" m => powerHeaderImage ar f.dst (readings m)
local notation3 (prettyPrint := false) "labelTicks" => labelPrefixCost (pub 0).val (readings published)
local notation3 (prettyPrint := false) "ticks" => ((labelTicks+publicBootCost ar f.dst)+(minimumCost ar.n+
  (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+
  directoryTicks ar (pub 0).val
local notation3 (prettyPrint := false) "owners" m => fun j : Fin ar.header.d => TeamNative.owner R ((wl).weight (initial m)) j.val

include P in
/-- A declaration passing the true label and histogram guards yields a physical
eleven-stage return with its writer receipts and measured charge. Its first
label memory is available for comparison across different exterior assignments. -/
theorem admitted_writers
    (room : PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
      f old fresh gates outputs width off ell controls G claims pad word R X)
    (range : declarationInRange word) (minimum : declaredMinimum word)
    (admitted : ∀ {es z m}, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg
      published es z m → capacities wl tl X (initial m)) :
    ∃ es z selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg published es z selected ∧
      traceCost es ≤ labelTicks ∧ (∀ j<ar.publicBase, readings selected j=readings published j) ∧
      TestRun pub mac (.block (beforeWriters ar.n (selectorWidth ar.n ar.K ar.h))) reg published
        ticks (declarationInRange word ∧ declaredMinimum word ∧ capacities wl tl X (initial selected))
        (fun h => WriterSources ar (pub 0).val controls f.team R dec (owners selected) (readings pub)
          (initial selected) (readings published) h.mem w) ∧
      ∃ events endReg out, ∃ H : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg published events endReg out,
        ReturnedWriters ar D pp lp (ar.receivingOwner (pub 0).val axis R (initial selected)) dec (owners selected)
          pins H ∧ traceCost events ≤ ticks+writerTicks (D.directory pp lp).length ar.header.d := by
  obtain ⟨es,z,selected,run,cost,low,source,forward⟩ :=
    P.raw_schedule f old fresh gates outputs width off ell controls mac reg G claims pad word R X
      room.boot room.geometry room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena
      room.labels room.cells room.teamCount room.teamArena room.budget room.million room.scaled room.controlLow
      room.pointers room.processors room.payload room.fields room.rawSpace room.records
  exact ⟨es,z,selected,run,cost,low,source,forward.1 ⟨range,minimum,admitted run⟩⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSharedDeclarationCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP.BurstRAM GroupWeights RoutingISA RoutingISA.LocalRow
open scoped BigOperators

/-- A native weight table representing the fixed public rows performs the two
checks on their actual, shared numerical values. Thus a successful preparation
on one team certifies the same bound at every equivalent row layout. -/
theorem declarationCapacity_iff {n blocks b K h X : ℕ} {l : GroupWeights.Layout} {t : TeamNative.Layout}
    {input : ℕ → ℕ} {decl : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {size : A → ℕ}
    (image : PhysicalImage l input blocks b K h decl label recv size) :
    capacities l t X input ↔ declarationCapacity t.r X blocks b K h decl label recv size := by
  let weight := declarationWeight blocks b K h decl label recv size
  have words (i : ℕ) (hi : i < l.groups) : l.weight input i = weight i :=
    (image.weight_eq ⟨i,hi⟩).trans (by simp only [weight,declarationWeight,dite_eq_left hi])
  have load := OAI.Computability.BorderVNP.Cube.Physical.loads_congr t.r l.groups (l.weight input) weight words
  have total : (∑ i ∈ Finset.range l.groups, l.weight input i) = ∑ i ∈ Finset.range l.groups, weight i :=
    Finset.sum_congr rfl (fun i hi => words i (Finset.mem_range.mp hi))
  unfold capacities declarationCapacity
  rw [load,total]
  rfl

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPinnedDeclarationImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing VPVNP.BurstRAM _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights Cube.LabelIndex
open Cube.MeanChoice LocalRow CubeHeaderInstall TeamContraction TeamContraction.JointHeader Transmission
open scoped Classical

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (ar : CubeArena.Layout) {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {slotted : Memory w} {base : ℕ}
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap)
    (R X : ℕ)
    (room : PinnedRawInput (ar := ar) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
      f old fresh gates outputs width off ell controls G claims pad rawDecl R X)
    {dim : ℕ} {P A : Type*} [Fintype A] {bits : P → ℕ} (N : Network dim P bits)
    (cell : N.Site → Fin ar.cells) (recv : A → Fin ar.cells) (amount : A → ℕ)
local notation3 (prettyPrint := false) "m₀" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "dir₀" => LabelIndex.layout (pub 0).val (readings m₀)
local notation3 (prettyPrint := false) "index" => readCode (ar.n+1) rawDecl.1
local notation3 (prettyPrint := false) "axis" => Fin.ofNat (ar.n+1) index
local notation3 (prettyPrint := false) "decl" => (axis,fun (pair : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (rawDecl.2 pair j))
local notation3 (prettyPrint := false) "wl" => weightLayout ar (pub 0).val (axis).val

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1400000 in
/-- The first two public scheduling passes on an in-range raw declaration
recover the common history's original cell labels and seven-word deliveries.
This holds for every return, before checking its least coordinate or team loads. -/
theorem pinned_declaration_image (hd : 0 < ar.header.d) {edgeOrd : N.CrossingEdge cell ↪ Fin (dir₀).cableCount}
    {dataOrd : A ↪ Fin (dir₀).deliveryCount}
    (placed : RowPlacement (networkRows N cell recv amount) (fromTables dir₀ (readings m₀) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd))
    (valid : declarationInRange rawDecl) (reg : Bank w)
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg m₀) :
    PhysicalImage wl (powerHeaderImage ar f.dst (readings z.val.2.2)) ar.header.blocks ar.b ar.K ar.h decl
      (meanPackedLabel N cell recv amount (List.finRange ar.cells) ar.n ar.header.d hd) recv amount := by
  obtain ⟨_,_,last,first,_,_,_,read⟩ := labelBoot_pinned pub f ar old fresh gates outputs width off ell mac reg
    m₀ G claims pad rawDecl room.boot room.geometry room.frameSpace room.copied hd room.blocks room.bank room.arena room.labels
  obtain rfl : last=z.val.2.2 := (first.unique_of_deterministic (by decide) z.property).2.2
  obtain ⟨_,lastReg,lastMem,_,_,decoded⟩ := read.complete valid
  have fit : ar.alphabet < 2^w := by
    have low : ar.alphabet ≤ ar.alphabet^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos hd _)
    have stop := room.arena
    obtain ⟨_,_,_,_,_,_,_,_⟩ := ar.writer_order
    omega
  have native := groupImage_pinned pub mac f ar old fresh G.length gates outputs width off ell reg m₀ room.boot
    z.property room.labels room.arena fit room.cells hd axis rawDecl (.ofWords lastReg lastMem) decoded
  exact numbered_directory_image (l := wl) («dir» := dir₀) (before := readings m₀)
    (m := powerHeaderImage ar f.dst (readings z.val.2.2)) (ep := room.labels.endpoints) (n := ar.n)
    (blocks := ar.header.blocks) (b := ar.b) (K := ar.K) (h := ar.h)
    (edgeOrd := edgeOrd) (dataOrd := dataOrd) N cell recv amount room.cells.symm placed hd decl native

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
/-- The eligible raw declarations are independent of the team, substituted
pin, and discarded external bits. The selected native state tests exactly
the common candidate predicate at every in-range header. -/
theorem pinned_allowed_iff (hd : 0 < ar.header.d) {edgeOrd : N.CrossingEdge cell ↪ Fin (dir₀).cableCount}
    {dataOrd : A ↪ Fin (dir₀).deliveryCount}
    (placed : RowPlacement (networkRows N cell recv amount) (fromTables dir₀ (readings m₀) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd))
    (valid : declarationInRange rawDecl) (reg : Bank w)
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg m₀) :
    broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h
        (meanPackedLabel N cell recv amount (List.finRange ar.cells) ar.n ar.header.d hd) recv amount rawDecl ↔
      declaredMinimum rawDecl ∧ capacities (weightLayout ar (pub 0).val index) (teamLayout ar R) X
        (powerHeaderImage ar f.dst (readings z.val.2.2)) := by
  have img := pinned_declaration_image ar f old fresh gates outputs width off ell controls G claims pad rawDecl R X
    room N cell recv amount hd placed valid reg z
  have bound := declarationCapacity_iff (t := teamLayout ar R) (X := X) img
  have ix : (axis).val=index := Nat.mod_eq_of_lt valid.1
  apply and_congr_right
  intro _
  simpa only [ix, weightLayout, teamLayout] using bound.symm

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalBootedOriginalOwnedBanks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator ProcessorSlots

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)} (sa : SignedTaskArena.Layout)
    {decl : LengthDeclaration sa.cube.n sa.cube.header.d} {group : Fin sa.cube.header.d → Fin (R+1)}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) →
      Fin sa.cube.header.d → Fin (R+1)} {template : Frame} {rows : ℕ}

open CellMacro.Generator RoutingISA.CompactMachine RoutingISA.Evaluator RoutingISA.Pins JointHeader SignedTaskArena
open PackedHistoryCircuit

variable {pub : Fin (R+1) → Arg → Word w}
  {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
  (B : (u : Fin (R+1)) → BootedPinStart SparseExterior.driver G pub reg args pin ext u)
  (active : (u : Fin (R+1)) → (B u).start.Prefix sa.id) (u : Fin (R+1))
local notation3 (prettyPrint := false) "history" => PinStart.ownedVisits (ar:=sa.cube) (fun t => (B t).start) active
local notation3 (prettyPrint := false) "V" => PinStart.visits sa.id (fun t => (B t).start) (active u)
local notation3 (prettyPrint := false) "afterPin" => ((B u).pins (active u).1).val.2
set_option maxRecDepth 7500
set_option maxHeartbeats 2200000

/-- Source and output of the original returning writer at a chosen team's
local prefix. The names of the physical directory and all addressed private
and public writes stay visible when this proposition is specialized to a
deployed tape. -/
abbrev BootedPinStart.ReturnedWriterReadback (A : StartupArena)
    {res side blocks hdrCap digits : ℕ} (fields : PositiveFields res side blocks hdrCap sa.cube.teams sa.dim digits)
    (D₀ : Packing.Directory.Layout) (fresh dest edges cells outputs entryWords indices : ℕ) : Prop :=
  ∀ {wire : WireLayout (R+1) r link} {pp₀ lp₀ : ℕ → ℕ × ℕ} {holder : ℕ → Fin (R+1)}
    {callBase spacing : ℕ} {hist : Fin (R+1) → TeamHistory w} {locations : Fin (R+1) → Pins.Layout}
    {del : ReturnedDelivery G pin ext wire D₀ pp₀ lp₀ holder callBase spacing hist locations}
    {shared : SharedRows.Layout} {prior : Fin (R+1) → ℕ → ℕ} {lead : Fin (R+1)}
    {lengths : LengthDeclaration sa.cube.n sa.cube.header.d} {groups : Fin sa.cube.header.d → Fin (R+1)}
    {who : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) →
      Fin sa.cube.header.d → Fin (R+1)}
    {proto : Frame} {nRows : ℕ} {original : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) who},
    SharedWriters del shared prior →
    SymbolFrame shared (prior lead) sa.cube.header.blocks sa.cube.K sa.cube.h lengths groups →
    OwnedHandoff del shared prior sa.cube lengths groups proto sa.id nRows history →
    ObservedOwned sa.cube lengths groups history who (del.receivedRows shared groups) original →
    ∀ {clock : ℕ} {values : Fin outputs → ℕ} {trace : List (TeamRAM.Event w)} {endReg : Bank w} {geo : Memory w},
    GeometryReturn (pub u) (install SparseExterior.driver n (B u).start.routines) afterPin.1 afterPin.2
      fresh dest clock values trace endReg geo →
    ∀ {gap : ℕ} {placed : Memory w},
    (Packing.RoutingOutputs.privateLayout A.frame dest edges cells D₀.entries D₀.description gap).Image
      (readings geo) D₀.entries (readings placed) →
    ∀ {s z : Bank w} {after : Memory w} {es : List (TeamRAM.Event w)}
      (W₁ : WriterHistory sa.cube.n (Tally.selectorWidth sa.cube.n sa.cube.K sa.cube.h) (pub u)
        (install SparseExterior.driver n (B u).start.routines) s
        (Packing.Directory.ISA.publish placed A.frame A.next (D₀.directory pp₀ lp₀)) es z after),
    ReturnedWriters sa.cube D₀ pp₀ lp₀ holder lengths groups (locations u) W₁ →
    prior u=readings W₁.sharedInput →
    ReaderKept A entryWords indices (B u).memory afterPin.2 (V).owned.val.2.2 ∧
      HeaderSeed sa fields (pub u) (rawAddress A res side blocks hdrCap) u.val (V).owned.val.2.2

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedHeaderWriterRun
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing Packing Packing.Directory VPVNP.BurstRAM TeamContraction JointHeader
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights Cube.LabelIndex Cube.MeanChoice Cube.Tally LocalRow

open scoped Classical

variable {w R X : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w}
  {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ} {pins : Pins.Layout}
  {slotted : Memory w} {base : ℕ} {I : Type*} [Fintype I] {host : I → Fin ar.cells}
  {id : I ↪ ℕ} {width : I → ℕ} (writer : SlottedWriter ar D pp lp pins pub slotted base host id width)
  (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ)
  (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)
  (room : PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
    f old fresh gates outputs bitWidth off ell controls G claims pad word R X)
  {dim : ℕ} {P A : Type*} [Fintype A] {bits : P → ℕ}
  (N : Network dim P bits) (cell : N.Site → Fin ar.cells) (recv : A → Fin ar.cells) (size : A → ℕ)
local notation3 (prettyPrint := false) "ram" => ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "dir" => LabelIndex.layout (pub 0).val (readings ram)
local notation3 (prettyPrint := false) "ix" => readCode (ar.n+1) word.1
local notation3 (prettyPrint := false) "axis" => Fin.ofNat (ar.n+1) ix
local notation3 (prettyPrint := false) "decl" => Prod.mk axis (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) =>
  readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "hd" => (Nat.zero_lt_of_lt room.alphabet : 0 < ar.header.d)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange ar.cells) ar.n ar.header.d hd
local notation3 (prettyPrint := false) "wl" => weightLayout ar (pub 0).val ix
local notation3 (prettyPrint := false) "tl" => teamLayout ar R
local notation3 (prettyPrint := false) "input" m => powerHeaderImage ar f.dst (readings m)
local notation3 (prettyPrint := false) "labelTicks" => labelPrefixCost (pub 0).val (readings ram)
local notation3 (prettyPrint := false) "ticks" => ((labelTicks+publicBootCost ar f.dst)+(minimumCost ar.n+
  (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+
  directoryTicks ar (pub 0).val
local notation3 (prettyPrint := false) "charge" => declarationWeight ar.header.blocks ar.b ar.K ar.h decl label recv size
local notation3 (prettyPrint := false) "group" => fun j : Fin ar.header.d => TeamNative.owner R charge j.val
local notation3 (prettyPrint := false) "owner" => fun c : ℕ => if h : c < ar.cells then group (label ⟨c,h⟩ axis) else 0

set_option maxHeartbeats 2200000 in
/-- For each permitted raw declaration, execute the physical unsigned scheduling
prefix on this pin. Every actual receiver and symbol uses the same fixed
geometric weight and least-loaded owner. The resulting signed writer receipt
retains the reference directory, including the original live zero-width slots. -/
theorem geometric_header_writers {edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount}
    {dataOrd : A ↪ Fin (dir).deliveryCount}
    (placed : RowPlacement (networkRows N cell recv size) (fromTables dir (readings ram) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd))
    (valid : declarationInRange word)
    (allowed : broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h label recv size word)
    (ref : BankPlacement D pp' lp' I host id width) (same : ∀ k,writer.placement.key k=ref.key k) :
    ∃ es z selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg ram es z selected ∧
      traceCost es ≤ labelTicks ∧ (∀ j<ar.publicBase,readings selected j=readings ram j) ∧
      (∀ j : Fin ar.header.d, TeamNative.owner R ((wl).weight (input selected)) j.val = group j) ∧
      (∀ c : Fin ar.cells, ar.receivingOwner (pub 0).val axis R (input selected) c.val = owner c.val) ∧
      ∃ events endReg out, ∃ W : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg ram events endReg out,
        ReturnedWriters ar D pp' lp' owner decl group pins W ∧
        traceCost events ≤ ticks+writerTicks (D.directory pp' lp').length ar.header.d := by
  have get (p : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg ram) :=
    pinned_allowed_iff ar f old fresh gates outputs bitWidth off ell controls G claims pad word R X room N cell recv
      size hd placed valid reg p
  obtain ⟨es,z,m,run,paid,low,_,events,endReg,out,W,report,bound⟩ :=
    admitted_writers writer f old fresh gates outputs bitWidth off ell controls G claims pad word room valid
      allowed.1 (fun {es z m} run => ((get ⟨(es,z,m),run⟩).mp allowed).2)
  let p : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg ram := ⟨(es,z,m),run⟩
  have image := pinned_declaration_image ar f old fresh gates outputs bitWidth off ell controls G claims pad word
    R X room N cell recv size hd placed valid reg p
  have read : (axis).val=ix := Nat.mod_eq_of_lt valid.1
  let W₀ := weightLayout ar (pub 0).val (axis).val
  have groups (j : Fin ar.header.d) : TeamNative.owner R (W₀.weight (input m)) j.val = group j := by
    apply congrArg firstMinimum
    apply OAI.Computability.BorderVNP.Cube.Physical.loads_congr
    intro i hi
    have h : i<ar.header.d := hi.trans j.isLt
    exact (image.weight_eq ⟨i,h⟩).trans (by simp only [declarationWeight,dite_eq_left h]; rfl)
  have owners (c : Fin ar.cells) : ar.receivingOwner (pub 0).val axis R (input m) c.val = owner c.val := by
    change TeamNative.owner R (W₀.weight (input m)) (W₀.symbol (input m) c.val) = if h : c.val < ar.cells then group (label ⟨c.val,h⟩ axis) else 0
    rw [dite_eq_left c.isLt]
    rw [image.symbol_eq c]
    exact groups _
  have equal := writer.placement.directory_eq ref same writer.destinations
  refine ⟨es,z,m,run,paid,low,?_,owners,events,endReg,out,W,?_,?_⟩
  · simpa only [W₀,read] using groups
  · apply report.congr_tables equal ref writer.destinations
    · intro c hc
      exact owners ⟨c,hc⟩
    · funext j
      simpa only [W₀,read] using groups j
  · simpa only [←equal] using bound

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedWriterReceipt
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing Packing Packing.Directory VPVNP.BurstRAM TeamContraction JointHeader
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights Cube.LabelIndex Cube.MeanChoice Cube.Tally LocalRow

open scoped Classical

/-- One actual signed-prefix execution, including the measured label pass inside the schedule and the
complete writer at this team's own memory. The owners used by its directory are common on live cells. -/
structure HeaderWriterReceipt (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    {R w : ℕ} (representative : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (pins : Pins.Layout) (f : BroadcastFrame)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (reg : Bank w) (mem : Memory w) where
  /-- The actual label-index and interval pass before the group scheduler. -/
  labeling : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg mem
  labelCost : traceCost labeling.val.1 ≤ labelPrefixCost (pub 0).val (readings mem)
  kept : ∀ j < ar.publicBase,readings labeling.val.2.2 j=readings mem j
  groups : ∀ j : Fin ar.header.d,TeamNative.owner R
    ((weightLayout ar (pub 0).val decl.1.val).weight (powerHeaderImage ar f.dst (readings labeling.val.2.2))) j.val=group j
  owners : ∀ c : Fin ar.cells,ar.receivingOwner (pub 0).val decl.1 R
    (powerHeaderImage ar f.dst (readings labeling.val.2.2)) c.val=representative c.val
  /-- The events of the entire native eleven-stage writer. -/
  events : List (TeamRAM.Event w)
  /-- Registers after the last shared-row writer. -/
  endReg : Bank w
  /-- The physical output RAM at that return. -/
  out : Memory w
  /-- The ordered decomposition of these events into the actual writer stages. -/
  history : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg mem events endReg out
  done : ReturnedWriters ar D pp lp representative decl group pins history
  cost : traceCost events ≤ ScheduleClock.rawScheduleTicks ar (pub 0).val f.dst decl.1.val R (D.directory pp lp).length
    (readings mem)

variable {w R X : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w}
  {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ} {pins : Pins.Layout}
  {slotted : Memory w} {base : ℕ} {I : Type*} [Fintype I] {host : I → Fin ar.cells}
  {id : I ↪ ℕ} {width : I → ℕ} (writer : SlottedWriter ar D pp lp pins pub slotted base host id width)
  (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ)
  (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)
  (room : PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
    f old fresh gates outputs bitWidth off ell controls G claims pad word R X)
  {dim : ℕ} {P A : Type*} [Fintype A] {bits : P → ℕ}
  (N : Network dim P bits) (cell : N.Site → Fin ar.cells) (recv : A → Fin ar.cells) (size : A → ℕ)
local notation3 (prettyPrint := false) "ram" => ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "dir" => LabelIndex.layout (pub 0).val (readings ram)
local notation3 (prettyPrint := false) "ix" => readCode (ar.n+1) word.1
local notation3 (prettyPrint := false) "axis" => Fin.ofNat (ar.n+1) ix
local notation3 (prettyPrint := false) "decl" => Prod.mk axis (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) =>
  readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "hd" => (Nat.zero_lt_of_lt room.alphabet : 0 < ar.header.d)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange ar.cells) ar.n ar.header.d hd

local notation3 (prettyPrint := false) "input" m => powerHeaderImage ar f.dst (readings m)

local notation3 (prettyPrint := false) "charge" => declarationWeight ar.header.blocks ar.b ar.K ar.h decl label recv size
local notation3 (prettyPrint := false) "group" => fun j : Fin ar.header.d => TeamNative.owner R charge j.val
local notation3 (prettyPrint := false) "owner" => fun c : ℕ => if h : c < ar.cells then group (label ⟨c,h⟩ axis) else 0

set_option maxHeartbeats 1500000 in
/-- Execute the common broadcast on the true directory-published memory and retain the returned writer. -/
noncomputable def geometricHeaderReceipt {edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount}
    {dataOrd : A ↪ Fin (dir).deliveryCount}
    (placed : RowPlacement (networkRows N cell recv size) (fromTables dir (readings ram) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd))
    (valid : declarationInRange word)
    (allowed : broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h label recv size word)
    (ref : BankPlacement D pp' lp' I host id width) (same : ∀ k,writer.placement.key k=ref.key k)
    (published : Memory w) (after : published=ram) :
    HeaderWriterReceipt ar D pp' lp' owner decl group pins f pub mac reg published := Classical.choice <| by
  subst published
  obtain ⟨ev,lb,selected,run,cost,kept,groups,owners,log,r,mt,W,done,paid⟩ :=
    geometric_header_writers writer f old fresh gates outputs bitWidth off ell controls G claims pad word room
      N cell recv size placed valid allowed ref same
  have ixEq : (axis).val=ix := Nat.mod_eq_of_lt valid.1
  exact ⟨{ labeling := ⟨(ev,lb,selected),run⟩
           labelCost := cost
           kept := kept
           groups := by simpa only [ixEq] using groups
           owners := owners
           events := log
           endReg := r
           out := mt
           history := W
           done := done
           cost := by simpa only [ScheduleClock.rawScheduleTicks,ixEq] using paid }⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalWriterProfileClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical TeamContraction ScheduleClock

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open RoutingISA.CompactMachine ProcessorSlots BorderVNP.Cube Physical Tally PackedHistoryCircuit LocalRow
open Cube.MeanChoice Cube.LabelIndex Crossing RoutingISA.Evaluator.ScheduleClock TeamScales Finset

/-- The two front windows after calibrating the header, route rows and writer
on a joint prefix. The remaining measurements are the startup geometry and its
own directory scan; their output state fixes the subsequent group schedule. -/
def ProcessorSlots.BootedPinStart.ProfileClock {R r t d link inner n w : ℕ} {Edge : Type}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    {ext : Exterior R r link → Bool} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun k => (B k).start)) (u : Fin (R+1))
    (header count geometry scanTicks : ℕ) (published : Bank w × Memory w) (budget : PhaseCharges) : Prop :=
  let mac := install SparseExterior.driver n (B u).start.routines
  let f := G.transferFrame u (args u).header (args u).dst
  let fields := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
  let v := PinStart.visits id (fun k => (B k).start) (a u)
  ∀ (runs : (Fin (B u).start.guessWidth → Bool) ≃ Returns (withStartup pinGeometry) (pub u) mac (reg u)
      (processorMemory fields w))
    (scan : Returns (.seq PrivatePlacement.program Packing.Directory.ISA.program) (pub u) mac
      (runs (a u).1).val.2.1 (runs (a u).1).val.2.2),
    (args u).header=header → w≤count → count≤r →
    (∀ g,(runs g).val.1.flatMap TeamRAM.Event.choices=List.ofFn g) →
    traceCost (runs (a u).1).val.1≤jointBudget count w+f.readTicks+2+
      (pinSetup.slots+17*(f.processors*f.literal)+1)+geometry →
    scan.val.2=published → traceCost scan.val.1 ≤ scanTicks →
    (B u).used+traceCost ((B u).pins (a u).1).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤
      budget.core+budget.before

section Returned

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun i => (B i).start)) (u : Fin (R+1))
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {frame : ℕ} {wire : WireLayout (R+1) r link}
    {header : ℕ} {label : Fin ar.cells → Label (ar.n+1) ar.header.d} {recv : Fin (D.directory pp lp).length → Fin ar.cells}
    {decl : LengthDeclaration ar.n ar.header.d} {α ξ : ℝ}

local notation3 (prettyPrint := false) "visit(" i ")" => PinStart.visits id (fun j => (B j).start) (a i)

end Returned

end TeamContraction

end BorderVNP
end Computability
end OAI

end


