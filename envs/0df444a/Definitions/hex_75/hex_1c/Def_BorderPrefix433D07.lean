-- Prove2me | Definitions.hex_75.hex_1c.Def_BorderPrefix433D07
-- name    : BorderPrefix433D07
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T21:46:10.012341+00:00
-- url     : https://prove2.me/theorems/751c0c7d-7263-5edc-a3ee-853d410008fe
-- title:
--   Joint boot and common placement on deployed sites
-- statement:
--   A deployed site has a frozen boot, physical header and observed owner bank. Common placement and route images record their shared data. Adapted from OpenAI's Lean development under Apache 2.0 for the field-general stretch theorem.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalDeployedFrozenBoots.lean

import Mathlib
import Definitions.hex_3c.hex_06.Def_BorderPrefix433D06
import Definitions.hex_61.hex_39.Def_BorderRealization433D06
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.BorderVNP.FiniteEvaluator
end OAI.Computability.BorderVNP.FiniteEvaluator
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
-- OAI.Computability.BorderVNP.CubeISALocalRowLabelPrefix
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube VPVNP.BurstRAM

/-- Bounds on the input frame, compressed endpoints and allocated scratch for
the public label and directed-interval passes. -/
structure LabelPrefixFits (base w : ℕ) (before : ℕ → ℕ) : Prop where
  /-- All sparse endpoint names lie in the public cell range. -/
  endpoints : LabelIndex.Endpoints (LabelIndex.layout base before) before
  /-- The chooser tables occupy their required disjoint spans. -/
  allocated : LabelIndex.Allocated (LabelIndex.layout base before)
  /-- There is at least one possible label. -/
  positive : 0 < (LabelIndex.layout base before).labels
  /-- Compressed cables are below the chooser's output. -/
  cables : let t := LabelIndex.layout base before
    t.cables+t.cableCount*3 ≤ before (base+48)
  /-- All frame fields read by either pass precede the chooser's output. -/
  frame : base+58 < before (base+48)
  /-- The output label vector precedes the chooser's incidence heads. -/
  heads : let t := LabelIndex.layout base before
    before (base+48)+t.cells ≤ t.heads
  /-- The last chooser subtotal fits shared memory. -/
  means : let t := LabelIndex.layout base before
    t.dataMean+t.labels ≤ 2^w
  /-- All chooser arithmetic on the incoming row widths fits a word. -/
  envelope : let t := LabelIndex.layout base before
    LabelIndex.wordEnvelope t.labels (LabelIndex.inputWidth t before) < 2^w
  /-- The directed width table is above the chooser's output. -/
  widths : before (base+48)+(LabelIndex.layout base before).cells ≤ before (base+57)
  /-- Every ordered-pair width precedes the cable prefix array. -/
  ordinals : before (base+57)+(LabelIndex.layout base before).labels^2 ≤ before (base+58)
  /-- Every cable prefix fits shared memory. -/
  space : before (base+58)+(LabelIndex.layout base before).cableCount ≤ 2^w

/-- Run both public passes on the incoming frame. Every memory word below the
actual label pointer has its original reading in the returned state. -/
theorem labelPrefix_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (fit : LabelPrefixFits (pub 0).val w (readings m)) :
    BoundedRun pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) s m
      (labelPrefixCost (pub 0).val (readings m))
      (fun st => ∀ a < readings m ((pub 0).val+48), st.mem a = readings m a) := by
  let base := (pub 0).val
  let before := readings m
  let t := LabelIndex.layout base before
  let lab := before (base+48)
  let l := NativeIntervals.chooserLayout t base lab (before (base+57)) (before (base+58))
  have positive : 0 < t.labels := fit.positive
  have frame : base+58 < lab := fit.frame
  have heads : lab+t.cells ≤ t.heads := fit.heads
  have hz : t.labels = (t.labels-1)+1 := by omega
  obtain ⟨tr,u,mid,run,clock,_,codes,off⟩ := LabelIndex.native_table_codes pub mac (t.labels-1) s m
    fit.endpoints fit.allocated hz heads (show base+56 < t.heads by omega) fit.means fit.envelope
  have keep (a : ℕ) (ha : a < lab) : readings mid a = before a := congrArg Fin.val (off a ha)
  have bound (i : Fin t.cells) : readings mid (lab+i.val) < t.labels := by
    change (mid (lab+i.val)).val < t.labels
    rw [codes i]
    exact (Physical.tableCodes t before fit.endpoints (t.labels-1) i).isLt.trans_le (by omega)
  have room := NativeIntervals.chooser_interval_fits t before (readings mid) base lab l.widths l.ordinals w
    fit.endpoints keep bound positive fit.cables frame fit.widths fit.ordinals fit.space fit.envelope
  have field (j : ℕ) (hj : j ≤ 58) := keep (base+j) (by omega)
  have fields : l.Fields (readings mid) :=
    ⟨field 6 (by decide),field 7 (by decide),field 48 (by decide),field 56 (by decide),
      field 57 (by decide),field 58 le_rfl⟩
  obtain ⟨fs,v,last,run',clock',_,img⟩ := NativeIntervals.run_prepare pub mac l u mid room rfl fields
  have finalImage : l.Image (readings mid) l.count (readings last) := img
  refine ⟨_,v,last,run.seq run',(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add clock clock'),?_⟩
  intro a ha
  have h : a < lab := ha
  have widths : lab+t.cells ≤ l.widths := fit.widths
  have ordinals : l.widths+t.labels^2 ≤ l.ordinals := fit.ordinals
  exact (finalImage.outside a (by omega) (by omega)).trans (keep a h)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupDirectoryWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical RoutingISA RoutingISA.LabelTrial VPVNP.BurstRAM

/-- The two per-cell word arrays returned by the public label routine. -/
structure DirectoryWords (dir : LabelIndex.Layout) (before : ℕ → ℕ) (ep : LabelIndex.Endpoints dir before)
    (z labelBase : ℕ) (after : ℕ → ℕ) : Prop where
  /-- The winner of the actual sparse public scan. -/
  labels : ∀ c : Fin dir.cells, after (labelBase+c.val) = (tableCodes dir before ep z c).val
  /-- Incoming width from every actual seven-word delivery row. -/
  demands : ∀ c : Fin dir.cells, after (dir.data+c.val) = ∑ j : Fin dir.deliveryCount,
    if (LabelIndex.deliveryAt dir before j.val).1 = c.val then (LabelIndex.deliveryAt dir before j.val).2 else 0

/-- Subsequent header or schedule preparation preserves both arrays whenever its
writes avoid their addresses. -/
theorem DirectoryWords.congr {dir : LabelIndex.Layout} {before after next : ℕ → ℕ}
    {ep : LabelIndex.Endpoints dir before} {z labelBase : ℕ}
    (words : DirectoryWords dir before ep z labelBase after)
    (labels : ∀ c : Fin dir.cells, next (labelBase+c.val) = after (labelBase+c.val))
    (demands : ∀ c : Fin dir.cells, next (dir.data+c.val) = after (dir.data+c.val)) :
    DirectoryWords dir before ep z labelBase next :=
  ⟨fun c => (labels c).trans (words.labels c),fun c => (demands c).trans (words.demands c)⟩

/-- One physical execution computes all labels and incoming sums together.
The certificate counts the real initializer, scans, and winner commits. -/
theorem native_directory_words {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (z : ℕ) (s : Bank w) (m : Memory w) :
    let before := readings m
    let base := (pub 0).val
    let dir := LabelIndex.layout base before
    let labelBase := before (base+48)
    ∀ (ep : LabelIndex.Endpoints dir before), LabelIndex.Allocated dir → dir.labels = z+1 →
      labelBase+dir.cells ≤ dir.heads → base+56 < dir.heads → dir.dataMean+dir.labels ≤ 2^w →
      LabelIndex.wordEnvelope dir.labels (LabelIndex.inputWidth dir before) < 2^w →
      BoundedRun pub macros LabelIndex.directoryProgram s m (LabelIndex.directoryTicks dir z before)
        (fun state => DirectoryWords dir before ep z labelBase state.mem) := by
  intro before base dir labelBase ep allocated labels separate frame addresses envelope
  have fit := LabelIndex.Fits.of_envelope dir before ep w (labels ▸ Nat.zero_lt_succ _) addresses envelope
  have chooser := LabelIndex.fitted_tables dir before ep allocated labelBase z w labels separate addresses envelope
  have ah := allocated.heads
  have an := allocated.nodes
  have ad := allocated.data
  have ac := allocated.cableMean
  obtain ⟨tr,t,mt,run,cost,_,mem,_⟩ :=
    LabelIndex.directoryProgram_run pub macros z s m frame (by omega) allocated ep fit chooser
  let initial := LabelIndex.image dir before
  let p := dir.trialFrame labelBase
  change readings mt = p.prefix z (LabelIndex.directoryRows dir before) initial.mem dir.cells at mem
  have view := LabelIndex.image_view dir before allocated ep
  have last := stage_cache dir before ep allocated initial view labelBase z labels separate dir.cells le_rfl
  refine ⟨tr,t,mt,run,cost,?_,?_⟩
  · intro c
    change readings mt (labelBase+c.val) = _
    rw [mem,← stage_tables dir before ep z]
    exact last.labels c c.isLt
  · intro c
    change readings mt (dir.data+c.val) = _
    rw [mem]
    exact (last.inputs _ (by omega) (by have := c.isLt; omega)).trans
      ((view.data _ c.isLt).trans (LabelIndex.sumWidth_eq_fin _ _))

variable {l : Layout} {dir : LabelIndex.Layout} {before mem : ℕ → ℕ}
variable {ep : LabelIndex.Endpoints dir before} {n blocks b K h : ℕ}

/-- Product label decoded from the public chooser, using the numbering in the
group-weight layout. -/
def directoryLabel (cells : l.cells = dir.cells) (hd : 0 < l.groups)
    (ep : LabelIndex.Endpoints dir before) (n : ℕ) (c : Fin l.cells) :=
  decodeProduct n l.groups hd (tableCodes dir before ep (l.groups^(n+1)-1) (finCongr cells c))

/-- Destination group cell ordinal of a genuine seven-word row. -/
def directoryRecv (cells : l.cells = dir.cells) (ep : LabelIndex.Endpoints dir before) (j : Fin dir.deliveryCount) :
    Fin l.cells := ⟨(LabelIndex.deliveryAt dir before j.val).1,cells ▸ ep.deliveries _ j.isLt⟩

/-- Combine the actual returned directory words with the claimed row array,
its selector header, and the packet dimensions. This constructs all the
physical inputs to the native weight computation. -/
theorem DirectoryWords.toPhysicalImage (D : LengthDeclaration n l.groups)
    (hd : 0 < l.groups) (cells : l.cells = dir.cells) (demandBase : l.demands = dir.data)
    (words : DirectoryWords dir before ep (l.groups^(n+1)-1) l.labels mem)
    (axes : l.axes = n+1) (axis : l.axis = D.1.val)
    (rows : CubeLengths.StoredRows mem l.rows D.2)
    (selectors : l.selectors = 2*blocks*(l.groups.choose 2)^n *
      VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h)
    (alphabet : l.alphabet = l.groups^(n+1)) (blockCount : l.blocks = blocks) (blockWidth : l.blockWidth = h*b) :
    PhysicalImage l mem blocks b K h D (directoryLabel cells hd ep n) (directoryRecv cells ep)
      (fun j => (LabelIndex.deliveryAt dir before j.val).2) := by
  refine ⟨axes,axis,rows,selectors,alphabet,blockCount,blockWidth,?_,?_⟩
  · intro c
    have eq := words.labels (finCongr cells c)
    simpa only [directoryLabel,decodeProduct,Equiv.trans_apply,Equiv.apply_symm_apply,finCongr_apply_coe] using eq
  · intro c
    rw [demandBase]
    have eq := words.demands (finCongr cells c)
    simp only [finCongr_apply_coe] at eq
    rw [eq]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hit : (LabelIndex.deliveryAt dir before j.val).1 = c.val
    · have ok : directoryRecv cells ep j = c := Fin.ext hit
      simp [hit,ok]
    · have no : directoryRecv cells ep j ≠ c := fun e => hit (congrArg Fin.val e)
      simp [hit,no]

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamOwnedLabelWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical

/-- Recover both per-cell tables from the actual label/interval return. Its
second pass writes the directed-pair widths and cable ordinals above both
of these earlier arrays. -/
theorem labelDirectoryWords_of_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {es out final}
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) s m es out final)
    (fit : LabelPrefixFits (pub 0).val w (readings m)) :
    let before := readings m
    let base := (pub 0).val
    let dir := LabelIndex.layout base before
    let lab := before (base+48)
    dir.data+dir.cells ≤ before (base+57) →
      GroupWeights.DirectoryWords dir before fit.endpoints (dir.labels-1) lab (readings final) := by
  intro before base dir lab demandsLow
  obtain ⟨u,mid,fs,gs,_,chooser,intervals⟩ := Runs.seq_iff.mp run
  let l := NativeIntervals.chooserLayout dir base lab (before (base+57)) (before (base+58))
  have positive : 0 < dir.labels := fit.positive
  have frame : base+58 < lab := fit.frame
  have heads : lab+dir.cells ≤ dir.heads := fit.heads
  have hz : dir.labels = (dir.labels-1)+1 := by omega
  have tables := GroupWeights.native_directory_words pub mac (dir.labels-1) s m fit.endpoints fit.allocated hz
    heads (by omega : base+56 < dir.heads) fit.means fit.envelope
  have words := ((tables.asTest LabelIndex.directoryProgram_deterministic).sound chooser).2
  obtain ⟨log,t,mt,computed,_,_,_,below⟩ := LabelIndex.native_table_codes pub mac (dir.labels-1) s m
    fit.endpoints fit.allocated hz heads (by omega : base+56 < dir.heads) fit.means fit.envelope
  obtain ⟨_,_,eq⟩ := chooser.unique_of_deterministic LabelIndex.directoryProgram_deterministic computed
  have keep (x : ℕ) (hx : x < lab) : readings mid x = before x := by
    rw [eq]
    exact congrArg Fin.val (below x hx)
  have bound (j : Fin dir.cells) : readings mid (lab+j.val) < dir.labels := by
    have h := words.labels j
    change readings mid (lab+j.val) = _ at h
    rw [h]
    exact (tableCodes dir before fit.endpoints (dir.labels-1) j).isLt.trans_le (by omega)
  have room := NativeIntervals.chooser_interval_fits dir before (readings mid) base lab l.widths l.ordinals w
    fit.endpoints keep bound positive fit.cables frame fit.widths fit.ordinals fit.space fit.envelope
  have field (j : ℕ) (hj : j ≤ 58) := keep (base+j) (by omega)
  have «fields» : l.Fields (readings mid) := ⟨field 6 (by decide),field 7 (by decide),field 48 (by decide),
    field 56 (by decide),field 57 (by decide),field 58 le_rfl⟩
  obtain ⟨trace,z,last,actual,_,_,image⟩ := NativeIntervals.run_prepare pub mac l u mid room rfl «fields»
  obtain ⟨_,_,res⟩ := intervals.unique_of_deterministic (by decide) actual
  rw [res]
  have result : l.Image (readings mid) l.count (readings last) := image
  have ord : l.widths+dir.labels^2 ≤ l.ordinals := fit.ordinals
  have labelsLow : lab+dir.cells ≤ l.widths := fit.widths
  change dir.data+dir.cells ≤ l.widths at demandsLow
  apply words.congr
  · intro c
    have hc : c.val < dir.cells := c.isLt
    exact result.outside (lab+c.val) (by omega) (by omega)
  · intro c
    have hc : c.val < dir.cells := c.isLt
    exact result.outside (dir.data+c.val) (by omega) (by omega)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderBroadcast
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open Physical RoutingISA VPVNP.BurstRAM TeamContraction.JointHeader

variable {n d cap w : ℕ}

/-- Instantiate the native layout with the fixed widths of the physical cube broadcast. -/
def layout (n d cap header source dense totals : ℕ) : HeaderDecode.Layout :=
  ⟨header,source,d,n+1,Nat.clog 2 (n+1),Nat.clog 2 (cap+1),cap,dense,totals⟩

/-- The source fields are binary, and the only additional native input tests
are the legal ranges for the grouping coordinate and for the actual row words. -/
theorem valid_iff {f : Broadcast n d cap} (header source dense totals : ℕ)
    (hw : 0 < w) {m : Memory w} (hs : FlatAt m source (spelling f)) :
    HeaderDecode.Valid (layout n d cap header source dense totals) (readings m) ↔
      readCode (n+1) f.1 < n+1 ∧ ∀ r j, readCode (cap+1) (f.2 r j) < cap+1 := by
  let l := layout n d cap header source dense totals
  have coord := read_bits (coordinate_bits hw hs)
  have check (k : Fin (d*d*(n+1))) (h : upper d (n+1) k.val) :
      SelectorRead.Valid (readings m) (l.start k.val) l.rw (cap+1) ↔ readCode (cap+1) (field f k) < cap+1 := by
    have digits := row_bits hw hs k h
    have hd := read_bits digits
    exact ⟨fun ok => hd ▸ ok.2, fun hr =>
      ⟨fun j hj => (digits ⟨j,hj⟩).trans_lt (Nat.lt_succ_of_le (Bool.toNat_le _)), hd.symm ▸ hr⟩⟩
  constructor
  · rintro ⟨hc,hr⟩
    refine ⟨coord ▸ hc.2, fun pair j => ?_⟩
    let st := Sym2.sortEquiv pair
    let k := CubeLengths.entryOrder d (n+1) (st.val,j)
    have h : upper d (n+1) k.val := (upper_iff _).mpr (by simpa [k] using st.property)
    have hh := (check k h).mp (hr k.val k.isLt h)
    simpa only [field,k,Equiv.symm_apply_apply,show Sym2.mk st.val.1 st.val.2 = pair from
      Sym2.sortEquiv.symm_apply_apply pair] using hh
  · rintro ⟨hc,hr⟩
    exact ⟨⟨fun j hj => (coordinate_bits hw hs ⟨j,hj⟩).trans_lt (Nat.lt_succ_of_le (Bool.toNat_le _)),
      coord.symm ▸ hc⟩, fun k hk h => (check ⟨k,hk⟩ h).mpr (hr _ _)⟩

/-- The row values of the decoder's actual shared-memory image agree with
all of the compact input words, with canonical zero padding below the diagonal. -/
theorem final_rows {f : Broadcast n d cap} (header source dense totals : ℕ)
    (hw : 0 < w) {m : Memory w} (hs : FlatAt m source (spelling f))
    (apart : dense+d*d*(n+1) ≤ totals ∨ totals+(n+1) ≤ dense) :
    let l := layout n d cap header source dense totals
    CubeLengths.StoredRows (l.finalImage (readings m)) dense (fun r j => readCode _ (f.2 r j)) := by
  intro l a b j
  let k := CubeLengths.entryOrder d (n+1) ((a,b),j)
  change l.finalImage (readings m) (l.dense+k.val) = _
  rw [l.finalEntry (readings m) k.isLt apart]
  have hu : upper d (n+1) k.val ↔ a ≤ b := by simpa only [k,Equiv.symm_apply_apply] using upper_iff k
  by_cases hab : a ≤ b
  · have h := hu.mpr hab
    have he := read_bits (row_bits hw hs k h)
    change (if upper d (n+1) k.val then _ else 0) = if a ≤ b then _ else _
    rw [ite_eq_left h, ite_eq_left hab]
    simpa only [l,layout,HeaderDecode.Layout.start,field,k,Equiv.symm_apply_apply] using he
  · change (if upper d (n+1) k.val then _ else 0) = if a ≤ b then _ else _
    rw [ite_eq_right (mt hu.mp hab),ite_eq_right hab]

/-- The columns built by the word program are the genuine sums over unordered
physical row declarations, counted once even on the diagonal. -/
theorem final_totals {f : Broadcast n d cap} (header source dense totals : ℕ)
    (hw : 0 < w) {m : Memory w} (hs : FlatAt m source (spelling f))
    (apart : dense+d*d*(n+1) ≤ totals ∨ totals+(n+1) ≤ dense) (j : Fin (n+1)) :
    let l := layout n d cap header source dense totals
    l.finalImage (readings m) (totals+j.val) = ∑ r, readCode _ (f.2 r j) := by
  intro l
  let z : CubeLengths.Layout := ⟨0,dense,l.entries,totals,n+1,0⟩
  have col := (final_rows header source dense totals hw hs apart).column_sum (l := z) rfl j
  change l.finalImage (readings m) (l.totals+j.val) = _
  rw [l.finalTotal (readings m) j.isLt,← col]
  apply Finset.sum_congr rfl
  intro k hk
  have lt : k*(n+1)+j.val < l.entries := by
    have h := Finset.mem_range.mp hk
    change k < d*d at h
    change k*(n+1)+j.val < (d*d)*(n+1)
    exact (Nat.add_lt_add_left j.isLt _).trans_le (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (n+1) h)
  exact (l.finalEntry (readings m) lt apart).symm

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderBroadcastRun
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open Physical RoutingISA VPVNP.BurstRAM TeamContraction.JointHeader

variable {n d cap w : ℕ}

/-- Execute the parser on the actual copied common header. The native test
accepts exactly the legal raw coordinate and entry values, and its concrete
memory image supplies the physical declaration arrays and their sums. -/
theorem program_from_copy (f : Broadcast n d cap) (geometry : List Bool) (claims : List (List Bool))
    (extra header saved dense totals : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w)
    (copied : FlatAt m saved (TeamContraction.JointHeader.padded
      (TeamContraction.JointHeader.spelling (geometry++spelling f) claims) extra)) :
    let source := saved+1+geometry.length
    let l := layout n d cap header source dense totals
    0 < w → HeaderDecode.Fits l w → HeaderDecode.AtFrame l (readings pub) (readings m) →
      (pub 0).val+63 < 2^w → header+12 < 2^w → totals+(n+1) ≤ 2^w →
      (dense+l.entries ≤ totals ∨ totals+(n+1) ≤ dense) →
      (header+5 < totals ∨ totals+(n+1) ≤ header+5) → d*d*cap < 2^w →
      TestRun pub mac HeaderDecode.program r m (HeaderDecode.cost l + HeaderTotals.cost (n+1) (d*d))
        (readCode (n+1) f.1 < n+1 ∧ ∀ pair j, readCode (cap+1) (f.2 pair j) < cap+1)
        (fun z => z.mem = l.finalImage (readings m) ∧ z.mem (header+5) = readCode (n+1) f.1 ∧
          CubeLengths.StoredRows z.mem dense (fun pair j => readCode (cap+1) (f.2 pair j)) ∧
          ∀ j : Fin (n+1), z.mem (totals+j.val) = ∑ pair, readCode (cap+1) (f.2 pair j)) := by
  intro source l hw fit atFrame primary head dst apart different sum
  have raw : FlatAt m source (spelling f) := from_common_header geometry claims extra copied
  apply (HeaderDecode.program_run (mac := mac) l r m fit atFrame primary head dst apart sum).mono le_rfl
    (valid_iff header source dense totals hw raw)
  intro z image
  rw [image]
  exact ⟨rfl,(l.finalCoordinate _ fit.different different).trans (read_bits (coordinate_bits hw raw)),
    final_rows header source dense totals hw raw apart,final_totals header source dense totals hw raw apart⟩

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionJointHeaderBoot
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP BurstRAM Routing RoutingISA RoutingISA.Pins ProcessorSlots

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

set_option maxRecDepth 3500 in
/-- Execute the packet startup on an arbitrary physical wire assignment carrying the common header. -/
theorem packet_header_runCommonWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (pin : Fin d → Bool)
    (L : WireLayout (R+1) r link) (bits : List Bool) (length : bits.length = L.header)
    (wire : Exterior R r link → Bool) (common : ∀ b, (L.exteriorEquiv wire).broadcast b = headerBits bits length)
    (ibase hbase starbase dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let ext := wire
    let loc := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u L.header dst
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame loc f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    (pub 0).val+112 ≤ dst → (A.dst+p.bits.length ≤ dst ∨ dst+L.header ≤ A.dst) →
    ∃ es t mt, Runs pub mac bootHeader s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w + f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧ BootHeaderState F f A p pub bits t mt := by
  intro G ext loc F f p initial scalar room advice extended off cap star frameBefore apart
  have hw : 0 < w := by
    by_contra! hz
    have h := extended.frameBound
    simp [show w = 0 by omega] at h
  obtain ⟨bs,b,mb,boot,bc,_,input,frame,extension,entry,ref,core⟩ :=
    jointPacket_run_coreWith physical P S pack link n e fit u pin ext ibase hbase starbase pub mac s f A
      scalar room advice extended off cap star
  obtain ⟨cs,z,mz,copy,cc,stable,stored,values⟩ :=
    native_copy L G u pin ext bits length common
      ibase hbase starbase dst pub mac b mb hw input frame.broadcast room
  change readings mz = f.copied (readings mb) L.header at stored
  have kept (addr : ℕ) (away : addr < dst ∨ dst+L.header ≤ addr) : mz addr = mb addr := by
    apply Fin.ext
    have value := congrFun stored addr
    change readings mz addr = (if dst ≤ addr ∧ addr-dst < L.header then _ else readings mb addr) at value
    change readings mz addr = readings mb addr
    simpa only [ite_eq_right (show ¬ (dst ≤ addr ∧ addr-dst < L.header) by omega)] using value
  have packetWord (addr : ℕ) (lo : A.dst ≤ addr) (hi : addr < A.dst+p.bits.length) :
      mz addr = mb addr := kept addr (by omega)
  have inputRoom : F.header.length ≤ (pub 0).val := by
    rw [F.header_length, scalar.input_extent]
    exact room.input
  have run : Runs pub mac bootHeader s initial (bs++cs) z mz := boot.seq copy
  refine ⟨_,_,_,run,(RAMBuckets.cost_append ..).trans_le (Nat.add_le_add bc cc),
    run.unsigned_events (by decide),?_,?_,?_,?_,?_,?_,flatAt_of_values hw mz dst bits values,stable⟩
  · intro j hj
    exact (kept j (.inl (by omega))).trans (input j hj)
  · apply frame.congr
    intro i hi
    exact congrArg Fin.val (kept ((pub 0).val+i) (.inl (by omega)))
  · intro i
    exact (kept ((pub 0).val+i.val) (.inl (by have := i.isLt; omega))).trans (core i)
  · intro i
    exact (kept ((pub 0).val+31+i.val) (.inl (by omega))).trans (extension i)
  · apply DiagonalTallyBits.words_congr mb mz A.dst w _ entry
    · intro v hv
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
      exact length_wordBits x
    · intro addr lo hi
      have bound : p.entry.length*w ≤ p.bits.length := by
        rw [p.bits_length,ReferencePacket.offset,Nat.mul_comm w (p.entry.length+81),Nat.add_mul]
        omega
      rw [List.length_map] at hi
      exact packetWord addr lo (hi.trans_le (Nat.add_le_add_left bound _))
  · intro i
    change mz (starbase+i.val) = _
    rw [packetWord _ (by omega) (by rw [p.bits_length]; omega)]
    exact ref i

end TeamContraction.JointHeader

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

-- OAI.Computability.BorderVNP.CubeISALocalRowImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally CubeHeaderInstall

/-- The shared-memory image of the actual secondary-header write and declaration decoding. -/
def headerImage (stat : Inputs) (n width saved : ℕ) (old : ℕ → ℕ) : ℕ → ℕ :=
  (stat.decoder saved).finalImage (stat.image n width old)

/-- Every address before the header or from the packet bank onward survives
both header phases. -/
theorem headerImage_outside (stat : Inputs) (n width saved : ℕ) (old : ℕ → ℕ)
    (x : ℕ) (outside : x < stat.header ∨ stat.packetBase ≤ x) :
    headerImage stat n width saved old x = old x := by
  let l := stat.decoder saved
  have cnt : l.entries = stat.entries := rfl
  have endBank : stat.packetBase = stat.header+13+2*stat.entries+stat.a := rfl
  have high : stat.header+13 ≤ stat.packetBase := by omega
  have dense : l.dense = stat.header+13+stat.entries := rfl
  have sums : l.totals = stat.header+13+2*stat.entries := rfl
  have ah : l.a = stat.a := rfl
  change l.finalImage _ x = old x
  rw [l.finalOutside _ (by change x ≠ stat.header+5; omega) (by omega) (by omega)]
  simp [Inputs.image,show ¬(stat.header ≤ x ∧ x < stat.header+13) by omega]

/-- Static secondary fields other than the decoded grouping coordinate retain
the exact contents written by the native initializer. -/
theorem headerImage_field (stat : Inputs) (n width saved : ℕ) (old : ℕ → ℕ)
    (k : ℕ) (hk : k < 13) (hk5 : k ≠ 5) :
    headerImage stat n width saved old (stat.header+k) = stat.value n width k := by
  let l := stat.decoder saved
  change l.finalImage _ _ = _
  rw [l.finalOutside _ (by change stat.header+k ≠ stat.header+5; omega)
    (.inl (by change stat.header+k < stat.header+13+stat.entries; omega))
    (.inl (by change stat.header+k < stat.header+13+2*stat.entries; omega))]
  simp [Inputs.image,hk]

/-- Compose the exact native power installation and the header return in their
actual order in the fixed public scheduling program. -/
def powerHeaderImage (a : CubeArena.Layout) (saved : ℕ) (old : ℕ → ℕ) :=
  headerImage a.header a.n (selectorWidth a.n a.K a.h) saved
    (CubePowers.image a.header.d a.powerBase (a.n+1) old)

/-- Every primary frame read, secondary header word and positional divisor of
local row setup is supplied by the two real installed images. The primary
metadata comes from the pinned physical frame before the power program. -/
theorem loaded_of_powerHeader (a : CubeArena.Layout) (pub : Arg → ℕ) (saved : ℕ) (old : ℕ → ℕ)
    (stat : a.header.Loaded pub old) (axes : a.header.a = a.n+1)
    (bc : frameField pub old 61 = a.h*a.b) (p62 : frameField pub old 62 = a.powerBase)
    (before : pub 0+112 ≤ a.header.header) :
    let l := rowLayout a.header a.b a.h a.powerBase
    let m := powerHeaderImage a saved old
    l.Loaded a.n pub m ∧ m a.header.header = a.header.header+13 ∧
      m (a.header.header+1) = a.header.header+13+a.header.entries := by
  intro l m
  let pw := CubePowers.image a.header.d a.powerBase (a.n+1) old
  have sep := arenaExtents a
  have ep : a.header.packetBase ≤ a.powerBase := by
    have := sep.1
    have := sep.2.1
    change a.packetEnd+8+a.h ≤ a.powerBase at this
    omega
  have hp : a.header.header+13 ≤ a.header.packetBase := by unfold Inputs.packetBase; omega
  have primary (k : ℕ) (hk : k < 112) : frameField pub m k = frameField pub old k := by
    change headerImage a.header a.n (selectorWidth a.n a.K a.h) saved pw (pub 0+k) = old (pub 0+k)
    rw [headerImage_outside _ _ _ _ _ _ (.inl (by omega))]
    simp only [pw,CubePowers.image,ite_eq_right (show ¬(a.powerBase ≤ pub 0+k ∧ pub 0+k-a.powerBase < a.n+1) by omega)]
  have field (k : ℕ) (hk : k < 13) (hk5 : k ≠ 5) :
      m (a.header.header+k) = a.header.value a.n (selectorWidth a.n a.K a.h) k :=
    headerImage_field _ _ _ _ _ _ hk hk5
  have power (j : ℕ) (hj : j ≤ a.n) : m (a.powerBase+j) = a.header.d^j := by
    change headerImage a.header a.n (selectorWidth a.n a.K a.h) saved pw (a.powerBase+j) = _
    rw [headerImage_outside _ _ _ _ _ _ (.inr (by omega))]
    simp [pw,CubePowers.image,hj]
  exact ⟨⟨(primary 59 (by decide)).trans stat.d,(primary 60 (by decide)).trans (stat.a.trans axes),
    (primary 61 (by decide)).trans bc,(primary 62 (by decide)).trans p62,
    (primary 63 (by decide)).trans stat.header,field 7 (by decide) (by decide),
    field 8 (by decide) (by decide),power⟩,field 0 (by decide) (by decide),field 1 (by decide) (by decide)⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowPublicBoot
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader

/-- The three consecutive native components of the public scheduling assembly
responsible for powers, static secondary fields, and the compact declaration. -/
def publicBoot (n selectorBits : ℕ) : Code := .seq CubePowers.install (prepare n selectorBits)

/-- The real power and declaration programs, starting from the addressed
primary metadata and the common broadcast. Their return directly satisfies
the physical row setup ABI and supplies the true advertised row words. -/
theorem publicBoot_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (a : CubeArena.Layout) (saved : ℕ)
    (geometry : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (decl : Broadcast a.n a.header.d a.header.cap) :
    let raw := padded (TeamContraction.JointHeader.spelling (geometry++DeclarationBits.spelling decl) claims) pad
    let stat := a.header
    let dyn := stat.decoder saved
    let layout := rowLayout stat a.b a.h a.powerBase
    let width := selectorWidth a.n a.K a.h
    stat.Loaded (readings pub) (readings m) → stat.a = a.n+1 → stat.profile = geometry.length →
      frameField (readings pub) (readings m) 61 = a.h*a.b → frameField (readings pub) (readings m) 62 = a.powerBase →
      frameField (readings pub) (readings m) 25 = saved → FlatAt m saved raw →
      (pub 0).val+112 ≤ stat.header → saved+raw.length ≤ stat.header → 0 < stat.d →
      a.stop < 2^w → stat.d^(a.n+1) < 2^w → stat.Fits w a.n width (pub 0).val →
      HeaderDecode.Fits dyn w → stat.d*stat.d*stat.cap < 2^w →
      TestRun pub mac (publicBoot a.n width) r m
        ((16+5*(a.n+1))+(stat.cost a.n width+(HeaderDecode.cost dyn + HeaderTotals.cost (a.n+1) (stat.d*stat.d))))
        (readCode (a.n+1) decl.1 < a.n+1 ∧ ∀ pair j, readCode (stat.cap+1) (decl.2 pair j) < stat.cap+1)
        (fun z => z.mem = powerHeaderImage a saved (readings m) ∧
          layout.Loaded a.n (readings pub) z.mem ∧ z.mem stat.header = stat.header+13 ∧
          z.mem (stat.header+1) = stat.header+13+stat.entries ∧ z.mem (stat.header+5) = readCode (a.n+1) decl.1 ∧
          CubeLengths.StoredRows z.mem dyn.dense (fun pair j => readCode _ (decl.2 pair j)) ∧
          ∀ j : Fin (a.n+1), z.mem (dyn.totals+j.val) = ∑ pair, readCode _ (decl.2 pair j)) := by
  intro raw stat dyn layout width loaded axes profile bc powerPtr savedPtr copy before endCopy alphabet endRoom labels fit room sumRoom
  let pw := CubePowers.image stat.d a.powerBase (a.n+1) (readings m)
  have ex := arenaExtents a
  have away : stat.header+13 ≤ a.powerBase := by
    have ep : a.packetEnd+8+a.h ≤ a.powerBase := ex.2.1
    have sb : stat.header+13 ≤ stat.packetBase := by dsimp [stat,Inputs.packetBase]; omega
    have := ex.1
    change stat.packetBase ≤ a.packetEnd at this
    omega
  have powerRoom := ex.2.2.trans_lt endRoom
  have pri (k : ℕ) (hk : k < 112) : frameField (readings pub) pw k = frameField (readings pub) (readings m) k := by
    change pw ((pub 0).val+k) = _
    simp [pw,CubePowers.image,frameField,readings,show ¬a.powerBase ≤ (pub 0).val+k by omega]
  have state : stat.Loaded (readings pub) pw :=
    ⟨(pri 63 (by decide)).trans loaded.header,(pri 59 (by decide)).trans loaded.d,
     (pri 60 (by decide)).trans loaded.a,(pri 109 (by decide)).trans loaded.blocks,
     (pri 110 (by decide)).trans loaded.profile,(pri 111 (by decide)).trans loaded.cap⟩
  have powers := CubePowers.install_run pub mac r m stat.d (a.n+1) a.powerBase loaded.d
    (loaded.a.trans axes) powerPtr alphabet (by change (pub 0).val+62 < 2^w; have := fit.primary; omega) powerRoom labels
  apply ((powers.asTest (by decide)).seq (fun t mt eq => ?_)).mono le_rfl (by simp only [true_and]; exact Iff.rfl) (fun _ h => h)
  change readings mt = pw at eq
  have statLoaded : stat.Loaded (readings pub) (readings mt) := eq ▸ state
  have start : frameField (readings pub) (readings mt) 25 = saved := eq ▸ ((pri 25 (by decide)).trans savedPtr)
  have ini := install_run pub mac t mt stat statLoaded fit
  apply ((ini.asTest (install_deterministic ..)).seq (fun u mu image => ?_)).mono le_rfl (by simp only [true_and]; exact Iff.rfl) (fun _ h => h)
  change readings mu = stat.image a.n width (readings mt) at image
  have frame : HeaderDecode.AtFrame dyn (readings pub) (readings mu) :=
    image ▸ stat.decoder_at a.n width saved (readings pub) (readings mt) statLoaded start before
  have actual : FlatAt mu saved raw := by
    intro j
    apply Fin.ext
    change readings mu (saved+j.val) = _
    rw [image,eq]
    have early : saved+j.val < stat.header := by have := j.isLt; omega
    simp only [Inputs.image,ite_eq_right (show ¬(stat.header ≤ saved+j.val ∧ saved+j.val < stat.header+13) by omega)]
    rw [show pw (saved+j.val) = readings m (saved+j.val) from by
      simp [pw,CubePowers.image,show ¬a.powerBase ≤ saved+j.val by omega]]
    exact congrArg Fin.val (copy j)
  have dynEq : DeclarationBits.layout a.n stat.d stat.cap stat.header (saved+1+geometry.length)
      dyn.dense dyn.totals = dyn := by
    simp [DeclarationBits.layout,dyn,Inputs.decoder,axes,profile]
  have hw : 0 < w := by by_contra! hz; have h := room.small; simp [Nat.eq_zero_of_le_zero hz] at h
  have hHead : stat.header+12 < 2^w := by
    have hb := fit.bank
    change stat.header+13+2*stat.entries+stat.a < _ at hb
    omega
  have roomTotals : dyn.totals+(a.n+1) ≤ 2^w := by rw [← axes]; exact fit.bank.le
  have disjoint : dyn.dense+dyn.entries ≤ dyn.totals := by
    change stat.header+13+stat.entries+stat.entries ≤ stat.header+13+2*stat.entries
    omega
  have dhead : dyn.header+5 < dyn.totals := by
    change stat.header+5 < stat.header+13+2*stat.entries
    omega
  have good := DeclarationBits.program_from_copy decl geometry claims pad stat.header saved dyn.dense dyn.totals
    pub mac u mu actual hw (dynEq ▸ room) (dynEq ▸ frame) (by have := fit.primary; omega)
    hHead roomTotals (.inl (dynEq ▸ disjoint)) (.inl dhead) sumRoom
  rw [dynEq] at good
  apply good.mono le_rfl Iff.rfl
  rintro z ⟨out,coord,rows,sums⟩
  have exMem : z.mem = powerHeaderImage a saved (readings m) := by
    rw [out,image,eq]
    rfl
  obtain ⟨operands,h0,h1⟩ := loaded_of_powerHeader a (readings pub) saved (readings m) loaded axes bc powerPtr before
  exact ⟨exMem,exMem ▸ operands,exMem ▸ h0,exMem ▸ h1,coord,rows,sums⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowPinnedBoot
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader TeamContraction.ProcessorSlots
open PackedHistoryCircuit

variable {w : ℕ} {pub : Arg → Word w} {f : BroadcastFrame} {ext : Fin 81 → Word w}
variable {bits : List Bool} {m : Memory w}

/-- The original boot state can be transported across writes outside its actual reads. -/
theorem BootPins.congr {m' : Memory w} (pins : BootPins pub f ext bits m)
    (fields : ∀ k ∈ [0,1,25], m' ((pub 0).val+k) = m ((pub 0).val+k))
    (extended : ∀ j : Fin 81, m' ((pub 0).val+31+j.val) = m ((pub 0).val+31+j.val))
    (copied : ∀ j : Fin bits.length, m' (f.dst+j.val) = m (f.dst+j.val)) : BootPins pub f ext bits m' :=
  ⟨(congrArg Fin.val (fields 0 (by simp))).trans pins.team,
    (congrArg Fin.val (fields 1 (by simp))).trans pins.teams,
    (congrArg Fin.val (fields 25 (by simp))).trans pins.saved,
    fun j => (extended j).trans (pins.extension j),fun j => (copied j).trans (pins.copy j)⟩

/-- Transport through a pass writing only above a common cutoff. -/
theorem BootPins.below {m' : Memory w} (pins : BootPins pub f ext bits m) {limit : ℕ}
    (frame : (pub 0).val+112 ≤ limit) (stream : f.dst+bits.length ≤ limit)
    (keep : ∀ a < limit, readings m' a = readings m a) : BootPins pub f ext bits m' := by
  apply pins.congr
  · intro k hk
    simp at hk
    exact Fin.ext (keep _ (by omega))
  · intro j
    exact Fin.ext (keep _ (by have := j.isLt; omega))
  · intro j
    exact Fin.ext (keep _ (by have := j.isLt; omega))

/-- Decode any native arena operand from its actual joint extension. Geometry and the
secondary-header bootstrap override disjoint fields in the same 81-word literal. -/
theorem BootPins.arenaOperand (a : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh profile gates outputs width off ell : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits m)
    {k value : ℕ} (field : a.operand k = some value) (fit : value < 2^w) :
    frameField (readings pub) (readings m) k = value := by
  have clean : 31 ≤ k ∧ k ≤ 111 ∧ k ∉ [96,97,98,99,100,101,104,105,106,107,108] ∧
      k ∉ [59,60,61,63,109,110,111] := by
    unfold CubeArena.Layout.operand at field
    split at field <;> simp_all
  let j : Fin 81 := ⟨k-31,by omega⟩
  have shift : j.val+31 = k := by dsimp [j]; omega
  have addr : (pub 0).val+31+j.val = (pub 0).val+k := by omega
  have h := pins.extension j
  unfold jointFields at h
  rw [GeometryAdvice.Allocation.fields_other _ _ _ _ _ _ _ _ j (shift ▸ clean.2.2.1),
      pinFields_other _ _ _ _ _ _ _ _ j (shift ▸ clean.2.2.2),addr] at h
  have lit : (a.extension old j).val = value := by
    simp only [CubeArena.Layout.extension,Nat.add_comm 31 j.val,shift,field,Option.elim_some]
    exact Nat.mod_eq_of_lt fit
  exact (congrArg Fin.val h).trans lit

/-- The team budget scalar in primary word 31 comes from the original reference
packet. All three overlays preserve that first extension word. -/
theorem BootPins.budgetWord (a : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh profile gates outputs width off ell : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits m) :
    frameField (readings pub) (readings m) 31 = (old 0).val := by
  have resident := pins.extension 0
  unfold jointFields at resident
  rw [GeometryAdvice.Allocation.fields_other _ _ _ _ _ _ _ _ 0 (by decide),
    pinFields_other _ _ _ _ _ _ _ _ 0 (by decide),a.extension_other old 0 rfl] at resident
  exact congrArg Fin.val resident

/-- All resident fields and the copied stream below the header survive native power
installation, the secondary header stores, compact decoding and column totals. -/
theorem BootPins.powerHeader {m' : Memory w} (a : CubeArena.Layout) (pins : BootPins pub f ext bits m)
    (image : readings m' = powerHeaderImage a f.dst (readings m))
    (frame : (pub 0).val+112 ≤ a.header.header) (stream : f.dst+bits.length ≤ a.header.header) :
    BootPins pub f ext bits m' := by
  have ex := arenaExtents a
  have low : a.header.header ≤ a.header.packetBase := by unfold Inputs.packetBase; omega
  have p : a.packetEnd+8+a.h ≤ a.powerBase := ex.2.1
  apply pins.below frame stream
  intro addr haddr
  rw [image]
  unfold powerHeaderImage
  rw [headerImage_outside _ _ _ _ _ _ (.inl haddr)]
  simp [CubePowers.image,show ¬a.powerBase ≤ addr by have := ex.1; omega]

/-- Exact row operands, dense claims, and directional totals resulting from a successful
power-table and declaration run, relative to its actual starting memory. -/
def DecodedRows (a : CubeArena.Layout) (pub : Arg → ℕ) (saved : ℕ)
    (decl : Broadcast a.n a.header.d a.header.cap) (before : ℕ → ℕ) (z : NatState) : Prop :=
  let stat := a.header
  let dyn := stat.decoder saved
  z.mem = powerHeaderImage a saved before ∧ (rowLayout stat a.b a.h a.powerBase).Loaded a.n pub z.mem ∧
    z.mem stat.header = stat.header+13 ∧ z.mem (stat.header+1) = stat.header+13+stat.entries ∧
    z.mem (stat.header+5) = readCode (a.n+1) decl.1 ∧
    CubeLengths.StoredRows z.mem dyn.dense (fun pair j => readCode _ (decl.2 pair j)) ∧
    ∀ j : Fin (a.n+1), z.mem (dyn.totals+j.val) = ∑ pair, readCode _ (decl.2 pair j)

/-- Recover the public boot's frame and broadcast from the actual overlaid literal,
including the separately allocated power pointer in field 62. -/
theorem publicBoot_pinned (a : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh gates outputs width off ell : ℕ) (mac : TeamOpcode.Macros w 8) (r : Bank w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap) :
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    BootPins pub f (jointFields (a.extension old) fresh G.length gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw m →
    a.header = physical → (pub 0).val+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
    0 < a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
    TestRun pub mac (publicBoot a.n (selectorWidth a.n a.K a.h)) r m (publicBootCost a f.dst)
      (declarationInRange decl) (DecodedRows a (readings pub) f.dst decl (readings m)) := by
  intro raw physical pins eq frame stream alphabet blocks stride endRoom
  have axes : a.header.a = a.n+1 := congrArg Inputs.a eq
  have prof : a.header.profile = G.length := congrArg Inputs.profile eq
  have fit := staticFits_of_arena a w (pub 0).val frame alphabet stride endRoom
  have room := decoderFits_of_copy a.header w a.n (selectorWidth a.n a.K a.h) (pub 0).val f.dst
    G claims pad decl axes prof stream fit
  obtain ⟨block,labels⟩ := bootScalars_of_arena a w alphabet blocks endRoom
  have sumRoom := columnSum_room a w endRoom
  have geoFit : physical.Fits w a.n (selectorWidth a.n a.K a.h) (pub 0).val := eq ▸ fit
  have plen : G.length ≤ raw.length := by
    simp only [raw,TeamContraction.JointHeader.padded,TeamContraction.JointHeader.spelling,List.length_append,List.length_cons,List.length_replicate]; omega
  have bank : a.header.header < 2^w := by
    have b := fit.bank
    unfold Inputs.packetBase at b
    omega
  obtain ⟨loaded,bc⟩ := resident_inputs pub m (a.extension old) fresh G.length gates outputs width off ell
    a.header.d a.n a.header.blocks a.b a.h a.s pins.extension geoFit (by omega) block
  have powerFit : a.powerBase < 2^w := by have := (arenaExtents a).2.2; omega
  exact publicBoot_run pub mac r m a f.dst G claims pad decl (eq ▸ loaded) axes prof bc
    (pins.arenaOperand a old fresh G.length gates outputs width off ell rfl powerFit)
    pins.saved pins.copy frame stream alphabet endRoom labels fit room sumRoom

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamOwnedScheduledWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeHeaderInstall TeamContraction.ProcessorSlots

/-- Addresses below the weight array precede each of the three arrays written
by the native group schedule. -/
theorem Layout.schedule_before (a : Layout) {wl : GroupWeights.Layout} {tl : TeamNative.Layout}
    {before after : ℕ → ℕ} (run : GroupWeights.ScheduleResult wl tl before after)
    (weights : wl.weights = a.groupWeights) (totals : tl.totals = a.teamTotals)
    (owners : tl.owners = a.ownerBase) {x : ℕ} (hx : x < a.groupWeights) : after x = before x := by
  have ht : a.groupWeights ≤ a.teamTotals := Nat.le_add_right ..
  have ho : a.teamTotals ≤ a.ownerBase := Nat.le_add_right ..
  apply run.other
  · intro k _; rw [weights]; omega
  · intro k; rw [totals]; omega
  · intro k _; rw [owners]; omega

theorem primary_image (a : Layout) (saved : ℕ) (orig : ℕ → ℕ) {x : ℕ}
    (hx : x < a.header.header) : powerHeaderImage a saved orig x = orig x := by
  have ex := arenaExtents a
  have hp : a.header.header ≤ a.header.packetBase := by unfold Inputs.packetBase; omega
  have bank : a.header.packetBase ≤ a.packetEnd := ex.1
  have power : a.packetEnd+8+a.h ≤ a.powerBase := ex.2.1
  unfold powerHeaderImage
  rw [headerImage_outside _ _ _ _ _ _ (.inl hx)]
  simp [CubePowers.image,show ¬ a.powerBase ≤ x by omega]

/-- The exact native boot postcondition and the subsequent minimum and group
schedule returns supply every word needed by the team scanner. Rows and coordinate
are the actual raw broadcast readings, even before identifying a passing tuple. -/
theorem Layout.scannerWords_of_schedule {w : ℕ} (a : Layout) (pub : Arg → Word w)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    {bits : List Bool} {orig : Memory w}
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits orig)
    (decl : Broadcast a.n a.header.d a.header.cap)
    {bootRegs : Bank w} {bootMem : Memory w}
    (decoded : DecodedRows a (readings pub) f.dst decl (readings orig) (.ofWords bootRegs bootMem))
    {mac : TeamOpcode.Macros w 8} {es minRegs minMem}
    (minimum : Runs pub mac CubeLengths.minimum bootRegs bootMem es minRegs minMem)
    (wl : GroupWeights.Layout) (tl : TeamNative.Layout) {final : ℕ → ℕ}
    (scheduled : GroupWeights.ScheduleResult wl tl (readings minMem) final)
    (groups : wl.groups = a.header.d) (weights : wl.weights = a.groupWeights)
    (totals : tl.totals = a.teamTotals) (owners : tl.owners = a.ownerBase)
    (axes : a.header.a = a.n+1) (primary : (pub 0).val+112 ≤ a.header.header)
    (positive : 0 < a.header.d) (stopFit : a.stop < 2^w) (labelsFit : a.alphabet < 2^w) :
    a.ScannerWords (readings pub 0) f.team (readCode (a.n+1) decl.1)
      (fun g => (TeamNative.owner tl.r (wl.weight (readings minMem)) g.val).val) (readings pub) final
      (fun p j => readCode (a.header.cap+1) (decl.2 p j)) := by
  have same : minMem = bootMem := minimum.memory_eq_of_storeFree (by decide)
  subst minMem
  obtain ⟨image,loaded,actual,claimed,axis,rows,_⟩ := decoded
  change readings bootMem = powerHeaderImage a f.dst (readings orig) at image
  have keep (x : ℕ) (hx : x < a.groupWeights) : final x = readings bootMem x :=
    a.schedule_before scheduled weights totals owners hx
  have dec := a.declaration_before_schedule axes
  have denseEnd : a.header.header+13+a.header.entries+a.header.d*a.header.d*(a.n+1) ≤ a.groupWeights :=
    dec.trans (min_le_left ..)
  have primaryKeep (k : ℕ) (hk : k < 112) : final ((pub 0).val+k) = readings bootMem ((pub 0).val+k) :=
    keep _ (by omega)
  have fieldKeep (k : ℕ) (hk : k < 13) : final (a.header.header+k) = readings bootMem (a.header.header+k) :=
    keep _ (by omega)
  have prim (k : ℕ) (hk : k < 112) : final ((pub 0).val+k) = readings orig ((pub 0).val+k) := by
    rw [primaryKeep k hk,image]
    exact primary_image _ _ _ (by omega)
  obtain ⟨_,single,vertex,publicLe,cell,stop⟩ := a.separated
  have vpub : a.vertexBase ≤ a.publicBase := Nat.le_add_right ..
  have views : a.pairBase ≤ a.stop := (Nat.le_add_right ..).trans (cell ▸ stop)
  have own : a.ownerBase ≤ a.pairBase := (Nat.le_add_right ..).trans a.source_order.2.2
  have strideBound : a.pairStride ≤ a.stop := by
    have lo := Nat.le_mul_of_pos_right a.pairStride (pow_pos positive 2)
    exact lo.trans ((Nat.le_add_left ..).trans a.orderedViews_before_tables)
  have pinned (k v : ℕ) (hk : k < 112) (operand : a.operand k = some v) (fits : v < 2^w) :
      final ((pub 0).val+k) = v := (prim k hk).trans
    (pins.arenaOperand a old fresh profile gates outputs width off ell operand fits)
  have setup : (rowLayout a.header a.b a.h a.powerBase).Loaded a.n (readings pub) final :=
    ⟨(primaryKeep 59 (by decide)).trans loaded.d,(primaryKeep 60 (by decide)).trans loaded.axes,
      (primaryKeep 61 (by decide)).trans loaded.bc,(primaryKeep 62 (by decide)).trans loaded.power,
      (primaryKeep 63 (by decide)).trans loaded.header,(fieldKeep 7 (by decide)).trans loaded.blocks,
      (fieldKeep 8 (by decide)).trans loaded.bank,fun j hj => (keep (a.powerBase+j) (by
        change a.powerBase+j < a.powerBase+(a.n+1); omega)).trans (loaded.powers j hj)⟩
  have static : readings bootMem (a.header.header+6) = a.rowSelectorBits := by
    rw [image,powerHeaderImage,headerImage_field _ _ _ _ _ _ (by decide) (by decide)]
    rfl
  refine ⟨rfl,setup,(fieldKeep 0 (by decide)).trans actual,(fieldKeep 1 (by decide)).trans claimed,?_,
    (prim 0 (by decide)).trans pins.team,pinned 56 _ (by decide) rfl labelsFit,
    pinned 77 _ (by decide) rfl (own.trans_lt (views.trans_lt stopFit)),
    pinned 78 _ (by decide) rfl ((vpub.trans publicLe).trans_lt (views.trans_lt stopFit)),
    pinned 85 _ (by decide) rfl (views.trans_lt stopFit),pinned 86 _ (by decide) rfl (strideBound.trans_lt stopFit),
    pinned 88 _ (by decide) rfl ((single.trans (vpub.trans publicLe)).trans_lt (views.trans_lt stopFit)),
    (fieldKeep 5 (by decide)).trans axis,(fieldKeep 6 (by decide)).trans static,?_⟩
  · intro x y j
    let k := (CubeLengths.entryOrder a.header.d (a.n+1) ((x,y),j)).val
    have hk : k < a.header.d*a.header.d*(a.n+1) := (CubeLengths.entryOrder _ _ ((x,y),j)).isLt
    exact (keep (a.header.header+13+a.header.entries+k) (by omega)).trans (rows x y j)
  · intro g
    rw [← owners]
    exact scheduled.owners g.val (g.isLt.trans_le groups.ge)

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowLabelBoot
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader

/-- The secondary header and its dense claims precede the public label scratch. -/
theorem header_le_publicBase (a : CubeArena.Layout) : a.header.header ≤ a.publicBase := by
  have bank : a.header.header ≤ a.header.packetBase := by unfold Inputs.packetBase; omega
  have endBank := (arenaExtents a).1
  have single : a.packetEnd+8+a.h = a.singleBank := rfl
  have bounds := a.separated
  omega

/-- Every returning label-and-interval trace preserves the low memory. In
particular the actual geometric cell count in frame word eleven survives. -/
theorem labelPrefix_preserved {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    {r out : Bank w} {m result : Memory w} {es : List (TeamRAM.Event w)}
    (fit : LabelPrefixFits (pub 0).val w (readings m))
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r m es out result) :
    (∀ x < readings m ((pub 0).val+48), readings result x = readings m x) ∧
      readings result ((pub 0).val+11) = readings m ((pub 0).val+11) := by
  obtain ⟨_,_,_,actual,_,keep⟩ := labelPrefix_run pub mac r m fit
  obtain ⟨_,rfl,rfl⟩ := run.unique_of_deterministic (by decide) actual
  have start := fit.frame
  exact ⟨keep,keep _ (by omega)⟩

/-- Execute the label and directed-width programs and continue with the actual
power table and dense declaration. Every successful path sees the same selected
label memory and every rejected declaration has no such continuation. -/
theorem labelBoot_pinned {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ)
    (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap) :
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s
    let labelPass : Code := .seq LabelIndex.directoryProgram NativeIntervals.prepare
    let labelTicks := labelPrefixCost (pub 0).val (readings m)
    BootPins pub f ext raw m → a.header = physical →
    (pub 0).val+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
    0 < a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
    LabelPrefixFits (pub 0).val w (readings m) →
    ∃ tr mid selected, Runs pub mac labelPass r m tr mid selected ∧ traceCost tr ≤ labelTicks ∧
      (∀ x < a.publicBase, readings selected x = readings m x) ∧ BootPins pub f ext raw selected ∧
      TestRun pub mac (.block [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
        install a.n (selectorWidth a.n a.K a.h),HeaderDecode.program]) r m
        (labelTicks+publicBootCost a f.dst) (declarationInRange decl)
        (DecodedRows a (readings pub) f.dst decl (readings selected)) := by
  intro raw physical ext labelPass labelTicks pins eq frame stream alphabet blocks stride high fit
  have bounds := a.separated
  have pubRoom : a.publicBase < 2^w := by omega
  have lab : readings m ((pub 0).val+48) = a.publicBase :=
    pins.arenaOperand a old fresh G.length gates outputs width off ell rfl pubRoom
  obtain ⟨es,t,mt,prefixRun,clock,kept⟩ := labelPrefix_run pub mac r m fit
  have low (x : ℕ) (hx : x < a.publicBase) : readings mt x = readings m x := kept x (lab ▸ hx)
  have start := header_le_publicBase a
  have middle := pins.below (frame.trans start) (stream.trans start) low
  have boot := publicBoot_pinned a old fresh gates outputs width off ell mac t G claims pad decl
    middle eq frame stream alphabet blocks stride high
  refine ⟨es,t,mt,prefixRun,clock,low,middle,⟨?_,?_⟩⟩
  · intro valid
    obtain ⟨fs,u,mu,execute,ticks,rows⟩ := boot.complete valid
    exact ⟨es++fs,u,mu,OAI.Computability.BorderVNP.RoutingISA.seq_assoc.mpr (prefixRun.seq execute),
      (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add clock ticks),rows⟩
  · intro fs u mu execute
    have joined : Runs pub mac (.seq labelPass (publicBoot a.n (selectorWidth a.n a.K a.h))) r m fs u mu :=
      OAI.Computability.BorderVNP.RoutingISA.seq_assoc.mp execute
    cases joined with
    | atom ha _ _ => cases ha
    | seq rp rb =>
      obtain ⟨_,rfl,rfl⟩ := rp.unique_of_deterministic (show labelPass.deterministic=true by decide) prefixRun
      exact boot.sound rb

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamOwnedCheckedWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM

/-- From an actual checked frame, the native schedule returns precisely when
the loads it computes meet the per-team and aggregate limits. -/
theorem checked_test_of_frame {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (wl : Layout) (tl : TeamNative.Layout) (X : ℕ)
    (base : readings pub 0 = wl.frame) (frame : CheckedFrame wl tl (readings m) w X)
    (sumFits : ∑ k ∈ Finset.range wl.groups, wl.weight (readings m) k < 2^w) :
    let budget : TeamBudget.Layout := ⟨tl.r+1,X,tl.totals⟩
    TestRun pub mac checkedSchedule r m
      (ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(tl.r+1)*(TeamBudget.row.slots+1)+1))
      ((∀ j, TeamNative.loads tl.r (wl.weight (readings m)) wl.groups j ≤ budget.teamLimit) ∧
        (∑ k ∈ Finset.range wl.groups, wl.weight (readings m) k) ≤ budget.totalLimit)
      (fun z => ScheduleResult wl tl (readings m) z.mem) := by
  intro budget
  have scheduled := run_schedule pub mac wl tl r m base frame.fields frame.setup frame.fits frame.allocated
    frame.frameFit frame.frame frame.groups frame.weights frame.keepAssign sumFits
  exact checked_test pub mac wl tl r m X scheduled budget rfl
    (base ▸ frame.budgetFields) (base ▸ frame.budgetFits) (base ▸ frame.keepBudget)

end Cube.GroupWeights

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical LocalRow CubeHeaderInstall TeamContraction.ProcessorSlots

/-- Every returning checked schedule produces its real greedy owner array and all
scanner words for this team. Conversely, meeting the two native capacity limits
gives an execution with these same outputs at the indicated clock bound. -/
theorem Layout.checkedScanner_test {w : ℕ} (a : Layout) (pub : Arg → Word w)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    {bits : List Bool} {orig : Memory w}
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits orig)
    (decl : Broadcast a.n a.header.d a.header.cap)
    {bootRegs : Bank w} {bootMem : Memory w}
    (decoded : DecodedRows a (readings pub) f.dst decl (readings orig) (.ofWords bootRegs bootMem))
    {mac : TeamOpcode.Macros w 8} {es minRegs minMem}
    (minimum : Runs pub mac CubeLengths.minimum bootRegs bootMem es minRegs minMem)
    (wl : GroupWeights.Layout) (tl : TeamNative.Layout) (X : ℕ)
    (base : readings pub 0 = wl.frame) (frame : GroupWeights.CheckedFrame wl tl (readings minMem) w X)
    (sumFits : ∑ k ∈ Finset.range wl.groups, wl.weight (readings minMem) k < 2^w)
    (groups : wl.groups = a.header.d) (weights : wl.weights = a.groupWeights)
    (totals : tl.totals = a.teamTotals) (owners : tl.owners = a.ownerBase)
    (axes : a.header.a = a.n+1) (primary : (pub 0).val+112 ≤ a.header.header)
    (positive : 0 < a.header.d) (stopFit : a.stop < 2^w) (labelsFit : a.alphabet < 2^w) :
    let budget : TeamBudget.Layout := ⟨tl.r+1,X,tl.totals⟩
    TestRun pub mac GroupWeights.checkedSchedule minRegs minMem
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(tl.r+1)*(TeamBudget.row.slots+1)+1))
      ((∀ j, TeamNative.loads tl.r (wl.weight (readings minMem)) wl.groups j ≤ budget.teamLimit) ∧
        (∑ k ∈ Finset.range wl.groups, wl.weight (readings minMem) k) ≤ budget.totalLimit)
      (fun z => GroupWeights.ScheduleResult wl tl (readings minMem) z.mem ∧
        a.ScannerWords (readings pub 0) f.team (readCode (a.n+1) decl.1)
          (fun g => (TeamNative.owner tl.r (wl.weight (readings minMem)) g.val).val)
          (readings pub) z.mem (fun p j => readCode (a.header.cap+1) (decl.2 p j))) := by
  intro budget
  apply (GroupWeights.checked_test_of_frame pub mac minRegs minMem wl tl X base frame sumFits).mono le_rfl Iff.rfl
  exact fun z hz => ⟨hz,a.scannerWords_of_schedule pub f old fresh profile gates outputs width off ell
    pins decl decoded minimum wl tl hz groups weights totals owners axes primary positive stopFit labelsFit⟩

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowBootMinimum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally CubeHeaderInstall

/-- All six words addressed by the minimum verifier, including the raw chosen coordinate. -/
theorem DecodedRows.minimumLayout (a : CubeArena.Layout) (p : Arg → ℕ) (saved : ℕ)
    (decl : Broadcast a.n a.header.d a.header.cap) (before : ℕ → ℕ) (z : NatState)
    (decoded : DecodedRows a p saved decl before z) (axes : a.header.a = a.n+1) :
    CubeLengths.layout p z.mem =
      ⟨a.header.header+13,a.header.header+13+a.header.entries,a.header.entries,
       a.header.header+13+2*a.header.entries,a.n+1,readCode (a.n+1) decl.1⟩ := by
  obtain ⟨image,loaded,actual,claimed,index,_⟩ := decoded
  have entry (j : ℕ) (hj : j < 13) (hk : j ≠ 5) :
      z.mem (a.header.header+j) = a.header.value a.n (selectorWidth a.n a.K a.h) j := by
    rw [image,powerHeaderImage,headerImage_field _ _ _ _ _ _ hj hk]
  have header : frameField p z.mem 63 = a.header.header := loaded.header
  simp only [CubeLengths.layout,header,Nat.add_zero]
  rw [actual,claimed,entry 2 (by decide) (by decide),
    entry 3 (by decide) (by decide),entry 4 (by decide) (by decide),index]
  simp only [Inputs.value,axes]

/-- The sixth instruction of public scheduling tests precisely the claimed first
minimum, preserving the entire decoded declaration and all addresses. -/
theorem DecodedRows.minimum_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (a : CubeArena.Layout) (saved : ℕ) (decl : Broadcast a.n a.header.d a.header.cap)
    (before : ℕ → ℕ) (r : Bank w) (m : Memory w)
    (decoded : DecodedRows a (readings pub) saved decl before (.ofWords r m))
    (axes : a.header.a = a.n+1) (primary : (pub 0).val+112 ≤ a.header.header) (room : a.stop < 2^w) :
    TestRun pub mac CubeLengths.minimum r m (minimumCost a.n) (declaredMinimum decl)
      (CubeLengths.Kept (readings r) (readings m)) := by
  let l := CubeLengths.layout (readings pub) (readings m)
  have fields : l = _ := decoded.minimumLayout a (readings pub) saved decl before _ axes
  have dim : l.coordinates = a.n+1 := congrArg CubeLengths.Layout.coordinates fields
  have sums : l.totals = (a.header.decoder saved).totals := congrArg CubeLengths.Layout.totals fields
  have choose : l.chosen = readCode (a.n+1) decl.1 := congrArg CubeLengths.Layout.chosen fields
  have bank := (arenaExtents a).1
  have tail := (arenaExtents a).2.1
  have stop := (arenaExtents a).2.2
  change a.packetEnd+8+a.h ≤ a.powerBase at tail
  change a.header.header+13+2*a.header.entries+a.header.a ≤ a.packetEnd at bank
  have head : frameField (readings pub) (readings m) 63 = a.header.header := decoded.2.1.header
  have fit : CubeLengths.Fits w (readings pub) (readings m) := by
    refine ⟨by change (pub 0).val+63 < _; omega,by rw [head]; omega,?_,?_,?_⟩
    · change l.actual+l.entries ≤ _
      rw [fields]; dsimp only; omega
    · change l.claimed+l.entries ≤ _
      rw [fields]; dsimp only; omega
    · change l.totals+l.coordinates ≤ _
      rw [fields]; dsimp only; omega
  have actual : (fun j : Fin (a.n+1) => readings m (l.totals+j.val)) =
      fun j => ∑ p, readCode (a.header.cap+1) (decl.2 p j) := by
    funext j
    rw [sums]
    exact decoded.2.2.2.2.2.2 j
  apply (CubeLengths.minimum_run (mac := mac) r m fit).mono
  · change _+l.coordinates*_+2 ≤ _
    rw [dim]
    exact le_rfl
  · change CubeLengths.Least l _ ↔ _
    rw [CubeLengths.least_iff_first _ _ dim,choose,actual]
    rfl
  · exact fun _ h => h

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowGroupFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally CubeHeaderInstall

/-- The three real frame loads see the installed cube dimensions, selected coordinate and power,
physical address literals, initial team count and exterior-budget word. The cell count is the
value published by the geometry prefix, preserved through its label and declaration passes. -/
theorem groupFields_of_decoded {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    (bits : List Bool) (selected m : Memory w) (regs : Bank w)
    (decl : Broadcast a.n a.header.d a.header.cap) (r X : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits selected)
    (decoded : DecodedRows a (readings pub) f.dst decl (readings selected) (.ofWords regs m))
    (axis : readCode (a.n+1) decl.1 < a.n+1) (base : (pub 0).val+112 ≤ a.header.header)
    (extent : f.dst+bits.length ≤ a.header.header) (count : readings selected ((pub 0).val+11) = a.cells)
    (teams : f.teams = r+1) (budget : (old 0).val = X) (high : a.stop < 2^w) :
    let frame := (pub 0).val
    let l := weightLayout a frame (readCode (a.n+1) decl.1)
    let t := teamLayout a r
    l.Fields (readings m) ∧ t.Frame frame (readings m) ∧
      (⟨r+1,X,a.teamTotals⟩ : TeamBudget.Layout).Fields frame (readings m) := by
  intro frame l t
  obtain ⟨image,loaded,_,claimed,chosen,_,_⟩ := decoded
  change readings m = powerHeaderImage a f.dst (readings selected) at image
  have atBoot := pins.powerHeader a image base extent
  have order := OAI.Computability.BorderVNP.RoutingISA.LocalRow.label_arena_order a
  have source := a.source_order
  have apart := a.separated
  have group : a.groupWeights ≤ a.teamTotals ∧ a.teamTotals ≤ a.ownerBase := ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
  have numeric (k v : ℕ) (hk : a.operand k = some v) (hv : v ≤ a.stop) : readings m (frame+k) = v :=
    atBoot.arenaOperand a old fresh profile gates outputs width off ell hk (hv.trans_lt high)
  have pubBase := numeric 48 a.publicBase rfl (by omega)
  have demand := numeric 51 a.demands rfl (by omega)
  have alphabet := numeric 56 a.alphabet rfl (by omega)
  have weights := numeric 75 a.groupWeights rfl (by omega)
  have totals := numeric 76 a.teamTotals rfl (by omega)
  have owners := numeric 77 a.ownerBase rfl (by omega)
  have size : readings m (frame+11) = a.cells := by
    rw [image]
    unfold powerHeaderImage
    rw [headerImage_outside _ _ _ _ _ _ (.inl (show frame+11 < a.header.header by dsimp only [frame]; omega))]
    simp only [CubePowers.image,show ¬ a.powerBase ≤ frame+11 by dsimp only [frame]; omega,false_and,ite_false]
    exact count
  have num := numeric 74 a.header.d rfl (by have := source.2.2; omega)
  have rows : readings m (a.header.header+6) = a.header.volume a.n (selectorWidth a.n a.K a.h) := by
    rw [image,powerHeaderImage,headerImage_field _ _ _ _ _ _ (by decide) (by decide)]
    rfl
  have nr : readings m (frame+1) = r+1 := atBoot.teams.trans teams
  exact ⟨⟨loaded.d,loaded.axes,loaded.header,weights,size,pubBase,demand,loaded.power,alphabet,
    loaded.bc,chosen,claimed,rows,loaded.blocks,loaded.powers _ (Nat.le_of_lt_succ axis)⟩,
    ⟨nr,num,weights,totals,owners⟩,⟨nr,(atBoot.budgetWord a old fresh profile gates outputs width off ell).trans budget,totals⟩⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamOwnedGroupImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open GroupWeights CubeHeaderInstall TeamContraction.JointHeader

/-- The packed label table and incoming demand array precede the powers.
The power and header writes consequently retain both chooser outputs. -/
theorem arena_label_arrays (a : CubeArena.Layout) : a.header.packetBase ≤ a.publicBase ∧
    a.publicBase+a.cells ≤ a.powerBase ∧ a.publicBase ≤ a.demands ∧
    a.demands+a.cells ≤ a.widthBase ∧ a.widthBase ≤ a.powerBase := by
  have s := a.separated
  have e : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  simp only [CubeArena.Layout.powerBase,CubeArena.Layout.ordinalBase,CubeArena.Layout.widthBase,
    CubeArena.Layout.dataMean,CubeArena.Layout.cableMean,CubeArena.Layout.demands,CubeArena.Layout.nodes,
    CubeArena.Layout.heads,CubeArena.Layout.publicBase,CubeArena.Layout.vertexBase,CubeArena.Layout.singleBank] at *
  omega

/-- The addressed winning cell codes and incoming widths in the seven-stage
prefix input equal the actual native chooser's mathematical outputs. -/
theorem directoryImage_pinned {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (f : BroadcastFrame) (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    {bits : List Bool} (r : Bank w) (m : Memory w) {es mid selected}
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits m)
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r m es mid selected)
    (fitted : LabelPrefixFits (pub 0).val w (readings m)) (endRoom : a.stop < 2^w) (labelFit : a.alphabet < 2^w)
    (cells : readings m ((pub 0).val+11) = a.cells) :
    let dir := LabelIndex.layout (pub 0).val (readings m)
    let input := powerHeaderImage a f.dst (readings selected)
    a.cells = dir.cells ∧ a.demands = dir.data ∧
      DirectoryWords dir (readings m) fitted.endpoints (a.alphabet-1) a.publicBase input := by
  intro dir input
  have ar := arena_label_arrays a
  have pe := (arenaExtents a).2.2
  have lim : a.powerBase < 2^w := by omega
  have p48 := pins.arenaOperand a old fresh profile gates outputs width off ell (k := 48) rfl (by omega : a.publicBase < 2^w)
  have p51 := pins.arenaOperand a old fresh profile gates outputs width off ell (k := 51) rfl (by omega : a.demands < 2^w)
  have p56 := pins.arenaOperand a old fresh profile gates outputs width off ell (k := 56) rfl labelFit
  have p57 := pins.arenaOperand a old fresh profile gates outputs width off ell (k := 57) rfl (by omega : a.widthBase < 2^w)
  have ed : dir.data = a.demands := p51
  have ec : dir.cells = a.cells := cells
  have ez : dir.labels = a.alphabet := p56
  change readings m ((pub 0).val+48) = a.publicBase at p48
  change readings m ((pub 0).val+57) = a.widthBase at p57
  have fromLabel := labelDirectoryWords_of_run pub mac r m run fitted (by change dir.data+dir.cells ≤ _; rw [ed,ec,p57]; exact ar.2.2.2.1)
  change DirectoryWords dir (readings m) fitted.endpoints (dir.labels-1) (readings m ((pub 0).val+48)) (readings selected) at fromLabel
  rw [ez,p48] at fromLabel
  have keep (x : ℕ) (after : a.publicBase ≤ x) (before : x < a.powerBase) : input x = readings selected x := by
    change headerImage a.header a.n _ _ (CubePowers.image a.header.d a.powerBase (a.n+1) (readings selected)) x = _
    rw [headerImage_outside _ _ _ _ _ _ (.inr (ar.1.trans after))]
    simp [CubePowers.image,show ¬ a.powerBase ≤ x by omega]
  refine ⟨ec.symm,ed.symm,fromLabel.congr (fun j => ?_) (fun j => ?_)⟩
  · have hj := j.isLt
    exact keep _ (by omega) (by omega)
  · have hj := j.isLt
    exact keep _ (by omega) (by omega)

/-- Real public label and interval execution and genuine native declaration
decoding furnish the complete histogram input image for the actual cells and
every seven-word delivery. -/
theorem groupImage_pinned {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (f : BroadcastFrame) (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    {bits : List Bool} (r : Bank w) (m : Memory w) {es mid selected}
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits m)
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r m es mid selected)
    (fitted : LabelPrefixFits (pub 0).val w (readings m)) (endRoom : a.stop < 2^w) (labelFit : a.alphabet < 2^w)
    (cells : readings m ((pub 0).val+11) = a.cells) (positive : 0 < a.header.d) (i : Fin (a.n+1))
    (decl : Broadcast a.n a.header.d a.header.cap) (z : NatState)
    (decoded : DecodedRows a (readings pub) f.dst decl (readings selected) z) :
    let dir := LabelIndex.layout (pub 0).val (readings m)
    let wl := weightLayout a (pub 0).val i.val
    let D : LengthDeclaration a.n a.header.d := (i,fun p j => readCode (a.header.cap+1) (decl.2 p j))
    let label := directoryLabel (l := wl) (dir := dir) (before := readings m) cells.symm positive fitted.endpoints a.n
    let recv := directoryRecv (l := wl) (dir := dir) (before := readings m) cells.symm fitted.endpoints
    let widthAt := fun j : Fin dir.deliveryCount => (LabelIndex.deliveryAt dir (readings m) j.val).2
    PhysicalImage wl (powerHeaderImage a f.dst (readings selected)) a.header.blocks a.b a.K a.h D label recv widthAt := by
  intro dir wl D label recv widthAt
  obtain ⟨ec,ed,words⟩ := directoryImage_pinned pub mac f a old fresh profile gates outputs width off ell r m pins run fitted
    endRoom labelFit cells
  have stored : CubeLengths.StoredRows (powerHeaderImage a f.dst (readings selected)) wl.rows D.2 :=
    decoded.1 ▸ decoded.2.2.2.2.2.1
  apply DirectoryWords.toPhysicalImage (l := wl) (dir := dir) (before := readings m) (ep := fitted.endpoints) (n := a.n) (blocks := a.header.blocks) (b := a.b) (K := a.K) (h := a.h) D positive ec ed words rfl rfl stored
  · exact a.rowSelectorBits_eq
  · rfl
  · rfl
  · rfl

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowGroupCheckedFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally CubeHeaderInstall
open TeamContraction.JointHeader Finset

/-- The computed histogram, greedy team assignment and capacity guard all start
from the physical header and the fixed arena. The word bounds concern the real
aggregate histogram and exterior volume. -/
theorem checkedFrame_of_decoded {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    (bits : List Bool) (selected m : Memory w) (regs : Bank w)
    (decl : Broadcast a.n a.header.d a.header.cap) (r X : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits selected)
    (decoded : DecodedRows a (readings pub) f.dst decl (readings selected) (.ofWords regs m))
    (axis : readCode (a.n+1) decl.1 < a.n+1) (axes : a.header.a = a.n+1)
    (primary : (pub 0).val+112 ≤ a.header.header) (extent : f.dst+bits.length ≤ a.header.header)
    (count : readings selected ((pub 0).val+11) = a.cells)
    (teams : f.teams = r+1) (reserved : a.teams = r+1) (budget : (old 0).val = X)
    (alpha : 0 < a.header.d) (high : a.stop < 2^w) (million : 1000000 < 2^w)
    (scaled : 1000000*X*(r+1) < 2^w) :
    let frame := (pub 0).val
    let l := weightLayout a frame (readCode (a.n+1) decl.1)
    (∑ i ∈ range a.header.d, l.weight (readings m) i) < 2^w →
      GroupWeights.CheckedFrame l (teamLayout a r) (readings m) w X := by
  intro frame l mass
  obtain ⟨hist,assign,guard⟩ := groupFields_of_decoded pub f a old fresh profile gates outputs width off ell
    bits selected m regs decl r X pins decoded axis primary extent count teams budget high
  have fit := weightFits_of_arena a w frame _ (readings m) axes alpha axis high mass
  have room := weightSetup_of_arena a w frame _ (readings m) primary axis high million fit
  have cap := budgetFits_of_arena a w frame r X reserved primary high million scaled
  have frameBound : frame+77 < 2^w := by
    have header := header_le_publicBase a
    have before := a.separated
    dsimp only [frame] at *
    omega
  refine ⟨hist,room,fit,teamAllocated_of_arena a w r reserved high,frameBound,assign,rfl,rfl,?_,guard,cap,?_⟩
  · intro k hk i _
    simp at hk
    exact (groupFrame_ne a frame primary k (by omega)).1 i
  · intro k hk
    simp at hk
    obtain ⟨one,two,three⟩ := groupFrame_ne a frame primary k (by omega)
    exact ⟨fun i _ => one i,fun j => two j.val,fun i _ => three i⟩

/-- From the actual return of the label and interval passes, execute the fitted powers
and declaration programs and recover the checked scheduling frame on their exact image.
The declaration needs only its intrinsic binary range checks here. -/
theorem checkedFrame_of_pins {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (selected : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap)
    (r X : ℕ) :
    let frame := (pub 0).val
    let l := weightLayout a frame (readCode (a.n+1) decl.1)
    let input := powerHeaderImage a f.dst (readings selected)
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    BootPins pub f (jointFields (a.extension old) fresh G.length gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw selected → a.header = physical →
    frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header → readings selected (frame+11) = a.cells →
    f.teams = r+1 → a.teams = r+1 → (old 0).val = X → 0 < a.header.d → 0 < a.header.blocks →
    0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w → 1000000 < 2^w → 1000000*X*(r+1) < 2^w →
    declarationInRange decl → (∑ i ∈ range a.header.d, l.weight input i) < 2^w →
    GroupWeights.CheckedFrame l (teamLayout a r) input w X := by
  intro frame l input raw physical pins eq primary extent count teams reserved budget alpha blocks stride high million scaled valid mass
  have check := publicBoot_pinned a old fresh gates outputs width off ell mac reg G claims pad decl
    pins eq primary extent alpha blocks stride high
  obtain ⟨_,out,m,_,_,decoded⟩ := check.complete valid
  have image : readings m = input := decoded.1
  rw [← image] at mass ⊢
  exact checkedFrame_of_decoded pub f a old fresh G.length gates outputs width off ell raw selected m out decl
    r X pins decoded valid.1 (congrArg Inputs.a eq) primary extent count teams reserved budget alpha high million scaled mass

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowGroupRawRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Finset

theorem rowCharge_sum_le (l : Layout) (mem : ℕ → ℕ) (cap q : ℕ)
    (positive : 0 < l.groups) (hq : q < l.groups*l.groups)
    (row : ∀ s < l.groups, ∀ t < l.groups, mem (l.rowAddr s t) ≤ cap) :
    ∑ s ∈ range l.groups, l.rowCharge mem q s ≤ cap+l.selectors := by
  have hs := (Nat.div_lt_iff_lt_mul positive).mpr hq
  have ht := Nat.mod_lt q positive
  rw [sum_eq_single_of_mem (q/l.groups) (mem_range.mpr hs)]
  · unfold Layout.rowCharge
    split
    · exact Nat.add_le_add_right (row _ hs _ ht) _
    · exact Nat.zero_le _
  · intro s _ diff
    simp [Layout.rowCharge,Ne.symm diff]

theorem dataCharge_sum (l : Layout) (mem : ℕ → ℕ) (c : ℕ) (positive : 0 < l.groups) :
    ∑ s ∈ range l.groups, l.dataCharge mem c s = mem (l.demands+c) := by
  have pos : l.symbol mem c < l.groups := Nat.mod_lt _ positive
  rw [sum_eq_single_of_mem (l.symbol mem c) (mem_range.mpr pos)]
  · simp [Layout.dataCharge]
  · intro s _ diff
    simp [Layout.dataCharge,Ne.symm diff]

/-- A legal but incorrect declaration can change each incident row word by at
most the cap. It cannot duplicate a cell's incoming demand across groups. -/
theorem histogram_mass_le (l : Layout) (mem : ℕ → ℕ) (cap : ℕ)
    (positive : 0 < l.groups) (row : ∀ s < l.groups, ∀ t < l.groups, mem (l.rowAddr s t) ≤ cap) :
    ∑ s ∈ range l.groups, l.weight mem s ≤
      1000000*(l.groups*l.groups*(cap+l.selectors) + ∑ c ∈ range l.cells, mem (l.demands+c)) + l.groups*l.raw := by
  have shared : ∑ s ∈ range l.groups, l.sharedTotal mem (l.groups*l.groups) s ≤
      l.groups*l.groups*(cap+l.selectors) := by
    unfold Layout.sharedTotal
    rw [sum_comm]
    simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id] using
      (sum_le_sum (fun q hq => rowCharge_sum_le l mem cap q positive (mem_range.mp hq) row))
  have data : ∑ s ∈ range l.groups, l.dataTotal mem l.cells s = ∑ c ∈ range l.cells, mem (l.demands+c) := by
    unfold Layout.dataTotal
    rw [sum_comm]
    exact sum_congr rfl (fun c _ => dataCharge_sum l mem c positive)
  simp only [Layout.weight,TeamNative.scaledWeight,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,data]
  omega

end Cube.GroupWeights

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Physical Finset

/-- The actual accepted bit decoder places in-range row values at the exact
addresses used by the histogram's sorted-pair reads. -/
theorem histogramRow_le (a : CubeArena.Layout) (pub : Arg → ℕ) (saved frame axis : ℕ)
    (decl : Broadcast a.n a.header.d a.header.cap) (before : ℕ → ℕ) (z : NatState)
    (decoded : DecodedRows a pub saved decl before z) (rangeOk : declarationInRange decl)
    (valid : axis < a.n+1) (s : ℕ) (hs : s < a.header.d) (t : ℕ) (ht : t < a.header.d) :
    z.mem ((weightLayout a frame axis).rowAddr s t) ≤ a.header.cap := by
  let i : Fin (a.n+1) := ⟨axis,valid⟩
  let u : Fin a.header.d := ⟨min s t,(min_le_left s t).trans_lt hs⟩
  let v : Fin a.header.d := ⟨max s t,max_lt hs ht⟩
  have order : u ≤ v := (min_le_left s t).trans (le_max_left s t)
  have rows := decoded.2.2.2.2.2.1 u v i
  rw [CubeLengths.entryOrder_val,ite_eq_left order] at rows
  have word := rangeOk.2 (Sym2.mk u v) i
  have eq : z.mem ((weightLayout a frame axis).rowAddr s t) = readCode (a.header.cap+1) (decl.2 (Sym2.mk u v) i) := by
    simpa only [weightLayout,GroupWeights.Layout.rowAddr,CubeHeaderInstall.Inputs.decoder,u,v,i,Nat.add_assoc] using rows
  omega

/-- The reserved pair views dominate every in-range row and selector word.
The two raw endpoints of an ordered wire contribute to at most two groups.
Consequently the full histogram fits a fixed multiple of the actual allocation
plus its incoming demand, independent of the correctness of the claimed lengths. -/
theorem rawHistogram_le (a : CubeArena.Layout) (pub : Arg → ℕ) (saved frame axis : ℕ)
    (decl : Broadcast a.n a.header.d a.header.cap) (before : ℕ → ℕ) (z : NatState)
    (decoded : DecodedRows a pub saved decl before z) (rangeOk : declarationInRange decl)
    (valid : axis < a.n+1) (positive : 0 < a.header.d) :
    ∑ s ∈ range a.header.d, (weightLayout a frame axis).weight z.mem s ≤
      1000000*(a.stop+∑ c ∈ range a.cells, z.mem (a.demands+c)) + 2*a.stop := by
  let l := weightLayout a frame axis
  have sum := GroupWeights.histogram_mass_le l z.mem a.header.cap positive
    (histogramRow_le a pub saved frame axis decl before z decoded rangeOk valid)
  have ⟨_,_,vertex,publicLe,views,endCell⟩ := a.separated
  have stride : a.header.cap+l.selectors ≤ a.pairStride := by
    unfold CubeArena.Layout.pairStride
    dsimp only [l,weightLayout]
    omega
  have shared := Nat.mul_le_mul_left (a.header.d*a.header.d) stride
  rw [pow_two] at views
  have bound : a.header.d*a.header.d*(a.header.cap+l.selectors) ≤ a.stop := by omega
  let bc := a.header.blocks*(a.h*a.b)
  let q := a.alphabet/a.header.d
  have first : a.header.d*q ≤ a.alphabet := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self ..
  have raw : a.header.d*l.raw ≤ 2*a.stop := calc
    _ = bc*((a.header.d*q)*(2*a.alphabet-q)) := by
      dsimp only [l,weightLayout,GroupWeights.Layout.raw,bc,q]
      ring
    _ ≤ bc*(a.alphabet*(2*a.alphabet)) :=
      Nat.mul_le_mul_left bc (Nat.mul_le_mul first (Nat.sub_le ..))
    _ = 2*(a.alphabet^2*bc) := by ring
    _ ≤ 2*a.stop := by
      have reserve : a.alphabet^2*bc ≤ a.vertexBase := Nat.le_add_left ..
      exact Nat.mul_le_mul_left 2 (by omega)
  change _ ≤ 1000000*(a.header.d*a.header.d*(a.header.cap+l.selectors)+
    ∑ c ∈ range a.cells, z.mem (a.demands+c)) + a.header.d*l.raw at sum
  exact sum.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right bound _)) raw)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteDemandEntry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Transmission CubeArena Packing.Directory
open DiagonalResidueRAM (word_val)

variable {w R : ℕ} {pub : Arg → Word w} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}

theorem populated_positive (i : Fin (D.directory pp lp).length) : 0 < (D.directory pp lp)[i.val].width := by
  obtain ⟨_,_,_,h⟩ := (D.mem_directory_iff pp lp _).mp (List.getElem_mem i.isLt)
  exact h

/-- The selected raw demand's receiving cell is in the physical allocation, including
when its position resulted from splitting a field at a processor boundary. -/
theorem BankPlacement.populated_cell_lt {I : Type*} [Fintype I] {C : ℕ} {cell : I → Fin C}
    {id : I ↪ ℕ} {width : I → ℕ} (place : Packing.Directory.BankPlacement D pp lp I cell id width)
    (bound : D.DestinationBounds) (i : Fin (D.directory pp lp).length) :
    (D.directory pp lp)[i.val].cell < C := by
  let b : D.PopulatedBit pp lp := ⟨i,⟨0,populated_positive i⟩⟩
  let x := D.rawBit pp lp b
  let k := D.destinationKey pp lp bound x
  have col := (D.destinationKey_placement pp lp bound x).1
  change (D.row pp lp x.1).cell = (D.keyPlacement pp lp k.1).1 at col
  rw [place.entry] at col
  rw [D.populatedRow pp lp i]
  exact col ▸ (cell (place.key k.1)).isLt

/-- The word-level data writer decodes a physical pin frame without changing any of its dimensions. -/
theorem dataWriter_pins {L : Pins.Layout} {pub : Arg → ℕ} {m : ℕ → ℕ} (h : Pins.Frame L pub m) :
    (DataWriter.layout pub m).pins = L := by
  rcases L with ⟨t,T,p,l,k,w,I,H,S⟩
  simp only [DataWriter.layout,h.team,h.teams,h.processors,h.literal,h.link,h.width,h.ibase,h.hbase,h.starbase]

theorem demand_congr (m v : ℕ → ℕ) (a : ℕ) (h : ∀ j < 7, m (a+j)=v (a+j)) :
    DataWriter.demandAt m a = DataWriter.demandAt v a := by
  unfold DataWriter.demandAt
  congr 1 <;> first | exact h 0 (by decide) | exact h 1 (by decide) | exact h 2 (by decide) |
    exact h 3 (by decide) | exact h 4 (by decide) | exact h 5 (by decide) | exact h 6 (by decide)

/-- At the actual post-group memory, reading the previously published seven-word directory
and the two-word cell assignments gives all numeric conditions of the native data writer.
The common arena sentinel and the physical packed-cell bounds cover every generated address. -/
theorem DemandInput.of_publication (ar : CubeArena.Layout) (L : Pins.Layout)
    (slotted entry : Memory w) (base : ℕ) (owner : ℕ → Fin (R+1))
    (pinFrame : Pins.Frame L (readings pub) (readings slotted))
    (pointers : readings slotted ((pub 0).val+8) = base ∧ readings slotted ((pub 0).val+12) = ar.records ∧
      readings slotted ((pub 0).val+72) = ar.hostDirectory)
    (keep : ∀ x < ar.header.header, readings entry x =
      readings (Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)) x)
    (host : ∀ c < ar.cells, readings entry (ar.hostDirectory+c*2) = (owner c).val ∧
      readings entry (ar.hostDirectory+c*2+1) = ar.cellBank+c*ar.cellStride)
    (low : (pub 0).val+112 ≤ base) (endRaw : base+(D.directory pp lp).length*7 ≤ ar.header.header)
    (sameTeams : D.teams = L.teams) (fields : 0 < D.fields)
    (tails : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (rows : (D.directory pp lp).length ≤ ar.maxRows) (room : ar.stop < 2^w)
    (teams : 0 < L.teams) (processors : D.processors = L.processors) (literal : D.literal = L.literal)
    (input : L.processors*L.stride ≤ ar.pairBase) (substitute : L.ibase+L.count ≤ ar.pairBase)
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (place : Packing.Directory.BankPlacement D pp lp I cell id width) (bound : D.DestinationBounds)
    (fitBank : ∀ c, DataSlabs.size cell width c ≤ ar.cellStride) :
    DemandInput ar D pp lp owner pub entry ∧ (DataWriter.layout (readings pub) (readings entry)).pins=L := by
  let items := D.directory pp lp
  let d := DataWriter.layout (readings pub) (readings entry)
  let f := (pub 0).val
  let published := Packing.Directory.ISA.publish slotted f base items
  have frame (j : ℕ) (hj : j < 112) (ne : j ≠ 9) : readings entry (f+j) = readings slotted (f+j) := by
    rw [keep _ (by dsimp only [f]; omega)]
    exact congrArg Fin.val (show published (f+j) = slotted (f+j) by
      dsimp only [published]; rw [Packing.Directory.ISA.publish,Function.update_of_ne (by omega : f+j ≠ f+9),
        Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl (by dsimp only [f]; omega))])
  have fld (j : ℕ) (hj : j < 112) (ne : j ≠ 9) : frameField (readings pub) (readings entry) j =
      frameField (readings pub) (readings slotted) j := frame j hj ne
  have pins : d.pins = L := by
    apply dataWriter_pins
    constructor <;> first | exact (fld _ (by decide) (by decide)).trans pinFrame.team |
      exact (fld _ (by decide) (by decide)).trans pinFrame.teams | exact (fld _ (by decide) (by decide)).trans pinFrame.processors |
      exact (fld _ (by decide) (by decide)).trans pinFrame.literal | exact (fld _ (by decide) (by decide)).trans pinFrame.link |
      exact (fld _ (by decide) (by decide)).trans pinFrame.ibase | exact (fld _ (by decide) (by decide)).trans pinFrame.hbase |
      exact (fld _ (by decide) (by decide)).trans pinFrame.width | exact (fld _ (by decide) (by decide)).trans pinFrame.starbase
  obtain ⟨head,lab,gw,own,pair,hostDir,rec,stop⟩ := ar.writer_order
  have len : items.length < 2^w := by change base+items.length*7 ≤ _ at endRaw; omega
  have ct : d.count = items.length := by
    change readings entry (f+9) = items.length
    rw [keep _ (by dsimp only [f]; omega)]
    exact (congrArg Fin.val (Packing.Directory.ISA.publish_read slotted f base items (by dsimp only [f]; omega)).1).trans
      (word_val _ _ len)
  have src : d.input = base := (frame 8 (by decide) (by decide)).trans pointers.1
  have dst : d.output = ar.records := (frame 12 (by decide) (by decide)).trans pointers.2.1
  have ownBase : d.owners = ar.hostDirectory := (frame 72 (by decide) (by decide)).trans pointers.2.2
  have fitted (i : Fin items.length) := D.populated_words_fit_of_slabs pp lp bound fields tails
    (W:=w) (by rw [sameTeams,← pinFrame.teams]; exact (slotted _).isLt.le)
    (by rw [processors,← pinFrame.processors]; exact (slotted _).isLt.le)
    (by have := bound.fields; omega)
    (by rw [literal,← pinFrame.literal]; exact (slotted _).isLt)
    (fun k => by rw [place.entry]; have := (cell (place.key k)).isLt; omega)
    (fun k => by
      rw [place.entry,← place.width_eq k]
      have h := (DataSlabs.base_end_le cell id width (place.key k)).trans (fitBank _)
      have pos := Nat.zero_lt_of_lt (cell (place.key k)).isLt
      have scale := Nat.le_mul_of_pos_left ar.cellStride pos
      change ar.cellBank+ar.cells*ar.cellStride < _ at room
      exact h.trans (by omega)) i
  have atRow (i : Fin items.length) : DataWriter.demandAt (readings entry) (d.input+i.val*7) = items[i.val] := by
    rw [src]
    apply (demand_congr (readings entry) (readings published) _ ?_).trans
      (DataWriter.demandAt_published slotted f base items (by dsimp only [f]; omega) i (fitted i))
    intro j hj
    apply keep
    change base+items.length*7 ≤ _ at endRaw
    have := i.isLt; omega
  have ownerRead (i : Fin items.length) := host items[i.val].cell (BankPlacement.populated_cell_lt place bound i)
  have cellFit (i : Fin items.length) : items[i.val].cell < ar.cells := BankPlacement.populated_cell_lt place bound i
  change base+items.length*7 ≤ ar.header.header at endRaw
  have prefit : 0 < L.processors := processors ▸ bound.processors
  have strideFit : L.stride < 2^w :=
    ((Nat.le_mul_of_pos_left _ prefit).trans (input.trans stop)).trans_lt room
  refine ⟨⟨?_,dst,ct.symm,atRow,fun i => ?_⟩,pins⟩
  · constructor
    · omega
    · change 0 < d.pins.teams; rwa [pins]
    · change d.pins.stride < _; rwa [pins]
    · change d.output+d.count*7 < _; rw [dst,ct]; change items.length ≤ _ at rows; omega
    · constructor
      · left; rw [src,ct,dst]; omega
      · intro i hi
        let j : Fin items.length := ⟨i,ct ▸ hi⟩
        change d.owners+(DataWriter.demandAt _ _).cell*2+2 ≤ d.output ∨ _
        rw [atRow j,ownBase,dst]; left; have := cellFit j; omega
    · change ∀ i < d.count, DataWriter.RowFits w d (readings entry) i
      intro i hi
      let j : Fin items.length := ⟨i,ct ▸ hi⟩
      have hr := atRow j
      have positive := populated_positive (D:=D) (pp:=pp) (lp:=lp) j
      have limit := place.deliveredAt_lt bound ar.cellBank ar.cellStride fitBank ⟨j,⟨0,positive⟩⟩
      change ar.cellBank+items[j.val].cell*ar.cellStride+items[j.val].slot+0 < ar.stop at limit
      constructor
      · rw [src]; have := j.isLt; change i < items.length at this; omega
      · rw [hr,ownBase]; have := cellFit j; omega
      · change readings entry (d.owners+(DataWriter.demandAt _ _).cell*2+1)+(DataWriter.demandAt _ _).slot < _
        rw [hr,ownBase,(ownerRead j).2]; omega
      · rw [hr,pins]
        exact (D.source_below pp lp (List.getElem_mem j.isLt) bound.processors positive L processors literal
          ar.pairBase input substitute).trans_le (stop.trans room.le)
  · change readings entry (d.owners+_*2) = _ ∧ readings entry (d.owners+_*2+1) = _
    rw [ownBase]; exact ownerRead i

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteCommonDemands
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- The same injected private entries and live ports, with the same cell assignment
and widths, give one ordered directory on all physical processor memories. -/
theorem BankPlacement.directory_eq {d : Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {C : ℕ} {cell : A → Fin C} {id : A ↪ ℕ} {width : A → ℕ}
    (left : BankPlacement d pp lp A cell id width) (right : BankPlacement d pp' lp' A cell id width)
    (keys : ∀ k, left.key k=right.key k) (bound : d.DestinationBounds) : d.directory pp lp = d.directory pp' lp' := by
  apply d.directory_congr_keys pp lp pp' lp' bound
  intro k
  rw [left.entry,right.entry,keys]

end Packing.Directory

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Transmission

/-- A physical data input may be indexed by the canonical common list of populated demands. -/
theorem DemandInput.congr_directory {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ}
    {R w : ℕ} {owner : ℕ → Fin (R+1)} {pub : Arg → Word w} {m : Memory w}
    (h : DemandInput a D pp lp owner pub m) (eq : D.directory pp lp = D.directory pp' lp') :
    DemandInput a D pp' lp' owner pub m := by
  refine ⟨h.ready,h.records,eq ▸ h.count,?_,?_⟩
  · exact transfer eq (fun i row => DataWriter.demandAt (readings m)
      ((DataWriter.layout (readings pub) (readings m)).input+i*7)=row) h.raw
  · let emit := DataWriter.layout (readings pub) (readings m)
    exact transfer eq (fun _ row => readings m (emit.owners+row.cell*2)=(owner row.cell).val ∧
      readings m (emit.owners+row.cell*2+1)=a.cellBank+row.cell*a.cellStride) h.cells
where
  transfer {l r : List Packing.Directory.Row} (same : l = r) (P : ℕ → Packing.Directory.Row → Prop)
      (rows : ∀ i : Fin l.length, P i.val l[i.val]) : ∀ i : Fin r.length, P i.val r[i.val] := by subst r; exact rows

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteCommonOwners
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube LocalRow CubeArena Transmission Packing.Directory

variable (a : CubeArena.Layout) (frame : ℕ) (axis : Fin (a.n+1)) (R : ℕ)

/-- Reindex the data compiler's placement by the common receiver assignment, using
only cell numbers that actually occur in its positive-width directory. -/
theorem DemandInput.congr_owner {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {w : ℕ}
    {pub : Arg → Word w} {m : Memory w} {u v : ℕ → Fin (R+1)} (h : DemandInput a D pp lp u pub m)
    {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (place : Packing.Directory.BankPlacement D pp lp I cell id width) (bounds : D.DestinationBounds)
    (same : ∀ c < a.cells, u c=v c) : DemandInput a D pp lp v pub m := by
  refine ⟨h.ready,h.records,h.count,h.raw,fun i => ?_⟩
  have eq := same _ (BankPlacement.populated_cell_lt place bounds i)
  exact ⟨(h.cells i).1.trans (congrArg Fin.val eq),(h.cells i).2⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteRawHistogram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical Finset

/-- Summing over the real cell table counts each physical source delivery exactly once. -/
theorem PhysicalImage.sum_demands {l : Layout} {m : ℕ → ℕ} {n blocks b K h : ℕ}
    {D : LengthDeclaration n l.groups} {label : Fin l.cells → Label (n+1) l.groups}
    {A : Type*} [Fintype A] {recv : A → Fin l.cells} {size : A → ℕ} (im : PhysicalImage l m blocks b K h D label recv size) :
    ∑ c ∈ range l.cells, m (l.demands+c) = ∑ i, size i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [im.demands]
  rw [sum_comm]
  simp

end Cube.GroupWeights

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeHeaderInstall CubeArena GroupWeights
open TeamContraction.JointHeader Finset Transmission Packing.Directory

variable {w : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}

/-- Reconstruct the entire incoming column and the decoded declaration directly from the slotted
geometry. This bound applies before any capacity guard or row checker runs, including at false
declarations whose values fit the header cap. -/
theorem SlottedWriter.raw_histogram_room (P : SlottedWriter a D pp lp pins pub slotted base cell id width)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell : ℕ) (mac : TeamOpcode.Macros w 8)
    (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap) :
    let frame := (pub 0).val
    let rows := D.directory pp lp
    let m := ISA.publish slotted frame base rows
    let raw := padded (spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs bitWidth w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs bitWidth off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) decl.1
    let wl := weightLayout a frame index
    BootPins pub f ext raw m → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      0 < a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings m) → readings m (frame+11)=a.cells → 0 < D.processors → 0 < D.block → D.fields ≤ 2 →
      1000000*(a.stop+3*D.teams*(D.processors*D.literal))+2*a.stop < 2^w →
      ∀ {fs out selected}, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m fs out selected →
        declarationInRange decl → ∑ s ∈ range a.header.d, wl.weight (powerHeaderImage a f.dst (readings selected)) s < 2^w := by
  intro frame rows m raw physical ext index wl boot shape low copied positive blocks stride arenaFit fit count
    processors block two room es out selected labelRun valid
  obtain ⟨tr,r,ms,first,_,_,_,decodedTest⟩ := labelBoot_pinned pub f a old fresh gates outputs bitWidth off ell
    mac reg m G claims pad decl boot shape low copied positive blocks stride arenaFit fit
  have memEq := (first.unique_of_deterministic (by decide) labelRun).2.2
  subst ms
  obtain ⟨_,z,mz,_,_,decoded⟩ := decodedTest.complete valid
  let dir := LabelIndex.layout frame (readings m)
  let axis := Fin.ofNat (a.n+1) index
  have alphaFit : a.alphabet < 2^w := by
    have bound : a.alphabet ≤ a.alphabet^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos positive _)
    obtain ⟨_,_,_,_,host,rec,pair,stop⟩ := a.writer_order
    omega
  have image := groupImage_pinned pub mac f a old fresh G.length gates outputs bitWidth off ell reg m boot
    labelRun fit arenaFit alphaFit count positive axis decl (.ofWords z mz) decoded
  obtain ⟨nrows,columns⟩ := P.guard_columns arenaFit
  let order := finCongr (show dir.deliveryCount=rows.length from nrows).symm
  let size := fun i : Fin dir.deliveryCount => (LabelIndex.deliveryAt dir (readings m) i.val).2
  have volume : (∑ i, size i) = (rows.map Row.width).sum := by
    rw [← order.sum_comp size]
    have col (i : Fin rows.length) : size (order i)=rows[i.val].width := congrArg Prod.snd (columns i)
    simp_rw [col]
    conv_rhs => rw [← List.ofFn_get rows,List.map_ofFn,List.sum_ofFn]
    rfl
  have source := D.populated_width pp lp processors P.fields block P.tailRoom
  have data : ∑ c ∈ range a.cells, readings mz (a.demands+c) ≤ 3*D.teams*(D.processors*D.literal) := by
    rw [show readings mz=powerHeaderImage a f.dst (readings selected) from decoded.1]
    have sumD : (∑ c ∈ range a.cells, powerHeaderImage a f.dst (readings selected) (a.demands+c))=∑ i, size i := image.sum_demands
    rw [sumD,volume]
    calc
      _ ≤ D.teams*((D.fields+1)*(D.processors*D.literal)) := source
      _ ≤ D.teams*(3*(D.processors*D.literal)) := by gcongr; omega
      _ = _ := by ring
  have rawCap := rawHistogram_le a (readings pub) f.dst frame index decl (readings selected) (.ofWords z mz) decoded
    valid valid.1 positive
  change (∑ s ∈ range a.header.d, wl.weight (readings mz) s) ≤ 1000000*(a.stop+∑ c ∈ range a.cells,
    readings mz (a.demands+c))+2*a.stop at rawCap
  rw [← (show readings mz=powerHeaderImage a f.dst (readings selected) from decoded.1)]
  exact rawCap.trans_lt ((Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left data _)) _).trans_lt room)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedPrepRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeArena CubeHeaderInstall
open TeamContraction.JointHeader Transmission DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {s reg : Bank w} {m input : Memory w}

variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {widths : I → ℕ}
variable (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
variable (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
variable (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap)
variable (R X : ℕ)

local notation3 (prettyPrint := false) "published" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "raw" => padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
local notation3 (prettyPrint := false) "physical" => geometryInputs fresh G.length gates outputs width w ar.header.d ar.n ar.header.blocks ar.b ar.h ar.s
local notation3 (prettyPrint := false) "ext" => jointFields (ar.extension old) fresh G.length gates outputs width off ell ar.header.d ar.n ar.header.blocks ar.b ar.h ar.s

/-- Physical input words and numeric room for the raw scheduler on the pinned
processor. All fields are prior to any range or minimum test of the declaration. -/
structure PinnedRawInput : Prop where
  boot : BootPins pub f ext raw published
  geometry : ar.header=physical
  frameSpace : (pub 0).val+112 ≤ ar.header.header
  copied : f.dst+(raw).length ≤ ar.header.header
  alphabet : 2 ≤ ar.header.d
  blocks : 0 < ar.header.blocks
  bank : 0 < bankWidth ar.n ar.b ar.h ar.K ar.s
  arena : ar.stop < 2^w
  labels : LabelPrefixFits (pub 0).val w (readings published)
  cells : readings published ((pub 0).val+11)=ar.cells
  teamCount : f.teams=R+1
  teamArena : ar.teams=R+1
  budget : (old 0).val=X
  million : 1000000 < 2^w
  scaled : 1000000*X*(R+1) < 2^w
  controlLow : controls+10 < ar.header.header
  pointers : readings published ((pub 0).val+92)=controls ∧ readings published (controls+9)=ar.cellBank ∧
    readings published (controls+10)=ar.cellStride
  processors : 0 < D.processors
  payload : 0 < D.block
  fields : D.fields ≤ 2
  rawSpace : 1000000*(ar.stop+3*D.teams*(D.processors*D.literal))+2*ar.stop < 2^w
  records : (D.directory pp lp).length+ar.header.d.choose 2 ≤ ar.maxRows

variable (room : PinnedRawInput (ar := ar) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
  f old fresh gates outputs width off ell controls G claims pad rawDecl R X)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalChosenBootPinStart
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Pins TeamScales
open Branch Crossing MvPolynomial TeamContraction TeamContraction.ProcessorSlots
open RoutingISA.CompactMachine CellMacro.Generator JointHeader
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
    {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {C : CommonField paid aux q k s ord}
    {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pinSize pc routines a link n ec : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally w pinSize)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (S : SiteData R r 64 32 w a) (fit : fitsWith physical 64 32 r w a R link n ec)
    (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word w)
    (L : Routing.WireLayout (R+1) r link)
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=64) physical a link L.header
local notation "place" => fun u : Fin (R+1) => ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "pack" => fun u : Fin (R+1) => reader.packetAt (place u)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinSize
local notation "off" => adviceOffsetWith physical r 32 64 w n
local notation "start" => freeStartWith physical r 32 64 w n
variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2200000 in
/-- Choose the actual native-valued positive pin start on any exterior with the
common positive header. Its preserved source contains the installed boot,
geometry and private description bits, before joining any routed payloads. -/
theorem ChosenReader.booted_sitesCommon (gen : Fragment IO) (tail : List Bool) (length : (true::tail).length=L.header)
    (ext : Exterior R r link → Bool)
    (common : ∀ b, (L.exteriorEquiv ext).broadcast b = headerBits (true::tail) length)
    (u : Fin (R+1)) (pin : Fin indexWidth → Bool) (regions : JointRoom D start a boot geom)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^w) :
    let T := reader.startupSitesWith physical P S place fit D boot geom bootBits geomBits strings L.header
    let G := wiringWith physical P T indexWidth link n ec fit
    let args := fun v : Fin (R+1) => (arena).unitAddresses off (pack v)
    let ad := args u
    let F := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let f := G.transferFrame u ad.header ad.dst
    ad.Fitted G u (pack u) (T.publicWords u) off → modeTag (w := w) G args pin ext u ≠ 0 →
    ∃ B : BootedPinStart gen G T.publicWords T.registers args pin ext u,
      B.used ≤ jointBudget ad.advice.count w+f.readTicks+2 ∧
      BootHeaderState F f ad.advice (pack u) (T.publicWords u) (true::tail) B.out B.memory ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  intro T G args ad F f ready tag
  let mac := TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
  have hdr : 0 < L.header := by rw [←length]; simp
  have fields := reader.arena_fitsWith physical P S fit valuation entry totals extension L u hdr copies ceiling
  have operands := reader.siteOperands_arenaWith physical P S fit valuation entry totals extension L u
  rw [operands] at fields
  have loops : LoopFits w (G.pinLayout u ad.ibase ad.hbase ad.starbase) := fields.2.2.2.2.1
  obtain ⟨es,z,mz,run,cost,_,post,image⟩ := reader.arena_header_startupCommonWith physical P S fit
    valuation entry totals extension L D boot geom bootBits geomBits strings (true::tail) length ext common u pin
    mac (T.registers u) regions hdr copies ceiling
  rw [operands] at run cost post image
  have paid : traceCost es ≤ jointBudget ad.advice.count w+f.readTicks := by
    change traceCost es ≤ jointBudget reader.packetBitCount w+f.readTicks
    rw [reader.packetAt_length] at cost
    exact cost
  obtain ⟨B,small,_,out,mem⟩ := bootedPinStart_of_header gen G T.publicWords T.registers args pin ext u tail
    ready loops tag es z mz run paid post
  exact ⟨B,small,out ▸ mem ▸ post,image⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalChosenJointBoot
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Pins TeamScales
open Branch Crossing MvPolynomial TeamContraction TeamContraction.ProcessorSlots
open CellMacro.Generator JointHeader
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
    {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {C : CommonField paid aux q k s ord}
    {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pinSize pc routines a link n ec : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally w pinSize)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (S : SiteData R r 64 32 w a) (fit : fitsWith physical 64 32 r w a R link n ec)
    (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word w)
    (L : Routing.WireLayout (R+1) r link)
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=64) physical a link L.header
local notation "place" => fun u : Fin (R+1) => ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "pack" => fun u : Fin (R+1) => reader.packetAt (place u)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinSize
local notation "off" => adviceOffsetWith physical r 32 64 w n
local notation "start" => freeStartWith physical r 32 64 w n
variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2200000 in
/-- Select the signed pin states for all positive exteriors of the actual
reader in one family. Both the gathered reference packet and the copies of
the geometric and private source bits are read from this same physical
site table, including arbitrary payload and padding positions. -/
theorem ChosenReader.booted_positive_sites (gen : Fragment IO) (fixed : Routing.Block (R+1))
    (pin : Fin indexWidth → Bool) (regions : JointRoom D start a boot geom)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^w) (hw : 0 < w) :
    let T := reader.startupSitesWith physical P S place fit D boot geom bootBits geomBits strings L.header
    let G := wiringWith physical P T indexWidth link n ec fit
    let args := fun u : Fin (R+1) => (arena).unitAddresses off (pack u)
    let frame := fun u => G.transferFrame u (args u).header (args u).dst
    let loc := fun u => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, (args u).Fitted G u (pack u) (T.publicWords u) off ∧
      packetUnitBudget (args u).advice.count w (frame u) (loc u) ≤ T.limit.val) →
    ∃ B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
        BootedPinStart gen G T.publicWords T.registers args pin x.val u,
      ∀ x u, let ad := args u
        let F := G.processorFields u pin x.val ad.ibase ad.hbase ad.starbase
        (B x u).used ≤ T.limit.val ∧
        BootHeaderState F (frame u) ad.advice (pack u) (T.publicWords u)
          (observed L x.val fixed) (B x u).out (B x u).memory ∧
        JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  intro T G args frame loc ready
  have choose (x : {ext // PositiveExterior G args pin w ext}) (u : Fin (R+1)) :
      ∃ B : BootedPinStart gen G T.publicWords T.registers args pin x.val u,
      let ad := args u
      let F := G.processorFields u pin x.val ad.ibase ad.hbase ad.starbase
      B.used ≤ T.limit.val ∧
      BootHeaderState F (frame u) ad.advice (pack u) (T.publicWords u) (observed L x.val fixed) B.out B.memory ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
    obtain ⟨tail,same,length,header⟩ := positive_common_boot_header G args pin L fixed hw (fun _ => rfl)
      (fun u => (T.publicWords u 0).val) (fun u => (ready u).1.physical) x.val x.property
    obtain ⟨B,paid,read,source⟩ :=
      reader.booted_sitesCommon physical P S fit valuation entry totals extension L D boot geom bootBits geomBits strings
        gen tail length x.val header u pin regions copies ceiling (ready u).1 (x.property u).1
    change B.used ≤ jointBudget (args u).advice.count w+(frame u).readTicks+2 at paid
    have room := (ready u).2
    unfold packetUnitBudget at room
    refine ⟨B,paid.trans (by omega),?_,source⟩
    rw [same]
    exact read
  exact ⟨fun x u => (choose x u).choose,fun x u => (choose x u).choose_spec⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedCommonPlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open Packing Packing.Directory TeamContraction VPVNP.BurstRAM
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Tally LocalRow JointHeader

variable {w : ℕ} {ar : CubeArena.Layout} {D : Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}

/-- The native input on this particular pinned memory can use the common
representative's placement table. Equality of the actual destination keys
suffices even if unused physical cells of the two tables differ. -/
noncomputable def SlottedWriter.commonPlacement (writer : SlottedWriter ar D pp lp pins pub slotted base cell id width)
    (ref : BankPlacement D pp' lp' I cell id width) (same : ∀ k,writer.placement.key k=ref.key k) :
    SlottedWriter ar D pp' lp' pins pub slotted base cell id width where
  pinFrame := writer.pinFrame
  pointers := writer.pointers
  rawStart := writer.rawStart
  rawEnd := by
    rw [←writer.placement.directory_eq ref same writer.destinations]
    exact writer.rawEnd
  teams := writer.teams
  fields := writer.fields
  tailRoom := writer.tailRoom
  active := writer.active
  processors := writer.processors
  literal := writer.literal
  tapeRoom := writer.tapeRoom
  substituteRoom := writer.substituteRoom
  placement := ref
  destinations := writer.destinations
  slabs := writer.slabs

variable {f : BroadcastFrame} {old : Fin 81 → Word w} {fresh gates outputs widthBits off ell controls : ℕ}
    {G : List Bool} {claims : List (List Bool)} {pad : ℕ} {word : Broadcast ar.n ar.header.d ar.header.cap}
    {R X : ℕ}

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteRouteNumberedImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Crossing Physical MeanChoice LabelIndex RoutingISA

variable {l : Layout} {dir : LabelIndex.Layout} {before m : ℕ → ℕ} {ep : Endpoints dir before}
    {D n blocks b K h : ℕ} {P : Type*} {bits : P → ℕ} {A : Type*} [Fintype A]
    (N : Network D P bits) (cell : N.Site → Fin l.cells) (recv : A → Fin l.cells) (width : A → ℕ)
    (same : l.cells=dir.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin dir.cableCount}
    {dataOrd : A ↪ Fin dir.deliveryCount}
    (placed : RowPlacement (networkRows N cell recv width) (fromTables dir before ep)
      (finCongr same) (edgeOrd.sumMap dataOrd))

theorem finRange_cast {x y : ℕ} (e : x=y) :
    (List.finRange y).map (finCongr e).symm = List.finRange x := by
  subst y
  exact List.map_id _

include placed in
/-- Reading the emitted fixed-order rows recovers exactly the source operands'
widths at each original numeric cell and its ascending conditional-mean label.
Slots in the native allocated directory which carry zero bits contribute zero. -/
theorem numbered_directory_image (pos : 0<l.groups) (decl : LengthDeclaration n l.groups)
    (native : PhysicalImage l m blocks b K h decl (directoryLabel same pos ep n)
      (directoryRecv same ep) (fun j => (deliveryAt dir before j.val).2)) :
    PhysicalImage l m blocks b K h decl
      (meanPackedLabel N cell recv width (List.finRange l.cells) n l.groups pos) recv width := by
  refine ⟨native.axes,native.axis,native.rows,native.selectors,native.alphabet,native.blockCount,
    native.blockWidth,?_,?_⟩
  · intro c
    have code := decoded_tableCodes N cell recv width dir before ep (finCongr same) placed n l.groups pos c
    rw [finRange_cast same] at code
    exact (native.labels c).trans (congrArg (fun value => (finFunctionFinEquiv value).val) code)
  · intro c
    rw [native.demands c]
    symm
    apply Fintype.sum_of_injective dataOrd dataOrd.injective
    · intro j unused
      have empty := placed.unused (.inr j) (by
        rintro ⟨i|a,eq⟩
        · contradiction
        · exact unused ⟨a,Sum.inr.inj eq⟩)
      change (deliveryAt dir before j.val).2=0 at empty
      simp [empty]
    · intro a
      have correct := placed.live (.inr a)
      change rowEquivalent
        (.delivery ⟨(deliveryAt dir before (dataOrd a).val).1,_⟩ (deliveryAt dir before (dataOrd a).val).2)
        (.delivery ((finCongr same) (recv a)) (width a)) at correct
      rcases correct with eq | ⟨empty,zero⟩
      · obtain ⟨dest,size⟩ := Traffic.delivery.inj eq
        have index : directoryRecv same ep (dataOrd a) = recv a := Fin.ext (congrArg (fun j : Fin dir.cells => j.val) dest)
        rw [index,size]
      · change (deliveryAt dir before (dataOrd a).val).2=0 at empty
        change width a=0 at zero
        simp only [empty,zero,ite_self]

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenSignedLiteral
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (valuation entry totals : Fin (R+1) → ℕ) (old : Fin (R+1) → Fin 81 → Word rw)
    (L : Routing.WireLayout (R+1) r link)
    {reserve o field : ℕ} (t : Table (Fin reserve ⊕ Fin 0) o field)
    (boot : Stripe) (bootBits : Fin (R+1) → List Bool) (gap : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "boxCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "bodyCap" => BottomGridBank.bodyBudget boxCap
local notation "H₀" => headerFactor*logWidth r (k+1)
local notation "dB" => seedDescriptionWidth (k+1) r axes d H₀ bodyCap
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation3 (prettyPrint := false) "fresh" => StartupArena.next arena+gap
local notation3 (prettyPrint := false) "off" => StartupArena.literal arena/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve t.size o field*rw) r
local notation3 (prettyPrint := false) "st" => Allocation.stripe fresh reserve t.size o field off ell
local notation3 (prettyPrint := false) "ext" u => Allocation.fields (old u) fresh reserve t.size o field off ell

local notation3 (prettyPrint := false) "geometryBits" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve t.size o field rw) t
    (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (arena).literal link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) dB
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles H₀

open CellPacketGeometry.History.Native CellSparse.Packet Packing.Inherited Packing.CellAddresses
open Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.BottomReports DiagonalTallyCellReports

variable {siteCap edgeCap portCap cellCount levels keyWidth liveCount gx : ℕ} {Port X O : Type}
    [Fintype Port] [Fintype X] {pw : Port → ℕ}
    (N : Network D Port pw) (cell : N.Site → Fin cellCount) (state : N.Site → Site)
    (sid : N.Site ↪ Fin siteCap) (edgeID : N.Edge ↪ Fin edgeCap) (portID : Port ↪ Fin portCap)
    (F : Fields siteCap edgeCap portCap cellCount levels keyWidth rw X) (x : X → Bool)
    (boxes : Fin siteCap → List (Source.Box O)) (idRow : Fin (bundles*GridHosts.tileCount axes d) → Fin siteCap)
    (host : Fin (bundles*GridHosts.tileCount axes d) → N.Site) (live : Fin liveCount → Port)
    (frame dest sourceBase stride reportGap digits : ℕ) (before placed : ℕ → ℕ)

local notation3 (prettyPrint := false) "sourceWord" j => ParseBatchSort.value (fun bit =>
  (SignedFields.frame F boxes idRow sourceBase stride reportGap dB gx digits).eval x (.inr j,bit))

section PhysicalBoot

open RoutingISA.Evaluator JointHeader BorderVNP.Cube RoutingISA.CompactMachine

variable (task : Fin (R+1) → SignedTaskArena.Layout) (rawBase teamBase totalBase : Fin (R+1) → ℕ)
    (cubeD cubeN blocks box lanes symbols : ℕ)
local notation3 (prettyPrint := false) "signedOld" u => (task u).extension (rawBase u) (teamBase u) (totalBase u) (old u)
local notation3 (prettyPrint := false) "imageOld" => fun u : Fin (R+1) => CubeHeaderInstall.pinFields (signedOld u)
  (Allocation.stop fresh reserve (Table.size t) o field rw) cubeD (cubeN+1) (lanes*box) blocks reserve
  (Physical.declarationCap cubeN cubeD blocks box lanes symbols)
local notation3 (prettyPrint := false) "overlay₀" v => CubeHeaderInstall.jointFields v fresh reserve (Table.size t) o field
  off ell cubeD cubeN blocks box lanes symbols
local notation3 (prettyPrint := false) "signedExt" => fun u : Fin (R+1) => overlay₀ (signedOld u)
local notation3 (prettyPrint := false) "signedPlaces" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (signedExt u)
local notation3 (prettyPrint := false) "signedData" => reader.frozenSignedData physical P S fit W pos sites edges ports copies
  bundles headerFactor valuation entry totals imageOld L t boot bootBits gap
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local notation3 (prettyPrint := false) "first" => freeStartWith physical r 32 64 rw (k+1)

set_option maxHeartbeats 2100000 in
/-- The same installed private W literals, public gate table and signed-task
reader fields serve all the live pins. Every positive exterior on the actual
sewn tape has its native timed boot, full 81-word image and delivered source
fields, before any private preparation or route check. -/
theorem ChosenReader.frozenSignedBoot (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a boot st) (copyRoom : reader.packetBitCount ≤ r)
    (ceiling : (arena).next < 2^rw) (hw : 0<rw) :
    let T := signedData
    let sewn := SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical fit
      (T.enrichedFree physical P (k+1) ec link) indexWidth
    let packet := fun u : Fin (R+1) => reader.packetAt (signedPlaces u)
    let args := fun u => (arena).unitAddresses adOff (packet u)
    let frame := fun u => sewn.transferFrame u (args u).header (args u).dst
    (∀ u, (args u).Fitted sewn u (packet u) (T.publicWords u) adOff ∧
      packetUnitBudget (args u).advice.count rw (frame u) (sewn.pinLayout u (args u).ibase (args u).hbase (args u).starbase) ≤ T.limit.val) →
    ∀ pin : Fin indexWidth → Bool, ∃ B : (x : {z // PositiveExterior sewn args pin rw z}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver sewn T.publicWords T.registers args pin x.val u,
    ∀ x u, let ad := args u
      let F := sewn.processorFields u pin x.val ad.ibase ad.hbase ad.starbase
      let pub := T.publicWords u
      let hdr := observed L x.val fixed
      let m := (B x u).memory
      (B x u).used ≤ T.limit.val ∧ BootHeaderState F (frame u) ad.advice (packet u) pub hdr (B x u).out m ∧
        JointImage dir first a boot st (bootBits u) (geometryBits u) strings u.val F ∧
        LocalRow.BootPins pub (frame u) (signedExt u) hdr m ∧
        ∀ j : Fin 81, m ((pub 0).val+31+j.val) = (task u).extension (rawBase u) (teamBase u) (totalBase u)
          (overlay₀ (old u)) j := by
  intro T sewn packet args frame ready pin
  obtain ⟨B,ok⟩ := reader.booted_positive_sites physical P S fit valuation entry totals signedExt L dir
    boot st bootBits geometryBits strings SparseExterior.driver fixed pin regions copyRoom ceiling hw ready
  refine ⟨B,?_⟩
  intro x u ad F pub hdr mem
  obtain ⟨cost,loaded,fields⟩ := ok x u
  obtain ⟨cube,taskWords⟩ := reader.signedStartup_boot (task u) arena (valuation u) (entry u) (totals u)
    (rawBase u) (teamBase u) (totalBase u) (old u) fresh reserve (Table.size t) o field off ell cubeD cubeN blocks
    box lanes symbols loaded
  rw [(task u).cube_extension_signed (rawBase u) (teamBase u) (totalBase u) (old u)] at cube
  exact ⟨cost,loaded,fields,cube,taskWords⟩

end PhysicalBoot

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeOwnerBankObserved
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CellDispatch CompactMachine CellMacro.Generator BorderVNP.Cube

variable {ar : CubeArena.Layout} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {gen : Fragment IO} {n w R : ℕ}

end RoutingISA.Evaluator.PositiveTeam

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CellDispatch CompactMachine CellMacro.Generator BorderVNP.Cube

variable {ar : CubeArena.Layout} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {gen : Fragment IO} {n w R : ℕ}

/-- All chronological stages of one true positive prefix, starting after its
own substituted pin guess. -/
noncomputable abbrev visited {dim box lanes choices supply : ℕ} {id : TableEntry dim box lanes choices supply → ℕ}
    (S : PinStart gen n w) (p : S.Prefix id) :=
  (SignedPrep.visitsEquiv id S.pub (install gen n S.routines)
    (S.pins p.1).val.2.1 (S.pins p.1).val.2.2).symm p.2

/-- The actual public registers, RAM and owned histories for a simultaneous
tuple of returning positive preparations. -/
noncomputable abbrev ownedVisits (S : Fin (R+1) → PinStart gen n w) (p : ∀ u, (S u).Prefix id) :=
  SignedPrep.ownedHistory ar (fun u => (S u).pub) (fun u => install gen n (S u).routines)
    (fun u => ((S u).visited (p u)).constants.val.2.1) (fun u => ((S u).visited (p u)).constants.val.2.2)
    (fun u => ((S u).visited (p u)).owned)

end RoutingISA.Evaluator.PinStart

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube Physical Scatter TeamRows Scatter.Assignment FiniteEvaluator
open CellDispatch CompactMachine CellMacro.Generator ScheduleClock PositiveTeam DiagonalTallyCellReports

section Bare

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {receive : ℕ → Fin (R+1)} {origin stride : ℕ}
    {hist : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext wire D pp lp receive origin stride hist pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {a : SignedTaskArena.Layout} {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {gen : Fragment IO} (S : Fin (R+1) → PinStart gen n w) (p : ∀ u, (S u).Prefix id)
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {group : Fin a.cube.header.d → Fin (R+1)}
    {A : Type*} [Fintype A] (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (width : A → ℕ)
    {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {offsets live ports bundles b description ctl u₀ v₀ k : ℕ}
    {l : ReportLayout} {cursor : ReportCursor} {cs : List (ReportCell l)}
    (bundleOwner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {Site : Type}

set_option quotPrecheck false

end Bare

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {receive : ℕ → Fin (R+1)} {origin stride : ℕ}
    {hist : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext wire D pp lp receive origin stride hist pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {a : SignedTaskArena.Layout} {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {gen : Fragment IO} (S : Fin (R+1) → PositiveTeam id gen n w) (p : ∀ u, (S u).Prefix)
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {group : Fin a.cube.header.d → Fin (R+1)}
    {A : Type*} [Fintype A] (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (width : A → ℕ)
    {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {offsets live ports bundles b description ctl u₀ v₀ k : ℕ}
    {l : ReportLayout} {cursor : ReportCursor} {cs : List (ReportCell l)}
    (bundleOwner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {Site : Type}

set_option quotPrecheck false

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalDeployedFrozenBoots
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation "first" => freeStartWith physical r 32 64 rw (k+1)

open RoutingISA.Evaluator JointHeader BorderVNP.Cube RoutingISA.CompactMachine

local notation3 (prettyPrint := false) "actual" => reader.deployedFrozenSites physical P S fit W pos sites edges ports copies bundles
  headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "sewn" => SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical fit
  ((actual).enrichedFree physical P (k+1) ec link) indexWidth
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local notation3 (prettyPrint := false) "rawBase" => SignedTaskArena.rawAddress A₀ task.cube.header.profile task.cube.n
  task.cube.header.d task.cube.header.cap
local notation3 (prettyPrint := false) "off" => (A₀).literal/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation3 (prettyPrint := false) "st" => Allocation.stripe fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "installed" u => Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "loc" u => ReaderPlacement.inArena A₀ (places u).valuation (places u).entry (places u).totals (installed u)
local notation3 (prettyPrint := false) "pk" u => reader.packetAt (loc u)
local notation3 (prettyPrint := false) "args" => fun u : Fin (R+1) => (A₀).unitAddresses adOff (pk u)
local notation3 (prettyPrint := false) "geomBits" => GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh
  (Allocation.packed fresh reserve (Table.size t) o field rw) t (fun i => (A₀).broadcastBase+1+Fin.val i))
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))
local notation3 (prettyPrint := false) "frame" u => (sewn).transferFrame u L.header (A₀).broadcastBase
local notation3 (prettyPrint := false) "full" u => signedProfileExtension task (signedBudgetWords rw exteriorBudget) dir origin
  task.cube.cables task.cube.cells rawBase (Fin.val u) rw fresh reserve (Table.size t) o field off ell

/-- For all live indices, choose a physical boot on the deployed signed literal
before selecting any local continuation. The reference bits, signed guard budget,
original verifier rows and entire gate stripe are those of this same deployment. -/
theorem ChosenReader.deployedFrozenSites_boots (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val) :
    (∀ u, ((args) u).Fitted sewn u (pk u) ((actual).publicWords u) adOff ∧
      (pk u).reference=(boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode reader.star) ∧
    ∃ B : (pin : Fin indexWidth → Bool) → (x : {z // PositiveExterior sewn args pin rw z}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver sewn (actual).publicWords (actual).registers args pin x.val u,
    ∀ pin x u, let ad := (args) u
      let F := (sewn).processorFields u pin x.val ad.ibase ad.hbase ad.starbase
      let pub := (actual).publicWords u
      let header := observed L x.val fixed
      let m := (B pin x u).memory
      (B pin x u).used≤(actual).limit.val ∧ BootHeaderState F (frame u) ad.advice (pk u) pub header (B pin x u).out m ∧
        JointImage dir first a (signedBootStripe first) st [] geomBits strings u.val F ∧
        LocalRow.BootPins pub (frame u) (full u) header m ∧ ∀ j : Fin 81, m ((pub 0).val+31+j.val)=(full u) j := by
  have fitted (u : Fin (R+1)) : ((args) u).Fitted sewn u (pk u) ((actual).publicWords u) adOff := by
    change ((args) u).Fitted sewn u (pk u) ((reader.siteOperandsWith physical P ordinary (fun j => loc j)
      fit L.header u).bank ((ordinary).publicWords u)) adOff
    rw [reader.siteOperands_arenaWith physical P ordinary fit (fun j => (places j).valuation)
      (fun j => (places j).entry) (fun j => (places j).totals) (fun j => installed j) L u]
    exact fitted_programArena physical P actual fit L.header reader.packetBitCount u (pk u) ((ordinary).publicWords u)
      three hdr cap (reader.packetAt_length (loc u)).le copiesFit memFit
  refine ⟨fun u => ⟨fitted u,?_⟩,?_⟩
  · rfl
  let runs := reader.frozenSignedBoot physical P ordinary fit W pos sites edges ports copies bundles headerFactor
    (fun u => (places u).valuation) (fun u => (places u).entry) (fun u => (places u).totals) (fun _ => routed)
    L t (signedBootStripe first) (fun _ => []) gap (fun _ => task) (fun _ => rawBase) Fin.val (fun _ => rw)
    task.cube.header.d task.cube.n task.cube.header.blocks task.cube.b task.cube.h task.cube.s
    fixed regions copiesFit memFit hw (fun u => ⟨fitted u,clock u⟩)
  refine ⟨fun pin => (runs pin).choose,?_⟩
  intro pin x u ad F pub header m
  obtain ⟨paid,boot,real,cube,loaded⟩ := (runs pin).choose_spec x u
  have eqn : (installed u)=full u := by
    apply reader.deployedFrozenSites_fields
  refine ⟨paid,boot,real,eqn ▸ cube,?_⟩
  intro j
  exact (loaded j).trans ((congrFun (task.extension_joint rawBase u.val rw routed fresh reserve (Table.size t)
    o field off ell task.cube.header.d task.cube.n task.cube.header.blocks task.cube.b task.cube.h task.cube.s).symm j).trans
    (congrFun eqn j))

end Diagonal

end BorderVNP
end Computability
end OAI

end


