-- Prove2me | Definitions.hex_ab.hex_f1.Def_BorderPrefix433D04
-- name    : BorderPrefix433D04
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T21:36:13.562886+00:00
-- url     : https://prove2.me/theorems/abf165d2-dd10-5b42-b658-3f0592492dce
-- title:
--   Installation of signed row data and keys
-- statement:
--   The shared row layouts and group bounds specify the addresses used by the signed transmission. Adapted from OpenAI under Apache 2.0 for Lean 4.33.1.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/CubeISALocalRowGroupRoom.lean

import Definitions.hex_4b.hex_c3.Def_BorderPrefix433D04Fields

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
-- OAI.Computability.BorderVNP.CubeISAHeaderInstallWriter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM Packing.Directory.ISA

/-- All thirteen stores give exactly the specified secondary memory image. -/
theorem write_run {w n bits : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Inputs) (fit : l.Fits w n bits (readings pub 0))
    (st : Static l (readings s)) (vol : readings s 27 = l.volume n bits)
    (cw : readings s 31 = Nat.clog 2 l.a) (rw : readings s 32 = Nat.clog 2 (l.cap+1)) :
    BoundedRun pub mac (pushWords columns) s m 27 (fun z => z.mem = l.image n bits (readings m)) := by
  have room : l.header+13 < 2^w := by have h := fit.bank; unfold Inputs.packetBase at h; omega
  have h20 : s 20 = DiagonalResidueRAM.word w l.header := Fin.ext <| st.header.trans
    (DiagonalResidueRAM.word_val _ _ (by omega)).symm
  have hw : 1 < 2^w := by omega
  have h1 : s 1 = 1 := Fin.ext <| st.one.trans (by simp [Nat.mod_eq_of_lt hw])
  obtain ⟨es,run,cost⟩ := pushWords_runs pub mac columns s m l.header h20 h1 room (by decide)
  refine ⟨es,_,_,run,cost.le,?_⟩
  change readings (putWords m l.header (columns.map s)) = _
  funext addr
  by_cases h : l.header ≤ addr ∧ addr < l.header+13
  · simp only [Inputs.image, h]
    let i : Fin (columns.map s).length := ⟨addr-l.header,by change _ < 13; omega⟩
    have hi : l.header+i.val = addr := by dsimp [i]; omega
    have read := putWords_read m l.header (columns.map s) i
    rw [hi] at read
    change (putWords m l.header (columns.map s) addr).val = _
    rw [read]
    change ((columns.map s)[i.val]).val = l.value n bits i.val
    generalize i = k
    obtain ⟨k,hk⟩ := k
    change k < 13 at hk
    rcases st with ⟨_,_,h21,h22,h23,h24,h25,h26,h28,h29,h30,h33⟩
    change (s _).val = _ at h21 h22 h23 h24 h25 h26 h28 h29 h30 h33 vol cw rw
    interval_cases k <;> simp [columns,Inputs.value, *]
  · simp only [Inputs.image, h, ite_false,readings]
    rw [putWords_outside _ _ _ _ (by change addr < l.header ∨ l.header+13 ≤ addr; omega)]

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeSharedRowsLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The rank of a real pair fits in the reserved triangular suffix. -/
theorem Layout.index_lt {l : Layout} {s t : ℕ} (hs : s < t) (ht : t < l.groups) :
    l.rowIndex s t < l.dataCount+l.groups.choose 2 := by
  have h := Nat.choose_le_choose 2 ht
  rw [choose_succ_two] at h
  dsimp [rowIndex]
  omega

theorem square_key {s t d : ℕ} (hs : s < d) (ht : t < d) : s*d+t < d^2 := calc
  _ < (s+1)*d := by rw [Nat.add_mul,one_mul]; omega
  _ ≤ _ := (Nat.mul_le_mul_right _ hs).trans_eq (pow_two _).symm

/-- The buffered row fields, with the original loop indices intact. -/
structure Buffered (l : Layout) (before : ℕ → ℕ) (s t : ℕ) (z : NatState) : Prop where
  /-- Immutable configuration registers. -/
  ready : l.Ready z
  /-- Outer and inner loop counters and output cursor. -/
  counters : z.reg 13 = t ∧ z.reg 14 = s ∧ z.reg 15 = l.rowIndex s t
  /-- Absolute start of this seven-word output. -/
  record : z.reg 16 = l.address (l.rowIndex s t)
  /-- Actual first and second owner, list width and both destination addresses. -/
  fields : z.reg 17 = before (l.owners+s) ∧ z.reg 18 = before (l.owners+t) ∧
    z.reg 19 = l.selectors+l.crossWidth before s t ∧ z.reg 20 = l.view s t ∧ z.reg 21 = l.view t s

set_option maxHeartbeats 2000000 in
/-- Correct natural contents and address safety of the physical group-row read.
The fresh descriptor is computed from the real declaration and owner arrays. -/
theorem run_loadFields {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {s t : ℕ} (hs : s < t) (ht : t < l.groups)
    (bank : Bank w) (m : Memory w) (ready : l.Ready (.ofWords bank m))
    (ct : (bank 13).val = t) (cs : (bank 14).val = s) (ci : (bank 15).val = l.rowIndex s t)
    (image : l.Image before (l.rowIndex s t) (readings m)) :
    BoundedRun pub macros loadFields bank m loadFields.slots (fun z =>
      Buffered l before s t z ∧ z.mem = readings m) := by
  let z := NatState.ofWords bank m
  have r2 : z.reg 2 = 7 := ready 2 (by decide)
  have r3 : z.reg 3 = l.groups := ready 3 (by decide)
  have r4 : z.reg 4 = l.axes := ready 4 (by decide)
  have r5 : z.reg 5 = l.axis := ready 5 (by decide)
  have r6 : z.reg 6 = l.owners := ready 6 (by decide)
  have r7 : z.reg 7 = l.lengths := ready 7 (by decide)
  have r8 : z.reg 8 = l.selectors := ready 8 (by decide)
  have r9 : z.reg 9 = l.banks := ready 9 (by decide)
  have r10 : z.reg 10 = l.stride := ready 10 (by decide)
  have r11 : z.reg 11 = l.records := ready 11 (by decide)
  have r13 : z.reg 13 = t := ct
  have r14 : z.reg 14 = s := cs
  have r15 : z.reg 15 = l.rowIndex s t := ci
  have hrow := l.index_lt hs ht
  have hout := fit.recordsFit
  change l.records+7*(l.dataCount+l.groups.choose 2) ≤ 2^w at hout
  have ext (a : ℕ) (ha : a ∈ [l.owners+s,l.owners+t,l.lengths+(s*l.groups+t)*l.axes+l.axis,l.frame+13]) :
      z.mem a = before a := by
    apply image.outside
    have ho := fit.separate t ht s hs a ha
    dsimp [Layout.address] at *
    omega
  have ro := ext (l.owners+s) (by simp)
  have rt := ext (l.owners+t) (by simp)
  have rd : z.mem (l.lengths+(s*l.groups+t)*l.axes+l.axis) = l.crossWidth before s t := ext _ (by simp)
  have ks := square_key (hs.trans ht) ht
  have kt := square_key ht (hs.trans ht)
  have kl (k : ℕ) (hk : k < l.groups^2) : l.lengths+k*l.axes+l.axis < 2^w := by
    have h := Nat.mul_le_mul_right l.axes hk
    rw [Nat.succ_mul] at h
    have := fit.lengthsFit
    have := fit.axisFit
    omega
  have kb (k : ℕ) (hk : k < l.groups^2) : l.banks+l.stride*k < 2^w := by
    have h := Nat.mul_le_mul_left l.stride hk
    rw [Nat.mul_succ] at h
    by_cases hz : l.stride = 0
    · have hb : l.banks < 2^w := r9 ▸ (bank 9).isLt
      simpa [hz] using hb
    · have := fit.viewsFit; omega
  have kvs := kb _ ks
  have kvt := kb _ kt
  have kvl := kl _ ks
  have hstride : l.stride < 2^w := r10 ▸ (bank 10).isLt
  have hlen := (fit.widthFit t ht s hs).trans_lt hstride
  have hsafe : loadFields.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [loadFields,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r13,r14,r15,
      rd,hlen]
    have := fit.square
    have := fit.ownersFit
    omega
  apply (loadFields.runFixed pub macros bank m hsafe).mono le_rfl
  rintro result rfl
  change Buffered l before s t (loadFields.fixedEval (readings pub) z) ∧ (loadFields.fixedEval (readings pub) z).mem = z.mem
  refine ⟨⟨ready.fixed (c := loadFields) (by decide) _,?_,?_,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [loadFields,Code.block,Code.fixedEval,Code.evalNat,
    addressOp,Layout.address,Layout.view,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r13,r14,r15,rd,ro,rt]

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALengthVerified
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM VPVNP.MotifBase Cube Cube.Physical Finset

variable {n d blocks K h : ℕ}

/-- The physical row-major column sum counts each unordered row exactly once. -/
theorem StoredRows.column_sum {l : Layout} {mem : ℕ → ℕ} {rows : Sym2 (Fin d) → Fin (n+1) → ℕ}
    (image : StoredRows mem l.claimed rows) (dim : l.coordinates = n+1) (j : Fin (n+1)) :
    columnPrefix l mem j.val (d*d) = ∑ r, rows r j := by
  classical
  let sorted (p : Fin d × Fin d) := p.1 ≤ p.2
  let value (p : Fin d × Fin d) := rows (Sym2.mk p.1 p.2) j
  let rowValue (k : Fin (d*d)) := mem (l.claimed+(k.val*l.coordinates+j.val))
  have hit (p : Fin d × Fin d) : rowValue (finProdFinEquiv p) =
      if sorted p then value p else 0 := by
    have offset : (entryOrder d (n+1) (p,j)).val = (finProdFinEquiv p).val*l.coordinates+j.val := by
      rw [dim]
      change j.val + (n+1)*(finProdFinEquiv p).val = (finProdFinEquiv p).val*(n+1)+j.val
      ac_rfl
    simpa only [rowValue,← offset] using image p.1 p.2 j
  calc
    columnPrefix l mem j.val (d*d) = ∑ k, rowValue k :=
      (Fin.sum_univ_eq_sum_range (fun k => mem (l.claimed+(k*l.coordinates+j.val))) (d*d)).symm
    _ = ∑ p, rowValue (finProdFinEquiv p) := (Equiv.sum_comp finProdFinEquiv rowValue).symm
    _ = ∑ p, if sorted p then value p else 0 := sum_congr rfl (fun p _ => hit p)
    _ = ∑ p : {p // sorted p}, value p.val := by
      rw [← sum_filter, sum_subtype (p := sorted) (univ.filter sorted) (fun _ => by simp) value]
    _ = ∑ r, rows r j := Fintype.sum_equiv Sym2.sortEquiv.symm _ _ fun _ => rfl

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeSharedRowsSetup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The actual public layout produced by the data, declaration and group-assignment passes. -/
structure Layout.Fields (l : Layout) (mem : ℕ → ℕ) : Prop where
  /-- Record buffer and the number of already written data rows. -/
  records : mem (l.frame+12) = l.records ∧ mem (l.frame+13) = l.dataCount
  /-- Alphabet size and cube dimension. -/
  shape : mem (l.frame+59) = l.groups ∧ mem (l.frame+60) = l.axes
  /-- Declaration header pointer. -/
  declaration : mem (l.frame+63) = l.header
  /-- The public base of the owner map. -/
  owners : mem (l.frame+77) = l.owners
  /-- Ordered pair-bank base and address stride. -/
  views : mem (l.frame+85) = l.banks ∧ mem (l.frame+86) = l.stride
  /-- Crossing-width matrix, chosen coordinate and fixed selector length. -/
  header : mem (l.header+1) = l.lengths ∧ mem (l.header+5) = l.axis ∧ mem (l.header+6) = l.selectors

set_option maxHeartbeats 2000000 in
/-- The native setup obtains its actual declarations from RAM. Its cost is fixed and it leaves all memory intact. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (h : l.Fields (readings m)) :
    BoundedRun pub macros setup s m setup.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  have hp : readings pub 0 = l.frame := hf
  have fs (d : Reg) (f : Word 8) (z : NatState) (hh : f.val ≤ 86) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by rw [hp]; have := fit.headers.1; omega)
  have room : 7 < 2^w := by have := fit.headers.1; omega
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,readFrame_fixedEval,NatState.ofWords,hp,h.declaration,room,
      fs _ _ _ (by decide : (59 : Word 8).val ≤ 86),fs _ _ _ (by decide : (60 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (63 : Word 8).val ≤ 86),fs _ _ _ (by decide : (77 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (85 : Word 8).val ≤ 86),fs _ _ _ (by decide : (86 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (12 : Word 8).val ≤ 86),fs _ _ _ (by decide : (13 : Word 8).val ≤ 86),
      indirect, addressOpFits,addressOp]
    have := fit.headers.2
    have hn : w ≠ 0 := by rintro rfl; norm_num at room
    omega
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro z rfl
  constructor
  · intro j hj
    rcases j with ⟨j,hj'⟩
    change j ≤ 12 at hj
    interval_cases j <;> simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
      readFrame_fixedEval,indirect_eval,NatState.ofWords,hp,h.declaration,h.records.1,h.records.2,
      h.owners,h.views.1,h.views.2,h.shape.1,h.shape.2,h.header.1,h.header.2.1,h.header.2.2,Layout.regValue]
  · simp [setup,Code.block,Code.fixedEval,readFrame_fixedEval,indirect_eval,NatState.ofWords]

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupWeightPass
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The three pass loops read the shape registers left by the setup. -/
theorem Phase.bound {l : Layout} {z : NatState} (p : Phase) (h : l.Ready z) :
    z.reg p.boundReg = p.count l := by
  cases p <;> exact h _ (by decide)

theorem update_run {p : Phase} {w : ℕ} (pub : Arg → ℕ) (l : Layout)
    (orig : ℕ → ℕ) (z : NatState) (i : ℕ) (hi : i < p.count l)
    (fit : l.Fits w orig) (ready : l.Ready z) (im : Image p l orig z.mem i) (hc : z.reg 20 = i) :
    let c := if p = .init then initWeight else p.readRow.seq addWeight
    c.fixedSafe w pub z ∧ (c.fixedEval pub z).mem = p.step l orig z.mem i ∧
      (c.fixedEval pub z).reg 20 = i ∧ l.Ready (c.fixedEval pub z) := by
  have r8 : z.reg 8 = l.weights := ready 8 (by decide)
  by_cases hp : p = .init
  · subst p
    have r13 : z.reg 13 = l.raw := ready 13 (by decide)
    have hw := fit.weights i hi
    refine ⟨?_,?_,?_,fun j hj => (initWeight.fixedEval_protected _ _ (by decide) j hj).trans (ready j hj)⟩ <;>
      simp (config := {decide := true}) [initWeight,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.evalNat,Code.safeReadOnly,addressOp,addressOpFits,r8,r13,hc,hw,Phase.step,Phase.target]
  · rw [ite_eq_right hp]
    obtain ⟨safe,target,delta,mem⟩ := p.readRow_sound hp pub l orig z i hi fit ready im hc
    let mid := p.readRow.fixedEval pub z
    have kept (a : Reg) (ha : a.val < 21) : mid.reg a = z.reg a :=
      p.readRow.fixedEval_protected _ z (by cases p <;> decide) a ha
    have r2 : mid.reg 2 = 1000000 := (kept 2 (by decide)).trans (ready 2 (by decide))
    have r8' : mid.reg 8 = l.weights := (kept 8 (by decide)).trans r8
    have r20 : mid.reg 20 = i := (kept 20 (by decide)).trans hc
    change mid.reg 21 = p.target l orig i at target
    change 1000000*mid.reg 26 = p.delta l orig i at delta
    change mid.mem = z.mem at mem
    have ht := p.target_lt (orig := orig) fit.positive hi
    have haddr := fit.weights _ ht
    have inc := im.incrementFits fit hp hi
    have hdelta : p.delta l orig i < 2^w := by omega
    change (_ ∧ addWeight.fixedSafe w pub mid) ∧ (addWeight.fixedEval pub mid).mem = _ ∧
      (addWeight.fixedEval pub mid).reg 20 = _ ∧ l.Ready (addWeight.fixedEval pub mid)
    refine ⟨⟨safe,?_⟩,?_,?_,fun j hj =>
      (addWeight.fixedEval_protected _ mid (by decide) j hj).trans ((kept j (by omega)).trans (ready j hj))⟩ <;>
      simp (config := {decide := true}) [addWeight,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,Phase.step,hp,r8',r20,r2,
        target,delta,mem,hdelta,haddr,inc]

/-- Execute an entire real histogram pass with its physical loop counter and bound. -/
theorem Phase.run_scan {w : ℕ} (p : Phase) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (orig : ℕ → ℕ) (s : Bank w) (m : Memory w) (fit : l.Fits w orig)
    (ready : l.Ready (.ofWords s m)) (init : Image p l orig (readings m) 0) :
    BoundedRun pub macros p.scan s m (p.ticks l)
      (fun z => l.Ready z ∧ Image p l orig z.mem (p.count l)) := by
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 20 = i ∧ Image p l orig z.mem i
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 20 = i ∧ z.reg p.boundReg = p.count l :=
    ⟨h.2.1,p.bound h.1⟩
  have step (i : ℕ) (hi : i < p.count l) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros p.body u mu p.body.slots (P (i+1)) := by
    let z := NatState.ofWords u mu
    let c := if p = .init then initWeight else p.readRow.seq addWeight
    let mid := c.fixedEval (readings pub) z
    obtain ⟨safe,mem,r20,hr⟩ := update_run (readings pub) l orig z i hi fit h.1 h.2.2 h.2.1
    change mid.reg 20 = i at r20
    have r1 : mid.reg 1 = 1 := hr 1 (by decide)
    have inc : i+1 < 2^w := Nat.lt_of_le_of_lt hi (p.bound h.1 ▸ (u p.boundReg).isLt)
    have safe' : p.body.fixedSafe w (readings pub) z :=
      ⟨safe,show mid.reg 20 + mid.reg 1 < 2^w by rwa [r20,r1]⟩
    apply (p.body.runFixed pub macros u mu safe').mono le_rfl
    rintro y rfl
    let c' := Code.binary .add 20 20 1
    change P (i+1) (c'.fixedEval (readings pub) mid)
    refine ⟨fun j hj => (c'.fixedEval_protected _ mid (by decide) j hj).trans (hr j hj), ?_, ?_⟩
    · simp [c',Code.fixedEval,Code.evalNat,addressOp,r20,r1]
    · change Image p l orig mid.mem (i+1)
      rw [mem]
      exact h.2.2.advance fit.positive hi
  have run := ((Code.copy 20 0).runFixed pub macros s m trivial).seq
    (b := .whileLt 20 p.boundReg p.body) (t := (p.count l-0)*(p.body.slots+1)+1) (Q := P (p.count l))
    (fun u mu hu => run_counted_loop pub macros 20 p.boundReg p.body (p.count l) p.body.slots P regs
      step 0 (by omega) u mu (by
        rw [hu]
        refine ⟨fun j hj => (Code.fixedEval_protected _ _ _ (by decide) j hj).trans (ready j hj),?_,init⟩
        simpa [Code.fixedEval,Code.evalNat,Layout.param] using ready 0 (by decide)))
  exact run.mono (by
    change 1+((p.count l-0)*(p.body.slots+1)+1) ≤ p.count l*(p.body.slots+1)+2
    rw [Nat.sub_zero]; omega) fun _ h => ⟨h.1,h.2.2⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryRowFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- The fitted ends of the source arrays and the occupied receiving intervals
bound every word actually emitted in the compact directory. -/
theorem Layout.populated_words_fit_of_slabs (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (bounds : d.DestinationBounds) («fields» : 0 < d.fields)
    (tails : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {W : ℕ} (teamsFit : d.teams ≤ 2^W) (procFit : d.processors ≤ 2^W)
    (fieldFit : d.fields ≤ 2^W) (literalFit : d.literal < 2^W)
    (cellFit : ∀ key, (d.keyPlacement pp lp key).1 < 2^W)
    (endFit : ∀ key, (d.keyPlacement pp lp key).2 + d.keyWidth key ≤ 2^W)
    (i : Fin (d.directory pp lp).length) :
    ∀ a ∈ (d.directory pp lp)[i.val].words, a < 2^W := by
  let r := (d.directory pp lp)[i.val]
  have mem : r ∈ d.directory pp lp := List.getElem_mem i.isLt
  obtain ⟨j,hj,row,pos⟩ := (d.mem_directory_iff pp lp r).mp mem
  have team := (d.populated_team pp lp bounds.processors «fields» tails mem).trans_le teamsFit
  have ⟨proc,last⟩ := d.populated_source_bounds pp lp mem bounds.processors
    (e := r.width-1) (by omega)
  have procWord := proc.trans_le procFit
  have field : r.field < d.fields := by
    rw [← row]
    by_cases p : j < 2*d.entries
    · simpa only [Layout.row,p,ite_true,Layout.privateRow] using «fields»
    · simp only [Layout.row,p,ite_false,Layout.liveRow]
      exact Nat.mod_lt _ «fields»
  have fieldWord := field.trans_le fieldFit
  let b : d.CandidateBit pp lp := ⟨⟨j,hj⟩,⟨0,by change 0 < (d.row pp lp j).width; rwa [row]⟩⟩
  let x := d.destinationKey pp lp bounds b
  obtain ⟨hc,hs⟩ := d.destinationKey_placement pp lp bounds b
  change (d.row pp lp j).cell = (d.keyPlacement pp lp x.1).1 at hc
  change (d.row pp lp j).slot + 0 = (d.keyPlacement pp lp x.1).2 + x.2.val at hs
  rw [row] at hc hs
  have cellWord := hc ▸ cellFit x.1
  have slotWord := (Nat.add_lt_add_left x.2.isLt (d.keyPlacement pp lp x.1).2).trans_le (endFit x.1)
  change ∀ a ∈ r.words, a < 2^W
  intro a ha
  simp only [Row.words,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with h|h|h|h|h|h|h <;> omega

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupNativeCheckedRun
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical RoutingISA TeamScales Filter VPVNP.BurstRAM

/-- The word and frame premises of the actual three passes: histogram, greedy
assignment, and the guard over the resulting team totals. -/
structure CheckedFrame (l : Layout) (t : TeamNative.Layout) (orig : ℕ → ℕ) (wordWidth X : ℕ) : Prop where
  /-- The histogram reads its real frame and does representable arithmetic. -/
  fields : l.Fields orig
  setup : l.SetupRoom wordWidth
  fits : l.Fits wordWidth orig
  /-- Allocation and frame read by the greedy traversal. -/
  allocated : t.Allocated wordWidth
  frameFit : l.frame+77 < 2^wordWidth
  frame : t.Frame l.frame orig
  groups : t.groups = l.groups
  weights : t.weights = l.weights
  keepAssign : ∀ f ∈ ([1,74,75,76,77] : List ℕ), ∀ i < l.groups, l.frame+f ≠ l.weights+i
  /-- Native budget fields and limit calculations fit before scanning the totals. -/
  budgetFields : (⟨t.r+1,X,t.totals⟩ : TeamBudget.Layout).Fields l.frame orig
  budgetFits : (⟨t.r+1,X,t.totals⟩ : TeamBudget.Layout).Fits l.frame wordWidth
  keepBudget : ∀ f ∈ ([1,31,76] : List ℕ),
    (∀ i < l.groups, l.frame+f ≠ l.weights+i) ∧
    (∀ j : Fin (t.r+1), l.frame+f ≠ t.totals+j.val) ∧
    (∀ i < l.groups, l.frame+f ≠ t.owners+i)

universe u v

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterSharedStreams
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.Owned VPVNP.MotifBase Tally

variable {n d blocks b h K s : ℕ}

/-- The selector prefix of one actual strict symbol-pair row. -/
def commonSelectors (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) : List Bool :=
  (packetVisits blocks i sym).flatMap (selectorStream ∘ select)

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamCheckedRowClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open RoutingISA Physical

variable {n d : ℕ}

/-- The per-role native clock with its separate strict/diagonal setups, all three
candidate loops, zeroing of the local tallies and the final comparison. -/
def checkedRoleTicks (blocks b h K s : ℕ) (tallySetup tallyFinish : Code) (i : Fin (n+1)) (u v : Fin d) :=
  (if u = v then OwnedRowSetup.single.slots else strictSetupSlots n b h K s) +
    tallySetup.slots + (4*(n+1)+1) + tallyFinish.slots + ((n+1)*(CubeLengths.rowBody.slots+1)+1) +
    (if u = v then 0 else 3) + scatterRoleTicks blocks b h K s i u v + tallyTicks blocks b h K i u v +
    vertexTicks n d blocks K h u v

/-- The role cost of the actual local checker, including its strict-only register swap. -/
def physicalRoleTicks (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  checkedRoleTicks blocks b h K s (LocalRow.setup n b h K s) LocalRow.finish i u v

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamPrivateKeys
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical

variable {n d blocks h K : ℕ} {Team : Type*} [DecidableEq Team]
variable (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))
variable (owner : Fin d → Team) (team : Team)

/-- Actual finite row block read by the selected team at the given square ordinal. -/
def teamBlock (q : Fin (d*d)) : List (Assignment.BitIndex b s select) :=
  let v := finProdFinEquiv.symm q
  if owner v.1 = team then rowPrivateKeys select i b s v else []

/-- Chronological private-key list of one team's outer symbol scan. -/
def teamPrivateKeys : List (Assignment.BitIndex b s select) :=
  (List.finRange (d*d)).flatMap (teamBlock b s select i owner team)

end Cube.Scatter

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

-- OAI.Computability.BorderVNP.CubeTeamPrivateKeysNative
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Physical Physical.Owned Scatter RoutingISA.Owned

variable {n d blocks b h K s : ℕ} {Team : Type*} {select : Packet n d blocks → Selector n K h}
variable {i : Fin (n+1)} {owner : Fin d → Team}

/-- The ordinary row-data constructors receive the payload lookup of the actual
distributed assignment. The two physical bank addresses are supplied at entry. -/
def Scatter.Assignment.bankData (f : Assignment.Choices b s select i owner) (packetBase singleBase : ℕ) :
    Padding.Banks.Data n d blocks b h K s :=
  ⟨i,packetBase,singleBase,select,Assignment.demands f,Assignment.supplies f,
    SingleRowData.extendSlots (fun z => Assignment.lookup f (.inl z))⟩

/-- Private bits of the native role executed on this directed view, at its real
selector and crossing addresses. -/
def Padding.Banks.Data.privateRowBits (A : Padding.Banks.Data n d blocks b h K s)
    (v : Fin d × Fin d) (sel cross : ℕ) : List Bool :=
  if lo : v.1 < v.2 then rowChoices packetTrialValid (A.packet ⟨v,lo⟩ false sel cross).choices
  else if hi : v.2 < v.1 then rowChoices packetTrialValid (A.packet ⟨v.swap,hi⟩ true sel cross).choices
  else
    let D := A.single v.1 v.2 sel cross
    rowChoices D.selected D.localBits

/-- The bit callback indexed by the native outer counter. Out-of-range values
are immaterial to the finite scan. -/
def Padding.Banks.Data.privateTapeAt (A : Padding.Banks.Data n d blocks b h K s)
    (l : TeamRowPrepare.Layout) (q : ℕ) : List Bool :=
  if hq : q < d*d then A.privateRowBits (TeamRows.pairAt d ⟨q,hq⟩) (l.view q) (l.crossing q) else []

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativePacketColumn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open TeamScales Filter Diagonal.Layout
open scoped BigOperators Classical

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- The live secondary positions, literal divisions and reference reads all fit
at the real word width. The ordinary packet and gather allocation implies these bounds. -/
theorem UnitAddresses.Fitted.pinRoom {a : UnitAddresses} {G : Wiring R r t d link inner n Edge}
    {u : Fin (R+1)} {p : ReferencePacket w d} {pub : Arg → Word w} {off : ℕ}
    (h : a.Fitted G u p pub off) :
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    L.stride < 2^w ∧ L.count < 2^w ∧ L.width ≤ L.count ∧ IdentityFits L w := by
  intro L
  let f := G.transferFrame u a.header a.dst
  have physical : f.Fits w (pub 0).val := h.physical
  have stride : L.stride = f.stride := by
    simp [L,f,Wiring.pinLayout,Wiring.transferFrame,Layout.stride,Layout.offset,BroadcastFrame.stride]
    omega
  have procs : 0 < L.processors := physical.procs
  have total : L.processors*L.stride ≤ (pub 0).val := stride ▸ physical.input
  have hs := ((Nat.le_mul_of_pos_left L.stride procs).trans total).trans_lt (pub 0).isLt
  have lit : 0 < L.literal := (Nat.zero_le _).trans_lt h.gather.literal
  have hc : L.count ≤ L.processors*L.stride :=
    Nat.mul_le_mul_left _ (show L.literal ≤ L.stride by simp [Layout.stride])
  have hd : L.width ≤ L.count := (p.dimensions_le h.packet).2.trans
    (h.gather.count.trans (Nat.le_mul_of_pos_right _ lit))
  have hp := h.packet
  rw [ReferencePacket.bits_length] at hp
  have endStar : a.starbase+d ≤ 2^w := by
    have out := h.gather.dest
    rw [h.reference,Nat.add_assoc]
    exact (Nat.add_le_add_left hp a.advice.dst).trans out
  exact ⟨hs,(hc.trans total).trans_lt (pub 0).isLt,hd,lit,fun i hi =>
    ((livePinAddress_lt L (hi.trans_le hd)).trans_le total).trans (pub 0).isLt,
    fun i hi => (Nat.add_lt_add_left hi a.starbase).trans_le endStar⟩

variable {m g a : ℕ} {Q Γ : Type} [Fintype Q]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterPaddingBanksSide
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical Physical.Owned Scatter RoutingISA RoutingISA.OwnedStages
open VPVNP.BurstRAM Tally

variable {n d blocks b h K s w : ℕ} (A : Data n d blocks b h K s)

theorem packet_end_le (p : Packet n d blocks) : A.packetAddr p + bankWidth n b h K s ≤
    A.packetBase+(d*d)^(n+1)*2*blocks*bankWidth n b h K s := by
  let pair := p.1.1 A.axis
  let t := (packetRowEquiv A.axis pair).symm ⟨p,rfl⟩
  have he : (packetRowEquiv A.axis pair t).val = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
  have idx := trialPacketIndex_lt A.axis pair t.val
  rw [trialPacketIndex_eq A.axis pair t,he] at idx
  have cap := Nat.mul_le_mul_right (bankWidth n b h K s) idx
  rw [Nat.succ_mul] at cap
  change A.packetBase+packetIndex p*bankWidth n b h K s+bankWidth n b h K s ≤ _
  omega

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterSharedArenaLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall CubeLengths

/-- Shared interval writer layout, directly from the native cube allocation,
the selected coordinate, and the number of preceding data records. -/
def Layout.sharedRows (a : Layout) (frame axis dataCount : ℕ) : SharedRows.Layout :=
  ⟨frame,a.header.d,a.n+1,axis,a.header.header,a.header.header+13+a.header.entries,
    a.rowSelectorBits,a.ownerBase,a.pairBase,a.pairStride,a.records,dataCount⟩

/-- The record array extends over both the data prefix and the triangular symbol-pair suffix. -/
theorem records_end (a : Layout) : a.records+7*a.maxRows ≤ a.pairBase := by
  unfold Layout.pairBase TableLayout.reserveEnd; omega

/-- A bounded physically decoded declaration and the allocated high-water word
supply all size, disjointness and word-arithmetic obligations of the seven-column writer. -/
theorem Layout.shared_fits (a : Layout) (w frame dataCount : ℕ) (axis : Fin (a.n+1))
    (mem : ℕ → ℕ) (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ)
    (table : StoredRows mem (a.header.header+13+a.header.entries) rows)
    (cap : ∀ p j, rows p j ≤ a.header.cap)
    (low : frame+112 ≤ a.header.header) (axes : a.header.a = a.n+1)
    (space : dataCount+a.header.d.choose 2 ≤ a.maxRows) (fit : a.stop < 2^w) :
    (a.sharedRows frame axis.val dataCount).Fits w mem := by
  let l := a.sharedRows frame axis.val dataCount
  have dec : a.header.header+13+a.header.entries+a.header.d^2*(a.n+1) ≤ a.header.packetBase := by
    simp only [Inputs.packetBase,Inputs.entries,axes,pow_two]; omega
  have pkt : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,vp,pair,stop⟩ := a.separated
  have vpub : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  obtain ⟨power,own,_⟩ := a.source_order
  have dir : a.ownerBase+a.header.d ≤ a.records := by
    unfold Layout.records Layout.hostDirectory Layout.pairDirectory; omega
  have rend := records_end a
  have plen := a.orderedViews_before_tables
  have positive : 0 < a.pairStride := by unfold Layout.pairStride; omega
  have square : a.header.d^2 < 2^w :=
    (Nat.le_mul_of_pos_left (a.header.d^2) positive).trans_lt ((Nat.le_add_left _ _).trans_lt (plen.trans_lt fit))
  have groupFit : a.header.d < 2^w := by
    rcases Nat.eq_zero_or_pos a.header.d with zero|pos
    · rw [zero]; positivity
    · rw [pow_two] at square
      exact (Nat.le_mul_of_pos_right _ pos).trans_lt square
  have ps : a.pairBase ≤ a.stop := (Nat.le_add_right _ _).trans plen
  have count := Nat.mul_le_mul_left 7 space
  have idx (t : ℕ) (ht : t < a.header.d) (s : ℕ) (hs : s < t) :
      (s*a.header.d+t)*(a.n+1)+axis.val < a.header.d^2*(a.n+1) := by
    let x : Fin a.header.d := ⟨s,hs.trans ht⟩
    let y : Fin a.header.d := ⟨t,ht⟩
    simpa only [entryOrder_val,x,y,pow_two] using (entryOrder a.header.d (a.n+1) ((x,y),axis)).isLt
  refine ⟨⟨?_,?_⟩,groupFit,axis.isLt,square,?_,?_,?_,plen.trans fit.le,?_,?_,?_⟩
  · change frame+86 < 2^w; omega
  · change a.header.header+6 < 2^w; omega
  · change a.header.header+13+a.header.entries+a.header.d^2*(a.n+1) ≤ _; omega
  · change a.ownerBase+a.header.d ≤ _; omega
  · intro t ht s hs
    let x : Fin a.header.d := ⟨s,hs.trans ht⟩
    let y : Fin a.header.d := ⟨t,ht⟩
    have row := table x y axis
    rw [entryOrder_val,ite_eq_left (show x ≤ y from hs.le),← Nat.add_assoc] at row
    change a.rowSelectorBits+mem (a.header.header+13+a.header.entries+(s*a.header.d+t)*(a.n+1)+axis.val) ≤ a.pairStride
    rw [row]
    have declared := cap (Sym2.mk x y) axis
    unfold Layout.pairStride Layout.rowSelectorBits
    omega
  · change dataCount+a.header.d.choose 2 < 2^w; omega
  · change a.records+7*(dataCount+a.header.d.choose 2) ≤ 2^w; omega
  · intro t ht s hs j hj
    have key := idx t ht s hs
    have src : j ∈ [a.ownerBase+s,a.ownerBase+t,
        a.header.header+13+a.header.entries+(s*a.header.d+t)*(a.n+1)+axis.val,frame+13] := hj
    apply Or.inl
    change j < a.records+7*dataCount
    simp only [List.mem_cons,List.not_mem_nil,or_false] at src
    change t < a.header.d at ht
    rcases src with rfl|rfl|rfl|rfl <;> omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowGroupRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube Finset

theorem groupIntervals (a : CubeArena.Layout) :
    a.header.packetBase ≤ a.publicBase ∧ a.publicBase+a.cells ≤ a.demands ∧
    a.demands+a.cells ≤ a.powerBase ∧ 2*a.alphabet ≤ a.powerBase ∧ a.pairDirectory ≤ a.stop := by
  have header := (arenaExtents a).1
  have ⟨raw,single,vertex,_,_,_⟩ := a.separated
  have twice := Nat.le_self_pow (by decide : 2 ≠ 0) a.alphabet
  refine ⟨by omega,?_,?_,?_,?_⟩
  · unfold CubeArena.Layout.demands CubeArena.Layout.nodes CubeArena.Layout.heads
    omega
  · unfold CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase CubeArena.Layout.widthBase
      CubeArena.Layout.dataMean CubeArena.Layout.cableMean
    omega
  · unfold CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase CubeArena.Layout.widthBase
    omega
  · unfold CubeArena.Layout.stop CubeArena.Layout.cellBank CubeArena.Layout.pairBase TableLayout.reserveEnd
      CubeArena.Layout.records CubeArena.Layout.hostDirectory
    omega

theorem groupPointers (a : CubeArena.Layout) :
    a.powerBase+(a.n+1) = a.groupWeights ∧ a.groupWeights+a.header.d = a.teamTotals ∧
    a.teamTotals+a.teams = a.ownerBase ∧ a.ownerBase+a.header.d = a.pairDirectory :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem row_before_public (a : CubeArena.Layout) (frame axis s t : ℕ)
    (axes : a.header.a = a.n+1) (valid : axis < a.n+1) (hs : s < a.header.d) (ht : t < a.header.d) :
    (weightLayout a frame axis).rowAddr s t < a.publicBase := by
  have minLt := (min_le_left s t).trans_lt hs
  have maxLt := max_lt hs ht
  have row : min s t*a.header.d+max s t < a.header.d*a.header.d := by
    have step := Nat.mul_le_mul_right a.header.d minLt
    rw [Nat.succ_mul] at step
    omega
  have cell := Nat.mul_le_mul_right (a.n+1) row
  rw [Nat.succ_mul] at cell
  have head := (groupIntervals a).1
  unfold CubeHeaderInstall.Inputs.packetBase at head
  have count : a.header.entries = a.header.d*a.header.d*(a.n+1) := by simp [CubeHeaderInstall.Inputs.entries,axes]
  change a.header.header+13+a.header.entries+(min s t*a.header.d+max s t)*(a.n+1)+axis < a.publicBase
  omega

/-- The checked aggregate histogram bounds every intermediate group sum.
The compact rows, chosen labels, and incoming demands all precede the histogram. -/
theorem weightFits_of_arena (a : CubeArena.Layout) (w frame axis : ℕ) (mem : ℕ → ℕ)
    (axes : a.header.a = a.n+1) (alphabet : 0 < a.header.d) (valid : axis < a.n+1)
    (high : a.stop < 2^w)
    (mass : ∑ i ∈ range a.header.d, (weightLayout a frame axis).weight mem i < 2^w) :
    (weightLayout a frame axis).Fits w mem := by
  let l := weightLayout a frame axis
  obtain ⟨head,labels,data,_,stop⟩ := groupIntervals a
  obtain ⟨powers,weights,totals,owners⟩ := groupPointers a
  have square : a.header.d*a.header.d ≤ a.header.entries := by
    change _ ≤ a.header.d*a.header.d*a.header.a
    apply Nat.le_mul_of_pos_right
    omega
  have hdr : a.header.entries ≤ a.header.packetBase := by unfold CubeHeaderInstall.Inputs.packetBase; omega
  refine ⟨alphabet,by change a.header.d*a.header.d < 2^w; omega,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro s hs
    change s < a.header.d at hs
    change a.groupWeights+s < 2^w
    omega
  · intro s hs t ht
    exact (row_before_public a frame axis s t axes valid hs ht).trans (by omega)
  · intro c hc
    change c < a.cells at hc
    change a.publicBase+c < 2^w
    omega
  · intro c hc
    change c < a.cells at hc
    change a.demands+c < 2^w
    omega
  · intro s hs t ht u _
    have row := row_before_public a frame axis s t axes valid hs ht
    change (weightLayout a frame axis).rowAddr s t ≠ a.groupWeights+u
    omega
  · intro c hc u _
    change c < a.cells at hc
    change a.publicBase+c ≠ a.groupWeights+u
    omega
  · intro c hc u _
    change c < a.cells at hc
    change a.demands+c ≠ a.groupWeights+u
    omega
  · intro s hs
    exact (single_le_sum (f := l.weight mem) (fun _ _ => Nat.zero_le _) (mem_range.mpr hs)).trans_lt mass

/-- Frame reads, the power lookup at the selected axis, and twice the label
alphabet all fit; the histogram bounds the remaining intermediate products. -/
theorem weightSetup_of_arena (a : CubeArena.Layout) (w frame axis : ℕ) (mem : ℕ → ℕ)
    (primary : frame+112 ≤ a.header.header) (valid : axis < a.n+1) (high : a.stop < 2^w)
    (million : 1000000 < 2^w) (fit : (weightLayout a frame axis).Fits w mem) :
    (weightLayout a frame axis).SetupRoom w := by
  obtain ⟨head,labels,data,twice,stop⟩ := groupIntervals a
  obtain ⟨powers,weights,totals,owners⟩ := groupPointers a
  have hHead : a.header.header+13 ≤ a.header.packetBase := by unfold CubeHeaderInstall.Inputs.packetBase; omega
  apply GroupWeights.Layout.setupRoom_of_fits fit rfl (Nat.succ_pos _)
  · change frame+75 < 2^w
    omega
  · change a.header.header+7 < 2^w
    omega
  · change a.powerBase+axis < 2^w
    omega
  · exact million
  · change 2*a.alphabet < 2^w
    omega

/-- The native assignment's two writable intervals are disjoint and follow
the exact range of input group words. -/
theorem teamAllocated_of_arena (a : CubeArena.Layout) (w r : ℕ)
    (teams : a.teams = r+1) (high : a.stop < 2^w) : (teamLayout a r).Allocated w := by
  have stop := (groupIntervals a).2.2.2.2
  obtain ⟨_,weights,totals,owners⟩ := groupPointers a
  constructor <;> dsimp only [teamLayout] <;> intros <;> (try have hj := (‹Fin (r+1)›).isLt) <;> omega

/-- The fixed scale constant and the scaled volume fit before either capacity
division. All team total addresses come from the actual allocated table. -/
theorem budgetFits_of_arena (a : CubeArena.Layout) (w frame r X : ℕ)
    (teams : a.teams = r+1) (primary : frame+112 ≤ a.header.header) (high : a.stop < 2^w)
    (million : 1000000 < 2^w) (scaled : 1000000*X*(r+1) < 2^w) :
    (⟨r+1,X,a.teamTotals⟩ : TeamBudget.Layout).Fits frame w := by
  have head := (groupIntervals a).1
  have below := a.separated
  have ext := (groupIntervals a).2.2.2.2
  have hh : a.header.header ≤ a.header.packetBase := by unfold CubeHeaderInstall.Inputs.packetBase; omega
  obtain ⟨_,weights,totals,owners⟩ := groupPointers a
  refine ⟨?_,million,(Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans_lt scaled,scaled,?_⟩
  · have pub := below.2.2.2.1
    have pair := below.2.2.2.2.1
    have endCell := below.2.2.2.2.2
    omega
  · intro i hi
    change i < r+1 at hi
    change a.teamTotals+i < 2^w
    omega

/-- The full primary frame survives all group-weight, team-total, and owner
stores, including the frame fields subsequently read by the guard. -/
theorem groupFrame_before (a : CubeArena.Layout) (frame : ℕ) (primary : frame+112 ≤ a.header.header) :
    frame+112 ≤ a.groupWeights ∧ frame+112 ≤ a.teamTotals ∧ frame+112 ≤ a.ownerBase := by
  obtain ⟨head,labels,data,_,_⟩ := groupIntervals a
  obtain ⟨powers,weights,totals,_⟩ := groupPointers a
  unfold CubeHeaderInstall.Inputs.packetBase at head
  omega

/-- Every addressed primary field lies outside all three scheduling arrays. -/
theorem groupFrame_ne (a : CubeArena.Layout) (frame : ℕ) (primary : frame+112 ≤ a.header.header)
    (k : ℕ) (hk : k < 112) :
    (∀ i, frame+k ≠ a.groupWeights+i) ∧ (∀ j, frame+k ≠ a.teamTotals+j) ∧
      (∀ i, frame+k ≠ a.ownerBase+i) := by
  obtain ⟨hw,ht,ho⟩ := groupFrame_before a frame primary
  exact ⟨fun i => by omega, fun j => by omega, fun i => by omega⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end


