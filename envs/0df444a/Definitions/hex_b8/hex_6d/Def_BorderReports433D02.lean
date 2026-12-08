-- Prove2me | Definitions.hex_b8.hex_6d.Def_BorderReports433D02
-- name    : BorderReports433D02
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T21:58:51.464552+00:00
-- url     : https://prove2.me/theorems/b86df5e0-bc45-5c69-a037-199c0c41714e
-- title:
--   Reading signed report words after an owned return
-- statement:
--   The opening and placement data describe how the report reads the physical host and verifies the contents of its allocated words against the initial publication. Adapted from OpenAI's Lean development under Apache 2.0 for the field-general stretch theorem.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/FiniteEvaluatorFragmentReportWords.lean

import Mathlib
import Definitions.hex_5b.hex_0e.Def_BorderReports433D01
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
-- OAI.Computability.BorderVNP.FiniteEvaluatorCubeVisits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeVisits

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Physical.VertexIndex RoutingISA.OwnedVertex
open scoped Classical

variable {n d : ℕ}

/-- Number of successfully decoded packet trials on a strict symbol pair. -/
def packets (n d blocks : ℕ) := 2*blocks*(d.choose 2)^n

/-- Chronological dense packet rank of the executable row, in both directions. -/
noncomputable def packet (axis : Fin (n+1)) (pair : Symbols d) (blocks : ℕ) :
    Fin (packets n d blocks) ≃ {p : Packet n d blocks // p.1.1 axis=pair} :=
  (densePacketEquiv axis pair).symm.trans (packetRowEquiv axis pair)

def vertexPair (axis : Fin (n+1)) (high : Bool) {blocks : ℕ} (p : Packet n d blocks) (j : Fin (2^n)) :=
  (p,(owned p axis high j).val)

noncomputable def atPair (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (xy : Fin (packets n d blocks) × Fin (2^n)) :=
  vertexPair axis high (packet axis pair blocks xy.1).val xy.2

/-- The emitted triple at a fixed compact packet/vertex rank. -/
noncomputable def atRank (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (i : Fin (packets n d blocks * 2^n)) : Packet n d blocks × Vertex (n+1) :=
  atPair axis pair high blocks (finProdFinEquiv.symm i)

/-- The exact fixed-length list appended by the strict native vertex emitter. -/
noncomputable def row (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ) :
    List (Packet n d blocks × Vertex (n+1)) := List.ofFn (atRank axis pair high blocks)

/-- The actual two possible strict emitter roles, with no vertices on a diagonal row. -/
noncomputable def orderedRow (axis : Fin (n+1)) (blocks : ℕ) (lo hi : Fin d) : List (Packet n d blocks × Vertex (n+1)) :=
  if h : lo<hi then row axis ⟨(lo,hi),h⟩ false blocks
  else if h : hi<lo then row axis ⟨(hi,lo),h⟩ true blocks else []

end FiniteEvaluator.CubeVisits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteEvaluatorCubeVisitTeams
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeVisits

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.VertexIndex
open FiniteDiagonal
open scoped Classical BigOperators

variable {n d : ℕ} {Team : Type*} [DecidableEq Team]

/-- The row appended at a true square-table ordinal when the team owns the first symbol. -/
noncomputable def teamRow (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team) (q : Fin (d*d)) :
    List (Packet n d blocks × Vertex (n+1)) :=
  let v := TeamRows.pairAt d q
  if owner v.1=t then orderedRow axis blocks v.1 v.2 else []

/-- The exact list of vertices written by the team scan in successive directed row order. -/
noncomputable def teamList (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team) :
    List (Packet n d blocks × Vertex (n+1)) :=
  (List.finRange (d*d)).flatMap (teamRow axis blocks owner t)

variable {b h K s D blocks : ℕ} {F Sing : Type*} [CommRing F] [Fintype Team]

end FiniteEvaluator.CubeVisits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeHostScatterProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Upper bound charging the bit loop only on the team's owned crossing endpoints. -/
def traversalTicks (l : Layout) (before : ℕ → ℕ) : ℕ :=
  2+l.count*(rowOverhead+1)+l.incident before*(scatterStep.slots+1)

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallySidecarDecode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TallySidecar

open VPVNP.BurstRAM VPVNP.TapeWord RoutingISA DiagonalResidueRAM DiagonalTallyBits

/-- Decoding the literal string writes exactly the packed count and metadata fields.
Every other register below 40 is available to the surrounding bundle traversal. -/
theorem decode_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (p d H : ℕ) (ps : List Position)
    (hp : (s 16).val=p) (hh : (s 17).val=H) (hd : (s 20).val=d)
    (hw : H ≤ w) (room : 3<2^w)
    (hfit : p+(1+3*ps.length)*H<2^w) (hdest : d+(1+3*ps.length)<2^w)
    (sep : p+(1+3*ps.length)*H ≤ d ∨ d+(1+3*ps.length) ≤ p)
    (valid : Fits H ps) (raw : WordsAt m p (words H ps)) :
    ∃ es t, Runs pub mac decode s m es t (outputMemory m d (words H ps)) ∧
      traceCost es ≤ headerSetup.slots + DiagonalTallyBits.ticks 1 H + rowsSetup.slots + DiagonalTallyBits.ticks (3*ps.length) H ∧
      (∀ j : Reg, j.val<40 → t j=s j) ∧ (t 53).val=d+1+3*ps.length := by
  let head := wordBits (word H ps.length)
  let rest := (ps.flatMap Position.fields).map (fun k => wordBits (word H k))
  have hwords : words H ps=head::rest := rfl
  have hlen : rest.length=3*ps.length := by
    have e := fields_length ps
    simp only [fields,List.length_cons] at e
    simp only [rest,List.length_map]
    omega
  have headLen : head.length=H := by simp [head]
  have allLen : ∀ b∈rest,b.length=H := by
    intro b hb
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
    simp
  have headVal : value head=ps.length := by
    simp [head,value_wordBits,word_val H ps.length (valid ps.length (by simp [fields]))]
  rw [hwords] at raw ⊢
  have raw₁ : WordsAt m p [head] := ⟨raw.1,trivial⟩
  have raw₂ : WordsAt m (p+H) rest := headLen ▸ raw.2
  have space₁ : p+H<2^w := by simp only [Nat.add_mul,Nat.one_mul] at hfit; omega
  have hwpos : w≠0 := by rintro rfl; simp at room
  have lowScratch (j : Reg) (hj : j.val<40) : j∉scratch := by
    intro hin
    have lb : ∀ x∈scratch, 40 ≤ x.val := by decide
    have := lb j hin
    omega
  have safe : headerSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [headerSetup,Code.block,Code.safeReadOnly,hwpos]
  obtain ⟨a,s₁,r₁,c₁,e₁⟩ := headerSetup.runReadOnly pub mac m s safe
  have state₁ : (s₁ 50).val=p ∧ (s₁ 53).val=d ∧ (s₁ 51).val=1 ∧
      (s₁ 52).val=H ∧ (s₁ 63).val=1 := by
    change readings s₁ 50=p ∧ readings s₁ 53=d ∧ readings s₁ 51=1 ∧
      readings s₁ 52=H ∧ readings s₁ 63=1
    rw [e₁]
    simp [headerSetup,Code.block,Code.evalNat,readings,Function.update,hp,hh,hd]
  obtain ⟨sp,sd,sc,sw,sone⟩ := state₁
  have sep₁ : p+H ≤ d ∨ d+1 ≤ p := by simp only [Nat.add_mul,Nat.one_mul] at sep; omega
  obtain ⟨b,s₂,r₂,cb,pr₂,sp₂,sd₂⟩ := pack_runs pub mac s₁ m [head] sp sd sc sw sone hw
    (by simpa using headLen) (by simpa using space₁) (by simp; omega) (by simpa using sep₁) raw₁
  let m₂ := outputMemory m d [head]
  have val₂ : (m₂ d).val=ps.length := by
    have e := outputMemory_word_val m d [head] 0 (by simp) (by simpa using headLen.trans_le hw)
    simpa [headVal] using e
  have below₁ (j : Reg) (hj : j.val<40) : s₁ j=s j := Fin.ext ((congrFun e₁ j).trans
    (headerSetup.evalNat_protected _ _ _ (show headerSetup.protects 40 = true by decide) _ hj))
  have below₂ (j : Reg) (hj : j.val<40) : s₂ j=s j := (pr₂ j (lowScratch j hj)).trans (below₁ j hj)
  have d₂ : (s₂ 20).val=d := (congrArg Fin.val (below₂ 20 (by decide))).trans hd
  have safe₂ : rowsSetup.safeReadOnly w (readings pub) (readings m₂) (readings s₂) := by
    simp [rowsSetup,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,readings,
      addressOpFits,d₂,val₂]
    omega
  obtain ⟨c,s₃,r₃,c₃,e₃⟩ := rowsSetup.runReadOnly pub mac m₂ s₂ safe₂
  have state₃ : (s₃ 50).val=p+H ∧ (s₃ 53).val=d+1 ∧ (s₃ 51).val=rest.length ∧
      (s₃ 52).val=H ∧ (s₃ 63).val=1 := by
    have sw₂ := (congrArg Fin.val (pr₂ 52 (by decide))).trans sw
    have one₂ := (congrArg Fin.val (pr₂ 63 (by decide))).trans sone
    change readings s₃ 50=p+H ∧ readings s₃ 53=d+1 ∧ readings s₃ 51=rest.length ∧
      readings s₃ 52=H ∧ readings s₃ 63=1
    rw [e₃]
    simp [rowsSetup,Code.block,Code.evalNat,Function.update,readings,addressOp,d₂,val₂,hlen,
      sw₂,one₂, Nat.mul_comm] at ⊢
    simpa using And.intro sp₂ sd₂
  have sep₂ : p+H+rest.length*H ≤ d+1 ∨ d+1+rest.length ≤ p+H := by
    rw [hlen]
    simp only [Nat.add_mul,Nat.one_mul] at sep
    omega
  have raw' : WordsAt m₂ (p+H) rest := words_congr m m₂ (p+H) H rest raw₂ allLen (by
    intro j hj hlo
    apply outputMemory_outside
    rw [hlen] at hlo
    simp only [Nat.add_mul,Nat.one_mul] at sep
    simp; omega)
  obtain ⟨sp₃,sd₃,sc₃,sw₃,one₃⟩ := state₃
  obtain ⟨e,t,r₄,ce,pr₄,_,dt⟩ := pack_runs pub mac s₃ m₂ rest sp₃ sd₃ sc₃ sw₃ one₃ hw allLen
    (by rw [hlen]; simpa [Nat.add_mul,Nat.add_assoc] using hfit)
    (by rw [hlen]; omega) sep₂ raw'
  have run := r₁.seq (r₂.seq (r₃.seq r₄))
  refine ⟨_,t,run,?_,?_,by simpa only [hlen] using dt⟩
  · have cb' := (DiagonalTallyRAM.ordinary_cost (show DiagonalTallyRAM.ordinary pack=true by decide) r₂).trans cb.1
    have ce' := (DiagonalTallyRAM.ordinary_cost (show DiagonalTallyRAM.ordinary pack=true by decide) r₄).trans ce.1
    simp only [List.length_singleton,hlen] at cb' ce'
    unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+(traceCost c+traceCost e)) ≤ _
    omega
  · intro j hj
    have outside := lowScratch j hj
    exact (pr₄ j outside).trans ((Fin.ext ((congrFun e₃ j).trans
      (rowsSetup.evalNat_protected _ _ _ (show rowsSetup.protects 40=true by decide) _ hj))).trans (below₂ j hj))

end TallySidecar

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACellControlRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open TypedTaskBuilder Packing.Directory.ISA VPVNP.BurstRAM

/-- Fixed scalar header fields, supplementing the base task-builder allocation. -/
structure Layout extends TypedTaskBuilder.Layout where
  /-- Number of grouped live port rows before the per-cell private end column. -/
  ports : ℕ
  /-- Pointer in frame word 65 to those two-word live port rows. -/
  live : ℕ
  /-- Compact four-word supplemental control table. -/
  four : ℕ
  /-- Per-cell supplemental stream arena. -/
  supplemental : ℕ
  /-- Reserved supplemental stream words per cell. -/
  stride : ℕ
  /-- Two actual counters per cell, record count followed by encoded word count. -/
  counters : ℕ
  /-- One scratch word per cell for the merged count. -/
  merged : ℕ
  /-- Actual length of the uniform public list of gadget subtotal address vectors. -/
  reportWords : ℕ
  /-- Compact six-word original-site sidecar header table. -/
  six : ℕ
  /-- True first and past bundle ordinals per global cell from the public geometry sort. -/
  ranges : ℕ

/-- Four operands for the sparse typed packet supplemental writer. -/
def Layout.rowFour (l : Layout) (c : ℕ) : List ℕ :=
  [l.supplemental+l.stride*c,l.counters+2*c,l.merged+c,l.reportWords]

/-- Six operands for the actual owned-cell original-bundle scan. -/
def Layout.rowSix (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : List ℕ :=
  [c,mem (l.banks+2*c+1),mem (l.offsets+2*l.cables+c),mem (l.live+2*l.ports+c),
    mem (l.ranges+2*c),mem (l.ranges+2*c+1)]

/-- Public outer and indirect fields read by the fused producer. -/
structure Layout.Fields (l : Layout) (mem : ℕ → ℕ) : Prop where
  /-- Ownership, real cell directory, and placement array pointers. -/
  frame : mem l.frame=l.team ∧ mem (l.frame+15)=l.cells ∧ mem (l.frame+72)=l.banks ∧
    mem (l.frame+87)=l.offsets ∧ mem (l.frame+7)=l.cables ∧ mem (l.frame+65)=l.live ∧
    mem (l.frame+1)*mem (l.frame+67)=l.ports ∧ mem (l.frame+92)=l.control
  /-- Frame-92 header words 11 through 18. -/
  control : mem (l.control+11)=l.four ∧ mem (l.control+12)=l.supplemental ∧
    mem (l.control+13)=l.stride ∧ mem (l.control+14)=l.counters ∧ mem (l.control+15)=l.merged ∧
    mem (l.control+16)=l.reportWords ∧ mem (l.control+17)=l.six ∧ mem (l.control+18)=l.ranges

/-- Physical input words consulted during one global-cell iteration. -/
def Layout.inputs (l : Layout) (c a : ℕ) : Prop :=
  a=l.banks+2*c ∨ a=l.banks+2*c+1 ∨ a=l.offsets+2*l.cables+c ∨ a=l.live+2*l.ports+c ∨
    a=l.ranges+2*c ∨ a=l.ranges+2*c+1

/-- Address spans written by the two compact control tables or their common count. -/
def Layout.outputs (l : Layout) (a : ℕ) : Prop :=
  (l.four ≤ a ∧ a < l.four+4*l.cells) ∨ (l.six ≤ a ∧ a < l.six+6*l.cells) ∨ a=l.frame+90

/-- Word bounds and disjoint live memory ranges. -/
structure Layout.Room (l : Layout) (w : ℕ) : Prop where
  /-- The two true scalar headers. -/
  frame : l.frame+112 < 2^w ∧ l.control+19 < 2^w
  /-- End of the four live input arrays. -/
  input : l.banks+2*l.cells < 2^w ∧ l.offsets+2*l.cables+l.cells < 2^w ∧
    l.live+2*l.ports+l.cells < 2^w ∧ l.ranges+2*l.cells < 2^w
  /-- End of the two returned tables. -/
  result : l.four+4*l.cells < 2^w ∧ l.six+6*l.cells < 2^w
  /-- Reserved supplement, counter, and merged-count addresses. -/
  fields : l.supplemental+l.stride*l.cells < 2^w ∧ l.counters+2*l.cells < 2^w ∧ l.merged+l.cells < 2^w
  /-- Reads of live control data never alias the two populated output arrays. -/
  inputApart : ∀ c < l.cells, ∀ a, l.inputs c a → ¬l.outputs a
  /-- Compact tables are disjoint and lie after the frame. -/
  outputApart : (l.four+4*l.cells ≤ l.six ∨ l.six+6*l.cells ≤ l.four) ∧ l.frame+112 ≤ l.four ∧ l.frame+112 ≤ l.six

/-- Memory after processing the cells before the cursor. -/
def Layout.image (l : Layout) (mem : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => mem
  | c+1 =>
    if l.owner mem c=l.team then
      let j := l.before mem c
      let z := putNat (l.image mem c) (l.six+6*j) (l.rowSix mem c)
      putNat z (l.four+4*j) (l.rowFour c)
    else l.image mem c

/-- The common populated count is written into frame word 90. -/
def Layout.published (l : Layout) (mem : ℕ → ℕ) : ℕ → ℕ :=
  Function.update (l.image mem l.cells) (l.frame+90) (l.before mem l.cells)

/-- The nineteen controls and the compact row count in the twenty low registers. -/
def Layout.regValue (l : Layout) (i j : ℕ) (r : Reg) : ℕ :=
  [0,1,2,4,6,l.team,l.cells,l.banks,l.offsets+2*l.cables,l.live+2*l.ports,l.ranges,
    l.four,l.supplemental,l.stride,l.counters,l.merged,l.reportWords,l.six,i,j].getD r.val 0

/-- Low registers at a global-cell boundary. -/
def Layout.Ready (l : Layout) (i j : ℕ) (z : NatState) : Prop :=
  ∀ r : Reg, r.val < 20 → z.reg r=l.regValue i j r

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACellControlGather
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open VPVNP.BurstRAM TypedTaskBuilder

/-- Physical register values produced at the current global cell. -/
structure Layout.Gathered (l : Layout) (mem : ℕ → ℕ) (i j : ℕ) (z : NatState) : Prop where
  /-- The low immutable registers and cursors. -/
  ready : l.Ready i j z
  /-- Team owning the actual cell. -/
  owner : z.reg 21=l.owner mem i
  /-- Live original-bundle scan row. -/
  six : [22,23,24,25,26,27].map z.reg=l.rowSix mem i
  /-- Supplemental packet writer row. -/
  four : [28,29,30,31].map z.reg=l.rowFour i

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATypedTaskStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM Packing.Directory.ISA

theorem pushEval (rs : List Reg) (pub : Arg → ℕ) (z : NatState) (a : ℕ)
    (one : z.reg 1=1) (ptr : z.reg 20=a) (apart : ∀ r ∈ rs, r ≠ 20) :
    (pushWords rs).fixedEval pub z =
      ⟨Function.update z.reg 20 (a+rs.length),putNat z.mem a (rs.map z.reg)⟩ := by
  induction rs generalizing a z with
  | nil =>
    simp only [pushWords,Code.fixedEval,Code.evalNat,List.length_nil,Nat.add_zero,List.map_nil,putNat,← ptr,
      Function.update_eq_self]
  | cons r rs ih =>
    let z' : NatState := ⟨Function.update z.reg 20 (a+1),Function.update z.mem a (z.reg r)⟩
    have hmap : rs.map z'.reg = rs.map z.reg := by
      apply List.map_congr_left
      intro v hv
      exact Function.update_of_ne (apart v (List.mem_cons_of_mem r hv)) ..
    have h := ih z' (a+1) (by simp [z',one]) (by simp [z'])
      (fun v hv => apart v (List.mem_cons_of_mem _ hv))
    rw [hmap] at h
    simp only [pushWords,Code.fixedEval,Code.evalNat,addressOp,one,ptr,List.length_cons,List.map_cons,putNat]
    simpa only [z',Function.update_idem,Nat.add_right_comm a 1 rs.length,Nat.add_assoc] using h

theorem pushSafe (rs : List Reg) (pub : Arg → ℕ) (z : NatState) (w : ℕ)
    (one : z.reg 1=1) (room : z.reg 20+rs.length < 2^w) : (pushWords rs).fixedSafe w pub z := by
  induction rs generalizing z with
  | nil => trivial
  | cons r rs ih =>
    let z' : NatState := ⟨Function.update z.reg 20 (z.reg 20+1),Function.update z.mem (z.reg 20) (z.reg r)⟩
    have h := ih z' (by simp [z',one]) (by simpa [z',Nat.add_assoc,Nat.add_comm 1] using room)
    simp only [pushWords,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,Code.evalNat,addressOp,addressOpFits,one,true_and]
    exact ⟨by simp only [List.length_cons] at room; omega,h⟩

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteDiagonalCubeRawGrid
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F}

/-- The public numbered site rows and the incoming deliveries used by the
actual greedy assignment of groups to teams. -/
structure FieldRawLayout (L : FieldPacketPlan N F) (S : FieldSiteDirectory N T) where
  /-- Number of site slots in the public frame. -/
  sites : ℕ
  /-- Real public ordering of the inherited work regions. -/
  siteID : N.Site ↪ Fin sites
  /-- The operands delivered to cells after the incoming index checks. -/
  Operand : Type
  finiteOperand : Fintype Operand
  /-- The cell receiving each operand. -/
  recv : Operand → L.Cell
  /-- Number of incoming bits for each delivered operand. -/
  dataWidth : Operand → ℕ

attribute [instance] FieldRawLayout.finiteOperand

namespace FieldRawLayout

variable {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T} (V : FieldRawLayout L S)

/-- Team owner computed by the real first-minimum-cut and greedy group schedule. -/
def owners (R : ℕ) (select : Packet L.dimension L.alphabet L.blocks → Selector L.dimension L.alternatives L.copies) :
    Fin L.alphabet → Fin (R+1) :=
  greedyOwner R L.bitWidth L.supply L.label V.recv V.dataWidth select

/-- Raw routed payload choices and the complete private wire and work bits. -/
abbrev Raw (R : ℕ) := S.RoutedRaw L (V.owners R)

/-- Each full raw choice array reconstructs its work bits and physical cube assignment. -/
noncomputable def read (R : ℕ) : V.Raw R ≃ (S.Work × L.Path) :=
  S.routedRawEquiv L V.siteID (V.owners R)

end FieldRawLayout
end FiniteDiagonal

namespace FinitePrewire

open Crossing Packing ParseBatch.Prewire TeamContraction FieldTeam FiniteDiagonal
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {D R r t d link inner n b K h : ℕ} {Edge : Type} [Fintype Edge]
  {F : Type*} [Field F] [Fintype F]
  (G : Wiring R r t d link inner n Edge)
  (teams : PackPorts Unit b K h ≃ Fin (R+1))
  (H : ProfileSum (ValuedPack F D (packWidth (fun _ : Fin r × Fin (publicWidth G) => 1) b K h)))
  (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F)
  (dirs : ∀ i : H.Index, FieldSiteDirectory (H.term i).1 (H.term i).2)
  (frames : ∀ i : H.Index, FieldRawLayout (plans i) (dirs i))

end FinitePrewire

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteEvaluatorCubeBanks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally Padding.Banks
open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase DiagonalTallyPacketEmit
open scoped Classical

variable {D R w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)

local notation "Packets" => Packet L.dimension L.alphabet L.blocks

local notation "path" => Prod.snd (V.read R raw)

/-- The true physical scatter data obtained by reading the routed raw choices. -/
noncomputable def bankData (packetBase singleBase : ℕ) :
    Padding.Banks.Data L.dimension L.alphabet L.blocks L.bitWidth L.copies L.alternatives L.supply :=
  Assignment.bankData raw.1.2 packetBase singleBase

/-- The table lookup for this actual packet and cube corner, using the very
selector, antipodal end words and edge words in the reconstructed field path. -/
noncomputable def visit (packetBase : ℕ) (p : Packets) (v : Vertex (L.dimension+1)) :
    Visit L.dimension L.bitWidth L.copies L.alternatives L.supply :=
  ⟨OwnedVertex.bankAt packetBase (bankWidth L.dimension L.bitWidth L.copies L.alternatives L.supply) p,
    path.2.2.2.1 p,v,path.2.2.1 p,path.2.2.2.2 p⟩

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedReportWriterDecoded
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.Writer

open RoutingISA VPVNP.BurstRAM VPVNP.TapeWord TallySidecar DiagonalTallyBits

theorem relative_field (ps : List Position) (i : ℕ) :
    (ps.flatMap Position.fields)[3*i+2]? = (ps[i]?).map Position.stagedReportRel := by
  induction ps generalizing i with
  | nil => simp
  | cons p ps ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simpa [Position.fields,Nat.mul_succ,Nat.add_assoc] using ih i

/-- The memory image returned by the native sidecar decoder supplies the header and
the third word of every position, including when the list is empty. -/
theorem Frame.input_decoded {w : ℕ} (f : Frame) (m : Memory w) (H : ℕ) (ps : List Position)
    (hw : H ≤ w) (valid : TallySidecar.Fits H ps) (rel : ℕ → ℕ)
    (rows : ∀ i (hi : i < ps.length), rel i = ps[i].stagedReportRel) :
    f.input ps.length rel (readings (outputMemory m f.side (words H ps))) := by
  constructor
  · have he := decoded_field m f.side H ps hw valid 0 (by simp [fields])
    simpa [readings,fields] using he
  · intro i hi
    have hj : 3*(i+1) < (fields ps).length := by rw [fields_length]; omega
    rw [readings,decoded_field m f.side H ps hw valid _ hj,rows i hi]
    have he := relative_field ps i
    have hfield : (fields ps)[3*(i+1)]? = some ps[i].stagedReportRel := by
      rw [show 3*(i+1) = (3*i+2)+1 by omega]
      simpa [fields,List.getElem?_eq_getElem hi] using he
    simpa [List.getElem?_eq_getElem hj] using hfield

/-- Decode the actual count and position triples, then append the corresponding
sparse equality and zero records. Only the two explicitly allocated output regions
change. Each step is a native probe, arithmetic instruction or loop guard. -/
theorem decode_write_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : Frame) (p H : ℕ) (ps : List Position) (rel : ℕ → ℕ)
    (loaded : f.loaded (.ofWords s m)) (fit : f.Fits w ps.length rel)
    (hp : (s 16).val = p) (hh : (s 17).val = H) (hw : H ≤ w)
    (rawRoom : p+(1+3*ps.length)*H < 2^w) (sideRoom : f.side+(1+3*ps.length) < 2^w)
    (separate : p+(1+3*ps.length)*H ≤ f.side ∨ f.side+(1+3*ps.length) ≤ p)
    (valid : TallySidecar.Fits H ps) (raw : WordsAt m p (words H ps))
    (rows : ∀ i (hi : i < ps.length), rel i = ps[i].stagedReportRel) :
    BoundedRun pub mac (.seq decode program) s m
      (TallySidecar.headerSetup.slots + ticks 1 H + rowsSetup.slots + ticks (3*ps.length) H + (28*ps.length+23))
      (f.Result ps.length rel (readings (outputMemory m f.side (words H ps)))) := by
  have room := fit.dst_end
  obtain ⟨a,t,ra,ca,keep,_⟩ := decode_runs pub mac s m p f.side H ps hp hh loaded.1.2.1 hw
    (by omega) rawRoom sideRoom separate valid raw
  have ht : f.loaded (.ofWords t (outputMemory m f.side (words H ps))) := by
    simpa only [Frame.loaded,Frame.static,NatState.ofWords,readings,keep 19 (by decide),keep 20 (by decide),
      keep 21 (by decide),keep 25 (by decide),keep 26 (by decide),keep 27 (by decide),keep 24 (by decide),
      keep 28 (by decide),keep 29 (by decide)] using loaded
  obtain ⟨b,u,mu,rb,cb,h⟩ := program_runs pub mac t (outputMemory m f.side (words H ps)) f ps.length
    rel ht fit (f.input_decoded m H ps hw valid rel rows)
  exact ⟨_,u,mu,ra.seq rb,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add ca cb),h⟩

end Packing.BottomReports.Writer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportBundle
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyPacketEmit
open DiagonalTallyBits TallySidecar
open Packing.BottomReports
open Packing.BottomReports.Writer (decoded_field)

/-- Chronological write of the packed metadata, the private checker bindings, and the
actual reference and descriptor tables for all copies of the marked positions. -/
def bundleImage {w : ℕ} (m : Memory w) (f : DiagonalTallyOperandArray.Frame) (g : Writer.Frame)
    (H : ℕ) (ps : List Position) (rel : ℕ → ℕ) : ℕ → ℕ :=
  f.image .unary (Writer.write (readings (outputMemory m g.side (words H ps))) g.dst
    (((g.rows rel ps.length)++[g.zeroRow ps.length]).flatMap CellSparse.Packet.record))

/-- All output cursors of the current bundle, including the private-stack report cursor. -/
structure BundleResult (f : DiagonalTallyOperandArray.Frame) (g : Writer.Frame)
    (n : ℕ) (r : Reg → ℕ) : Prop where
  /-- Persistent decoded metadata immediately after the count and triples. -/
  packed : r 20=f.side+1+3*n
  /-- Compact external use-report pointer after all marked copies. -/
  external : r 22=f.external+f.nrefs .unary
  /-- Corresponding use cursor inside the private macro assignment. -/
  privateUse : r 24=g.useStart+n*g.copies
  /-- Supplemental checker packet cursor, including the zero-padding row. -/
  supplement : r 28=g.dst+9*n+6
  /-- Number of supplemental records, including the padding record. -/
  supplementCount : r 29=g.previousRows+n+1
  /-- Next five-word operand descriptor. -/
  descriptors : r 30=f.descriptors+5*f.nrows .unary
  /-- Next indirect bit-address vector. -/
  refs : r 31=f.refs+f.nrefs .unary
  /-- Accumulated local operand count. -/
  operands : r 32=f.prior+f.nrows .unary

/-- Exact physical execution on a genuine decoded box, with no table of selected rows
in the common advice. The number of copies affects the operand writer and the lane
strides, while the sidecar is read just once per bottom bundle. -/
theorem bundleKernel_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : DiagonalTallyOperandArray.Frame) (g : Writer.Frame)
    (p H : ℕ) (ps : List Position) (rel : ℕ → ℕ)
    (load : f.Loaded (readings s)) (lg : g.loaded (.ofWords s m))
    (fit : f.Fits .unary w) (fg : g.Fits w ps.length rel)
    (marks : f.marked=ps.length) (hp : (s 16).val=p) (hh : (s 17).val=H) (hw : H ≤ w)
    (rawRoom : p+(1+3*ps.length)*H<2^w) (sideRoom : g.side+(1+3*ps.length)<2^w)
    (separate : p+(1+3*ps.length)*H ≤ g.side ∨ g.side+(1+3*ps.length) ≤ p)
    (valid : Fits H ps) (raw : WordsAt m p (words H ps))
    (rows : ∀ i (hi : i<ps.length), rel i=ps[i].stagedReportRel)
    (refSep : f.side<f.refs) (descSep : f.side<f.descriptors) :
    ∃ es t mt, Runs pub mac bundleKernel s m es t mt ∧
      traceCost es ≤ TallySidecar.headerSetup.slots+DiagonalTallyBits.ticks 1 H+rowsSetup.slots+
        DiagonalTallyBits.ticks (3*ps.length) H+(28*ps.length+23)+f.cost .unary+advancePacked.slots ∧
      readings mt=bundleImage m f g H ps rel ∧ BundleResult f g ps.length (readings t) := by
  have side : f.side=g.side := load.side.symm.trans lg.1.2.1
  obtain ⟨a,t₁,m₁,r₁,c₁,h₁⟩ := Writer.decode_write_runs pub mac s m g p H ps rel lg fg hp hh hw
    rawRoom sideRoom separate valid raw rows
  have l₁ : f.Loaded (readings t₁) := by
    obtain ⟨a,b,c,d,e,h,i,j,k,l⟩ := load
    constructor <;> first | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans a
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans b
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans c
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans d
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans e
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans h
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans i
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans j
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans k
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans l
  let before := readings (outputMemory m g.side (words H ps))
  let rows' := ((g.rows rel ps.length)++[g.zeroRow ps.length]).flatMap CellSparse.Packet.record
  have out₁ : readings m₁=Writer.write before g.dst rows' := h₁.image
  have len : rows'.length=9*ps.length+6 := by
    simp [rows',List.flatMap_append,g.rows_words_length,Writer.Frame.zeroRow,CellSparse.Packet.record,CellSparse.Packet.port]
  have hdr₁ : (m₁ f.side).val=f.marked := by
    change readings m₁ f.side=_
    rw [out₁,side,Writer.write_outside _ _ _ _ (by rw [len]; have := fg.disjoint; omega),marks]
    have hd := decoded_field m g.side H ps hw valid 0 (by simp [fields])
    simpa [before,readings,fields] using hd
  obtain ⟨b,t₂,m₂,r₂,c₂,h₂,ext,desc,refs,oper⟩ :=
    DiagonalTallyOperandArray.writer_runs f .unary pub mac t₁ m₁ l₁ fit hdr₁
  have img : readings m₂=bundleImage m f g H ps rel := by rw [h₂,out₁]; rfl
  have hdr₂ : (m₂ f.side).val=f.marked := by
    change readings m₂ f.side=_
    rw [h₂,DiagonalTallyOperandArray.Frame.image,written_before _ _ _ descSep,written_before _ _ _ refSep]
    exact hdr₁
  have ptr : (t₂ 20).val=f.side := (congrArg Fin.val (r₂.keepsReg (by decide))).trans l₁.side
  have hs := fit.sideEnd
  have hm := fit.small
  have hwpos : w≠0 := by rintro rfl; simp at hm
  have safe : advancePacked.safeReadOnly w (readings pub) (readings m₂) (readings t₂) := by
    simp [advancePacked,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      readings,ptr,hdr₂,hwpos]; omega
  obtain ⟨c,t₃,r₃,c₃,e₃⟩ := advancePacked.runReadOnly pub mac m₂ t₂ safe
  have pack : readings t₃ 20=f.side+1+3*ps.length := by
    rw [e₃]
    simp [advancePacked,Code.block,Code.evalNat,Function.update,addressOp,readings,ptr,hdr₂,marks]; omega
  refine ⟨_,_,_,r₁.seq (r₂.seq r₃),?_,img,?_⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost c) ≤ _
    omega
  · have keep (j : Reg) (h : advancePacked.keeps j=true) := congrArg Fin.val (r₃.keepsReg h)
    have keep' (j : Reg) (h : (DiagonalTallyOperandArray.writer .unary).keeps j=true) :=
      congrArg Fin.val (r₂.keepsReg h)
    exact ⟨pack,(keep 22 (by decide)).trans ext,
      (keep 24 (by decide)).trans ((keep' 24 (by decide)).trans h₁.useLane),
      (keep 28 (by decide)).trans ((keep' 28 (by decide)).trans h₁.output),
      (keep 29 (by decide)).trans ((keep' 29 (by decide)).trans h₁.count),
      (keep 30 (by decide)).trans desc,(keep 31 (by decide)).trans refs,(keep 32 (by decide)).trans oper⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACellControlEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open VPVNP.BurstRAM Packing.Directory.ISA TypedTaskBuilder

def written (z : NatState) (a : ℕ) (rs : List Reg) : NatState :=
  ⟨Function.update z.reg 20 (a+rs.length),putNat z.mem a (rs.map z.reg)⟩

abbrev rs6 : List Reg := [22,23,24,25,26,27]
abbrev rs4 : List Reg := [28,29,30,31]

def both (l : Layout) (mem : ℕ → ℕ) (i j : ℕ) (z : NatState) : NatState :=
  let a := l.six+6*j
  let b := l.four+4*j
  ⟨Function.update (Function.update z.reg 20 (b+4)) 19 (j+1),
    putNat (putNat z.mem a (l.rowSix mem i)) b (l.rowFour i)⟩

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteEvaluatorCubeDeck
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeDeck

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit
open scoped Classical

variable {F : Type*} [Fintype F] {n b h K s w : ℕ}
variable (table : TableEntry n b h K s → F)

/-- Word stored at the Boolean argument of one physical cube table. -/
noncomputable def entry (e : TableEntry n b h K s) : ℕ := CubeWord.encode (table e)

variable (f : Frame) (fresh : ℕ)

local notation "frame" => CubeConstants.inArena f fresh n b h K s
local notation "ptr" => CubeConstants.idBase fresh n b h K s

/-- Actual finite evaluator inputs with the common contiguous deck and runtime
owned-vertex columns. -/
noncomputable def inputs (visits : Fin f.count → Visit n b h K s) (dst demand : ℕ) : CubePacket.Inputs n b h K s F :=
  ⟨frame,visits,table,ptr,dst,demand⟩

end FiniteEvaluator.CubeDeck

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteEvaluatorCubeBanksTeams
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally Padding.Banks
open FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical BigOperators

variable {D R w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)

local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))

/-- Packets and vertices in the exact order of this team's native triple directory. -/
noncomputable def teamPairs (team : Fin (R+1)) :=
  CubeVisits.teamList axis L.blocks (V.owners R raw.1.1) team

/-- Physical lookup on the actual local directory ordinal. -/
noncomputable def teamVisit (packetBase : ℕ) (team : Fin (R+1)) (j : Fin (V.teamPairs R raw team).length) :
    Visit L.dimension L.bitWidth L.copies L.alternatives L.supply :=
  let pv := (V.teamPairs R raw team).get j
  V.visit R raw packetBase pv.1 pv.2

end FiniteDiagonal.FieldRawLayout

namespace FiniteDiagonal.FieldPacketPlan

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical Diagonal
open scoped Classical

variable {D m d : ℕ} {P : Type*} {bits : P → ℕ} {F : Type*} [Field F]
  {Cell A : Type} [Fintype Cell] [DecidableEq Cell] [Fintype A]
  (N : Network D P bits) [DecidableEq N.Edge] (cell : N.Site → Cell)
  (recv : A → Cell) (dataWidth : A → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
  (cs : List Cell) (hcs : cs.toFinset = Finset.univ) (cube : FixedCube F) (hd : 0 < d)
  {W : ℝ} {M : ℕ} (budget : PackedLabelBudget N cell recv dataWidth W M (d^(cube.pred+1)))

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteEvaluatorCubeBanksInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally Padding.Banks
open FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical BigOperators

variable {D R w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (t : Fin (R+1))

variable (packetBase : ℕ) (f : Frame) (count : f.count=(V.teamPairs R raw t).length)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F) (fresh dst : ℕ)

/-- Concrete input of the installed evaluator, using the real published count. -/
noncomputable def cubeInputs : CubePacket.Inputs L.dimension L.bitWidth L.copies L.alternatives L.supply F :=
  CubeDeck.inputs table f fresh (fun i => V.teamVisit R raw packetBase t (Fin.cast count i)) dst D

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportBundleStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyBits TallySidecar Packing.BottomReports

/-- Registers with fixed input data throughout the cell traversal. -/
def stableRegs : List Reg := [2,3,9,10,11,12,17,23]

/-- The layout-wide input registers remain available across native fragments that do not write them. -/
theorem ReportLayout.stable_after {w : ℕ} (l : ReportLayout) {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {c : Code} {s m es t mt} (r : Runs pub mac c s m es t mt)
    (hs : l.stable (readings s)) (kept : stableRegs.all c.keeps=true) : l.stable (readings t) := by
  have eq (j : Reg) (hj : j∈stableRegs) : readings t j=readings s j :=
    congrArg Fin.val (r.keepsReg ((List.all_eq_true.mp kept) j hj))
  simpa only [ReportLayout.stable,eq 2 (by decide),eq 3 (by decide),eq 9 (by decide),eq 10 (by decide),
    eq 11 (by decide),eq 12 (by decide),eq 17 (by decide),eq 23 (by decide)] using hs

/-- Explicit tick allowance charged to one source description and its actual weighted copies. -/
def ReportBundle.cost (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) :=
  enterBundle.slots + (TallySidecar.headerSetup.slots+DiagonalTallyBits.ticks 1 l.fieldWidth+rowsSetup.slots+
  DiagonalTallyBits.ticks (3*b.positions.length) l.fieldWidth + (28*b.positions.length+23)+
  (b.frame l q.toReportCursor q.external).cost .unary+advancePacked.slots)

/-- One whole bundle iteration consumes the genuine six-word geometry row and opaque site
string. The next cursor state and numerical memory image contain no predicted reads. -/
theorem ReportBundle.runs {w : ℕ} (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor)
    (p stop description : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ready : q.ready l p stop (readings s)) (input : b.Input (w := w) l q p description (readings m)) :
    ∃ es t mt, Runs pub mac bundleReports s m es t mt ∧ traceCost es ≤ b.cost l q ∧
      (q.advance b).ready l (p+6) stop (readings t) ∧ readings mt=b.image l q (readings m) := by
  obtain ⟨stable,loaded,ptr,stopReg,ext,priv,supp,rows⟩ := ready
  obtain ⟨ctrl,tab,params,gadgets,width,zero,H,skip⟩ := stable
  obtain ⟨packed,descs,refs,prior⟩ := loaded
  have data := input.descriptionRoom
  have rawEnd := input.rawEnd
  obtain ⟨a,t₁,r₁,c₁,next,site,copies,base,stride,cap,orig⟩ :=
    enterBundle_runs pub mac s m b.header p _ ptr skip input.headerEnd (by omega) input.header
  let f := b.frame l q.toReportCursor q.external
  let g := b.header.writer q.packed q.privateUse q.supplement q.previousRows
  have keep (j : Reg) (hj : enterBundle.keeps j=true) : readings t₁ j=readings s j :=
    congrArg Fin.val (r₁.keepsReg hj)
  have lf : f.Loaded (readings t₁) := ⟨(keep 9 (by decide)).trans params,(keep 10 (by decide)).trans gadgets,
    (keep 11 (by decide)).trans width,(keep 12 (by decide)).trans zero,(keep 20 (by decide)).trans packed,
    copies,(keep 22 (by decide)).trans ext,(keep 30 (by decide)).trans descs,(keep 31 (by decide)).trans refs,
    (keep 32 (by decide)).trans prior⟩
  have lg : g.loaded (.ofWords t₁ m) := ⟨⟨orig,(keep 20 (by decide)).trans packed,copies,base,stride,cap⟩,
    (keep 24 (by decide)).trans priv,(keep 28 (by decide)).trans supp,(keep 29 (by decide)).trans rows⟩
  have raw := delivered_words m b.header.siteSlot l.fieldWidth l.bodyCap b.factors b.positions
    input.bodyRoom input.descriptionRoom input.received
  have len := bits_length l.fieldWidth b.positions
  have rawRoom : b.header.siteSlot+l.fieldWidth+l.bodyCap+(1+3*b.positions.length)*l.fieldWidth<2^w := by
    rw [← Nat.mul_comm,← len]; omega
  have sideRoom := input.operandFit.sideEnd
  change q.packed+1+3*b.positions.length<2^w at sideRoom
  have apart := input.rawPacked
  have rawSep : b.header.siteSlot+l.fieldWidth+l.bodyCap+(1+3*b.positions.length)*l.fieldWidth ≤ q.packed ∨
      q.packed+(1+3*b.positions.length) ≤ b.header.siteSlot+l.fieldWidth+l.bodyCap := by
    rw [← Nat.mul_comm,← len]; omega
  obtain ⟨e,t,mt,r₂,c₂,img,post⟩ := bundleKernel_runs pub mac t₁ m f g _ _ b.positions b.relative lf lg
    input.operandFit input.rowFit rfl (by simpa [Nat.add_assoc] using site) ((keep 17 (by decide)).trans H)
    input.width rawRoom (by change q.packed+(1+3*b.positions.length)<2^w; omega)
    rawSep
    input.values raw (fun i hi => by simp [ReportBundle.relative,List.getElem?_eq_getElem hi])
    input.outputAfter.1 input.outputAfter.2
  have run := r₁.seq r₂
  refine ⟨_,t,mt,run,?_,?_,?_⟩
  · rw [show traceCost (a++e)=traceCost a+traceCost e from VPVNP.RAMBuckets.cost_append ..]
    exact Nat.add_le_add c₁ c₂
  · refine ⟨l.stable_after run ⟨ctrl,tab,params,gadgets,width,zero,H,skip⟩ (by decide),
      ⟨post.packed,post.descriptors,post.refs,post.operands⟩,?_,?_,post.external,
      post.privateUse,post.supplement,post.supplementCount⟩
    · exact (congrArg Fin.val (r₂.keepsReg (by decide))).trans next
    · exact (congrArg Fin.val (run.keepsReg (by decide))).trans stopReg
  · rw [img]
    unfold bundleImage ReportBundle.image
    rw [packed_readings _ _ _ _ input.width input.values]
    rfl

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportBundleLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA

/-- The actual sparse loop visits each original description once and each of its
marked copies once, in the native order. -/
def bundleTicks (l : ReportLayout) : List ReportBundle → LocalReportCursor → ℕ
  | [],_ => 1
  | b::bs,q => 1+b.cost l q+bundleTicks l bs (q.advance b)

/-- Fixed compiled loop for the half-open range named by the six-word cell header. -/
theorem bundleLoop_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : ReportLayout) (description : ℕ) (bs : List ReportBundle) (q : LocalReportCursor)
    (p : ℕ) (s : Bank w) (m : Memory w)
    (ready : q.ready l p (p+6*bs.length) (readings s))
    (input : bundleInputs w l description bs q p (readings m)) :
    ∃ es t mt, Runs pub mac (.whileLt 5 6 bundleReports) s m es t mt ∧
      traceCost es ≤ bundleTicks l bs q ∧
      (bs.foldl LocalReportCursor.advance q).ready l (p+6*bs.length) (p+6*bs.length) (readings t) ∧
      readings mt=bundleImages l bs q (readings m) := by
  induction bs generalizing q p s m with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero,List.foldl_nil,bundleTicks,bundleImages] at ready ⊢
    have endLoop : ¬s 5<s 6 := by
      change ¬readings s 5<readings s 6
      rw [ready.2.2.1,ready.2.2.2.1]; omega
    exact ⟨_,s,m,.whileDone endLoop,by simp [traceCost,tick,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra],
      ready,rfl⟩
  | cons b bs ih =>
    have tailEnd : p+6*(b::bs).length=(p+6)+6*bs.length := by simp; omega
    have guard : s 5<s 6 := by
      change readings s 5<readings s 6
      rw [ready.2.2.1,ready.2.2.2.1,tailEnd]; omega
    obtain ⟨a,t,mt,r₁,c₁,h₁,m₁⟩ := b.runs l q p _ description pub mac s m ready input.1
    rw [tailEnd] at h₁
    obtain ⟨e,u,mu,r₂,c₂,h₂,m₂⟩ := ih (q.advance b) (p+6) t mt h₁ (m₁ ▸ input.2)
    have r := Runs.whileStep guard r₁ r₂
    refine ⟨_,u,mu,r,?_,?_,?_⟩
    · change 1+traceCost (a++e) ≤ 1+b.cost l q+bundleTicks l bs (q.advance b)
      rw [show traceCost (a++e)=traceCost a+traceCost e from VPVNP.RAMBuckets.cost_append ..]; omega
    · simpa only [List.foldl_cons,tailEnd] using h₂
    · rw [m₂,m₁,bundleImages]

/-- The global descriptor cursors are the ones used in the exact operand list. -/
theorem local_fold_global (bs : List ReportBundle) (q : LocalReportCursor) :
    (bs.foldl LocalReportCursor.advance q).toReportCursor =
      bs.foldl ReportCursor.afterBundle q.toReportCursor := by
  induction bs generalizing q with
  | nil => rfl
  | cons b bs ih => exact ih (q.advance b)

/-- Only actual marked copies consume the compact use tail. -/
theorem local_fold_external (bs : List ReportBundle) (q : LocalReportCursor) :
    (bs.foldl LocalReportCursor.advance q).external=q.external+(bs.map ReportBundle.useCount).sum := by
  induction bs generalizing q with
  | nil => simp
  | cons b bs ih => simp [List.foldl_cons,ih,LocalReportCursor.advance,Nat.add_assoc]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportCellPrefix
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyOperandArray

/-- Cursor state immediately before publishing the two counters and guessing the compact tail. -/
def ReportCell.prepared {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (p : ℕ) (r : Reg → ℕ) :=
  let endPtr := l.bundleTable+6*(c.first+c.bundles.length)
  (c.localEnd q).ready l endPtr endPtr r ∧ r 0=p+6 ∧ r 7=c.number ∧
    r 4=c.external+c.supplied ∧ r 8=l.supplement+c.number*l.supplementStride

/-- Tick cost of the count and variable-size use descriptor preparations in this cell. -/
def ReportCell.prefixCost {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :=
  enterCell.slots+(c.countFrame q).cost .count+bundleTicks l c.bundles (c.localStart q)

/-- Native execution of the complete owned-cell prefix, with the actual memory image and
end cursors used by the width publisher and outer branch guesses. -/
theorem ReportCell.prefix_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (c : ReportCell l) (q : ReportCursor)
    (p description : ℕ) (hs : l.stable (readings s)) (hq : q.loaded (readings s))
    (cursor : (s 0).val=p) (input : c.PrefixInput q w p description (readings m)) :
    ∃ es t mt, Runs pub mac cellPrefix s m es t mt ∧ traceCost es ≤ c.prefixCost q ∧
      c.prepared q p (readings t) ∧ readings mt=c.prefixImage q (readings m) := by
  obtain ⟨a,t₁,r₁,c₁,enter⟩ := enterCell_runs pub mac s m l c p cursor hs input.headerFit
    input.supplement.1 input.supplement.2 input.row
  obtain ⟨step,number,start,_,first,last,ext,use,sbase,supp,rows,copies⟩ := enter
  have k₁ (j : Reg) (h : enterCell.keeps j=true) : readings t₁ j=readings s j := congrArg Fin.val (r₁.keepsReg h)
  have st₁ := l.stable_after r₁ hs (by decide)
  obtain ⟨_,_,par,g,H,zero,_,_⟩ := st₁
  obtain ⟨pack,desc,refs,prior⟩ := hq
  let f := c.countFrame q
  have lf : f.Loaded (readings t₁) := ⟨par,g,H,zero,(k₁ 20 (by decide)).trans pack,copies,ext,
    (k₁ 30 (by decide)).trans desc,(k₁ 31 (by decide)).trans refs,(k₁ 32 (by decide)).trans prior⟩
  obtain ⟨b,t₂,m₂,r₂,c₂,mimg,ext₂,desc₂,ref₂,prior₂⟩ := writer_runs f .count pub mac t₁ m lf input.countFit trivial
  have k₂ (j : Reg) (h : (writer .count).keeps j=true) : readings t₂ j=readings t₁ j :=
    congrArg Fin.val (r₂.keepsReg h)
  have stop : l.bundleTable+6*(c.first+c.bundles.length)=(l.bundleTable+6*c.first)+6*c.bundles.length := by omega
  have ready : (c.localStart q).ready l (l.bundleTable+6*c.first)
      ((l.bundleTable+6*c.first)+6*c.bundles.length) (readings t₂) :=
    ⟨l.stable_after (r₁.seq r₂) hs (by decide),
    ⟨(k₂ 20 (by decide)).trans ((k₁ 20 (by decide)).trans pack),desc₂,ref₂,prior₂⟩,
    (k₂ 5 (by decide)).trans first,(k₂ 6 (by decide)).trans (last.trans stop),ext₂,
    (k₂ 24 (by decide)).trans use,(k₂ 28 (by decide)).trans supp,(k₂ 29 (by decide)).trans rows⟩
  obtain ⟨e,t,mt,r₃,c₃,ending,img⟩ := bundleLoop_runs pub mac l description c.bundles (c.localStart q)
    (l.bundleTable+6*c.first) t₂ m₂ ready (mimg ▸ input.bundles)
  have rest := r₂.seq r₃
  refine ⟨_,t,mt,r₁.seq rest,?_,?_,?_⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost e) ≤ _
    rw [prefixCost,Nat.add_assoc]
    exact Nat.add_le_add c₁ (Nat.add_le_add c₂ c₃)
  · rw [← stop] at ending
    have k₃ (j : Reg) (h : (Code.seq (writer .count) (.whileLt 5 6 bundleReports)).keeps j=true) :
        readings t j=readings t₁ j := congrArg Fin.val (rest.keepsReg h)
    exact ⟨ending,(k₃ 0 (by decide)).trans step,(k₃ 7 (by decide)).trans number,
      (k₃ 4 (by decide)).trans start,(k₃ 8 (by decide)).trans sbase⟩
  · rw [img,mimg,ReportCell.prefixImage]

/-- The publisher derives the precise guess count by subtracting the physical first-bit
address from the advancing actual output cursor. -/
theorem ReportCell.external_end {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.localEnd q).external=c.external+c.supplied+c.tailWidth := by
  rw [localEnd,local_fold_external]
  simp [localStart,tailWidth,Nat.add_assoc]

theorem ReportCell.global_end {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.localEnd q).toReportCursor=c.after q := local_fold_global c.bundles (c.localStart q)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportCell
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Work for exactly this cell's compiled native instructions. -/
def ReportCell.work {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :=
  c.prefixCost q+publishCell.slots+(6*c.bits.length+6)

/-- Each step preserves the uniform outer inputs and advances the four persistent cursors.
The only choices are the emitted count and use flags of this one cell. -/
theorem ReportCell.runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (c : ReportCell l) (q : ReportCursor)
    (p description : ℕ) (hs : l.stable (readings s)) (hq : q.loaded (readings s))
    (cursor : (s 0).val=p) (input : c.Input q w p description (readings m)) :
    ∃ es t mt, Runs pub mac cellReports s m es t mt ∧ TraceOK es c.bits es.length ∧
      traceCost es ≤ c.work q ∧ l.stable (readings t) ∧ (c.after q).loaded (readings t) ∧
      (t 0).val=p+6 ∧ readings mt=c.image q (readings m) := by
  obtain ⟨a,u,mu,r₁,c₁,pre,img⟩ := c.prefix_runs pub mac s m l q p description hs hq cursor input.1
  obtain ⟨loc,ptr,num,start,sbase⟩ := pre
  obtain ⟨ls,lq,_,_,ext,_,supp,rows⟩ := loc
  have regs : c.PublishRegs (c.localEnd q) (readings u) := ⟨ls.1,num,start,sbase,ext,supp,rows⟩
  obtain ⟨b,t,mt,r₂,tr₂,cb,img₂,keep⟩ := publishGuess_runs pub mac u mu l c (c.localEnd q)
    regs (img ▸ input.2) (c.external_end q)
  have fields := r₁.unsigned_events (by decide)
  have tr₁ : TraceOK a [] a.length :=
    ⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (fields e he).1,fun e he => (fields e he).2⟩
  have run := r₁.seq r₂
  refine ⟨_,t,mt,run,?_,?_,l.stable_after run hs (by decide),?_,?_,?_⟩
  · rw [List.length_append,tr₂.1]
    simpa only [List.nil_append] using tr₁.append tr₂
  · rw [show traceCost (a++b)=traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..,cb,work,
      Nat.add_assoc]
    exact Nat.add_le_add_right c₁ _
  · rw [c.global_end q] at lq
    obtain ⟨packed,desc,refs,prior⟩ := lq
    exact ⟨(congrArg Fin.val (keep 20 (by decide) (by decide) (by decide))).trans packed,
      (congrArg Fin.val (keep 30 (by decide) (by decide) (by decide))).trans desc,
      (congrArg Fin.val (keep 31 (by decide) (by decide) (by decide))).trans refs,
      (congrArg Fin.val (keep 32 (by decide) (by decide) (by decide))).trans prior⟩
  · exact (congrArg Fin.val (keep 0 (by decide) (by decide) (by decide))).trans ptr
  · rw [img₂,img,image]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportBatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Physical memory after preparing the actual owned cells, in their stable order. -/
def cellImages {l : ReportLayout} : List (ReportCell l) → ReportCursor → (ℕ → ℕ) → ℕ → ℕ
  | [],_,m => m
  | c::cs,q,m => cellImages cs (c.after q) (c.image q m)

/-- Sum of the actual variable cell charges and loop tests. -/
def cellTicks {l : ReportLayout} : List (ReportCell l) → ReportCursor → ℕ
  | [],_ => 1
  | c::cs,q => 1+c.work q+cellTicks cs (c.after q)

/-- The descriptor pointer and count advance together over all weighted copies. -/
theorem bundleOperands_length (bs : List ReportBundle) (q : ReportCursor) (p : ℕ) :
    (bundleOperands bs q p).length=weightedCopies bs := by
  induction bs generalizing q p with
  | nil => rfl
  | cons b bs ih => simp [bundleOperands,weightedCopies,ih]

theorem fold_prior (bs : List ReportBundle) (q : ReportCursor) :
    (bs.foldl ReportCursor.afterBundle q).prior=q.prior+weightedCopies bs := by
  induction bs generalizing q with
  | nil => simp [weightedCopies]
  | cons b bs ih => simp [List.foldl_cons,ih,ReportCursor.afterBundle,weightedCopies,Nat.add_assoc]

/-- Number of five-word descriptors at the end of one cell. -/
theorem ReportCell.after_prior {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.after q).prior=q.prior+(c.operands q).length := by
  simp [after,fold_prior,operands,ReportCursor.afterCounts,bundleOperands_length,Nat.add_assoc,countFrame]

/-- The aggregate count passed in frame slot 35 is the true emitted list length. -/
theorem cellOperands_count {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    (cs.foldl (fun a c => c.after a) q).prior=q.prior+(cellOperands cs q).length := by
  induction cs generalizing q with
  | nil => simp [cellOperands]
  | cons c cs ih => simp [cellOperands,List.foldl_cons,ih,c.after_prior,Nat.add_assoc]

theorem cells_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor) (p description : ℕ) (s : Bank w) (m : Memory w)
    (stable : l.stable (readings s)) (loaded : q.loaded (readings s)) (ptr : (s 0).val=p)
    (stop : (s 1).val=p+6*cs.length) (input : cellInputs w description cs q p (readings m)) :
    ∃ es t mt, Runs pub mac (.whileLt 0 1 cellReports) s m es t mt ∧ TraceOK es (reportBits cs) es.length ∧
      traceCost es ≤ cellTicks cs q ∧ (cs.foldl (fun a c => c.after a) q).loaded (readings t) ∧
      readings mt=cellImages cs q (readings m) := by
  induction cs generalizing q p s m with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at stop
    have guard : ¬s 0<s 1 := by change ¬(s 0).val<(s 1).val; rw [ptr,stop]; omega
    exact ⟨_,s,m,.whileDone guard,by simp [TraceOK,tick,reportBits],
      by simp [cellTicks,traceCost,tick,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra],loaded,rfl⟩
  | cons c cs ih =>
    have endAddr : p+6*(c::cs).length=(p+6)+6*cs.length := by simp; omega
    have guard : s 0<s 1 := by change (s 0).val<(s 1).val; rw [ptr,stop,endAddr]; omega
    obtain ⟨a,u,mu,r₁,tr₁,c₁,st,ld,p',m₁⟩ := c.runs pub mac s m l q p description stable loaded ptr input.1
    have stp : (u 1).val=(p+6)+6*cs.length := (congrArg Fin.val (r₁.keepsReg (by decide))).trans (stop.trans endAddr)
    obtain ⟨b,t,mt,r₂,tr₂,c₂,final,image⟩ := ih (c.after q) (p+6) u mu st ld p' stp (m₁ ▸ input.2)
    refine ⟨_,t,mt,.whileStep guard r₁ r₂,?_,?_,final,?_⟩
    · simpa only [reportBits,List.flatMap_cons,List.length_cons,List.length_append] using (tr₁.append tr₂).cons_tick
    · change 1+traceCost (a++b) ≤ 1+c.work q+cellTicks cs (c.after q)
      rw [show traceCost (a++b)=traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]; omega
    · rw [image,m₁,cellImages]

/-- The actual pre-call owner traversal installs the true operand count and every physically
addressed report bit, private checker binding and tally descriptor. Only the represented
cell bits are guessed. All arithmetic and delivery preconditions refer to real input words
and the explicitly given intermediate memory writes. -/
theorem prepareCellReports_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor)
    (description : ℕ) (fp : (pub 0).val=l.frame) (zero : q.prior=0)
    (seed : l.seed q cs.length (readings m)) (frame : l.frame+95<2^w) (ctl : l.control+27<2^w)
    (headerRoom : l.headers+6*cs.length<2^w) (raw : l.fieldWidth+l.bodyCap<2^w)
    (input : cellInputs w description cs q l.headers (readings m)) :
    ∃ es t mt, Runs pub mac prepareCellReports s m es t mt ∧ TraceOK es (reportBits cs) es.length ∧
      traceCost es ≤ prepareSetup.slots+cellTicks cs q+(writeFrame 32 60 61 35).slots ∧
      readings mt=Function.update (cellImages cs q (readings m)) (l.frame+35) (cellOperands cs q).length := by
  obtain ⟨a,u,r₁,c₁,st,ld,ptr,stop⟩ := prepareSetup_runs pub mac s m l q cs.length fp zero seed frame ctl headerRoom raw
  obtain ⟨b,y,my,r₂,tr₂,c₂,final,img⟩ := cells_run pub mac l cs q l.headers description u m st ld ptr stop input
  let z := NatState.ofWords y my
  have count : z.reg 32=(cellOperands cs q).length := by
    have he := final.2.2.2
    change readings y 32=(cellOperands cs q).length
    simpa [cellOperands_count,zero] using he
  have safe : (writeFrame 32 60 61 35).fixedSafe w (readings pub) z := by
    simp [writeFrame,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,readings,fp]; omega
  obtain ⟨d,t,mt,r₃,c₃,e₃⟩ := (writeFrame 32 60 61 35).runFixed pub mac y my safe
  have plain {code : Code} {s₀ m₀ xs s₁ m₁} (r : Runs pub mac code s₀ m₀ xs s₁ m₁) (h : code.unsigned=true) :
      TraceOK xs [] xs.length :=
    ⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (r.unsigned_events h e he).1,fun e he => (r.unsigned_events h e he).2⟩
  refine ⟨_,t,mt,r₁.seq (r₂.seq r₃),?_,?_,?_⟩
  · simpa only [List.length_append,List.nil_append,List.append_nil] using
      (plain r₁ (by decide)).append (tr₂.append (plain r₃ (by decide)))
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost d) ≤ _
    omega
  · have he := congrArg NatState.mem e₃
    change readings mt=((writeFrame 32 60 61 35).fixedEval (readings pub) z).mem at he
    rw [he]
    have hm : z.mem=cellImages cs q (readings m) := img
    simp [writeFrame,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,readings,fp,count,hm]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Once the actual report stream is fixed, two native returns are identical in every
event, register and shared-memory word, including all original load/store histories. -/
theorem prepareCellReports_unique {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m a t mt b u mu} (ra : Runs pub mac prepareCellReports s m a t mt)
    (rb : Runs pub mac prepareCellReports s m b u mu)
    (choice : a.flatMap TeamRAM.Event.choices=b.flatMap TeamRAM.Event.choices) :
    a=b ∧ t=u ∧ mt=mu :=
  unique_returns (c := prepareCellReports) (by decide) ra rb
    (tail := []) (tail' := []) (by simpa using choice)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportWrites
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit Packing.BottomReports

/-- One physically contiguous block of report words written by the owner. -/
structure ReportWrite where
  /-- Absolute destination. -/
  address : ℕ
  /-- The actual successive natural scalar values. -/
  data : List ℕ

/-- Consecutive native stores as a numerical memory update. -/
def ReportWrite.apply (s : ReportWrite) (m : ℕ → ℕ) := Writer.write m s.address s.data

/-- Chronological execution of a list of compact write intervals. -/
def applyWrites (m : ℕ → ℕ) (ss : List ReportWrite) := ss.foldl (fun x s => s.apply x) m

/-- The actual bit-reference block and the five-word descriptor block of one writer. -/
def operandWrites (f : DiagonalTallyOperandArray.Frame) (k : DiagonalTallyOperandArray.Kind) : List ReportWrite :=
  [⟨f.refs,List.ofFn fun i : Fin (f.nrefs k) => f.refValue k i.val⟩,
   ⟨f.descriptors,List.ofFn fun i : Fin (5*f.nrows k) => f.field k i.val⟩]

/-- Chronological outputs for one original retained site. -/
def ReportBundle.writes (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) :=
  [⟨q.packed,TallySidecar.fields b.positions⟩,⟨q.supplement,(b.rows q).flatMap CellSparse.Packet.record⟩] ++
    operandWrites (b.frame l q.toReportCursor q.external) .unary

/-- The compact memory writes of all bundles in their stable physical order. -/
def bundleWrites (l : ReportLayout) : List ReportBundle → LocalReportCursor → List ReportWrite
  | [],_ => []
  | b::bs,q => b.writes l q ++ bundleWrites l bs (q.advance b)

/-- Per-cell counter, width and sampled report words after emitting the physical bindings. -/
def ReportCell.finalWrites {l : ReportLayout} (c : ReportCell l) (endCursor : LocalReportCursor) :
    List ReportWrite :=
  [⟨l.counters+2*c.number,[endCursor.previousRows,endCursor.supplement-(l.supplement+c.number*l.supplementStride)]⟩,
   ⟨l.tailWidths+c.number,[endCursor.external-(c.external+c.supplied)]⟩,
   ⟨c.external+c.supplied,c.bits.map Bool.toNat⟩]

/-- True compact layout of the entire cell, including the scalar words in the typed task input. -/
def ReportCell.writes {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :=
  operandWrites (c.countFrame q) .count ++ bundleWrites l c.bundles (c.localStart q) ++
    c.finalWrites (c.localEnd q)

/-- Complete chronological plan for the true owned headers. -/
def cellWrites {l : ReportLayout} : List (ReportCell l) → ReportCursor → List ReportWrite
  | [],_ => []
  | c::cs,q => c.writes q ++ cellWrites cs (c.after q)

/-- Final dynamic count in the real frame word, after all owned-cell writes. -/
def prepareWrites {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :=
  cellWrites cs q ++ [⟨l.frame+35,[(cellOperands cs q).length]⟩]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportRanges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BottomReports

/-- The number of compact packed source scalars in a list of genuine original bundles. -/
def packedWords (bs : List ReportBundle) := (bs.map fun b => 1+3*b.positions.length).sum

/-- Scalar length of the emitted supplemental checker rows for these genuine bundles. -/
def supplementWords (bs : List ReportBundle) := (bs.map fun b => 9*b.positions.length+6).sum

/-- Total compact source-word stream of the selected team. -/
def teamPacked {l : ReportLayout} (cs : List (ReportCell l)) := (cs.map fun c => packedWords c.bundles).sum

/-- Half-open containment of the entire store block, allowing zero-word arrays. -/
def ReportWrite.within (s : ReportWrite) (a b : ℕ) := a ≤ s.address ∧ s.address+s.data.length ≤ b

/-- The four physical output streams over a contiguous sequence of original bundles. -/
def bundleRange (q e : LocalReportCursor) (s : ReportWrite) :=
  s.within q.packed e.packed ∨ s.within q.refs e.refs ∨
    s.within q.descriptors e.descriptors ∨ s.within q.supplement e.supplement

/-- The three globally contiguous output streams shared by all cells of one owner. -/
def cursorRange (q e : ReportCursor) (s : ReportWrite) :=
  s.within q.packed e.packed ∨ s.within q.refs e.refs ∨ s.within q.descriptors e.descriptors

/-- All other stores lie in the true global cell's supplemental rows, counter pair,
width word or freshly guessed tail of the receiving bank. -/
def cellRange {l : ReportLayout} (c : ReportCell l) (s : ReportWrite) :=
  let a := l.supplement+c.number*l.supplementStride
  s.within a (a+supplementWords c.bundles) ∨ s.within (l.counters+2*c.number) (l.counters+2*c.number+2) ∨
    s.within (l.tailWidths+c.number) (l.tailWidths+c.number+1) ∨
    s.within (c.external+c.supplied) (c.external+c.supplied+c.tailWidth)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteEvaluatorCubeBanksAllocation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open RoutingISA BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open BorderVNP.Cube.Padding.Banks DiagonalTallyAllocation DiagonalTallyPacketEmit

variable {F : Type*} [Fintype F] (a : CubeArena.Layout)
variable (table : TableEntry a.n a.b a.h a.K a.s → F) (B : Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ)

local notation "stop" => CubeConstants.arenaEnd a.stop (CubeDeck.entry table)
local notation "width" => argumentWidth a.n a.b a.h a.K a.s

/-- Use the true cube shape and the maximal public vertex count in the report allocation. -/
noncomputable def sizes : Bounds := {B with vertices := a.vertexCap, cubeWidth := width}

/-- The report controls and supplemental row source banks begin after the fixed field deck. -/
noncomputable def before : BeforeTasks := ⟨stop,sizes a B⟩

/-- Lookup rows, bit references and selected scalar words follow all signed task windows. -/
noncomputable def after : AfterTasks := ⟨l.windowsEnd (before a table B).limit sw bw,sizes a B⟩

/-- Frame supplied to the scalar cube lookup. The dynamic count is exactly the
published number of owned triples. -/
noncomputable def frame (count : ℕ) : Frame :=
  ⟨count,a.vertexBase,a.stop+2,(after a table B l sw bw).lookupRefs,(after a table B l sw bw).lookupRows,
    a.stop,a.stop+1,width,Fintype.card (Vertex (a.n+1))⟩

end FiniteEvaluator.CubeAllocation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportChoiceCover
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Every terminating native path has exactly the prescribed shape of choices, writes
the count and use bits from that very tape, and pays the sparse stage clock. The
arithmetic input condition is evaluated for each possible report tape. -/
theorem prepareCellReports_cover {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor)
    (description : ℕ) (fp : (pub 0).val=l.frame) (zero : q.prior=0)
    (seed : l.seed q cs.length (readings m)) (frame : l.frame+95<2^w) (ctl : l.control+27<2^w)
    (headerRoom : l.headers+6*cs.length<2^w) (raw : l.fieldWidth+l.bodyCap<2^w)
    (input : ∀ a : ℕ → Bool, cellInputs w description (tapeCells a 0 cs) q l.headers (readings m))
    {es t mt} (run : Runs pub mac prepareCellReports s m es t mt) :
    ∃ a : ℕ → Bool, let rows := tapeCells a 0 cs
      TraceOK es (reportBits rows) es.length ∧
      traceCost es ≤ prepareSetup.slots+cellTicks rows q+(writeFrame 32 60 61 35).slots ∧
      readings mt=Function.update (cellImages rows q (readings m)) (l.frame+35) (cellOperands rows q).length := by
  let n := (reportBits cs).length
  let stream := es.flatMap TeamRAM.Event.choices++List.replicate n false
  let a : ℕ → Bool := fun i => stream[i]?.getD false
  have long : n ≤ stream.length := by simp [stream]
  have exactBits : reportBits (tapeCells a 0 cs)=stream.take n := by
    rw [tapeCells_bits]
    apply List.ext_getElem
    · simp [reportSlice,n,long]
    · intro i hi hj
      have fit : i<stream.length := by simp [reportSlice] at hi; omega
      simp [reportSlice,a,fit]
  obtain ⟨fs,u,mu,r,tr,cost,mem⟩ := prepareCellReports_runs pub mac s m l (tapeCells a 0 cs) q description
    fp zero (by simpa using seed) frame ctl (by simpa using headerRoom) raw (input a)
  have same : es.flatMap TeamRAM.Event.choices++List.replicate n false=fs.flatMap TeamRAM.Event.choices++stream.drop n := by
    rw [tr.2.1,exactBits,List.take_append_drop]
  obtain ⟨rfl,_,rfl⟩ := unique_returns (c := prepareCellReports) (by decide) run r same
  exact ⟨a,tr,cost,mem⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedPrepReports
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM

variable {w : ℕ} {l : ReportLayout} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

variable {m : Memory w} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8) (s : Bank w)

/-- Given a tape, the report stage has a native return whose post-memory contains
the exact guess words, sidecar bindings, physical operand arrays and their count. -/
theorem exists_reportReturn (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (tape : ReportTape cs) :
    ∃ x : Returns prepareCellReports pub mac s m, let rows := cellsOfTape cs tape
      TraceOK x.val.1 (List.ofFn tape) x.val.1.length ∧
      traceCost x.val.1 ≤ prepareSetup.slots+cellTicks rows q+(writeFrame 32 60 61 35).slots ∧
      readings x.val.2.2=Function.update (cellImages rows q (readings m)) (l.frame+35) (cellOperands rows q).length := by
  obtain ⟨es,t,mt,r,tr,cost,image⟩ := prepareCellReports_runs pub mac s m l (cellsOfTape cs tape) q description
    seed.framePointer seed.first (by simpa [cellsOfTape] using seed.seeded) seed.frameRoom seed.controlRoom
    (by simpa [cellsOfTape] using seed.headerRoom) seed.rawRoom (seed.inputs _)
  exact ⟨⟨(es,t,mt),r⟩,by simpa only [cellsOfTape_bits] using tr,cost,image⟩

/-- The equivalence includes every native return, with its own chronological event
sequence, final register bank and shared memory. It works for an empty owner too. -/
noncomputable def reportReturnEquiv (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) : ReportTape cs ≃ Returns prepareCellReports pub mac s m := by
  apply Equiv.ofBijective (fun tape => (exists_reportReturn seed mac s tape).choose)
  constructor
  · intro a b same
    have ha := (exists_reportReturn seed mac s a).choose_spec.1.2.1
    have hb := (exists_reportReturn seed mac s b).choose_spec.1.2.1
    dsimp only at same
    rw [same] at ha
    exact List.ofFn_injective (ha.symm.trans hb)
  · intro x
    obtain ⟨a,tr,_,_⟩ := prepareCellReports_cover pub mac s m l cs q description
      seed.framePointer seed.first seed.seeded seed.frameRoom seed.controlRoom seed.headerRoom seed.rawRoom
      seed.inputs x.property
    let tape : ReportTape cs := fun i => a i.val
    have bits : reportBits (tapeCells a 0 cs)=List.ofFn tape := by simp [tape,tapeCells_bits,reportSlice]
    let y := (exists_reportReturn seed mac s tape).choose
    have same := prepareCellReports_unique y.property x.property
      ((exists_reportReturn seed mac s tape).choose_spec.1.2.1.trans (tr.2.1.trans bits).symm)
    exact ⟨tape,Subtype.ext (Prod.ext same.1 (Prod.ext same.2.1 same.2.2))⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteEvaluatorCubeBanksNative
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical Padding.Banks TeamRowSources
open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop : ℕ} {initial final : Memory w}

end FiniteEvaluator.CubeTriple

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally Padding.Banks
open FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (t : Fin (R+1))

/-- Place the paper's finite packet plan in the native length-only routing arena.
The secondary header starts immediately after the supplied geometry allocation. -/
def planArena (L : FieldPacketPlan N F) (R header profile cells cables maxRows stride : ℕ) : CubeArena.Layout :=
  ⟨⟨header,L.alphabet,L.dimension+1,L.blocks,profile,declarationCap L.dimension L.alphabet L.blocks L.bitWidth L.copies L.supply⟩,
    L.dimension,L.bitWidth,L.copies,L.alternatives,L.supply,cells,cables,maxRows,R+1,stride⟩

variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (B : DiagonalTallyAllocation.Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ)
variable (pub : Arg → Word w)

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenSuffix
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OpenSuffix

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube Packing

/-- The four fixed instructions following the completed native vertex scan. -/
def code : Code := .block [Padding.verify,HostScatter.program,BundleDirectory.program,CellControlRows.program]

/-- Actual marker-sorted bundle groups and the true tables addressed by the suffix. -/
structure Inputs where
  /-- The stable producer's input and output addresses. -/
  bundles : BundleDirectory.Layout
  /-- Original six-word headers in each cell's sorted order. -/
  groups : ℕ → List BottomReports.BundleHeader
  /-- Width of the physical sorted array. -/
  sortWidth : ℕ
  /-- Addresses of the six-word and four-word per-owned-cell control rows. -/
  control : CellControlRows.Layout

variable {w : ℕ} (H : Inputs) (base : ℕ) (initial : ℕ → ℕ)

/-- The real cable copy into the endpoint cells, after the read-only padding test. -/
def hostImage :=
  let host := HostScatter.Layout.fromFrame base initial
  host.prefix initial host.count

/-- The marker-free bundle table and range stores occur after the cable copies. -/
def Inputs.bundleImage := H.bundles.image H.groups (hostImage base initial) H.bundles.cells

/-- Final image includes the common owned-cell count published in frame word 90. -/
def Inputs.image := H.control.published (H.bundleImage base initial)

/-- Numerical and physical input premises of the four native subroutines, using
the actual preceding writer's image at each boundary. -/
structure Ready (w : ℕ) : Prop where
  paddingHeader : Padding.HeaderFits w base initial
  padding : (Padding.Layout.fromFrame base initial).Fits w initial
  host : (HostScatter.Layout.fromFrame base initial).Fits w initial
  frameRoom : base+94 < 2^w
  headerRoom : initial (base+63)+8 < 2^w
  bundleLoaded : H.bundles.loaded base (hostImage base initial)
  bundleFit : H.bundles.Fits w H.sortWidth
  sections : H.bundles.Sections H.groups H.sortWidth (hostImage base initial)
  total : BundleDirectory.«prefix» H.groups H.bundles.cells=H.bundles.bundles
  controlBase : H.control.frame=base
  fields : H.control.Fields (H.bundleImage base initial)
  controls : H.control.Room w

/-- Chronological bound on this suffix, charging the true local widths and group counts. -/
def Inputs.cost :=
  let p := Padding.Layout.fromFrame base initial
  let h := HostScatter.Layout.fromFrame base initial
  p.budget initial + (68+82*h.count+22*h.incident initial +
    (BundleDirectory.setup.slots+16*H.bundles.cells+30*H.bundles.bundles+1 +
      (CellControlRows.setup.slots+H.control.cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots)))

variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {mem : Memory w}

/-- The four actual output arrays of the bundle and control producers begin
at or above the end of the immutable cube deck. -/
structure AfterDeck (deckEnd : ℕ) : Prop where
  ranges : deckEnd ≤ H.bundles.ranges
  bundles : deckEnd ≤ H.bundles.output
  four : deckEnd ≤ H.control.four
  six : deckEnd ≤ H.control.six

variable {F : Type*} [Fintype F] {n b h K d : ℕ}
variable (P : CubePacket.Inputs n b h K d F) (a : CubeArena.Layout) (deckEnd : ℕ)

end FiniteEvaluator.OpenSuffix

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportAllocatedWrites
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyAllocation RoutingISA

/-- The actual source and output bank assignments and the physical volume ceilings.
The finite global ordinal is shared by the receive bank, counters, width and supplement. -/
structure ReportAllocation (pre : BeforeTasks) (post : AfterTasks) (banks : CellBanks.Layout)
    (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor) : Prop where
  /-- The receiving banks have one index per physical cell. The later report tables can reserve more rows. -/
  bankCells : banks.cells ≤ pre.bound.cells
  postCells : post.bound.cells=pre.bound.cells
  /-- Public frame, receive banks and earlier source data precede the pre-task scratch. -/
  frameBefore : l.frame+96 ≤ banks.bankStart
  bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start
  /-- Typed call windows fit between the two named partitions. -/
  preBefore : pre.limit ≤ post.start
  /-- Actual pre-task pointers. -/
  headers : l.headers=pre.six
  table : l.bundleTable=pre.bundleTable
  widths : l.tailWidths=pre.tailWidths
  supplement : l.supplement=pre.supplement
  stride : l.supplementStride=pre.bound.supplementStride
  counters : l.counters=pre.counters
  /-- Fixed dimensional controls and actual initial global cursors. -/
  gadgets : l.gadgets=post.bound.gadgets
  countWidth : l.countWidth=post.bound.countWidth
  initial : q=⟨post.packed,post.descriptors,post.refs,0⟩
  /-- One distinct global cell number per genuine owned row. -/
  owned : ∃ ix : Fin cs.length ↪ Fin banks.cells, ∀ i, cs[i].number=(ix i).val
  /-- Receiving-bank base and true original-plus-guessed width of each row. -/
  receiving : ∀ c∈cs, c.external=banks.bank c.number ∧ c.supplied+c.tailWidth ≤ banks.stride
  /-- Actual supplemental record words of each owned cell. -/
  supplements : ∀ c∈cs, supplementWords c.bundles ≤ pre.bound.supplementStride
  /-- Total genuine original bundle count, maximum one-copy marks, and expanded weighted copies. -/
  bundleCount : (cs.map fun c => c.bundles.length).sum ≤ post.bound.bundles
  marked : ∀ c∈cs, ∀ b∈c.bundles, b.positions.length ≤ post.bound.marked
  uses : teamWeighted cs ≤ post.bound.uses

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenReadback
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OpenSuffix

open VPVNP.BurstRAM BorderVNP.Cube RoutingISA

/-- Readable numerical controls for the receiving cells and compact output arrays. -/
structure Placement (H : Inputs) (a : CubeArena.Layout) (allocated : DiagonalTallyAllocation.BeforeTasks)
    (base : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Frame word 72 points to the real two-word receiving-cell directory. -/
  pointer : mem (base+72) = a.hostDirectory
  /-- Each second directory word is the address of its actual receiving-cell bank. -/
  bank : ∀ c < a.cells, mem (a.hostDirectory+2*c+1)=a.cellBank+c*a.cellStride
  /-- Every owned endpoint of a delivered cable fits the assigned receiving-cell stride. -/
  ends : let host := HostScatter.Layout.fromFrame base mem
    ∀ i < host.count, ∀ side, host.Owned mem i side →
      host.cell mem i side < a.cells ∧ mem (host.relative+2*i+side.toNat)+host.width mem i ≤ a.cellStride
  /-- Compacted per-cell range directory in the report reservation. -/
  ranges : H.bundles.ranges = allocated.ranges
  /-- Six-word bundle rows in the same report reservation. -/
  bundles : H.bundles.output = allocated.bundleTable
  /-- Four-word owned-cell control array. -/
  four : H.control.four = allocated.four
  /-- Six-word owned-cell control array. -/
  six : H.control.six = allocated.six

variable {w n b h K d : ℕ} {F : Type*} (H : Inputs) (a : CubeArena.Layout)
variable (allocated : DiagonalTallyAllocation.BeforeTasks) (deckEnd : ℕ)
variable (P : CubePacket.Inputs n b h K d F) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r z : Bank w} {mem out : Memory w} {es : List (TeamRAM.Event w)}

end FiniteEvaluator.OpenSuffix

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (t : Fin (R+1))
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (B : DiagonalTallyAllocation.Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ)
variable (pub : Arg → Word w)

variable (H : OpenSuffix.Inputs)
variable {mac : TeamOpcode.Macros w 8} {r z : Bank w} {es : List (TeamRAM.Event w)} {mem out : Memory w}

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open VPVNP.BurstRAM BorderVNP.Cube RoutingISA Packing
open RoutingOutputs

variable (a : CubeArena.Layout) (frame : ℕ) (mem : ℕ → ℕ)

theorem host_order :
    a.header.header ≤ a.cellBank ∧ a.publicBase+a.cells ≤ a.cellBank ∧
      a.ordinalBase+a.cables ≤ a.cellBank ∧ a.hostDirectory+2*a.cells ≤ a.cellBank ∧
      a.pairDirectory+3*a.alphabet^2 ≤ a.cellBank ∧ a.vertexBase ≤ a.cellBank := by
  obtain ⟨_,cells,owners,pair,host,records,pairBase,_⟩ := a.writer_order
  have group := a.group_order
  have power : a.ordinalBase+a.cables=a.powerBase := rfl
  have later : a.pairBase ≤ a.cellBank := Nat.le_add_right ..
  have vertex : a.vertexBase ≤ a.publicBase := Nat.le_add_right ..
  omega

end FiniteEvaluator.CubeAllocation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenLayouts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open Packing DiagonalTallyAllocation FiniteEvaluator

variable (t : Layout)

/-- Pointers from signed controls 18–21 and the true frame bundle and cell counts. -/
noncomputable def Layout.bundleLayout (frame control bundles : ℕ) : BundleDirectory.Layout :=
  ⟨frame,control,t.cube.cells,bundles,t.before.ranges,t.before.bundleTable,t.p.bundlePayload,t.p.bundleInverse⟩

/-- Native per-owned-cell controls use the same geometry, receiving banks, and
report reservations as the subsequent signed task and scanner. -/
noncomputable def Layout.controlRows (team frame offsets control live ports : ℕ) : CellControlRows.Layout :=
  { t.tasks team frame offsets control with
    ports := ports, live := live, four := t.before.four, supplemental := t.before.supplement,
    stride := t.before.bound.supplementStride, counters := t.before.counters, merged := t.before.merged,
    reportWords := 1+t.before.bound.gadgets*(1+t.before.bound.countWidth), six := t.before.six,
    ranges := t.before.ranges }

/-- The bundle groups of the fixed native suffix follow the geometry sort's stable
source order, including empty cells. -/
noncomputable def Layout.openInputs (team frame offsets control live ports bundles b : ℕ)
    (owner : Fin bundles → Fin t.cube.cells) (header : Fin bundles → BottomReports.BundleHeader) : OpenSuffix.Inputs :=
  ⟨t.bundleLayout frame control bundles,BundleDirectory.groups owner header,2^b,
    t.controlRows team frame offsets control live ports⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteEvaluatorFragmentReportWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator Packing BorderVNP.Cube VPVNP.BurstRAM RoutingISA.Evaluator ScheduleClock

/-- The immutable part of the primary frame and the actual cell bank pointers
at a scalar report exit. A signed report may additionally write the descriptor count at frame word 35. -/
structure ReportWords (a : Layout) (frame : ℕ) (initial written result : ℕ → ℕ) (signed : Bool := false) : Prop where
  primary : frame+112 ≤ a.cube.header.header
  lower : ∀ x < a.cube.header.header, x≠frame+13 → x≠frame+46 → x≠frame+90 → (signed = true → x≠frame+35) → result x=initial x
  banks : ∀ c<a.cube.cells, result (a.cube.hostDirectory+c*2+1)=written (a.cube.hostDirectory+c*2+1)

variable (a : Layout) {team frame offsets control live ports bundles b : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (hdr : Fin bundles → BottomReports.BundleHeader)

variable {a : Layout} {initial written result : ℕ → ℕ} {signed : Bool} (h : ReportWords a frame initial written result signed)

include h

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end


