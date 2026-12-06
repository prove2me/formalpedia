-- Prove2me | Definitions.hex_9d.hex_ad.Def_SscGraphBuffers
-- name    : SscGraphBuffers
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:30:56.529127+00:00
-- url     : https://prove2.me/theorems/9dad9bf6-6028-5cd6-b38a-bf4050114634
-- title:
--   Storage of actual graph visits
-- statement:
--   Apply the uniform space bounds to internal calls and to native leaf returns.

import Definitions.hex_e4.hex_5a.Def_SscVisitInvariants
import Definitions.hex_fd.hex_94.Def_SscVisitBuffers

namespace Ssc.D1.VisitInvariants

open VisitGeometry NodeStore WordCode WordFunction

variable {C deg cutoff d k R} {I : Input} {entry : Entry I} {w : Fin (d+1)→Bool} {mon : (wordPolynomial (R:=ℤ) w).Monic}

theorem shifts (V : Placed I entry w mon k cutoff (degreeLimit I.s)) (inv : At C V.doc V.depth V.precision)
    (h : Admissible C deg I) :
    2*NodeFrame.half (VisitGraph.ctx k cutoff (2^(d+1)) I w) V.N≤VisitCharges.shifts C I.s := by
  unfold NodeFrame.half NodeDimensions.half
  rw [V.edges]
  have cnt := inv.edges.trans h.2.2.2.2.2.1
  have bound := min_le_left (3*V.doc.graph.edges) (2^V.P.a)
  unfold VisitCharges.shifts
  change 2*min (3*V.doc.graph.edges) (2^V.P.a)≤_
  omega

theorem buffers (V : Placed I entry w mon k cutoff (degreeLimit I.s)) (inv : At C V.doc V.depth V.precision)
    (h : Admissible C deg I) (bounds : VisitParameters.Bounds C I d k R) (height : V.depth≤VisitCharges.limit C I.s) :
    GridSpace.Buffers (VisitGraph.ctx k cutoff (2^(d+1)) I w) V.N V.raw R := by
  let ctx := VisitGraph.ctx k cutoff (2^(d+1)) I w
  have cap (t : Grid V.P.a) := ((precision V inv t).trans (upper h)).trans bounds.precision
  refine ⟨fits h inv bounds height,?_,bounds.levels,(shifts V inv h).trans bounds.shifts,bounds.points,?_,?_⟩
  · simpa only [VisitGraph.ctx,List.length_ofFn] using bounds.width
  · intro i hi
    let t : Grid V.P.a := i
    have eq : t.val=i := ZMod.val_natCast_of_lt (hi.trans_eq V.total)
    exact (congrArg (NodeFrame.v ctx V.N) eq).symm.le.trans ((V.current t).le.trans (cap t))
  · intro i _ j _
    exact (V.length i j).le.trans (GridSpace.blockFit bounds.levels bounds.width (cap _))

theorem leaf {D : VisitGraph.Description I entry w mon k} {depth p B top} (alu : BinaryMagnitude.Sound) (h : Admissible C deg I)
    (inv : At C D depth p) (bounds : VisitParameters.Bounds C I d k R) (height : depth≤top) (global : top=VisitCharges.limit C I.s)
    (store : FrameCapacity.room (GridSpace.capacity R) top≤B) (small : D.graph.edges≤cutoff) (trail : List Bool) (prior : FrameUsage.paid R depth trail) :
    let ctx := VisitGraph.ctx k cutoff (2^(d+1)) I w
    let native := VisitGraph.native I entry w mon k B cutoff
    let N := BranchSelection.node D depth p
    NodeMoves.path alu ctx B native (NodeMoves.state (NodeFrame.initial N) trail) (NodeMoves.returned ctx (VisitGraph.answer D p) trail) 3 := by
  intro ctx native N
  have nfit := fits h inv bounds (height.trans_eq global)
  have h1 := (FrameUsage.ordinary (FrameUsage.entry nfit) prior height).trans store
  have h2 := (FrameUsage.leaf nfit prior height).trans store
  have block : (VisitGraph.answer D p).length≤GridSpace.block R := (BlockWords.width _).le.trans (GridSpace.blockFit bounds.levels bounds.width nfit.precision)
  have h3 := (FrameUsage.answer block prior height).trans store
  have ok : native (NodeMoves.pending N.directory p trail) (VisitGraph.answer D p) := by
    obtain ⟨b,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt inv.positive)
    exact ⟨h2,D,b,trail,small,by rw [eq]; rfl,by rw [eq]⟩
  exact NodeMoves.leaf h1 h2 h3 ok (NodeCommands.enterLeaf alu ctx N ((BranchSelection.edgeCount D depth p).symm ▸ small))

end Ssc.D1.VisitInvariants


