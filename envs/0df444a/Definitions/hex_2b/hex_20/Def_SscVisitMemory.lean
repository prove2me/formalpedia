-- Prove2me | Definitions.hex_2b.hex_20.Def_SscVisitMemory
-- name    : SscVisitMemory
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:31:05.327227+00:00
-- url     : https://prove2.me/theorems/2b20c7a6-0150-587c-af53-abe00f6778e6
-- title:
--   Workspace of the complete interpreter
-- statement:
--   Bound the root input, configuration and suspended stack by one polynomial in the original size.

import Definitions.hex_e4.hex_5a.Def_SscVisitInvariants

namespace Ssc.D1.VisitMemory

open WordCode WordFunction

theorem rawLength (I : Input) : ((encode I).flatMap symbolBits).length=2*(encode I).length := by
  suffices h : ∀ws : List Symbol,(ws.flatMap symbolBits).length=2*ws.length from h _
  intro ws
  induction ws with
  | nil => rfl
  | cons sym ws ih =>
    have size : (symbolBits sym).length=2 := by cases sym <;> rfl
    simp only [List.flatMap_cons,List.length_append,List.length_cons,size,ih]; omega

theorem threshold (switch : ℕ) (I : Input) (big : 2≤I.s) :
    RootControl.threshold switch I.s I.edges≤I.s+(encode I).length+2 := by
  unfold RootControl.threshold
  split
  · have h := VisitParameters.header I; omega
  · have log : 0<NodeDimensions.logScale I.s := by rw [VisitInvariants.log big]; exact Nat.clog_pos (by decide) (by omega)
    have pos : 0<(NodeDimensions.logScale I.s).sqrt := Nat.sqrt_pos.mpr log
    have cap : leafThreshold I.s (NodeDimensions.logScale I.s)≤I.s := (ceilDiv_le_iff_le_mul pos).mpr (Nat.le_mul_of_pos_left _ pos)
    omega

theorem context {C switch d k R top} (I : Input) (w : Fin (d+1)→Bool) (big : 2≤I.s) (bound : VisitParameters.Bounds C I d k R) :
    let ctx := VisitGraph.ctx k (RootControl.threshold switch I.s I.edges) (2^(d+1)) I w
    (packed ctx.fields).length≤FrameCapacity.room (GridSpace.capacity R) top := by
  intro ctx
  have base := bound.root
  have fields := VisitParameters.header I
  have word := rawLength I
  have cut := threshold switch I big
  have a := bound.width; have b := bound.levels; have c := bound.points
  have small (i : Fin 7) : (ctx.fields i).length≤2*R := by
    fin_cases i
    · change (List.ofFn w).length≤2*R; rw [List.length_ofFn]; omega
    · change (natWord (k+1)).length≤2*R; rw [lengthNat]; omega
    · change (natWord I.s).length≤2*R; rw [lengthNat]; omega
    · change (natWord (RootControl.threshold switch I.s I.edges)).length≤2*R; rw [lengthNat]; omega
    · change (natWord (2^(d+1))).length≤2*R; rw [lengthNat]; omega
    · change (natWord I.prec).length≤2*R; rw [lengthNat]; omega
    · change ((encode I).flatMap symbolBits).length≤2*R; omega
  apply (DirectoryBudget.array ctx.fields (2*R) small).trans
  unfold FrameCapacity.room FrameCapacity.frame GridSpace.capacity
  omega

theorem uniform (C b : ℕ) : ∃f e,∀(I : Input) (d k : ℕ),d+1=extensionDegree C I.s→k+1=I.ell→
    let N := I.s+(encode I).length+2
    let R := N^f
    let B := N^e
    VisitParameters.Bounds C I d k R ∧ 2≤B ∧ N^b≤B ∧ ((encode I).flatMap symbolBits).length≤B ∧
      FrameCapacity.room (GridSpace.capacity R) (VisitCharges.limit C I.s)≤B := by
  obtain ⟨f,parameters⟩ := VisitParameters.uniform C
  obtain ⟨g,space⟩ := GridSpace.polynomial
  let q := f*g+f+1
  obtain ⟨v,rooms⟩ := FrameCapacity.space q
  let e := v+b+2
  refine ⟨f,e,?_⟩
  intro I d k deg len N R B
  have base : 2≤N := by dsimp [N]; omega
  have one : 1≤N := by omega
  have bounds := parameters I d k deg len
  have large : 2≤R := base.trans bounds.root
  have rcap : GridSpace.capacity R≤N^q := (space R large).trans (by
    change (N^f)^g≤N^q; rw [←pow_mul]; exact Nat.pow_le_pow_right one (by dsimp [q]; omega))
  have hcap : VisitCharges.limit C I.s≤N^q := bounds.height.trans (Nat.pow_le_pow_right one (by dsimp [q]; omega))
  have room := rooms N base _ rcap _ hcap
  have sq : 2*N≤B := (Nat.mul_le_mul_right N base).trans (by
    change N*N≤N^e; rw [←pow_two]; exact Nat.pow_le_pow_right one (by dsimp [e]; omega))
  refine ⟨bounds,(by omega : 2≤2*N).trans sq,Nat.pow_le_pow_right one (by dsimp [e]; omega),?_,room.trans (Nat.pow_le_pow_right one (by dsimp [e]; omega))⟩
  rw [rawLength]
  exact (Nat.mul_le_mul_left 2 (by dsimp [N]; omega)).trans sq

end Ssc.D1.VisitMemory


