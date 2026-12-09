-- Prove2me | solution 1 for CutRankHarsanyiExt.golden_ratio_sv_projection_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:01:20.951655+00:00
-- url     : https://prove2.me/submissions/4cf81fea-05ae-4726-be13-2e7686e14a2a

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem solution (r s : Int) :
    let mx0 : ZPhi := ⟨-r, s - r⟩
    let mx1 : ZPhi := ⟨-s, -s⟩
    let v0 : ZPhi := ⟨1, 0⟩
    let v1 : ZPhi := ⟨0, -1⟩
    let bNum : ZPhi := ZPhi.mul v0 mx0
    let lNum : ZPhi := ZPhi.add bNum (ZPhi.mul v1 mx1)
    let phi2 : ZPhi := ⟨1, 1⟩
    let phi2Plus1Phi : ZPhi := ⟨1, 3⟩
    let onePlus5Phi : ZPhi := ⟨1, 5⟩
    let phiMinus1 : ZPhi := ⟨-1, 1⟩
    lNum = ZPhi.sub (ZPhi.scale s phi2Plus1Phi) (ZPhi.scale r phi2) ∧
    ZPhi.sub lNum (ZPhi.scale 2 bNum) = ZPhi.scale (s + r) phi2 ∧
    ZPhi.add lNum (ZPhi.scale 2 bNum) =
      ZPhi.add (ZPhi.scale (s - r) onePlus5Phi) (ZPhi.scale (2 * r) phiMinus1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [ZPhi.mul, ZPhi.add, ZPhi.sub, ZPhi.scale] <;>
    congr 1 <;> omega
