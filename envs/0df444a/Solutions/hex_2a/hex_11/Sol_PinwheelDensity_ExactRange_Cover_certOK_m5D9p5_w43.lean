-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w43
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:37:21.342377+00:00
-- url     : https://prove2.me/submissions/81b9173e-a27a-4510-9490-5c0ff1ae8fbd

import Theorems.hex_5e.hex_ba.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w116
import Theorems.hex_35.hex_2b.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w117
import Theorems.hex_e1.hex_6a.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w118
import Theorems.hex_94.hex_ed.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w119
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_ec.hex_49.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w43
namespace PinwheelDensity.ExactRange.Cover

private def selectChild (right : Bool) : BT → BT
  | .leaf w b => .leaf w b
  | .node l r => if right then r else l

private theorem child_valid (right : Bool) {t : BT} (h : btOK t = true) :
    btOK (selectChild right t) = true := by
  cases t with
  | leaf w b => exact h
  | node l r =>
    change (btOK l && btOK r) = true at h
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    cases right with
    | false => exact hl
    | true => exact hr

private abbrev CertifiedTree := {t : BT // btOK t = true}

private def certificateChild (right : Bool) (tree : CertifiedTree) : CertifiedTree :=
  ⟨selectChild right tree.1, child_valid right tree.2⟩

private def certificatePair (l r : CertifiedTree) : CertifiedTree :=
  ⟨nd l.1 r.1, Bool.and_eq_true_iff.mpr ⟨l.2, r.2⟩⟩

set_option maxRecDepth 8000 in
theorem _root_.solution :
    btOK certM5D9p5W43 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW116, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w116⟩
  let tree1 : CertifiedTree := certificateChild true tree0
  let tree2 : CertifiedTree := certificateChild true tree1
  let tree3 : CertifiedTree := certificateChild true tree2
  let tree4 : CertifiedTree := certificateChild false tree3
  let tree5 : CertifiedTree := certificateChild false tree4
  let tree6 : CertifiedTree := certificateChild true tree5
  let tree7 : CertifiedTree := certificateChild true tree4
  let tree8 : CertifiedTree := certificateChild false tree7
  let tree9 : CertifiedTree := certificatePair tree6 tree8
  let tree10 : CertifiedTree := certificateChild true tree7
  let tree11 : CertifiedTree := certificatePair tree9 tree10
  let tree12 : CertifiedTree := certificateChild true tree3
  let tree13 : CertifiedTree := certificateChild false tree12
  let tree14 : CertifiedTree := certificateChild true tree12
  let tree15 : CertifiedTree := certificateChild false tree14
  let tree16 : CertifiedTree := certificateChild true tree14
  let tree17 : CertifiedTree := certificateChild false tree16
  let tree18 : CertifiedTree := certificatePair tree15 tree17
  let tree19 : CertifiedTree := certificatePair tree13 tree18
  let tree20 : CertifiedTree := certificatePair tree11 tree19
  let tree21 : CertifiedTree := certificateChild true tree16
  let tree22 : CertifiedTree := ⟨certM5D9p5bW117, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w117⟩
  let tree23 : CertifiedTree := certificateChild false tree22
  let tree24 : CertifiedTree := certificateChild false tree23
  let tree25 : CertifiedTree := certificateChild false tree24
  let tree26 : CertifiedTree := certificateChild false tree25
  let tree27 : CertifiedTree := certificatePair tree21 tree26
  let tree28 : CertifiedTree := certificateChild true tree25
  let tree29 : CertifiedTree := certificatePair tree27 tree28
  let tree30 : CertifiedTree := certificateChild true tree24
  let tree31 : CertifiedTree := certificateChild false tree30
  let tree32 : CertifiedTree := certificateChild true tree30
  let tree33 : CertifiedTree := certificateChild false tree32
  let tree34 : CertifiedTree := certificatePair tree31 tree33
  let tree35 : CertifiedTree := certificateChild true tree32
  let tree36 : CertifiedTree := certificateChild true tree23
  let tree37 : CertifiedTree := certificateChild false tree36
  let tree38 : CertifiedTree := certificateChild false tree37
  let tree39 : CertifiedTree := certificatePair tree35 tree38
  let tree40 : CertifiedTree := certificatePair tree34 tree39
  let tree41 : CertifiedTree := certificatePair tree29 tree40
  let tree42 : CertifiedTree := certificatePair tree20 tree41
  let tree43 : CertifiedTree := certificateChild true tree37
  let tree44 : CertifiedTree := certificateChild true tree36
  let tree45 : CertifiedTree := certificateChild false tree44
  let tree46 : CertifiedTree := certificatePair tree43 tree45
  let tree47 : CertifiedTree := certificateChild true tree44
  let tree48 : CertifiedTree := certificateChild true tree22
  let tree49 : CertifiedTree := certificateChild false tree48
  let tree50 : CertifiedTree := certificateChild false tree49
  let tree51 : CertifiedTree := certificateChild false tree50
  let tree52 : CertifiedTree := certificateChild true tree50
  let tree53 : CertifiedTree := certificateChild false tree52
  let tree54 : CertifiedTree := certificatePair tree51 tree53
  let tree55 : CertifiedTree := certificatePair tree47 tree54
  let tree56 : CertifiedTree := certificatePair tree46 tree55
  let tree57 : CertifiedTree := certificateChild true tree52
  let tree58 : CertifiedTree := certificateChild true tree49
  let tree59 : CertifiedTree := certificateChild false tree58
  let tree60 : CertifiedTree := certificateChild false tree59
  let tree61 : CertifiedTree := certificatePair tree57 tree60
  let tree62 : CertifiedTree := certificateChild true tree59
  let tree63 : CertifiedTree := certificateChild true tree58
  let tree64 : CertifiedTree := certificateChild false tree63
  let tree65 : CertifiedTree := certificatePair tree62 tree64
  let tree66 : CertifiedTree := certificatePair tree61 tree65
  let tree67 : CertifiedTree := certificateChild true tree63
  let tree68 : CertifiedTree := certificateChild true tree48
  let tree69 : CertifiedTree := certificateChild false tree68
  let tree70 : CertifiedTree := certificateChild false tree69
  let tree71 : CertifiedTree := certificatePair tree67 tree70
  let tree72 : CertifiedTree := certificateChild true tree69
  let tree73 : CertifiedTree := certificatePair tree71 tree72
  let tree74 : CertifiedTree := certificatePair tree66 tree73
  let tree75 : CertifiedTree := certificatePair tree56 tree74
  let tree76 : CertifiedTree := certificatePair tree42 tree75
  let tree77 : CertifiedTree := certificateChild true tree68
  let tree78 : CertifiedTree := ⟨certM5D9p5bW118, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w118⟩
  let tree79 : CertifiedTree := certificateChild false tree78
  let tree80 : CertifiedTree := certificateChild false tree79
  let tree81 : CertifiedTree := certificatePair tree77 tree80
  let tree82 : CertifiedTree := certificateChild true tree79
  let tree83 : CertifiedTree := certificateChild true tree78
  let tree84 : CertifiedTree := certificateChild false tree83
  let tree85 : CertifiedTree := certificatePair tree82 tree84
  let tree86 : CertifiedTree := certificatePair tree81 tree85
  let tree87 : CertifiedTree := certificateChild true tree83
  let tree88 : CertifiedTree := ⟨certM5D9p5bW119, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w119⟩
  let tree89 : CertifiedTree := certificateChild false tree88
  let tree90 : CertifiedTree := certificateChild false tree89
  let tree91 : CertifiedTree := certificateChild false tree90
  let tree92 : CertifiedTree := certificateChild false tree91
  let tree93 : CertifiedTree := certificateChild true tree91
  let tree94 : CertifiedTree := certificateChild false tree93
  let tree95 : CertifiedTree := certificateChild true tree93
  let tree96 : CertifiedTree := certificateChild false tree95
  let tree97 : CertifiedTree := certificatePair tree94 tree96
  let tree98 : CertifiedTree := certificatePair tree92 tree97
  let tree99 : CertifiedTree := certificatePair tree87 tree98
  let tree100 : CertifiedTree := certificateChild true tree95
  let tree101 : CertifiedTree := certificateChild true tree90
  let tree102 : CertifiedTree := certificateChild false tree101
  let tree103 : CertifiedTree := certificateChild false tree102
  let tree104 : CertifiedTree := certificatePair tree100 tree103
  let tree105 : CertifiedTree := certificateChild true tree102
  let tree106 : CertifiedTree := certificatePair tree104 tree105
  let tree107 : CertifiedTree := certificateChild true tree101
  let tree108 : CertifiedTree := certificateChild false tree107
  let tree109 : CertifiedTree := certificateChild true tree107
  let tree110 : CertifiedTree := certificateChild false tree109
  let tree111 : CertifiedTree := certificatePair tree108 tree110
  let tree112 : CertifiedTree := certificateChild true tree109
  let tree113 : CertifiedTree := certificateChild true tree89
  let tree114 : CertifiedTree := certificateChild false tree113
  let tree115 : CertifiedTree := certificateChild false tree114
  let tree116 : CertifiedTree := certificateChild false tree115
  let tree117 : CertifiedTree := certificateChild true tree115
  let tree118 : CertifiedTree := certificateChild false tree117
  let tree119 : CertifiedTree := certificatePair tree116 tree118
  let tree120 : CertifiedTree := certificatePair tree112 tree119
  let tree121 : CertifiedTree := certificatePair tree111 tree120
  let tree122 : CertifiedTree := certificatePair tree106 tree121
  let tree123 : CertifiedTree := certificatePair tree99 tree122
  let tree124 : CertifiedTree := certificatePair tree86 tree123
  let tree125 : CertifiedTree := certificatePair tree76 tree124
  have htree : certM5D9p5W43 = tree125.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree125.2

end PinwheelDensity.ExactRange.Cover
