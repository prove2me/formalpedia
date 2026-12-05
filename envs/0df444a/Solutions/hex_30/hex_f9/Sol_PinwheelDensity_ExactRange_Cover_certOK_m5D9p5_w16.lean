-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w16
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:35:47.914476+00:00
-- url     : https://prove2.me/submissions/e0cf8e91-2de9-4d50-88c7-f3fef936e1a0

import Theorems.hex_f2.hex_f2.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w43
import Theorems.hex_95.hex_35.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w44
import Theorems.hex_18.hex_70.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w45
import Theorems.hex_9f.hex_d8.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w46
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_78.hex_5d.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w16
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
    btOK certM5D9p5W16 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW43, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w43⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild true tree1
  let tree3 : CertifiedTree := certificateChild false tree2
  let tree4 : CertifiedTree := certificateChild true tree3
  let tree5 : CertifiedTree := certificateChild true tree2
  let tree6 : CertifiedTree := certificateChild false tree5
  let tree7 : CertifiedTree := certificatePair tree4 tree6
  let tree8 : CertifiedTree := certificateChild true tree5
  let tree9 : CertifiedTree := certificateChild true tree0
  let tree10 : CertifiedTree := certificateChild false tree9
  let tree11 : CertifiedTree := certificateChild false tree10
  let tree12 : CertifiedTree := certificateChild false tree11
  let tree13 : CertifiedTree := certificatePair tree8 tree12
  let tree14 : CertifiedTree := certificatePair tree7 tree13
  let tree15 : CertifiedTree := certificateChild true tree11
  let tree16 : CertifiedTree := certificateChild true tree10
  let tree17 : CertifiedTree := certificateChild false tree16
  let tree18 : CertifiedTree := certificatePair tree15 tree17
  let tree19 : CertifiedTree := certificateChild true tree16
  let tree20 : CertifiedTree := certificateChild true tree9
  let tree21 : CertifiedTree := certificateChild false tree20
  let tree22 : CertifiedTree := certificateChild false tree21
  let tree23 : CertifiedTree := certificatePair tree19 tree22
  let tree24 : CertifiedTree := certificatePair tree18 tree23
  let tree25 : CertifiedTree := certificatePair tree14 tree24
  let tree26 : CertifiedTree := certificateChild true tree21
  let tree27 : CertifiedTree := certificateChild true tree20
  let tree28 : CertifiedTree := certificateChild false tree27
  let tree29 : CertifiedTree := certificatePair tree26 tree28
  let tree30 : CertifiedTree := certificateChild true tree27
  let tree31 : CertifiedTree := ⟨certM5D9p5bW44, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w44⟩
  let tree32 : CertifiedTree := certificateChild false tree31
  let tree33 : CertifiedTree := certificateChild false tree32
  let tree34 : CertifiedTree := certificateChild false tree33
  let tree35 : CertifiedTree := certificatePair tree30 tree34
  let tree36 : CertifiedTree := certificatePair tree29 tree35
  let tree37 : CertifiedTree := certificateChild true tree33
  let tree38 : CertifiedTree := certificateChild true tree32
  let tree39 : CertifiedTree := certificateChild false tree38
  let tree40 : CertifiedTree := certificatePair tree37 tree39
  let tree41 : CertifiedTree := certificateChild true tree38
  let tree42 : CertifiedTree := certificateChild false tree41
  let tree43 : CertifiedTree := certificateChild true tree41
  let tree44 : CertifiedTree := certificateChild false tree43
  let tree45 : CertifiedTree := certificatePair tree42 tree44
  let tree46 : CertifiedTree := certificateChild true tree43
  let tree47 : CertifiedTree := certificateChild true tree31
  let tree48 : CertifiedTree := certificateChild false tree47
  let tree49 : CertifiedTree := certificateChild false tree48
  let tree50 : CertifiedTree := certificateChild false tree49
  let tree51 : CertifiedTree := certificatePair tree46 tree50
  let tree52 : CertifiedTree := certificatePair tree45 tree51
  let tree53 : CertifiedTree := certificatePair tree40 tree52
  let tree54 : CertifiedTree := certificatePair tree36 tree53
  let tree55 : CertifiedTree := certificatePair tree25 tree54
  let tree56 : CertifiedTree := certificateChild true tree49
  let tree57 : CertifiedTree := certificateChild true tree48
  let tree58 : CertifiedTree := certificateChild false tree57
  let tree59 : CertifiedTree := certificatePair tree56 tree58
  let tree60 : CertifiedTree := certificateChild true tree57
  let tree61 : CertifiedTree := certificatePair tree59 tree60
  let tree62 : CertifiedTree := certificateChild true tree47
  let tree63 : CertifiedTree := certificateChild false tree62
  let tree64 : CertifiedTree := certificateChild true tree62
  let tree65 : CertifiedTree := certificateChild false tree64
  let tree66 : CertifiedTree := certificateChild true tree64
  let tree67 : CertifiedTree := certificateChild false tree66
  let tree68 : CertifiedTree := certificatePair tree65 tree67
  let tree69 : CertifiedTree := certificatePair tree63 tree68
  let tree70 : CertifiedTree := certificatePair tree61 tree69
  let tree71 : CertifiedTree := certificateChild true tree66
  let tree72 : CertifiedTree := ⟨certM5D9p5bW45, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w45⟩
  let tree73 : CertifiedTree := certificateChild false tree72
  let tree74 : CertifiedTree := certificateChild false tree73
  let tree75 : CertifiedTree := certificateChild false tree74
  let tree76 : CertifiedTree := certificateChild false tree75
  let tree77 : CertifiedTree := certificatePair tree71 tree76
  let tree78 : CertifiedTree := certificateChild true tree75
  let tree79 : CertifiedTree := certificateChild true tree74
  let tree80 : CertifiedTree := certificateChild false tree79
  let tree81 : CertifiedTree := certificatePair tree78 tree80
  let tree82 : CertifiedTree := certificatePair tree77 tree81
  let tree83 : CertifiedTree := certificateChild true tree79
  let tree84 : CertifiedTree := certificateChild true tree73
  let tree85 : CertifiedTree := certificateChild false tree84
  let tree86 : CertifiedTree := certificatePair tree83 tree85
  let tree87 : CertifiedTree := certificatePair tree82 tree86
  let tree88 : CertifiedTree := certificatePair tree70 tree87
  let tree89 : CertifiedTree := certificateChild true tree84
  let tree90 : CertifiedTree := certificateChild false tree89
  let tree91 : CertifiedTree := certificateChild true tree89
  let tree92 : CertifiedTree := certificateChild false tree91
  let tree93 : CertifiedTree := certificatePair tree90 tree92
  let tree94 : CertifiedTree := certificateChild true tree91
  let tree95 : CertifiedTree := certificateChild true tree72
  let tree96 : CertifiedTree := certificateChild false tree95
  let tree97 : CertifiedTree := certificateChild false tree96
  let tree98 : CertifiedTree := certificateChild false tree97
  let tree99 : CertifiedTree := certificatePair tree94 tree98
  let tree100 : CertifiedTree := certificatePair tree93 tree99
  let tree101 : CertifiedTree := certificateChild true tree97
  let tree102 : CertifiedTree := certificateChild true tree96
  let tree103 : CertifiedTree := certificateChild false tree102
  let tree104 : CertifiedTree := certificatePair tree101 tree103
  let tree105 : CertifiedTree := certificateChild true tree102
  let tree106 : CertifiedTree := certificatePair tree104 tree105
  let tree107 : CertifiedTree := certificatePair tree100 tree106
  let tree108 : CertifiedTree := certificateChild true tree95
  let tree109 : CertifiedTree := certificateChild false tree108
  let tree110 : CertifiedTree := certificateChild true tree108
  let tree111 : CertifiedTree := certificateChild false tree110
  let tree112 : CertifiedTree := certificateChild true tree110
  let tree113 : CertifiedTree := certificateChild false tree112
  let tree114 : CertifiedTree := certificatePair tree111 tree113
  let tree115 : CertifiedTree := certificatePair tree109 tree114
  let tree116 : CertifiedTree := certificateChild true tree112
  let tree117 : CertifiedTree := ⟨certM5D9p5bW46, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w46⟩
  let tree118 : CertifiedTree := certificateChild false tree117
  let tree119 : CertifiedTree := certificateChild false tree118
  let tree120 : CertifiedTree := certificateChild false tree119
  let tree121 : CertifiedTree := certificateChild false tree120
  let tree122 : CertifiedTree := certificateChild false tree121
  let tree123 : CertifiedTree := certificatePair tree116 tree122
  let tree124 : CertifiedTree := certificateChild true tree121
  let tree125 : CertifiedTree := certificateChild true tree120
  let tree126 : CertifiedTree := certificateChild false tree125
  let tree127 : CertifiedTree := certificatePair tree124 tree126
  let tree128 : CertifiedTree := certificatePair tree123 tree127
  let tree129 : CertifiedTree := certificatePair tree115 tree128
  let tree130 : CertifiedTree := certificatePair tree107 tree129
  let tree131 : CertifiedTree := certificatePair tree88 tree130
  let tree132 : CertifiedTree := certificatePair tree55 tree131
  have htree : certM5D9p5W16 = tree132.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree132.2

end PinwheelDensity.ExactRange.Cover
