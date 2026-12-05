-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w8
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:35:46.466502+00:00
-- url     : https://prove2.me/submissions/44f9e079-2d79-4df3-bab7-265f0d9320ee

import Theorems.hex_62.hex_3a.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w21
import Theorems.hex_84.hex_d9.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w22
import Theorems.hex_fe.hex_88.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w23
import Theorems.hex_c7.hex_cd.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w24
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_fa.hex_e8.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w8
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
    btOK certM5D9p5W8 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW21, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w21⟩
  let tree1 : CertifiedTree := certificateChild true tree0
  let tree2 : CertifiedTree := certificateChild false tree1
  let tree3 : CertifiedTree := certificateChild true tree1
  let tree4 : CertifiedTree := certificateChild false tree3
  let tree5 : CertifiedTree := certificateChild true tree3
  let tree6 : CertifiedTree := certificateChild false tree5
  let tree7 : CertifiedTree := certificatePair tree4 tree6
  let tree8 : CertifiedTree := certificateChild true tree5
  let tree9 : CertifiedTree := ⟨certM5D9p5bW22, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w22⟩
  let tree10 : CertifiedTree := certificateChild false tree9
  let tree11 : CertifiedTree := certificateChild false tree10
  let tree12 : CertifiedTree := certificateChild false tree11
  let tree13 : CertifiedTree := certificateChild false tree12
  let tree14 : CertifiedTree := certificatePair tree8 tree13
  let tree15 : CertifiedTree := certificatePair tree7 tree14
  let tree16 : CertifiedTree := certificatePair tree2 tree15
  let tree17 : CertifiedTree := certificateChild true tree12
  let tree18 : CertifiedTree := certificateChild true tree11
  let tree19 : CertifiedTree := certificateChild false tree18
  let tree20 : CertifiedTree := certificatePair tree17 tree19
  let tree21 : CertifiedTree := certificateChild true tree18
  let tree22 : CertifiedTree := certificateChild true tree10
  let tree23 : CertifiedTree := certificateChild false tree22
  let tree24 : CertifiedTree := certificateChild false tree23
  let tree25 : CertifiedTree := certificatePair tree21 tree24
  let tree26 : CertifiedTree := certificatePair tree20 tree25
  let tree27 : CertifiedTree := certificateChild true tree23
  let tree28 : CertifiedTree := certificateChild true tree22
  let tree29 : CertifiedTree := certificateChild false tree28
  let tree30 : CertifiedTree := certificatePair tree27 tree29
  let tree31 : CertifiedTree := certificateChild true tree28
  let tree32 : CertifiedTree := certificateChild true tree9
  let tree33 : CertifiedTree := certificateChild false tree32
  let tree34 : CertifiedTree := certificateChild false tree33
  let tree35 : CertifiedTree := certificateChild false tree34
  let tree36 : CertifiedTree := certificatePair tree31 tree35
  let tree37 : CertifiedTree := certificatePair tree30 tree36
  let tree38 : CertifiedTree := certificatePair tree26 tree37
  let tree39 : CertifiedTree := certificatePair tree16 tree38
  let tree40 : CertifiedTree := certificateChild true tree34
  let tree41 : CertifiedTree := certificateChild true tree33
  let tree42 : CertifiedTree := certificateChild false tree41
  let tree43 : CertifiedTree := certificatePair tree40 tree42
  let tree44 : CertifiedTree := certificateChild true tree41
  let tree45 : CertifiedTree := certificateChild true tree32
  let tree46 : CertifiedTree := certificateChild false tree45
  let tree47 : CertifiedTree := certificateChild false tree46
  let tree48 : CertifiedTree := certificatePair tree44 tree47
  let tree49 : CertifiedTree := certificatePair tree43 tree48
  let tree50 : CertifiedTree := certificateChild true tree46
  let tree51 : CertifiedTree := certificateChild true tree45
  let tree52 : CertifiedTree := certificateChild false tree51
  let tree53 : CertifiedTree := certificatePair tree50 tree52
  let tree54 : CertifiedTree := certificateChild true tree51
  let tree55 : CertifiedTree := ⟨certM5D9p5bW23, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w23⟩
  let tree56 : CertifiedTree := certificateChild false tree55
  let tree57 : CertifiedTree := certificateChild false tree56
  let tree58 : CertifiedTree := certificateChild false tree57
  let tree59 : CertifiedTree := certificateChild false tree58
  let tree60 : CertifiedTree := certificatePair tree54 tree59
  let tree61 : CertifiedTree := certificatePair tree53 tree60
  let tree62 : CertifiedTree := certificatePair tree49 tree61
  let tree63 : CertifiedTree := certificateChild true tree58
  let tree64 : CertifiedTree := certificateChild true tree57
  let tree65 : CertifiedTree := certificateChild false tree64
  let tree66 : CertifiedTree := certificatePair tree63 tree65
  let tree67 : CertifiedTree := certificateChild true tree64
  let tree68 : CertifiedTree := certificateChild true tree56
  let tree69 : CertifiedTree := certificateChild false tree68
  let tree70 : CertifiedTree := certificateChild false tree69
  let tree71 : CertifiedTree := certificateChild true tree69
  let tree72 : CertifiedTree := certificateChild false tree71
  let tree73 : CertifiedTree := certificatePair tree70 tree72
  let tree74 : CertifiedTree := certificatePair tree67 tree73
  let tree75 : CertifiedTree := certificatePair tree66 tree74
  let tree76 : CertifiedTree := certificatePair tree62 tree75
  let tree77 : CertifiedTree := certificatePair tree39 tree76
  let tree78 : CertifiedTree := certificateChild true tree71
  let tree79 : CertifiedTree := certificateChild true tree68
  let tree80 : CertifiedTree := certificateChild false tree79
  let tree81 : CertifiedTree := certificateChild false tree80
  let tree82 : CertifiedTree := certificatePair tree78 tree81
  let tree83 : CertifiedTree := certificateChild true tree80
  let tree84 : CertifiedTree := certificateChild true tree79
  let tree85 : CertifiedTree := certificateChild false tree84
  let tree86 : CertifiedTree := certificatePair tree83 tree85
  let tree87 : CertifiedTree := certificatePair tree82 tree86
  let tree88 : CertifiedTree := certificateChild true tree84
  let tree89 : CertifiedTree := certificateChild true tree55
  let tree90 : CertifiedTree := certificateChild false tree89
  let tree91 : CertifiedTree := certificateChild false tree90
  let tree92 : CertifiedTree := certificateChild false tree91
  let tree93 : CertifiedTree := certificatePair tree88 tree92
  let tree94 : CertifiedTree := certificateChild true tree91
  let tree95 : CertifiedTree := certificatePair tree93 tree94
  let tree96 : CertifiedTree := certificatePair tree87 tree95
  let tree97 : CertifiedTree := certificateChild true tree90
  let tree98 : CertifiedTree := certificateChild true tree89
  let tree99 : CertifiedTree := certificateChild false tree98
  let tree100 : CertifiedTree := certificatePair tree97 tree99
  let tree101 : CertifiedTree := certificatePair tree96 tree100
  let tree102 : CertifiedTree := certificateChild true tree98
  let tree103 : CertifiedTree := ⟨certM5D9p5bW24, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w24⟩
  let tree104 : CertifiedTree := certificateChild false tree103
  let tree105 : CertifiedTree := certificateChild false tree104
  let tree106 : CertifiedTree := certificateChild false tree105
  let tree107 : CertifiedTree := certificateChild false tree106
  let tree108 : CertifiedTree := certificateChild true tree106
  let tree109 : CertifiedTree := certificateChild false tree108
  let tree110 : CertifiedTree := certificateChild true tree108
  let tree111 : CertifiedTree := certificateChild false tree110
  let tree112 : CertifiedTree := certificatePair tree109 tree111
  let tree113 : CertifiedTree := certificatePair tree107 tree112
  let tree114 : CertifiedTree := certificatePair tree102 tree113
  let tree115 : CertifiedTree := certificateChild true tree110
  let tree116 : CertifiedTree := certificateChild true tree105
  let tree117 : CertifiedTree := certificateChild false tree116
  let tree118 : CertifiedTree := certificateChild false tree117
  let tree119 : CertifiedTree := certificatePair tree115 tree118
  let tree120 : CertifiedTree := certificateChild true tree117
  let tree121 : CertifiedTree := certificateChild true tree116
  let tree122 : CertifiedTree := certificateChild false tree121
  let tree123 : CertifiedTree := certificatePair tree120 tree122
  let tree124 : CertifiedTree := certificatePair tree119 tree123
  let tree125 : CertifiedTree := certificateChild true tree121
  let tree126 : CertifiedTree := certificateChild true tree104
  let tree127 : CertifiedTree := certificateChild false tree126
  let tree128 : CertifiedTree := certificateChild false tree127
  let tree129 : CertifiedTree := certificatePair tree125 tree128
  let tree130 : CertifiedTree := certificatePair tree124 tree129
  let tree131 : CertifiedTree := certificatePair tree114 tree130
  let tree132 : CertifiedTree := certificatePair tree101 tree131
  let tree133 : CertifiedTree := certificatePair tree77 tree132
  have htree : certM5D9p5W8 = tree133.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree133.2

end PinwheelDensity.ExactRange.Cover
