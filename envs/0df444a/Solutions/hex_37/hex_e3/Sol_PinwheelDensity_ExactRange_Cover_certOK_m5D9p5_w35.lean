-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w35
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:36:51.284776+00:00
-- url     : https://prove2.me/submissions/e19c5da1-1d1d-44b1-a5be-df870a67eef3

import Theorems.hex_03.hex_be.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w95
import Theorems.hex_52.hex_56.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w96
import Theorems.hex_28.hex_14.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w97
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_88.hex_35.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w35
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
    btOK certM5D9p5W35 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW95, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w95⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild false tree1
  let tree3 : CertifiedTree := certificateChild true tree2
  let tree4 : CertifiedTree := certificateChild true tree1
  let tree5 : CertifiedTree := certificateChild false tree4
  let tree6 : CertifiedTree := certificatePair tree3 tree5
  let tree7 : CertifiedTree := certificateChild true tree4
  let tree8 : CertifiedTree := certificateChild true tree0
  let tree9 : CertifiedTree := certificateChild false tree8
  let tree10 : CertifiedTree := certificateChild false tree9
  let tree11 : CertifiedTree := certificatePair tree7 tree10
  let tree12 : CertifiedTree := certificatePair tree6 tree11
  let tree13 : CertifiedTree := certificateChild true tree9
  let tree14 : CertifiedTree := certificateChild true tree8
  let tree15 : CertifiedTree := certificateChild false tree14
  let tree16 : CertifiedTree := certificatePair tree13 tree15
  let tree17 : CertifiedTree := certificateChild true tree14
  let tree18 : CertifiedTree := certificateChild false tree17
  let tree19 : CertifiedTree := certificateChild false tree18
  let tree20 : CertifiedTree := certificateChild true tree18
  let tree21 : CertifiedTree := certificateChild true tree17
  let tree22 : CertifiedTree := certificateChild false tree21
  let tree23 : CertifiedTree := certificatePair tree20 tree22
  let tree24 : CertifiedTree := certificatePair tree19 tree23
  let tree25 : CertifiedTree := certificateChild true tree21
  let tree26 : CertifiedTree := ⟨certM5D9p5bW96, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w96⟩
  let tree27 : CertifiedTree := certificateChild false tree26
  let tree28 : CertifiedTree := certificateChild false tree27
  let tree29 : CertifiedTree := certificateChild false tree28
  let tree30 : CertifiedTree := certificateChild false tree29
  let tree31 : CertifiedTree := certificatePair tree25 tree30
  let tree32 : CertifiedTree := certificatePair tree24 tree31
  let tree33 : CertifiedTree := certificatePair tree16 tree32
  let tree34 : CertifiedTree := certificatePair tree12 tree33
  let tree35 : CertifiedTree := certificateChild true tree29
  let tree36 : CertifiedTree := certificateChild true tree28
  let tree37 : CertifiedTree := certificateChild false tree36
  let tree38 : CertifiedTree := certificateChild false tree37
  let tree39 : CertifiedTree := certificateChild true tree37
  let tree40 : CertifiedTree := certificateChild true tree36
  let tree41 : CertifiedTree := certificateChild false tree40
  let tree42 : CertifiedTree := certificatePair tree39 tree41
  let tree43 : CertifiedTree := certificatePair tree38 tree42
  let tree44 : CertifiedTree := certificatePair tree35 tree43
  let tree45 : CertifiedTree := certificateChild true tree40
  let tree46 : CertifiedTree := certificateChild false tree45
  let tree47 : CertifiedTree := certificateChild true tree45
  let tree48 : CertifiedTree := certificateChild true tree27
  let tree49 : CertifiedTree := certificateChild false tree48
  let tree50 : CertifiedTree := certificateChild false tree49
  let tree51 : CertifiedTree := certificateChild false tree50
  let tree52 : CertifiedTree := certificatePair tree47 tree51
  let tree53 : CertifiedTree := certificatePair tree46 tree52
  let tree54 : CertifiedTree := certificateChild true tree50
  let tree55 : CertifiedTree := certificateChild true tree49
  let tree56 : CertifiedTree := certificateChild false tree55
  let tree57 : CertifiedTree := certificateChild true tree55
  let tree58 : CertifiedTree := certificateChild false tree57
  let tree59 : CertifiedTree := certificatePair tree56 tree58
  let tree60 : CertifiedTree := certificatePair tree54 tree59
  let tree61 : CertifiedTree := certificatePair tree53 tree60
  let tree62 : CertifiedTree := certificatePair tree44 tree61
  let tree63 : CertifiedTree := certificateChild true tree57
  let tree64 : CertifiedTree := certificateChild true tree48
  let tree65 : CertifiedTree := certificateChild false tree64
  let tree66 : CertifiedTree := certificatePair tree63 tree65
  let tree67 : CertifiedTree := certificateChild true tree64
  let tree68 : CertifiedTree := certificatePair tree66 tree67
  let tree69 : CertifiedTree := certificateChild true tree26
  let tree70 : CertifiedTree := certificateChild false tree69
  let tree71 : CertifiedTree := certificateChild false tree70
  let tree72 : CertifiedTree := certificateChild false tree71
  let tree73 : CertifiedTree := certificateChild false tree72
  let tree74 : CertifiedTree := certificateChild true tree72
  let tree75 : CertifiedTree := certificateChild true tree71
  let tree76 : CertifiedTree := certificateChild false tree75
  let tree77 : CertifiedTree := certificatePair tree74 tree76
  let tree78 : CertifiedTree := certificatePair tree73 tree77
  let tree79 : CertifiedTree := certificateChild true tree75
  let tree80 : CertifiedTree := certificateChild false tree79
  let tree81 : CertifiedTree := certificateChild true tree79
  let tree82 : CertifiedTree := certificateChild true tree70
  let tree83 : CertifiedTree := certificateChild false tree82
  let tree84 : CertifiedTree := certificateChild false tree83
  let tree85 : CertifiedTree := certificatePair tree81 tree84
  let tree86 : CertifiedTree := certificatePair tree80 tree85
  let tree87 : CertifiedTree := certificatePair tree78 tree86
  let tree88 : CertifiedTree := certificatePair tree68 tree87
  let tree89 : CertifiedTree := certificatePair tree62 tree88
  let tree90 : CertifiedTree := certificatePair tree34 tree89
  let tree91 : CertifiedTree := certificateChild true tree83
  let tree92 : CertifiedTree := certificateChild true tree82
  let tree93 : CertifiedTree := certificateChild false tree92
  let tree94 : CertifiedTree := certificateChild true tree92
  let tree95 : CertifiedTree := certificateChild false tree94
  let tree96 : CertifiedTree := certificatePair tree93 tree95
  let tree97 : CertifiedTree := certificatePair tree91 tree96
  let tree98 : CertifiedTree := certificateChild true tree94
  let tree99 : CertifiedTree := certificateChild true tree69
  let tree100 : CertifiedTree := certificateChild false tree99
  let tree101 : CertifiedTree := certificateChild false tree100
  let tree102 : CertifiedTree := certificatePair tree98 tree101
  let tree103 : CertifiedTree := certificatePair tree97 tree102
  let tree104 : CertifiedTree := certificateChild true tree100
  let tree105 : CertifiedTree := certificateChild true tree99
  let tree106 : CertifiedTree := certificateChild false tree105
  let tree107 : CertifiedTree := certificatePair tree104 tree106
  let tree108 : CertifiedTree := certificatePair tree103 tree107
  let tree109 : CertifiedTree := certificateChild true tree105
  let tree110 : CertifiedTree := ⟨certM5D9p5bW97, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w97⟩
  let tree111 : CertifiedTree := certificateChild false tree110
  let tree112 : CertifiedTree := certificateChild false tree111
  let tree113 : CertifiedTree := certificateChild false tree112
  let tree114 : CertifiedTree := certificateChild false tree113
  let tree115 : CertifiedTree := certificateChild false tree114
  let tree116 : CertifiedTree := certificateChild true tree114
  let tree117 : CertifiedTree := certificateChild true tree113
  let tree118 : CertifiedTree := certificateChild false tree117
  let tree119 : CertifiedTree := certificatePair tree116 tree118
  let tree120 : CertifiedTree := certificatePair tree115 tree119
  let tree121 : CertifiedTree := certificatePair tree109 tree120
  let tree122 : CertifiedTree := certificateChild true tree117
  let tree123 : CertifiedTree := certificateChild true tree112
  let tree124 : CertifiedTree := certificateChild false tree123
  let tree125 : CertifiedTree := certificatePair tree122 tree124
  let tree126 : CertifiedTree := certificateChild true tree123
  let tree127 : CertifiedTree := certificatePair tree125 tree126
  let tree128 : CertifiedTree := certificatePair tree121 tree127
  let tree129 : CertifiedTree := certificatePair tree108 tree128
  let tree130 : CertifiedTree := certificateChild true tree111
  let tree131 : CertifiedTree := certificateChild false tree130
  let tree132 : CertifiedTree := certificateChild false tree131
  let tree133 : CertifiedTree := certificateChild false tree132
  let tree134 : CertifiedTree := certificateChild true tree132
  let tree135 : CertifiedTree := certificateChild true tree131
  let tree136 : CertifiedTree := certificateChild false tree135
  let tree137 : CertifiedTree := certificatePair tree134 tree136
  let tree138 : CertifiedTree := certificatePair tree133 tree137
  let tree139 : CertifiedTree := certificateChild true tree135
  let tree140 : CertifiedTree := certificateChild false tree139
  let tree141 : CertifiedTree := certificateChild true tree139
  let tree142 : CertifiedTree := certificateChild true tree130
  let tree143 : CertifiedTree := certificateChild false tree142
  let tree144 : CertifiedTree := certificateChild false tree143
  let tree145 : CertifiedTree := certificatePair tree141 tree144
  let tree146 : CertifiedTree := certificatePair tree140 tree145
  let tree147 : CertifiedTree := certificatePair tree138 tree146
  let tree148 : CertifiedTree := certificateChild true tree143
  let tree149 : CertifiedTree := certificateChild true tree142
  let tree150 : CertifiedTree := certificateChild false tree149
  let tree151 : CertifiedTree := certificateChild true tree149
  let tree152 : CertifiedTree := certificateChild false tree151
  let tree153 : CertifiedTree := certificatePair tree150 tree152
  let tree154 : CertifiedTree := certificatePair tree148 tree153
  let tree155 : CertifiedTree := certificateChild true tree151
  let tree156 : CertifiedTree := certificateChild true tree110
  let tree157 : CertifiedTree := certificateChild false tree156
  let tree158 : CertifiedTree := certificateChild false tree157
  let tree159 : CertifiedTree := certificateChild false tree158
  let tree160 : CertifiedTree := certificatePair tree155 tree159
  let tree161 : CertifiedTree := certificatePair tree154 tree160
  let tree162 : CertifiedTree := certificatePair tree147 tree161
  let tree163 : CertifiedTree := certificateChild true tree158
  let tree164 : CertifiedTree := certificateChild false tree163
  let tree165 : CertifiedTree := certificateChild true tree163
  let tree166 : CertifiedTree := certificateChild true tree157
  let tree167 : CertifiedTree := certificateChild false tree166
  let tree168 : CertifiedTree := certificateChild false tree167
  let tree169 : CertifiedTree := certificatePair tree165 tree168
  let tree170 : CertifiedTree := certificatePair tree164 tree169
  let tree171 : CertifiedTree := certificateChild true tree167
  let tree172 : CertifiedTree := certificateChild true tree166
  let tree173 : CertifiedTree := certificateChild false tree172
  let tree174 : CertifiedTree := certificateChild true tree172
  let tree175 : CertifiedTree := certificateChild false tree174
  let tree176 : CertifiedTree := certificatePair tree173 tree175
  let tree177 : CertifiedTree := certificatePair tree171 tree176
  let tree178 : CertifiedTree := certificatePair tree170 tree177
  let tree179 : CertifiedTree := certificateChild true tree174
  let tree180 : CertifiedTree := certificateChild true tree156
  let tree181 : CertifiedTree := certificateChild false tree180
  let tree182 : CertifiedTree := certificateChild false tree181
  let tree183 : CertifiedTree := certificatePair tree179 tree182
  let tree184 : CertifiedTree := certificateChild true tree181
  let tree185 : CertifiedTree := certificatePair tree183 tree184
  let tree186 : CertifiedTree := certificatePair tree178 tree185
  let tree187 : CertifiedTree := certificatePair tree162 tree186
  let tree188 : CertifiedTree := certificatePair tree129 tree187
  let tree189 : CertifiedTree := certificatePair tree90 tree188
  have htree : certM5D9p5W35 = tree189.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree189.2

end PinwheelDensity.ExactRange.Cover
