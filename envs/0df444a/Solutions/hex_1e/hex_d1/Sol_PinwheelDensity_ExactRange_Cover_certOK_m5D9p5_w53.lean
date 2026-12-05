-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w53
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:36:16.921429+00:00
-- url     : https://prove2.me/submissions/cf1c81fd-a985-4582-b11c-39dd40274320

import Theorems.hex_93.hex_9f.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w143
import Theorems.hex_ef.hex_3c.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w144
import Theorems.hex_1c.hex_f6.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w145
import Theorems.hex_41.hex_77.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w146
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_46.hex_2b.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w53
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
    btOK certM5D9p5W53 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW143, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w143⟩
  let tree1 : CertifiedTree := certificateChild true tree0
  let tree2 : CertifiedTree := certificateChild true tree1
  let tree3 : CertifiedTree := certificateChild false tree2
  let tree4 : CertifiedTree := certificateChild false tree3
  let tree5 : CertifiedTree := certificateChild false tree4
  let tree6 : CertifiedTree := certificateChild true tree4
  let tree7 : CertifiedTree := certificateChild false tree6
  let tree8 : CertifiedTree := certificatePair tree5 tree7
  let tree9 : CertifiedTree := certificateChild true tree6
  let tree10 : CertifiedTree := certificateChild true tree3
  let tree11 : CertifiedTree := certificateChild false tree10
  let tree12 : CertifiedTree := certificateChild true tree10
  let tree13 : CertifiedTree := certificateChild false tree12
  let tree14 : CertifiedTree := certificatePair tree11 tree13
  let tree15 : CertifiedTree := certificatePair tree9 tree14
  let tree16 : CertifiedTree := certificatePair tree8 tree15
  let tree17 : CertifiedTree := certificateChild true tree12
  let tree18 : CertifiedTree := certificateChild true tree2
  let tree19 : CertifiedTree := certificateChild false tree18
  let tree20 : CertifiedTree := certificateChild false tree19
  let tree21 : CertifiedTree := certificatePair tree17 tree20
  let tree22 : CertifiedTree := certificateChild true tree19
  let tree23 : CertifiedTree := certificateChild false tree22
  let tree24 : CertifiedTree := certificateChild true tree22
  let tree25 : CertifiedTree := certificateChild true tree18
  let tree26 : CertifiedTree := certificateChild false tree25
  let tree27 : CertifiedTree := certificateChild false tree26
  let tree28 : CertifiedTree := certificatePair tree24 tree27
  let tree29 : CertifiedTree := certificatePair tree23 tree28
  let tree30 : CertifiedTree := certificatePair tree21 tree29
  let tree31 : CertifiedTree := certificatePair tree16 tree30
  let tree32 : CertifiedTree := certificateChild true tree26
  let tree33 : CertifiedTree := certificateChild true tree25
  let tree34 : CertifiedTree := certificateChild false tree33
  let tree35 : CertifiedTree := certificatePair tree32 tree34
  let tree36 : CertifiedTree := certificateChild true tree33
  let tree37 : CertifiedTree := ⟨certM5D9p5bW144, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w144⟩
  let tree38 : CertifiedTree := certificateChild false tree37
  let tree39 : CertifiedTree := certificateChild false tree38
  let tree40 : CertifiedTree := certificateChild false tree39
  let tree41 : CertifiedTree := certificateChild false tree40
  let tree42 : CertifiedTree := certificatePair tree36 tree41
  let tree43 : CertifiedTree := certificatePair tree35 tree42
  let tree44 : CertifiedTree := certificateChild true tree40
  let tree45 : CertifiedTree := certificateChild true tree39
  let tree46 : CertifiedTree := certificateChild false tree45
  let tree47 : CertifiedTree := certificateChild false tree46
  let tree48 : CertifiedTree := certificateChild true tree46
  let tree49 : CertifiedTree := certificateChild true tree45
  let tree50 : CertifiedTree := certificateChild false tree49
  let tree51 : CertifiedTree := certificatePair tree48 tree50
  let tree52 : CertifiedTree := certificatePair tree47 tree51
  let tree53 : CertifiedTree := certificatePair tree44 tree52
  let tree54 : CertifiedTree := certificatePair tree43 tree53
  let tree55 : CertifiedTree := certificatePair tree31 tree54
  let tree56 : CertifiedTree := certificateChild true tree49
  let tree57 : CertifiedTree := certificateChild true tree38
  let tree58 : CertifiedTree := certificateChild false tree57
  let tree59 : CertifiedTree := certificateChild false tree58
  let tree60 : CertifiedTree := certificateChild false tree59
  let tree61 : CertifiedTree := certificateChild true tree59
  let tree62 : CertifiedTree := certificateChild true tree58
  let tree63 : CertifiedTree := certificateChild false tree62
  let tree64 : CertifiedTree := certificatePair tree61 tree63
  let tree65 : CertifiedTree := certificatePair tree60 tree64
  let tree66 : CertifiedTree := certificatePair tree56 tree65
  let tree67 : CertifiedTree := certificateChild true tree62
  let tree68 : CertifiedTree := certificateChild false tree67
  let tree69 : CertifiedTree := certificateChild true tree67
  let tree70 : CertifiedTree := certificateChild true tree57
  let tree71 : CertifiedTree := certificateChild false tree70
  let tree72 : CertifiedTree := certificateChild false tree71
  let tree73 : CertifiedTree := certificatePair tree69 tree72
  let tree74 : CertifiedTree := certificatePair tree68 tree73
  let tree75 : CertifiedTree := certificateChild true tree71
  let tree76 : CertifiedTree := certificateChild true tree70
  let tree77 : CertifiedTree := certificateChild false tree76
  let tree78 : CertifiedTree := certificateChild true tree76
  let tree79 : CertifiedTree := certificateChild false tree78
  let tree80 : CertifiedTree := certificatePair tree77 tree79
  let tree81 : CertifiedTree := certificatePair tree75 tree80
  let tree82 : CertifiedTree := certificatePair tree74 tree81
  let tree83 : CertifiedTree := certificatePair tree66 tree82
  let tree84 : CertifiedTree := certificateChild true tree78
  let tree85 : CertifiedTree := certificateChild true tree37
  let tree86 : CertifiedTree := certificateChild false tree85
  let tree87 : CertifiedTree := certificateChild false tree86
  let tree88 : CertifiedTree := certificateChild false tree87
  let tree89 : CertifiedTree := certificateChild false tree88
  let tree90 : CertifiedTree := certificatePair tree84 tree89
  let tree91 : CertifiedTree := certificateChild true tree88
  let tree92 : CertifiedTree := certificateChild true tree87
  let tree93 : CertifiedTree := certificateChild false tree92
  let tree94 : CertifiedTree := certificateChild true tree92
  let tree95 : CertifiedTree := certificateChild false tree94
  let tree96 : CertifiedTree := certificatePair tree93 tree95
  let tree97 : CertifiedTree := certificatePair tree91 tree96
  let tree98 : CertifiedTree := certificatePair tree90 tree97
  let tree99 : CertifiedTree := certificateChild true tree94
  let tree100 : CertifiedTree := certificateChild true tree86
  let tree101 : CertifiedTree := certificateChild false tree100
  let tree102 : CertifiedTree := certificatePair tree99 tree101
  let tree103 : CertifiedTree := certificateChild true tree100
  let tree104 : CertifiedTree := certificatePair tree102 tree103
  let tree105 : CertifiedTree := certificatePair tree98 tree104
  let tree106 : CertifiedTree := certificatePair tree83 tree105
  let tree107 : CertifiedTree := certificatePair tree55 tree106
  let tree108 : CertifiedTree := certificateChild true tree85
  let tree109 : CertifiedTree := ⟨certM5D9p5bW145, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w145⟩
  let tree110 : CertifiedTree := certificateChild false tree109
  let tree111 : CertifiedTree := certificateChild false tree110
  let tree112 : CertifiedTree := certificateChild false tree111
  let tree113 : CertifiedTree := certificateChild true tree111
  let tree114 : CertifiedTree := certificateChild false tree113
  let tree115 : CertifiedTree := certificatePair tree112 tree114
  let tree116 : CertifiedTree := certificateChild true tree113
  let tree117 : CertifiedTree := certificateChild true tree110
  let tree118 : CertifiedTree := certificateChild false tree117
  let tree119 : CertifiedTree := certificatePair tree116 tree118
  let tree120 : CertifiedTree := certificatePair tree115 tree119
  let tree121 : CertifiedTree := certificateChild true tree117
  let tree122 : CertifiedTree := certificateChild false tree121
  let tree123 : CertifiedTree := certificateChild true tree121
  let tree124 : CertifiedTree := certificateChild true tree109
  let tree125 : CertifiedTree := certificateChild false tree124
  let tree126 : CertifiedTree := certificateChild false tree125
  let tree127 : CertifiedTree := certificateChild false tree126
  let tree128 : CertifiedTree := certificatePair tree123 tree127
  let tree129 : CertifiedTree := certificatePair tree122 tree128
  let tree130 : CertifiedTree := certificateChild true tree126
  let tree131 : CertifiedTree := certificateChild true tree125
  let tree132 : CertifiedTree := certificatePair tree130 tree131
  let tree133 : CertifiedTree := certificatePair tree129 tree132
  let tree134 : CertifiedTree := certificatePair tree120 tree133
  let tree135 : CertifiedTree := certificatePair tree108 tree134
  let tree136 : CertifiedTree := certificateChild true tree124
  let tree137 : CertifiedTree := certificateChild false tree136
  let tree138 : CertifiedTree := certificateChild true tree136
  let tree139 : CertifiedTree := certificateChild false tree138
  let tree140 : CertifiedTree := certificateChild true tree138
  let tree141 : CertifiedTree := ⟨certM5D9p5bW146, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w146⟩
  let tree142 : CertifiedTree := certificateChild false tree141
  let tree143 : CertifiedTree := certificateChild false tree142
  let tree144 : CertifiedTree := certificateChild false tree143
  let tree145 : CertifiedTree := certificateChild false tree144
  let tree146 : CertifiedTree := certificatePair tree140 tree145
  let tree147 : CertifiedTree := certificatePair tree139 tree146
  let tree148 : CertifiedTree := certificatePair tree137 tree147
  let tree149 : CertifiedTree := certificateChild true tree144
  let tree150 : CertifiedTree := certificateChild false tree149
  let tree151 : CertifiedTree := certificateChild true tree149
  let tree152 : CertifiedTree := certificateChild true tree143
  let tree153 : CertifiedTree := certificateChild false tree152
  let tree154 : CertifiedTree := certificatePair tree151 tree153
  let tree155 : CertifiedTree := certificatePair tree150 tree154
  let tree156 : CertifiedTree := certificateChild true tree152
  let tree157 : CertifiedTree := certificateChild false tree156
  let tree158 : CertifiedTree := certificateChild true tree156
  let tree159 : CertifiedTree := certificateChild true tree142
  let tree160 : CertifiedTree := certificateChild false tree159
  let tree161 : CertifiedTree := certificateChild false tree160
  let tree162 : CertifiedTree := certificatePair tree158 tree161
  let tree163 : CertifiedTree := certificatePair tree157 tree162
  let tree164 : CertifiedTree := certificatePair tree155 tree163
  let tree165 : CertifiedTree := certificatePair tree148 tree164
  let tree166 : CertifiedTree := certificateChild true tree160
  let tree167 : CertifiedTree := certificateChild true tree159
  let tree168 : CertifiedTree := certificateChild false tree167
  let tree169 : CertifiedTree := certificateChild false tree168
  let tree170 : CertifiedTree := certificateChild true tree168
  let tree171 : CertifiedTree := certificateChild true tree167
  let tree172 : CertifiedTree := certificateChild false tree171
  let tree173 : CertifiedTree := certificatePair tree170 tree172
  let tree174 : CertifiedTree := certificatePair tree169 tree173
  let tree175 : CertifiedTree := certificatePair tree166 tree174
  let tree176 : CertifiedTree := certificateChild true tree171
  let tree177 : CertifiedTree := certificateChild true tree141
  let tree178 : CertifiedTree := certificateChild false tree177
  let tree179 : CertifiedTree := certificateChild false tree178
  let tree180 : CertifiedTree := certificateChild false tree179
  let tree181 : CertifiedTree := certificateChild true tree179
  let tree182 : CertifiedTree := certificateChild false tree181
  let tree183 : CertifiedTree := certificatePair tree180 tree182
  let tree184 : CertifiedTree := certificatePair tree176 tree183
  let tree185 : CertifiedTree := certificateChild true tree181
  let tree186 : CertifiedTree := certificateChild true tree178
  let tree187 : CertifiedTree := certificateChild false tree186
  let tree188 : CertifiedTree := certificateChild true tree186
  let tree189 : CertifiedTree := certificateChild false tree188
  let tree190 : CertifiedTree := certificatePair tree187 tree189
  let tree191 : CertifiedTree := certificatePair tree185 tree190
  let tree192 : CertifiedTree := certificatePair tree184 tree191
  let tree193 : CertifiedTree := certificatePair tree175 tree192
  let tree194 : CertifiedTree := certificatePair tree165 tree193
  let tree195 : CertifiedTree := certificatePair tree135 tree194
  let tree196 : CertifiedTree := certificatePair tree107 tree195
  have htree : certM5D9p5W53 = tree196.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree196.2

end PinwheelDensity.ExactRange.Cover
