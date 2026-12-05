-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w17
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:36:55.699961+00:00
-- url     : https://prove2.me/submissions/1b08e931-caa8-4964-a3e7-68d667e3fcaf

import Theorems.hex_9f.hex_d8.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w46
import Theorems.hex_af.hex_52.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w47
import Theorems.hex_ce.hex_68.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w48
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_cf.hex_2a.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w17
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
    btOK certM5D9p5W17 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW46, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w46⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild false tree1
  let tree3 : CertifiedTree := certificateChild false tree2
  let tree4 : CertifiedTree := certificateChild true tree3
  let tree5 : CertifiedTree := certificateChild true tree4
  let tree6 : CertifiedTree := certificateChild true tree2
  let tree7 : CertifiedTree := certificateChild false tree6
  let tree8 : CertifiedTree := certificateChild false tree7
  let tree9 : CertifiedTree := certificatePair tree5 tree8
  let tree10 : CertifiedTree := certificateChild true tree7
  let tree11 : CertifiedTree := certificateChild true tree6
  let tree12 : CertifiedTree := certificateChild false tree11
  let tree13 : CertifiedTree := certificateChild true tree11
  let tree14 : CertifiedTree := certificateChild false tree13
  let tree15 : CertifiedTree := certificatePair tree12 tree14
  let tree16 : CertifiedTree := certificatePair tree10 tree15
  let tree17 : CertifiedTree := certificatePair tree9 tree16
  let tree18 : CertifiedTree := certificateChild true tree13
  let tree19 : CertifiedTree := certificateChild true tree1
  let tree20 : CertifiedTree := certificateChild false tree19
  let tree21 : CertifiedTree := certificateChild false tree20
  let tree22 : CertifiedTree := certificateChild false tree21
  let tree23 : CertifiedTree := certificatePair tree18 tree22
  let tree24 : CertifiedTree := certificateChild true tree21
  let tree25 : CertifiedTree := certificateChild true tree20
  let tree26 : CertifiedTree := certificatePair tree24 tree25
  let tree27 : CertifiedTree := certificatePair tree23 tree26
  let tree28 : CertifiedTree := certificatePair tree17 tree27
  let tree29 : CertifiedTree := certificateChild true tree19
  let tree30 : CertifiedTree := certificateChild true tree0
  let tree31 : CertifiedTree := certificateChild false tree30
  let tree32 : CertifiedTree := certificateChild false tree31
  let tree33 : CertifiedTree := certificateChild false tree32
  let tree34 : CertifiedTree := certificateChild true tree32
  let tree35 : CertifiedTree := certificateChild false tree34
  let tree36 : CertifiedTree := certificateChild true tree34
  let tree37 : CertifiedTree := certificateChild true tree31
  let tree38 : CertifiedTree := certificateChild false tree37
  let tree39 : CertifiedTree := certificateChild false tree38
  let tree40 : CertifiedTree := certificatePair tree36 tree39
  let tree41 : CertifiedTree := certificatePair tree35 tree40
  let tree42 : CertifiedTree := certificatePair tree33 tree41
  let tree43 : CertifiedTree := certificatePair tree29 tree42
  let tree44 : CertifiedTree := certificatePair tree28 tree43
  let tree45 : CertifiedTree := certificateChild true tree38
  let tree46 : CertifiedTree := certificateChild true tree37
  let tree47 : CertifiedTree := certificateChild false tree46
  let tree48 : CertifiedTree := certificatePair tree45 tree47
  let tree49 : CertifiedTree := certificateChild true tree46
  let tree50 : CertifiedTree := certificateChild false tree49
  let tree51 : CertifiedTree := certificateChild true tree49
  let tree52 : CertifiedTree := certificateChild true tree30
  let tree53 : CertifiedTree := certificateChild false tree52
  let tree54 : CertifiedTree := certificateChild false tree53
  let tree55 : CertifiedTree := certificateChild false tree54
  let tree56 : CertifiedTree := certificatePair tree51 tree55
  let tree57 : CertifiedTree := certificatePair tree50 tree56
  let tree58 : CertifiedTree := certificatePair tree48 tree57
  let tree59 : CertifiedTree := certificateChild true tree54
  let tree60 : CertifiedTree := certificateChild true tree53
  let tree61 : CertifiedTree := certificateChild false tree60
  let tree62 : CertifiedTree := certificatePair tree59 tree61
  let tree63 : CertifiedTree := certificateChild true tree60
  let tree64 : CertifiedTree := certificateChild false tree63
  let tree65 : CertifiedTree := certificateChild true tree63
  let tree66 : CertifiedTree := certificateChild true tree52
  let tree67 : CertifiedTree := certificateChild false tree66
  let tree68 : CertifiedTree := certificateChild false tree67
  let tree69 : CertifiedTree := certificatePair tree65 tree68
  let tree70 : CertifiedTree := certificatePair tree64 tree69
  let tree71 : CertifiedTree := certificatePair tree62 tree70
  let tree72 : CertifiedTree := certificatePair tree58 tree71
  let tree73 : CertifiedTree := certificateChild true tree67
  let tree74 : CertifiedTree := certificateChild true tree66
  let tree75 : CertifiedTree := certificateChild false tree74
  let tree76 : CertifiedTree := certificatePair tree73 tree75
  let tree77 : CertifiedTree := certificateChild true tree74
  let tree78 : CertifiedTree := certificateChild false tree77
  let tree79 : CertifiedTree := certificateChild true tree77
  let tree80 : CertifiedTree := ⟨certM5D9p5bW47, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w47⟩
  let tree81 : CertifiedTree := certificateChild false tree80
  let tree82 : CertifiedTree := certificateChild false tree81
  let tree83 : CertifiedTree := certificateChild false tree82
  let tree84 : CertifiedTree := certificateChild false tree83
  let tree85 : CertifiedTree := certificatePair tree79 tree84
  let tree86 : CertifiedTree := certificatePair tree78 tree85
  let tree87 : CertifiedTree := certificatePair tree76 tree86
  let tree88 : CertifiedTree := certificateChild true tree83
  let tree89 : CertifiedTree := certificateChild true tree82
  let tree90 : CertifiedTree := certificateChild false tree89
  let tree91 : CertifiedTree := certificateChild true tree89
  let tree92 : CertifiedTree := certificateChild false tree91
  let tree93 : CertifiedTree := certificatePair tree90 tree92
  let tree94 : CertifiedTree := certificatePair tree88 tree93
  let tree95 : CertifiedTree := certificateChild true tree91
  let tree96 : CertifiedTree := certificateChild true tree81
  let tree97 : CertifiedTree := certificateChild false tree96
  let tree98 : CertifiedTree := certificatePair tree95 tree97
  let tree99 : CertifiedTree := certificatePair tree94 tree98
  let tree100 : CertifiedTree := certificatePair tree87 tree99
  let tree101 : CertifiedTree := certificatePair tree72 tree100
  let tree102 : CertifiedTree := certificatePair tree44 tree101
  let tree103 : CertifiedTree := certificateChild true tree96
  let tree104 : CertifiedTree := certificateChild false tree103
  let tree105 : CertifiedTree := certificateChild true tree103
  let tree106 : CertifiedTree := certificateChild false tree105
  let tree107 : CertifiedTree := certificatePair tree104 tree106
  let tree108 : CertifiedTree := certificateChild true tree105
  let tree109 : CertifiedTree := certificateChild true tree80
  let tree110 : CertifiedTree := certificateChild false tree109
  let tree111 : CertifiedTree := certificateChild false tree110
  let tree112 : CertifiedTree := certificatePair tree108 tree111
  let tree113 : CertifiedTree := certificatePair tree107 tree112
  let tree114 : CertifiedTree := certificateChild true tree110
  let tree115 : CertifiedTree := certificateChild false tree114
  let tree116 : CertifiedTree := certificateChild true tree114
  let tree117 : CertifiedTree := certificateChild false tree116
  let tree118 : CertifiedTree := certificatePair tree115 tree117
  let tree119 : CertifiedTree := certificateChild true tree116
  let tree120 : CertifiedTree := certificateChild true tree109
  let tree121 : CertifiedTree := certificateChild false tree120
  let tree122 : CertifiedTree := certificatePair tree119 tree121
  let tree123 : CertifiedTree := certificatePair tree118 tree122
  let tree124 : CertifiedTree := certificatePair tree113 tree123
  let tree125 : CertifiedTree := certificateChild true tree120
  let tree126 : CertifiedTree := certificateChild false tree125
  let tree127 : CertifiedTree := certificateChild true tree125
  let tree128 : CertifiedTree := certificateChild false tree127
  let tree129 : CertifiedTree := certificatePair tree126 tree128
  let tree130 : CertifiedTree := certificateChild true tree127
  let tree131 : CertifiedTree := ⟨certM5D9p5bW48, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w48⟩
  let tree132 : CertifiedTree := certificateChild false tree131
  let tree133 : CertifiedTree := certificateChild false tree132
  let tree134 : CertifiedTree := certificateChild false tree133
  let tree135 : CertifiedTree := certificateChild false tree134
  let tree136 : CertifiedTree := certificateChild true tree134
  let tree137 : CertifiedTree := certificateChild false tree136
  let tree138 : CertifiedTree := certificatePair tree135 tree137
  let tree139 : CertifiedTree := certificatePair tree130 tree138
  let tree140 : CertifiedTree := certificatePair tree129 tree139
  let tree141 : CertifiedTree := certificateChild true tree136
  let tree142 : CertifiedTree := certificateChild true tree133
  let tree143 : CertifiedTree := certificateChild false tree142
  let tree144 : CertifiedTree := certificateChild false tree143
  let tree145 : CertifiedTree := certificatePair tree141 tree144
  let tree146 : CertifiedTree := certificateChild true tree143
  let tree147 : CertifiedTree := certificateChild true tree142
  let tree148 : CertifiedTree := certificatePair tree146 tree147
  let tree149 : CertifiedTree := certificatePair tree145 tree148
  let tree150 : CertifiedTree := certificatePair tree140 tree149
  let tree151 : CertifiedTree := certificatePair tree124 tree150
  let tree152 : CertifiedTree := certificateChild true tree132
  let tree153 : CertifiedTree := certificateChild false tree152
  let tree154 : CertifiedTree := certificateChild false tree153
  let tree155 : CertifiedTree := certificateChild true tree153
  let tree156 : CertifiedTree := certificateChild false tree155
  let tree157 : CertifiedTree := certificatePair tree154 tree156
  let tree158 : CertifiedTree := certificateChild true tree155
  let tree159 : CertifiedTree := certificateChild true tree152
  let tree160 : CertifiedTree := certificateChild false tree159
  let tree161 : CertifiedTree := certificatePair tree158 tree160
  let tree162 : CertifiedTree := certificatePair tree157 tree161
  let tree163 : CertifiedTree := certificateChild true tree159
  let tree164 : CertifiedTree := certificateChild true tree131
  let tree165 : CertifiedTree := certificateChild false tree164
  let tree166 : CertifiedTree := certificateChild false tree165
  let tree167 : CertifiedTree := certificatePair tree163 tree166
  let tree168 : CertifiedTree := certificatePair tree162 tree167
  let tree169 : CertifiedTree := certificateChild true tree165
  let tree170 : CertifiedTree := certificateChild false tree169
  let tree171 : CertifiedTree := certificateChild true tree169
  let tree172 : CertifiedTree := certificateChild false tree171
  let tree173 : CertifiedTree := certificateChild true tree171
  let tree174 : CertifiedTree := certificateChild true tree164
  let tree175 : CertifiedTree := certificateChild false tree174
  let tree176 : CertifiedTree := certificateChild false tree175
  let tree177 : CertifiedTree := certificateChild false tree176
  let tree178 : CertifiedTree := certificatePair tree173 tree177
  let tree179 : CertifiedTree := certificatePair tree172 tree178
  let tree180 : CertifiedTree := certificatePair tree170 tree179
  let tree181 : CertifiedTree := certificateChild true tree176
  let tree182 : CertifiedTree := certificateChild true tree175
  let tree183 : CertifiedTree := certificatePair tree181 tree182
  let tree184 : CertifiedTree := certificateChild true tree174
  let tree185 : CertifiedTree := certificateChild false tree184
  let tree186 : CertifiedTree := certificateChild false tree185
  let tree187 : CertifiedTree := certificateChild true tree185
  let tree188 : CertifiedTree := certificateChild true tree184
  let tree189 : CertifiedTree := certificateChild false tree188
  let tree190 : CertifiedTree := certificatePair tree187 tree189
  let tree191 : CertifiedTree := certificatePair tree186 tree190
  let tree192 : CertifiedTree := certificatePair tree183 tree191
  let tree193 : CertifiedTree := certificatePair tree180 tree192
  let tree194 : CertifiedTree := certificatePair tree168 tree193
  let tree195 : CertifiedTree := certificatePair tree151 tree194
  let tree196 : CertifiedTree := certificatePair tree102 tree195
  have htree : certM5D9p5W17 = tree196.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree196.2

end PinwheelDensity.ExactRange.Cover
