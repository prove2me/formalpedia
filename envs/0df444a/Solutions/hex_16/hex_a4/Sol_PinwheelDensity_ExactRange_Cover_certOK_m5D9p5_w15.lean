-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w15
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:36:22.301941+00:00
-- url     : https://prove2.me/submissions/7ce49f11-9bd2-4885-83be-c469e2bc54f0

import Theorems.hex_78.hex_f6.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w40
import Theorems.hex_0a.hex_4d.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w41
import Theorems.hex_ec.hex_2b.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w42
import Theorems.hex_f2.hex_f2.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w43
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_f5.hex_ea.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w15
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
    btOK certM5D9p5W15 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW40, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w40⟩
  let tree1 : CertifiedTree := certificateChild true tree0
  let tree2 : CertifiedTree := certificateChild false tree1
  let tree3 : CertifiedTree := certificateChild true tree2
  let tree4 : CertifiedTree := certificateChild true tree3
  let tree5 : CertifiedTree := certificateChild false tree4
  let tree6 : CertifiedTree := certificateChild true tree5
  let tree7 : CertifiedTree := certificateChild true tree4
  let tree8 : CertifiedTree := certificatePair tree6 tree7
  let tree9 : CertifiedTree := certificateChild true tree1
  let tree10 : CertifiedTree := certificateChild false tree9
  let tree11 : CertifiedTree := certificateChild false tree10
  let tree12 : CertifiedTree := certificateChild false tree11
  let tree13 : CertifiedTree := certificateChild false tree12
  let tree14 : CertifiedTree := certificateChild true tree12
  let tree15 : CertifiedTree := certificateChild true tree11
  let tree16 : CertifiedTree := certificateChild false tree15
  let tree17 : CertifiedTree := certificatePair tree14 tree16
  let tree18 : CertifiedTree := certificatePair tree13 tree17
  let tree19 : CertifiedTree := certificatePair tree8 tree18
  let tree20 : CertifiedTree := certificateChild true tree15
  let tree21 : CertifiedTree := certificateChild true tree10
  let tree22 : CertifiedTree := certificateChild false tree21
  let tree23 : CertifiedTree := certificatePair tree20 tree22
  let tree24 : CertifiedTree := certificateChild true tree21
  let tree25 : CertifiedTree := certificateChild false tree24
  let tree26 : CertifiedTree := certificateChild true tree24
  let tree27 : CertifiedTree := certificateChild true tree9
  let tree28 : CertifiedTree := certificateChild false tree27
  let tree29 : CertifiedTree := certificateChild false tree28
  let tree30 : CertifiedTree := certificateChild false tree29
  let tree31 : CertifiedTree := certificatePair tree26 tree30
  let tree32 : CertifiedTree := certificatePair tree25 tree31
  let tree33 : CertifiedTree := certificatePair tree23 tree32
  let tree34 : CertifiedTree := certificatePair tree19 tree33
  let tree35 : CertifiedTree := certificateChild true tree29
  let tree36 : CertifiedTree := certificateChild true tree28
  let tree37 : CertifiedTree := certificatePair tree35 tree36
  let tree38 : CertifiedTree := certificateChild true tree27
  let tree39 : CertifiedTree := certificateChild false tree38
  let tree40 : CertifiedTree := certificateChild false tree39
  let tree41 : CertifiedTree := certificateChild true tree39
  let tree42 : CertifiedTree := certificateChild true tree38
  let tree43 : CertifiedTree := certificateChild false tree42
  let tree44 : CertifiedTree := certificatePair tree41 tree43
  let tree45 : CertifiedTree := certificatePair tree40 tree44
  let tree46 : CertifiedTree := certificatePair tree37 tree45
  let tree47 : CertifiedTree := certificateChild true tree42
  let tree48 : CertifiedTree := ⟨certM5D9p5bW41, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w41⟩
  let tree49 : CertifiedTree := certificateChild false tree48
  let tree50 : CertifiedTree := certificateChild false tree49
  let tree51 : CertifiedTree := certificateChild false tree50
  let tree52 : CertifiedTree := certificateChild false tree51
  let tree53 : CertifiedTree := certificatePair tree47 tree52
  let tree54 : CertifiedTree := certificateChild true tree51
  let tree55 : CertifiedTree := certificateChild true tree50
  let tree56 : CertifiedTree := certificateChild false tree55
  let tree57 : CertifiedTree := certificatePair tree54 tree56
  let tree58 : CertifiedTree := certificatePair tree53 tree57
  let tree59 : CertifiedTree := certificatePair tree46 tree58
  let tree60 : CertifiedTree := certificatePair tree34 tree59
  let tree61 : CertifiedTree := certificateChild true tree55
  let tree62 : CertifiedTree := certificateChild false tree61
  let tree63 : CertifiedTree := certificateChild true tree61
  let tree64 : CertifiedTree := certificateChild true tree49
  let tree65 : CertifiedTree := certificateChild false tree64
  let tree66 : CertifiedTree := certificateChild false tree65
  let tree67 : CertifiedTree := certificateChild false tree66
  let tree68 : CertifiedTree := certificatePair tree63 tree67
  let tree69 : CertifiedTree := certificatePair tree62 tree68
  let tree70 : CertifiedTree := certificateChild true tree66
  let tree71 : CertifiedTree := certificateChild true tree65
  let tree72 : CertifiedTree := certificatePair tree70 tree71
  let tree73 : CertifiedTree := certificatePair tree69 tree72
  let tree74 : CertifiedTree := certificateChild true tree64
  let tree75 : CertifiedTree := certificateChild false tree74
  let tree76 : CertifiedTree := certificateChild false tree75
  let tree77 : CertifiedTree := certificateChild true tree75
  let tree78 : CertifiedTree := certificateChild true tree74
  let tree79 : CertifiedTree := certificateChild false tree78
  let tree80 : CertifiedTree := certificatePair tree77 tree79
  let tree81 : CertifiedTree := certificatePair tree76 tree80
  let tree82 : CertifiedTree := certificateChild true tree78
  let tree83 : CertifiedTree := certificateChild true tree48
  let tree84 : CertifiedTree := certificateChild false tree83
  let tree85 : CertifiedTree := certificateChild false tree84
  let tree86 : CertifiedTree := certificateChild false tree85
  let tree87 : CertifiedTree := certificatePair tree82 tree86
  let tree88 : CertifiedTree := certificatePair tree81 tree87
  let tree89 : CertifiedTree := certificatePair tree73 tree88
  let tree90 : CertifiedTree := certificateChild true tree85
  let tree91 : CertifiedTree := certificateChild false tree90
  let tree92 : CertifiedTree := certificateChild true tree90
  let tree93 : CertifiedTree := certificateChild true tree84
  let tree94 : CertifiedTree := certificateChild false tree93
  let tree95 : CertifiedTree := certificateChild false tree94
  let tree96 : CertifiedTree := certificatePair tree92 tree95
  let tree97 : CertifiedTree := certificatePair tree91 tree96
  let tree98 : CertifiedTree := certificateChild true tree94
  let tree99 : CertifiedTree := certificateChild true tree93
  let tree100 : CertifiedTree := certificatePair tree98 tree99
  let tree101 : CertifiedTree := certificatePair tree97 tree100
  let tree102 : CertifiedTree := certificateChild true tree83
  let tree103 : CertifiedTree := certificateChild false tree102
  let tree104 : CertifiedTree := certificateChild false tree103
  let tree105 : CertifiedTree := certificateChild false tree104
  let tree106 : CertifiedTree := certificateChild true tree104
  let tree107 : CertifiedTree := certificateChild true tree103
  let tree108 : CertifiedTree := certificateChild false tree107
  let tree109 : CertifiedTree := certificatePair tree106 tree108
  let tree110 : CertifiedTree := certificatePair tree105 tree109
  let tree111 : CertifiedTree := certificateChild true tree107
  let tree112 : CertifiedTree := certificateChild true tree102
  let tree113 : CertifiedTree := certificateChild false tree112
  let tree114 : CertifiedTree := certificateChild false tree113
  let tree115 : CertifiedTree := certificatePair tree111 tree114
  let tree116 : CertifiedTree := certificateChild true tree113
  let tree117 : CertifiedTree := certificateChild true tree112
  let tree118 : CertifiedTree := certificateChild false tree117
  let tree119 : CertifiedTree := certificatePair tree116 tree118
  let tree120 : CertifiedTree := certificatePair tree115 tree119
  let tree121 : CertifiedTree := certificatePair tree110 tree120
  let tree122 : CertifiedTree := certificatePair tree101 tree121
  let tree123 : CertifiedTree := certificatePair tree89 tree122
  let tree124 : CertifiedTree := certificatePair tree60 tree123
  let tree125 : CertifiedTree := certificateChild true tree117
  let tree126 : CertifiedTree := certificateChild false tree125
  let tree127 : CertifiedTree := certificateChild true tree125
  let tree128 : CertifiedTree := ⟨certM5D9p5bW42, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w42⟩
  let tree129 : CertifiedTree := certificateChild false tree128
  let tree130 : CertifiedTree := certificateChild false tree129
  let tree131 : CertifiedTree := certificateChild false tree130
  let tree132 : CertifiedTree := certificateChild false tree131
  let tree133 : CertifiedTree := certificateChild false tree132
  let tree134 : CertifiedTree := certificatePair tree127 tree133
  let tree135 : CertifiedTree := certificatePair tree126 tree134
  let tree136 : CertifiedTree := certificateChild true tree132
  let tree137 : CertifiedTree := certificateChild true tree131
  let tree138 : CertifiedTree := certificatePair tree136 tree137
  let tree139 : CertifiedTree := certificatePair tree135 tree138
  let tree140 : CertifiedTree := certificateChild true tree130
  let tree141 : CertifiedTree := certificateChild false tree140
  let tree142 : CertifiedTree := certificateChild false tree141
  let tree143 : CertifiedTree := certificateChild true tree141
  let tree144 : CertifiedTree := certificateChild true tree140
  let tree145 : CertifiedTree := certificateChild false tree144
  let tree146 : CertifiedTree := certificatePair tree143 tree145
  let tree147 : CertifiedTree := certificatePair tree142 tree146
  let tree148 : CertifiedTree := certificateChild true tree144
  let tree149 : CertifiedTree := certificateChild false tree148
  let tree150 : CertifiedTree := certificateChild true tree148
  let tree151 : CertifiedTree := certificateChild true tree129
  let tree152 : CertifiedTree := certificateChild false tree151
  let tree153 : CertifiedTree := certificateChild false tree152
  let tree154 : CertifiedTree := certificateChild false tree153
  let tree155 : CertifiedTree := certificatePair tree150 tree154
  let tree156 : CertifiedTree := certificatePair tree149 tree155
  let tree157 : CertifiedTree := certificatePair tree147 tree156
  let tree158 : CertifiedTree := certificatePair tree139 tree157
  let tree159 : CertifiedTree := certificateChild true tree153
  let tree160 : CertifiedTree := certificateChild true tree152
  let tree161 : CertifiedTree := certificateChild false tree160
  let tree162 : CertifiedTree := certificateChild true tree160
  let tree163 : CertifiedTree := certificateChild false tree162
  let tree164 : CertifiedTree := certificatePair tree161 tree163
  let tree165 : CertifiedTree := certificatePair tree159 tree164
  let tree166 : CertifiedTree := certificateChild true tree162
  let tree167 : CertifiedTree := certificateChild true tree151
  let tree168 : CertifiedTree := certificateChild false tree167
  let tree169 : CertifiedTree := certificatePair tree166 tree168
  let tree170 : CertifiedTree := certificatePair tree165 tree169
  let tree171 : CertifiedTree := certificateChild true tree167
  let tree172 : CertifiedTree := certificateChild true tree128
  let tree173 : CertifiedTree := certificateChild false tree172
  let tree174 : CertifiedTree := certificateChild false tree173
  let tree175 : CertifiedTree := certificateChild false tree174
  let tree176 : CertifiedTree := certificateChild true tree174
  let tree177 : CertifiedTree := certificateChild false tree176
  let tree178 : CertifiedTree := certificateChild true tree176
  let tree179 : CertifiedTree := certificateChild false tree178
  let tree180 : CertifiedTree := certificatePair tree177 tree179
  let tree181 : CertifiedTree := certificatePair tree175 tree180
  let tree182 : CertifiedTree := certificatePair tree171 tree181
  let tree183 : CertifiedTree := certificatePair tree170 tree182
  let tree184 : CertifiedTree := certificatePair tree158 tree183
  let tree185 : CertifiedTree := certificateChild true tree178
  let tree186 : CertifiedTree := certificateChild true tree173
  let tree187 : CertifiedTree := certificateChild false tree186
  let tree188 : CertifiedTree := certificatePair tree185 tree187
  let tree189 : CertifiedTree := certificateChild true tree186
  let tree190 : CertifiedTree := certificatePair tree188 tree189
  let tree191 : CertifiedTree := certificateChild true tree172
  let tree192 : CertifiedTree := certificateChild false tree191
  let tree193 : CertifiedTree := certificateChild false tree192
  let tree194 : CertifiedTree := certificateChild false tree193
  let tree195 : CertifiedTree := certificateChild true tree193
  let tree196 : CertifiedTree := certificateChild true tree192
  let tree197 : CertifiedTree := certificateChild false tree196
  let tree198 : CertifiedTree := certificatePair tree195 tree197
  let tree199 : CertifiedTree := certificatePair tree194 tree198
  let tree200 : CertifiedTree := certificateChild true tree196
  let tree201 : CertifiedTree := certificateChild true tree191
  let tree202 : CertifiedTree := certificateChild false tree201
  let tree203 : CertifiedTree := certificatePair tree200 tree202
  let tree204 : CertifiedTree := certificatePair tree199 tree203
  let tree205 : CertifiedTree := certificatePair tree190 tree204
  let tree206 : CertifiedTree := certificateChild true tree201
  let tree207 : CertifiedTree := ⟨certM5D9p5bW43, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w43⟩
  let tree208 : CertifiedTree := certificateChild false tree207
  let tree209 : CertifiedTree := certificateChild false tree208
  let tree210 : CertifiedTree := certificateChild false tree209
  let tree211 : CertifiedTree := certificateChild false tree210
  let tree212 : CertifiedTree := certificateChild false tree211
  let tree213 : CertifiedTree := certificateChild true tree211
  let tree214 : CertifiedTree := certificateChild true tree210
  let tree215 : CertifiedTree := certificateChild false tree214
  let tree216 : CertifiedTree := certificatePair tree213 tree215
  let tree217 : CertifiedTree := certificatePair tree212 tree216
  let tree218 : CertifiedTree := certificatePair tree206 tree217
  let tree219 : CertifiedTree := certificateChild true tree214
  let tree220 : CertifiedTree := certificateChild true tree209
  let tree221 : CertifiedTree := certificateChild false tree220
  let tree222 : CertifiedTree := certificatePair tree219 tree221
  let tree223 : CertifiedTree := certificateChild true tree220
  let tree224 : CertifiedTree := certificateChild true tree208
  let tree225 : CertifiedTree := certificateChild false tree224
  let tree226 : CertifiedTree := certificateChild false tree225
  let tree227 : CertifiedTree := certificatePair tree223 tree226
  let tree228 : CertifiedTree := certificatePair tree222 tree227
  let tree229 : CertifiedTree := certificatePair tree218 tree228
  let tree230 : CertifiedTree := certificatePair tree205 tree229
  let tree231 : CertifiedTree := certificatePair tree184 tree230
  let tree232 : CertifiedTree := certificatePair tree124 tree231
  have htree : certM5D9p5W15 = tree232.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree232.2

end PinwheelDensity.ExactRange.Cover
