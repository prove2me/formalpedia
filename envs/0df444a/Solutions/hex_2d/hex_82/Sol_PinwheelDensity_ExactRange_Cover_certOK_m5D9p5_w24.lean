-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w24
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:36:51.019189+00:00
-- url     : https://prove2.me/submissions/fe15f217-7ac0-4298-8def-c96666705ed0

import Theorems.hex_42.hex_de.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w65
import Theorems.hex_91.hex_16.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w66
import Theorems.hex_32.hex_51.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w67
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_ae.hex_cd.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w24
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
    btOK certM5D9p5W24 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW65, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w65⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild true tree1
  let tree3 : CertifiedTree := certificateChild true tree2
  let tree4 : CertifiedTree := certificateChild false tree3
  let tree5 : CertifiedTree := certificateChild true tree3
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
  let tree22 : CertifiedTree := certificatePair tree19 tree21
  let tree23 : CertifiedTree := certificatePair tree18 tree22
  let tree24 : CertifiedTree := certificatePair tree14 tree23
  let tree25 : CertifiedTree := certificateChild true tree20
  let tree26 : CertifiedTree := certificateChild false tree25
  let tree27 : CertifiedTree := certificateChild true tree25
  let tree28 : CertifiedTree := certificateChild false tree27
  let tree29 : CertifiedTree := certificatePair tree26 tree28
  let tree30 : CertifiedTree := certificateChild true tree27
  let tree31 : CertifiedTree := ⟨certM5D9p5bW66, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w66⟩
  let tree32 : CertifiedTree := certificateChild false tree31
  let tree33 : CertifiedTree := certificateChild false tree32
  let tree34 : CertifiedTree := certificateChild false tree33
  let tree35 : CertifiedTree := certificateChild false tree34
  let tree36 : CertifiedTree := certificateChild false tree35
  let tree37 : CertifiedTree := certificatePair tree30 tree36
  let tree38 : CertifiedTree := certificatePair tree29 tree37
  let tree39 : CertifiedTree := certificateChild true tree35
  let tree40 : CertifiedTree := certificateChild true tree34
  let tree41 : CertifiedTree := certificateChild false tree40
  let tree42 : CertifiedTree := certificatePair tree39 tree41
  let tree43 : CertifiedTree := certificateChild true tree40
  let tree44 : CertifiedTree := certificateChild true tree33
  let tree45 : CertifiedTree := certificateChild false tree44
  let tree46 : CertifiedTree := certificatePair tree43 tree45
  let tree47 : CertifiedTree := certificatePair tree42 tree46
  let tree48 : CertifiedTree := certificatePair tree38 tree47
  let tree49 : CertifiedTree := certificatePair tree24 tree48
  let tree50 : CertifiedTree := certificateChild true tree44
  let tree51 : CertifiedTree := certificateChild false tree50
  let tree52 : CertifiedTree := certificateChild true tree50
  let tree53 : CertifiedTree := certificateChild false tree52
  let tree54 : CertifiedTree := certificatePair tree51 tree53
  let tree55 : CertifiedTree := certificateChild true tree52
  let tree56 : CertifiedTree := certificateChild true tree32
  let tree57 : CertifiedTree := certificateChild false tree56
  let tree58 : CertifiedTree := certificateChild false tree57
  let tree59 : CertifiedTree := certificateChild false tree58
  let tree60 : CertifiedTree := certificatePair tree55 tree59
  let tree61 : CertifiedTree := certificatePair tree54 tree60
  let tree62 : CertifiedTree := certificateChild true tree58
  let tree63 : CertifiedTree := certificateChild true tree57
  let tree64 : CertifiedTree := certificateChild false tree63
  let tree65 : CertifiedTree := certificatePair tree62 tree64
  let tree66 : CertifiedTree := certificateChild true tree63
  let tree67 : CertifiedTree := certificateChild true tree56
  let tree68 : CertifiedTree := certificateChild false tree67
  let tree69 : CertifiedTree := certificatePair tree66 tree68
  let tree70 : CertifiedTree := certificatePair tree65 tree69
  let tree71 : CertifiedTree := certificatePair tree61 tree70
  let tree72 : CertifiedTree := certificateChild true tree67
  let tree73 : CertifiedTree := certificateChild false tree72
  let tree74 : CertifiedTree := certificateChild true tree72
  let tree75 : CertifiedTree := certificateChild false tree74
  let tree76 : CertifiedTree := certificatePair tree73 tree75
  let tree77 : CertifiedTree := certificateChild true tree74
  let tree78 : CertifiedTree := certificateChild true tree31
  let tree79 : CertifiedTree := certificateChild false tree78
  let tree80 : CertifiedTree := certificateChild false tree79
  let tree81 : CertifiedTree := certificateChild false tree80
  let tree82 : CertifiedTree := certificatePair tree77 tree81
  let tree83 : CertifiedTree := certificatePair tree76 tree82
  let tree84 : CertifiedTree := certificateChild true tree80
  let tree85 : CertifiedTree := certificateChild true tree79
  let tree86 : CertifiedTree := certificateChild false tree85
  let tree87 : CertifiedTree := certificateChild false tree86
  let tree88 : CertifiedTree := certificateChild true tree86
  let tree89 : CertifiedTree := certificateChild true tree85
  let tree90 : CertifiedTree := certificateChild false tree89
  let tree91 : CertifiedTree := certificatePair tree88 tree90
  let tree92 : CertifiedTree := certificatePair tree87 tree91
  let tree93 : CertifiedTree := certificatePair tree84 tree92
  let tree94 : CertifiedTree := certificatePair tree83 tree93
  let tree95 : CertifiedTree := certificatePair tree71 tree94
  let tree96 : CertifiedTree := certificatePair tree49 tree95
  let tree97 : CertifiedTree := certificateChild true tree89
  let tree98 : CertifiedTree := certificateChild true tree78
  let tree99 : CertifiedTree := certificateChild false tree98
  let tree100 : CertifiedTree := certificateChild false tree99
  let tree101 : CertifiedTree := certificatePair tree97 tree100
  let tree102 : CertifiedTree := certificateChild true tree99
  let tree103 : CertifiedTree := certificateChild true tree98
  let tree104 : CertifiedTree := certificateChild false tree103
  let tree105 : CertifiedTree := certificateChild false tree104
  let tree106 : CertifiedTree := certificateChild true tree104
  let tree107 : CertifiedTree := certificateChild true tree103
  let tree108 : CertifiedTree := certificateChild false tree107
  let tree109 : CertifiedTree := certificatePair tree106 tree108
  let tree110 : CertifiedTree := certificatePair tree105 tree109
  let tree111 : CertifiedTree := certificatePair tree102 tree110
  let tree112 : CertifiedTree := certificatePair tree101 tree111
  let tree113 : CertifiedTree := certificateChild true tree107
  let tree114 : CertifiedTree := ⟨certM5D9p5bW67, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w67⟩
  let tree115 : CertifiedTree := certificateChild false tree114
  let tree116 : CertifiedTree := certificateChild false tree115
  let tree117 : CertifiedTree := certificateChild false tree116
  let tree118 : CertifiedTree := certificateChild false tree117
  let tree119 : CertifiedTree := certificateChild true tree117
  let tree120 : CertifiedTree := certificateChild false tree119
  let tree121 : CertifiedTree := certificatePair tree118 tree120
  let tree122 : CertifiedTree := certificatePair tree113 tree121
  let tree123 : CertifiedTree := certificateChild true tree119
  let tree124 : CertifiedTree := certificateChild true tree116
  let tree125 : CertifiedTree := certificateChild false tree124
  let tree126 : CertifiedTree := certificatePair tree123 tree125
  let tree127 : CertifiedTree := certificateChild true tree124
  let tree128 : CertifiedTree := certificateChild false tree127
  let tree129 : CertifiedTree := certificateChild true tree127
  let tree130 : CertifiedTree := certificateChild true tree115
  let tree131 : CertifiedTree := certificateChild false tree130
  let tree132 : CertifiedTree := certificateChild false tree131
  let tree133 : CertifiedTree := certificatePair tree129 tree132
  let tree134 : CertifiedTree := certificatePair tree128 tree133
  let tree135 : CertifiedTree := certificatePair tree126 tree134
  let tree136 : CertifiedTree := certificatePair tree122 tree135
  let tree137 : CertifiedTree := certificatePair tree112 tree136
  let tree138 : CertifiedTree := certificateChild true tree131
  let tree139 : CertifiedTree := certificateChild true tree130
  let tree140 : CertifiedTree := certificateChild false tree139
  let tree141 : CertifiedTree := certificatePair tree138 tree140
  let tree142 : CertifiedTree := certificateChild true tree139
  let tree143 : CertifiedTree := certificateChild true tree114
  let tree144 : CertifiedTree := certificateChild false tree143
  let tree145 : CertifiedTree := certificateChild false tree144
  let tree146 : CertifiedTree := certificatePair tree142 tree145
  let tree147 : CertifiedTree := certificatePair tree141 tree146
  let tree148 : CertifiedTree := certificateChild true tree144
  let tree149 : CertifiedTree := certificateChild false tree148
  let tree150 : CertifiedTree := certificateChild true tree148
  let tree151 : CertifiedTree := certificateChild false tree150
  let tree152 : CertifiedTree := certificateChild true tree150
  let tree153 : CertifiedTree := certificateChild true tree143
  let tree154 : CertifiedTree := certificateChild false tree153
  let tree155 : CertifiedTree := certificateChild false tree154
  let tree156 : CertifiedTree := certificatePair tree152 tree155
  let tree157 : CertifiedTree := certificatePair tree151 tree156
  let tree158 : CertifiedTree := certificatePair tree149 tree157
  let tree159 : CertifiedTree := certificateChild true tree154
  let tree160 : CertifiedTree := certificateChild true tree153
  let tree161 : CertifiedTree := certificateChild false tree160
  let tree162 : CertifiedTree := certificateChild false tree161
  let tree163 : CertifiedTree := certificateChild true tree161
  let tree164 : CertifiedTree := certificateChild true tree160
  let tree165 : CertifiedTree := certificateChild false tree164
  let tree166 : CertifiedTree := certificatePair tree163 tree165
  let tree167 : CertifiedTree := certificatePair tree162 tree166
  let tree168 : CertifiedTree := certificatePair tree159 tree167
  let tree169 : CertifiedTree := certificatePair tree158 tree168
  let tree170 : CertifiedTree := certificatePair tree147 tree169
  let tree171 : CertifiedTree := certificatePair tree137 tree170
  let tree172 : CertifiedTree := certificatePair tree96 tree171
  have htree : certM5D9p5W24 = tree172.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree172.2

end PinwheelDensity.ExactRange.Cover
