-- Prove2me | Definitions.hex_0b.hex_1e.Def_TFIMPhaseDiagram_Classical_M11L_G_MB0x
-- name    : TFIMPhaseDiagram_Classical_M11L_G_MB0x
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T00:14:09.107632+00:00
-- url     : https://prove2.me/theorems/0b1eaefc-9627-55b7-8b4f-fb6adcf068a2
-- title:
--   Theorem 11 program verification, module G_MB0x
-- statement:
--   Library module `G_MB0x` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_5b.hex_54.Def_TFIMPhaseDiagram_Classical_M11L_G_SBMB
import Definitions.hex_16.hex_1a.Def_TFIMPhaseDiagram_Classical_M11L_MI
section

set_option autoImplicit false
set_option linter.all false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15 TFIMPhaseDiagram.Classical.S15P
attribute [local instance] Classical.propDecidable
lemma ps0 : prog = pre0 ++ suf0 := rfl
lemma ps1 : prog = pre1 ++ suf1 := by rw [ps0, pre1, suf0, List.append_assoc]
lemma ps2 : prog = pre2 ++ suf2 := by rw [ps1, pre2, suf1, List.append_assoc]
lemma ps36 : prog = pre36 ++ suf36 := by rw [ps2, pre36, suf2, List.append_assoc]
lemma ps37 : prog = pre37 ++ suf37 := by rw [ps36, pre37, suf36, List.append_assoc]
lemma ps38 : prog = pre38 ++ suf38 := by rw [ps37, pre38, suf37, List.append_assoc]
lemma ps39 : prog = pre39 ++ suf39 := by rw [ps38, pre39, suf38, List.append_assoc]
lemma ps40 : prog = pre40 ++ suf40 := by rw [ps39, pre40, suf39, List.append_assoc]
lemma ps41 : prog = pre41 ++ suf41 := by rw [ps40, pre41, suf40, List.append_assoc]
lemma ps42 : prog = pre42 ++ suf42 := by rw [ps41, pre42, suf41, List.append_assoc]
lemma ps43 : prog = pre43 ++ suf43 := by rw [ps42, pre43, suf42, List.append_assoc]
lemma ps44 : prog = pre44 ++ suf44 := by rw [ps43, pre44, suf43, List.append_assoc]
lemma ps45 : prog = pre45 ++ suf45 := by rw [ps44, pre45, suf44, List.append_assoc]
lemma ps46 : prog = pre46 ++ suf46 := by rw [ps45, pre46, suf45, List.append_assoc]
lemma ps47 : prog = pre47 ++ suf47 := by rw [ps46, pre47, suf46, List.append_assoc]
lemma ps48 : prog = pre48 ++ suf48 := by rw [ps47, pre48, suf47, List.append_assoc]
lemma ps49 : prog = pre49 ++ suf49 := by rw [ps48, pre49, suf48, List.append_assoc]
lemma ps50 : prog = pre50 ++ suf50 := by rw [ps49, pre50, suf49, List.append_assoc]
lemma ps51 : prog = pre51 ++ suf51 := by rw [ps50, pre51, suf50, List.append_assoc]
lemma ps52 : prog = pre52 ++ suf52 := by rw [ps51, pre52, suf51, List.append_assoc]
lemma ps53 : prog = pre53 ++ suf53 := by rw [ps52, pre53, suf52, List.append_assoc]
lemma ps54 : prog = pre54 ++ suf54 := by rw [ps53, pre54, suf53, List.append_assoc]
lemma ps55 : prog = pre55 ++ suf55 := by rw [ps54, pre55, suf54, List.append_assoc]
lemma ps56 : prog = pre56 ++ suf56 := by rw [ps55, pre56, suf55, List.append_assoc]
lemma ps57 : prog = pre57 ++ suf57 := by rw [ps56, pre57, suf56, List.append_assoc]
lemma ps58 : prog = pre58 ++ suf58 := by rw [ps57, pre58, suf57, List.append_assoc]
lemma ps59 : prog = pre59 ++ suf59 := by rw [ps58, pre59, suf58, List.append_assoc]
lemma ps60 : prog = pre60 ++ suf60 := by rw [ps59, pre60, suf59, List.append_assoc]
lemma ps61 : prog = pre61 ++ suf61 := by rw [ps60, pre61, suf60, List.append_assoc]
lemma ps62 : prog = pre62 ++ suf62 := by rw [ps61, pre62, suf61, List.append_assoc]
lemma ps63 : prog = pre63 ++ suf63 := by rw [ps62, pre63, suf62, List.append_assoc]
lemma ps64 : prog = pre64 ++ suf64 := by rw [ps63, pre64, suf63, List.append_assoc]
lemma ps65 : prog = pre65 ++ suf65 := by rw [ps64, pre65, suf64, List.append_assoc]
lemma ps66 : prog = pre66 ++ suf66 := by rw [ps65, pre66, suf65, List.append_assoc]
lemma ps67 : prog = pre67 ++ suf67 := by rw [ps66, pre67, suf66, List.append_assoc]
lemma ps68 : prog = pre68 ++ suf68 := by rw [ps67, pre68, suf67, List.append_assoc]
lemma ps69 : prog = pre69 ++ suf69 := by rw [ps68, pre69, suf68, List.append_assoc]
lemma ps70 : prog = pre70 ++ suf70 := by rw [ps69, pre70, suf69, List.append_assoc]
lemma ps71 : prog = pre71 ++ suf71 := by rw [ps70, pre71, suf70, List.append_assoc]
lemma ps72 : prog = pre72 ++ suf72 := by rw [ps71, pre72, suf71, List.append_assoc]
lemma ps73 : prog = pre73 ++ suf73 := by rw [ps72, pre73, suf72, List.append_assoc]
lemma ps74 : prog = pre74 ++ suf74 := by rw [ps73, pre74, suf73, List.append_assoc]
lemma ps75 : prog = pre75 ++ suf75 := by rw [ps74, pre75, suf74, List.append_assoc]
lemma ps76 : prog = pre76 ++ suf76 := by rw [ps75, pre76, suf75, List.append_assoc]
lemma ps77 : prog = pre77 ++ suf77 := by rw [ps76, pre77, suf76, List.append_assoc]
lemma ps78 : prog = pre78 ++ suf78 := by rw [ps77, pre78, suf77, List.append_assoc]
lemma ps79 : prog = pre79 ++ suf79 := by rw [ps78, pre79, suf78, List.append_assoc]
lemma ps80 : prog = pre80 ++ suf80 := by rw [ps79, pre80, suf79, List.append_assoc]
lemma ps81 : prog = pre81 ++ suf81 := by rw [ps80, pre81, suf80, List.append_assoc]
lemma ps82 : prog = pre82 ++ suf82 := by rw [ps81, pre82, suf81, List.append_assoc]
lemma ps83 : prog = pre83 ++ suf83 := by rw [ps82, pre83, suf82, List.append_assoc]
lemma ps84 : prog = pre84 ++ suf84 := by rw [ps83, pre84, suf83, List.append_assoc]
lemma ps85 : prog = pre85 ++ suf85 := by rw [ps84, pre85, suf84, List.append_assoc]
lemma ps86 : prog = pre86 ++ suf86 := by rw [ps85, pre86, suf85, List.append_assoc]
lemma ps87 : prog = pre87 ++ suf87 := by rw [ps86, pre87, suf86, List.append_assoc]
lemma ps88 : prog = pre88 ++ suf88 := by rw [ps87, pre88, suf87, List.append_assoc]
lemma ps89 : prog = pre89 ++ suf89 := by rw [ps88, pre89, suf88, List.append_assoc]
lemma ps90 : prog = pre90 ++ suf90 := by rw [ps89, pre90, suf89, List.append_assoc]
lemma ps91 : prog = pre91 ++ suf91 := by rw [ps90, pre91, suf90, List.append_assoc]
lemma ps92 : prog = pre92 ++ suf92 := by rw [ps91, pre92, suf91, List.append_assoc]
lemma ps93 : prog = pre93 ++ suf93 := by rw [ps92, pre93, suf92, List.append_assoc]
lemma ps94 : prog = pre94 ++ suf94 := by rw [ps93, pre94, suf93, List.append_assoc]
lemma ps95 : prog = pre95 ++ suf95 := by rw [ps94, pre95, suf94, List.append_assoc]
lemma ps96 : prog = pre96 ++ suf96 := by rw [ps95, pre96, suf95, List.append_assoc]
lemma ps97 : prog = pre97 ++ suf97 := by rw [ps96, pre97, suf96, List.append_assoc]
lemma ps98 : prog = pre98 ++ suf98 := by rw [ps97, pre98, suf97, List.append_assoc]
lemma ps99 : prog = pre99 ++ suf99 := by rw [ps98, pre99, suf98, List.append_assoc]
lemma ps100 : prog = pre100 ++ suf100 := by rw [ps99, pre100, suf99, List.append_assoc]
lemma ps101 : prog = pre101 ++ suf101 := by rw [ps100, pre101, suf100, List.append_assoc]
lemma ps102 : prog = pre102 ++ suf102 := by rw [ps101, pre102, suf101, List.append_assoc]
lemma ps103 : prog = pre103 ++ suf103 := by rw [ps102, pre103, suf102, List.append_assoc]
lemma ps104 : prog = pre104 ++ suf104 := by rw [ps103, pre104, suf103, List.append_assoc]
lemma ps105 : prog = pre105 ++ suf105 := by rw [ps104, pre105, suf104, List.append_assoc]
lemma ps106 : prog = pre106 ++ suf106 := by rw [ps105, pre106, suf105, List.append_assoc]
lemma ps107 : prog = pre107 ++ suf107 := by rw [ps106, pre107, suf106, List.append_assoc]
lemma ps108 : prog = pre108 ++ suf108 := by rw [ps107, pre108, suf107, List.append_assoc]
lemma ps109 : prog = pre109 ++ suf109 := by rw [ps108, pre109, suf108, List.append_assoc]
lemma ps110 : prog = pre110 ++ suf110 := by rw [ps109, pre110, suf109, List.append_assoc]
lemma ps111 : prog = pre111 ++ suf111 := by rw [ps110, pre111, suf110, List.append_assoc]
lemma ps112 : prog = pre112 ++ suf112 := by rw [ps111, pre112, suf111, List.append_assoc]
lemma ps113 : prog = pre113 ++ suf113 := by rw [ps112, pre113, suf112, List.append_assoc]
lemma ps114 : prog = pre114 ++ suf114 := by rw [ps113, pre114, suf113, List.append_assoc]
lemma ps115 : prog = pre115 ++ suf115 := by rw [ps114, pre115, suf114, List.append_assoc]
lemma ps116 : prog = pre116 ++ suf116 := by rw [ps115, pre116, suf115, List.append_assoc]
lemma ps117 : prog = pre117 ++ suf117 := by rw [ps116, pre117, suf116, List.append_assoc]
lemma ps118 : prog = pre118 ++ suf118 := by rw [ps117, pre118, suf117, List.append_assoc]
lemma ps119 : prog = pre119 ++ suf119 := by rw [ps118, pre119, suf118, List.append_assoc]
lemma ps120 : prog = pre120 ++ suf120 := by rw [ps119, pre120, suf119, List.append_assoc]
lemma ps121 : prog = pre121 ++ suf121 := by rw [ps120, pre121, suf120, List.append_assoc]
lemma ps122 : prog = pre122 ++ suf122 := by rw [ps121, pre122, suf121, List.append_assoc]
lemma ps123 : prog = pre123 ++ suf123 := by rw [ps122, pre123, suf122, List.append_assoc]
lemma ps124 : prog = pre124 ++ suf124 := by rw [ps123, pre124, suf123, List.append_assoc]
lemma ps125 : prog = pre125 ++ suf125 := by rw [ps124, pre125, suf124, List.append_assoc]
lemma ps126 : prog = pre126 ++ suf126 := by rw [ps125, pre126, suf125, List.append_assoc]
lemma ps127 : prog = pre127 ++ suf127 := by rw [ps126, pre127, suf126, List.append_assoc]
lemma ps128 : prog = pre128 ++ suf128 := by rw [ps127, pre128, suf127, List.append_assoc]
lemma ps129 : prog = pre129 ++ suf129 := by rw [ps128, pre129, suf128, List.append_assoc]
lemma ps130 : prog = pre130 ++ suf130 := by rw [ps129, pre130, suf129, List.append_assoc]
lemma ps131 : prog = pre131 ++ suf131 := by rw [ps130, pre131, suf130, List.append_assoc]
lemma ps132 : prog = pre132 ++ suf132 := by rw [ps131, pre132, suf131, List.append_assoc]
lemma ps133 : prog = pre133 ++ suf133 := by rw [ps132, pre133, suf132, List.append_assoc]
lemma ps134 : prog = pre134 ++ suf134 := by rw [ps133, pre134, suf133, List.append_assoc]
lemma ps135 : prog = pre135 ++ suf135 := by rw [ps134, pre135, suf134, List.append_assoc]
lemma ps136 : prog = pre136 ++ suf136 := by rw [ps135, pre136, suf135, List.append_assoc]
lemma ps137 : prog = pre137 ++ suf137 := by rw [ps136, pre137, suf136, List.append_assoc]
lemma ps138 : prog = pre138 ++ suf138 := by rw [ps137, pre138, suf137, List.append_assoc]
lemma ps139 : prog = pre139 ++ suf139 := by rw [ps138, pre139, suf138, List.append_assoc]
lemma ps140 : prog = pre140 ++ suf140 := by rw [ps139, pre140, suf139, List.append_assoc]
lemma ps141 : prog = pre141 ++ suf141 := by rw [ps140, pre141, suf140, List.append_assoc]
lemma ps142 : prog = pre142 ++ suf142 := by rw [ps141, pre142, suf141, List.append_assoc]
lemma ps143 : prog = pre143 ++ suf143 := by rw [ps142, pre143, suf142, List.append_assoc]
lemma ps144 : prog = pre144 ++ suf144 := by rw [ps143, pre144, suf143, List.append_assoc]
lemma ps145 : prog = pre145 ++ suf145 := by rw [ps144, pre145, suf144, List.append_assoc]
lemma ps146 : prog = pre146 ++ suf146 := by rw [ps145, pre146, suf145, List.append_assoc]
lemma ps147 : prog = pre147 ++ suf147 := by rw [ps146, pre147, suf146, List.append_assoc]
lemma ps148 : prog = pre148 ++ suf148 := by rw [ps147, pre148, suf147, List.append_assoc]
lemma ps149 : prog = pre149 ++ suf149 := by rw [ps148, pre149, suf148, List.append_assoc]
lemma ps150 : prog = pre150 ++ suf150 := by rw [ps149, pre150, suf149, List.append_assoc]
lemma ps151 : prog = pre151 ++ suf151 := by rw [ps150, pre151, suf150, List.append_assoc]
lemma ps152 : prog = pre152 ++ suf152 := by rw [ps151, pre152, suf151, List.append_assoc]
lemma ps153 : prog = pre153 ++ suf153 := by rw [ps152, pre153, suf152, List.append_assoc]
lemma ps154 : prog = pre154 ++ suf154 := by rw [ps153, pre154, suf153, List.append_assoc]
lemma ps155 : prog = pre155 ++ suf155 := by rw [ps154, pre155, suf154, List.append_assoc]
lemma ps156 : prog = pre156 ++ suf156 := by rw [ps155, pre156, suf155, List.append_assoc]
lemma ps157 : prog = pre157 ++ suf157 := by rw [ps156, pre157, suf156, List.append_assoc]
lemma ps158 : prog = pre158 ++ suf158 := by rw [ps157, pre158, suf157, List.append_assoc]
lemma ps159 : prog = pre159 ++ suf159 := by rw [ps158, pre159, suf158, List.append_assoc]
lemma ps160 : prog = pre160 ++ suf160 := by rw [ps159, pre160, suf159, List.append_assoc]
lemma ps161 : prog = pre161 ++ suf161 := by rw [ps160, pre161, suf160, List.append_assoc]
lemma ps162 : prog = pre162 ++ suf162 := by rw [ps161, pre162, suf161, List.append_assoc]
lemma ps163 : prog = pre163 ++ suf163 := by rw [ps162, pre163, suf162, List.append_assoc]
lemma ps164 : prog = pre164 ++ suf164 := by rw [ps163, pre164, suf163, List.append_assoc]
lemma ps165 : prog = pre165 ++ suf165 := by rw [ps164, pre165, suf164, List.append_assoc]
lemma ps166 : prog = pre166 ++ suf166 := by rw [ps165, pre166, suf165, List.append_assoc]
lemma ps167 : prog = pre167 ++ suf167 := by rw [ps166, pre167, suf166, List.append_assoc]
lemma ps168 : prog = pre168 ++ suf168 := by rw [ps167, pre168, suf167, List.append_assoc]
lemma ps169 : prog = pre169 ++ suf169 := by rw [ps168, pre169, suf168, List.append_assoc]
lemma ps170 : prog = pre170 ++ suf170 := by rw [ps169, pre170, suf169, List.append_assoc]
lemma ps171 : prog = pre171 ++ suf171 := by rw [ps170, pre171, suf170, List.append_assoc]
lemma ps172 : prog = pre172 ++ suf172 := by rw [ps171, pre172, suf171, List.append_assoc]
lemma ps173 : prog = pre173 ++ suf173 := by rw [ps172, pre173, suf172, List.append_assoc]
lemma ps174 : prog = pre174 ++ suf174 := by rw [ps173, pre174, suf173, List.append_assoc]
lemma ps175 : prog = pre175 ++ suf175 := by rw [ps174, pre175, suf174, List.append_assoc]
lemma ps176 : prog = pre176 ++ suf176 := by rw [ps175, pre176, suf175, List.append_assoc]
lemma ps177 : prog = pre177 ++ suf177 := by rw [ps176, pre177, suf176, List.append_assoc]
lemma ps178 : prog = pre178 ++ suf178 := by rw [ps177, pre178, suf177, List.append_assoc]
lemma ps179 : prog = pre179 ++ suf179 := by rw [ps178, pre179, suf178, List.append_assoc]
lemma ps180 : prog = pre180 ++ suf180 := by rw [ps179, pre180, suf179, List.append_assoc]
lemma ps181 : prog = pre181 ++ suf181 := by rw [ps180, pre181, suf180, List.append_assoc]
lemma ps182 : prog = pre182 ++ suf182 := by rw [ps181, pre182, suf181, List.append_assoc]
lemma ps183 : prog = pre183 ++ suf183 := by rw [ps182, pre183, suf182, List.append_assoc]
lemma ps184 : prog = pre184 ++ suf184 := by rw [ps183, pre184, suf183, List.append_assoc]
lemma ps185 : prog = pre185 ++ suf185 := by rw [ps184, pre185, suf184, List.append_assoc]
lemma ps186 : prog = pre186 ++ suf186 := by rw [ps185, pre186, suf185, List.append_assoc]
lemma Scode_len : Scode.length = 431 := by
  unfold Scode
  simp only [List.length_append]
  rw [S15P.len_hdr0, S15P.len_hdr1, S15P.len_hdrPar0, S15P.len_hdrPar1, S15P.len_hdrOrd0, S15P.len_hdrCommon0, S15P.len_caseTest0, S15P.len_parLoad0, S15P.len_parTest0, S15P.len_szero0, S15P.len_szeroJmp0, S15P.len_spos0, S15P.len_sposJmp0, S15P.len_sord0, S15P.len_setupPre0, S15P.len_setupHead0, S15P.len_setupHead1, S15P.len_setupBody0, S15P.len_setupJmp0, S15P.len_fixup0, S15P.len_backHead0, S15P.len_backHead1, S15P.len_backBody0, S15P.len_backJmp0, S15P.len_fwd00, S15P.len_fwdHead0, S15P.len_fwdHead1, S15P.len_fwdBody0, S15P.len_fwdJmp0, S15P.len_outPre0, S15P.len_outHead0, S15P.len_outHead1, S15P.len_outBody0, S15P.len_outJmp0]
end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
set_option linter.all false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15 TFIMPhaseDiagram.Classical.S15P
attribute [local instance] Classical.propDecidable
lemma plen0 : pre0.length = 0 := rfl
lemma plen1 : pre1.length = 1 := by rw [pre1, List.length_append, plen0, len_start0]
lemma plen2 : pre2.length = 2 := by rw [pre2, List.length_append, plen1, len_start1]
lemma plen36 : pre36.length = 433 := by rw [pre36, List.length_append, plen2, Scode_len]
lemma plen37 : pre37.length = 434 := by rw [pre37, List.length_append, plen36, len_after0]
lemma plen38 : pre38.length = 435 := by rw [pre38, List.length_append, plen37, len_CVh0]
lemma plen39 : pre39.length = 436 := by rw [pre39, List.length_append, plen38, len_CVh1]
lemma plen40 : pre40.length = 448 := by rw [pre40, List.length_append, plen39, len_CVb0]
lemma plen41 : pre41.length = 449 := by rw [pre41, List.length_append, plen40, len_CVb1]
lemma plen42 : pre42.length = 450 := by rw [pre42, List.length_append, plen41, len_CVa0]
lemma plen43 : pre43.length = 451 := by rw [pre43, List.length_append, plen42, len_CVa1]
lemma plen44 : pre44.length = 460 := by rw [pre44, List.length_append, plen43, len_pro0]
lemma plen45 : pre45.length = 461 := by rw [pre45, List.length_append, plen44, len_SQh0]
lemma plen46 : pre46.length = 462 := by rw [pre46, List.length_append, plen45, len_SQh1]
lemma plen47 : pre47.length = 464 := by rw [pre47, List.length_append, plen46, len_SQb0]
lemma plen48 : pre48.length = 465 := by rw [pre48, List.length_append, plen47, len_SQb1]
lemma plen49 : pre49.length = 472 := by rw [pre49, List.length_append, plen48, len_SQa0]
lemma plen50 : pre50.length = 473 := by rw [pre50, List.length_append, plen49, len_CPh0]
lemma plen51 : pre51.length = 474 := by rw [pre51, List.length_append, plen50, len_CPh1]
lemma plen52 : pre52.length = 478 := by rw [pre52, List.length_append, plen51, len_CPb0]
lemma plen53 : pre53.length = 479 := by rw [pre53, List.length_append, plen52, len_CPb1]
lemma plen54 : pre54.length = 519 := by rw [pre54, List.length_append, plen53, len_CPa0c0]
lemma plen55 : pre55.length = 547 := by rw [pre55, List.length_append, plen54, len_CPa0c1]
lemma plen56 : pre56.length = 548 := by rw [pre56, List.length_append, plen55, len_STh0]
lemma plen57 : pre57.length = 549 := by rw [pre57, List.length_append, plen56, len_STh1]
lemma plen58 : pre58.length = 589 := by rw [pre58, List.length_append, plen57, len_STb0c0]
lemma plen59 : pre59.length = 628 := by rw [pre59, List.length_append, plen58, len_STb0c1]
lemma plen60 : pre60.length = 629 := by rw [pre60, List.length_append, plen59, len_RSh0]
lemma plen61 : pre61.length = 630 := by rw [pre61, List.length_append, plen60, len_RSh1]
lemma plen62 : pre62.length = 648 := by rw [pre62, List.length_append, plen61, len_RSb0]
lemma plen63 : pre63.length = 649 := by rw [pre63, List.length_append, plen62, len_RSb1]
lemma plen64 : pre64.length = 689 := by rw [pre64, List.length_append, plen63, len_RSa0c0]
lemma plen65 : pre65.length = 729 := by rw [pre65, List.length_append, plen64, len_RSa0c1]
lemma plen66 : pre66.length = 769 := by rw [pre66, List.length_append, plen65, len_RSa0c2]
lemma plen67 : pre67.length = 777 := by rw [pre67, List.length_append, plen66, len_RSa0c3]
lemma plen68 : pre68.length = 778 := by rw [pre68, List.length_append, plen67, len_RSa1]
lemma plen69 : pre69.length = 818 := by rw [pre69, List.length_append, plen68, len_STa0c0]
lemma plen70 : pre70.length = 836 := by rw [pre70, List.length_append, plen69, len_STa0c1]
lemma plen71 : pre71.length = 876 := by rw [pre71, List.length_append, plen70, len_parB0c0]
lemma plen72 : pre72.length = 877 := by rw [pre72, List.length_append, plen71, len_parB0c1]
lemma plen73 : pre73.length = 903 := by rw [pre73, List.length_append, plen72, len_parC0]
lemma plen74 : pre74.length = 929 := by rw [pre74, List.length_append, plen73, len_parD0]
lemma plen75 : pre75.length = 967 := by rw [pre75, List.length_append, plen74, len_parE0]
lemma plen76 : pre76.length = 968 := by rw [pre76, List.length_append, plen75, len_NMh0]
lemma plen77 : pre77.length = 969 := by rw [pre77, List.length_append, plen76, len_NMh1]
lemma plen78 : pre78.length = 971 := by rw [pre78, List.length_append, plen77, len_NMb0]
lemma plen79 : pre79.length = 972 := by rw [pre79, List.length_append, plen78, len_NMb1]
lemma plen80 : pre80.length = 974 := by rw [pre80, List.length_append, plen79, len_NMa0]
lemma plen81 : pre81.length = 975 := by rw [pre81, List.length_append, plen80, len_RXh0]
lemma plen82 : pre82.length = 976 := by rw [pre82, List.length_append, plen81, len_RXh1]
lemma plen83 : pre83.length = 980 := by rw [pre83, List.length_append, plen82, len_RXb0]
lemma plen84 : pre84.length = 981 := by rw [pre84, List.length_append, plen83, len_RXb1]
lemma plen85 : pre85.length = 987 := by rw [pre85, List.length_append, plen84, len_RXa0]
lemma plen86 : pre86.length = 988 := by rw [pre86, List.length_append, plen85, len_HMIh0]
lemma plen87 : pre87.length = 989 := by rw [pre87, List.length_append, plen86, len_HMIh1]
lemma plen88 : pre88.length = 997 := by rw [pre88, List.length_append, plen87, len_HMIb0]
lemma plen89 : pre89.length = 998 := by rw [pre89, List.length_append, plen88, len_HMIb1]
lemma plen90 : pre90.length = 1004 := by rw [pre90, List.length_append, plen89, len_HMIa0]
lemma plen91 : pre91.length = 1005 := by rw [pre91, List.length_append, plen90, len_DLh0]
lemma plen92 : pre92.length = 1006 := by rw [pre92, List.length_append, plen91, len_DLh1]
lemma plen93 : pre93.length = 1046 := by rw [pre93, List.length_append, plen92, len_DLb0c0]
lemma plen94 : pre94.length = 1049 := by rw [pre94, List.length_append, plen93, len_DLb0c1]
lemma plen95 : pre95.length = 1050 := by rw [pre95, List.length_append, plen94, len_PWh0]
lemma plen96 : pre96.length = 1051 := by rw [pre96, List.length_append, plen95, len_PWh1]
lemma plen97 : pre97.length = 1088 := by rw [pre97, List.length_append, plen96, len_PWb0]
lemma plen98 : pre98.length = 1089 := by rw [pre98, List.length_append, plen97, len_PWb1]
lemma plen99 : pre99.length = 1115 := by rw [pre99, List.length_append, plen98, len_PWa0]
lemma plen100 : pre100.length = 1116 := by rw [pre100, List.length_append, plen99, len_PWa1]
lemma plen101 : pre101.length = 1123 := by rw [pre101, List.length_append, plen100, len_DLa0]
lemma plen102 : pre102.length = 1124 := by rw [pre102, List.length_append, plen101, len_ELh0]
lemma plen103 : pre103.length = 1125 := by rw [pre103, List.length_append, plen102, len_ELh1]
lemma plen104 : pre104.length = 1126 := by rw [pre104, List.length_append, plen103, len_ELb0]
lemma plen105 : pre105.length = 1127 := by rw [pre105, List.length_append, plen104, len_RHh0]
lemma plen106 : pre106.length = 1128 := by rw [pre106, List.length_append, plen105, len_RHh1]
lemma plen107 : pre107.length = 1132 := by rw [pre107, List.length_append, plen106, len_RHb0]
lemma plen108 : pre108.length = 1133 := by rw [pre108, List.length_append, plen107, len_SGh0]
lemma plen109 : pre109.length = 1134 := by rw [pre109, List.length_append, plen108, len_SGh1]
lemma plen110 : pre110.length = 1147 := by rw [pre110, List.length_append, plen109, len_SGb0]
lemma plen111 : pre111.length = 1148 := by rw [pre111, List.length_append, plen110, len_JSh0]
lemma plen112 : pre112.length = 1149 := by rw [pre112, List.length_append, plen111, len_JSh1]
lemma plen113 : pre113.length = 1150 := by rw [pre113, List.length_append, plen112, len_JSb0]
lemma plen114 : pre114.length = 1151 := by rw [pre114, List.length_append, plen113, len_JSb1]
lemma plen115 : pre115.length = 1166 := by rw [pre115, List.length_append, plen114, len_cret00]
lemma plen116 : pre116.length = 1167 := by rw [pre116, List.length_append, plen115, len_cret01]
lemma plen117 : pre117.length = 1178 := by rw [pre117, List.length_append, plen116, len_JSa0]
lemma plen118 : pre118.length = 1179 := by rw [pre118, List.length_append, plen117, len_JSa1]
lemma plen119 : pre119.length = 1184 := by rw [pre119, List.length_append, plen118, len_SGa0]
lemma plen120 : pre120.length = 1185 := by rw [pre120, List.length_append, plen119, len_SGa1]
lemma plen121 : pre121.length = 1186 := by rw [pre121, List.length_append, plen120, len_RHa0]
lemma plen122 : pre122.length = 1187 := by rw [pre122, List.length_append, plen121, len_BZh0]
lemma plen123 : pre123.length = 1188 := by rw [pre123, List.length_append, plen122, len_BZh1]
lemma plen124 : pre124.length = 1192 := by rw [pre124, List.length_append, plen123, len_BZb0]
lemma plen125 : pre125.length = 1193 := by rw [pre125, List.length_append, plen124, len_BZb1]
lemma plen126 : pre126.length = 1194 := by rw [pre126, List.length_append, plen125, len_BZa0]
lemma plen127 : pre127.length = 1195 := by rw [pre127, List.length_append, plen126, len_BCh0]
lemma plen128 : pre128.length = 1196 := by rw [pre128, List.length_append, plen127, len_BCh1]
lemma plen129 : pre129.length = 1230 := by rw [pre129, List.length_append, plen128, len_BCb0]
lemma plen130 : pre130.length = 1231 := by rw [pre130, List.length_append, plen129, len_BCb1]
lemma plen131 : pre131.length = 1237 := by rw [pre131, List.length_append, plen130, len_BCa0]
lemma plen132 : pre132.length = 1238 := by rw [pre132, List.length_append, plen131, len_SCh0]
lemma plen133 : pre133.length = 1239 := by rw [pre133, List.length_append, plen132, len_SCh1]
lemma plen134 : pre134.length = 1262 := by rw [pre134, List.length_append, plen133, len_SCb0]
lemma plen135 : pre135.length = 1263 := by rw [pre135, List.length_append, plen134, len_SCb1]
lemma plen136 : pre136.length = 1281 := by rw [pre136, List.length_append, plen135, len_SCa0]
lemma plen137 : pre137.length = 1282 := by rw [pre137, List.length_append, plen136, len_SCa1]
lemma plen138 : pre138.length = 1286 := by rw [pre138, List.length_append, plen137, len_ELa0]
lemma plen139 : pre139.length = 1287 := by rw [pre139, List.length_append, plen138, len_MNh0]
lemma plen140 : pre140.length = 1288 := by rw [pre140, List.length_append, plen139, len_MNh1]
lemma plen141 : pre141.length = 1294 := by rw [pre141, List.length_append, plen140, len_MNb0]
lemma plen142 : pre142.length = 1295 := by rw [pre142, List.length_append, plen141, len_MNb1]
lemma plen143 : pre143.length = 1310 := by rw [pre143, List.length_append, plen142, len_cret10]
lemma plen144 : pre144.length = 1311 := by rw [pre144, List.length_append, plen143, len_cret11]
lemma plen145 : pre145.length = 1351 := by rw [pre145, List.length_append, plen144, len_MNa0c0]
lemma plen146 : pre146.length = 1352 := by rw [pre146, List.length_append, plen145, len_MNa0c1]
lemma plen147 : pre147.length = 1353 := by rw [pre147, List.length_append, plen146, len_fin0]
lemma plen148 : pre148.length = 1354 := by rw [pre148, List.length_append, plen147, len_chain0]
lemma plen149 : pre149.length = 1355 := by rw [pre149, List.length_append, plen148, len_chh0]
lemma plen150 : pre150.length = 1356 := by rw [pre150, List.length_append, plen149, len_chh1]
lemma plen151 : pre151.length = 1396 := by rw [pre151, List.length_append, plen150, len_chb0c0]
lemma plen152 : pre152.length = 1427 := by rw [pre152, List.length_append, plen151, len_chb0c1]
lemma plen153 : pre153.length = 1428 := by rw [pre153, List.length_append, plen152, len_FL_h0]
lemma plen154 : pre154.length = 1429 := by rw [pre154, List.length_append, plen153, len_FL_h1]
lemma plen155 : pre155.length = 1431 := by rw [pre155, List.length_append, plen154, len_FL_b0]
lemma plen156 : pre156.length = 1432 := by rw [pre156, List.length_append, plen155, len_FJh0]
lemma plen157 : pre157.length = 1433 := by rw [pre157, List.length_append, plen156, len_FJh1]
lemma plen158 : pre158.length = 1442 := by rw [pre158, List.length_append, plen157, len_FJb0]
lemma plen159 : pre159.length = 1443 := by rw [pre159, List.length_append, plen158, len_FJb1]
lemma plen160 : pre160.length = 1457 := by rw [pre160, List.length_append, plen159, len_FJa0]
lemma plen161 : pre161.length = 1458 := by rw [pre161, List.length_append, plen160, len_FJa1]
lemma plen162 : pre162.length = 1460 := by rw [pre162, List.length_append, plen161, len_FL_a0]
lemma plen163 : pre163.length = 1461 := by rw [pre163, List.length_append, plen162, len_FL_a1]
lemma plen164 : pre164.length = 1465 := by rw [pre164, List.length_append, plen163, len_che0]
lemma plen165 : pre165.length = 1466 := by rw [pre165, List.length_append, plen164, len_WIh0]
lemma plen166 : pre166.length = 1467 := by rw [pre166, List.length_append, plen165, len_WIh1]
lemma plen167 : pre167.length = 1472 := by rw [pre167, List.length_append, plen166, len_WIb0]
lemma plen168 : pre168.length = 1473 := by rw [pre168, List.length_append, plen167, len_WJh0]
lemma plen169 : pre169.length = 1474 := by rw [pre169, List.length_append, plen168, len_WJh1]
lemma plen170 : pre170.length = 1478 := by rw [pre170, List.length_append, plen169, len_WJb0]
lemma plen171 : pre171.length = 1479 := by rw [pre171, List.length_append, plen170, len_WKh0]
lemma plen172 : pre172.length = 1480 := by rw [pre172, List.length_append, plen171, len_WKh1]
lemma plen173 : pre173.length = 1487 := by rw [pre173, List.length_append, plen172, len_WKb0]
lemma plen174 : pre174.length = 1488 := by rw [pre174, List.length_append, plen173, len_WKb1]
lemma plen175 : pre175.length = 1497 := by rw [pre175, List.length_append, plen174, len_WKa0]
lemma plen176 : pre176.length = 1498 := by rw [pre176, List.length_append, plen175, len_WKa1]
lemma plen177 : pre177.length = 1499 := by rw [pre177, List.length_append, plen176, len_WJa0]
lemma plen178 : pre178.length = 1500 := by rw [pre178, List.length_append, plen177, len_WJa1]
lemma plen179 : pre179.length = 1513 := by rw [pre179, List.length_append, plen178, len_WIa0]
lemma plen180 : pre180.length = 1514 := by rw [pre180, List.length_append, plen179, len_MS_h0]
lemma plen181 : pre181.length = 1515 := by rw [pre181, List.length_append, plen180, len_MS_h1]
lemma plen182 : pre182.length = 1530 := by rw [pre182, List.length_append, plen181, len_MS_b0]
lemma plen183 : pre183.length = 1531 := by rw [pre183, List.length_append, plen182, len_MS_b1]
lemma plen184 : pre184.length = 1535 := by rw [pre184, List.length_append, plen183, len_MS_a0]
lemma plen185 : pre185.length = 1536 := by rw [pre185, List.length_append, plen184, len_MS_a1]
lemma plen186 : pre186.length = 1537 := by rw [pre186, List.length_append, plen185, len_chd0]
end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
set_option linter.all false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15 TFIMPhaseDiagram.Classical.S15P
attribute [local instance] Classical.propDecidable
lemma split_start0 : prog = pre0 ++ (b_start0 ++ suf1) := by rw [ps0, suf0]
lemma prelen_start0 : pre0.length = 0 := plen0
lemma str_start0 : ∀ ins ∈ b_start0, straight ins := by
  simp only [b_start0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_start1 : prog = pre1 ++ (b_start1 ++ suf2) := by rw [ps1, suf1]
lemma prelen_start1 : pre1.length = 1 := plen1
lemma get_start1 : prog[1]? = some (.core (.nblt 3 2 451)) := by
  have := get_single prog _ _ _ split_start1; rwa [prelen_start1] at this
lemma split_after0 : prog = pre36 ++ (b_after0 ++ suf37) := by rw [ps36, suf36]
lemma prelen_after0 : pre36.length = 433 := plen36
lemma str_after0 : ∀ ins ∈ b_after0, straight ins := by
  simp only [b_after0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_CVh0 : prog = pre37 ++ (b_CVh0 ++ suf38) := by rw [ps37, suf37]
lemma prelen_CVh0 : pre37.length = 434 := plen37
lemma get_CVh0 : prog[434]? = some (.core (.nblt 59 27 436)) := by
  have := get_single prog _ _ _ split_CVh0; rwa [prelen_CVh0] at this
lemma split_CVh1 : prog = pre38 ++ (b_CVh1 ++ suf39) := by rw [ps38, suf38]
lemma prelen_CVh1 : pre38.length = 435 := plen38
lemma get_CVh1 : prog[435]? = some (.core (.nblt 3 2 449)) := by
  have := get_single prog _ _ _ split_CVh1; rwa [prelen_CVh1] at this
lemma split_CVb0 : prog = pre39 ++ (b_CVb0 ++ suf40) := by rw [ps39, suf39]
lemma prelen_CVb0 : pre39.length = 436 := plen39
lemma str_CVb0 : ∀ ins ∈ b_CVb0, straight ins := by
  simp only [b_CVb0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_CVb1 : prog = pre40 ++ (b_CVb1 ++ suf41) := by rw [ps40, suf40]
lemma prelen_CVb1 : pre40.length = 448 := plen40
lemma get_CVb1 : prog[448]? = some (.core (.nblt 3 2 434)) := by
  have := get_single prog _ _ _ split_CVb1; rwa [prelen_CVb1] at this
lemma split_CVa0 : prog = pre41 ++ (b_CVa0 ++ suf42) := by rw [ps41, suf41]
lemma prelen_CVa0 : pre41.length = 449 := plen41
lemma str_CVa0 : ∀ ins ∈ b_CVa0, straight ins := by
  simp only [b_CVa0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_CVa1 : prog = pre42 ++ (b_CVa1 ++ suf43) := by rw [ps42, suf42]
lemma prelen_CVa1 : pre42.length = 450 := plen42
lemma get_CVa1 : prog[450]? = some (.core (.nblt 3 2 1354)) := by
  have := get_single prog _ _ _ split_CVa1; rwa [prelen_CVa1] at this
lemma split_pro0 : prog = pre43 ++ (b_pro0 ++ suf44) := by rw [ps43, suf43]
lemma prelen_pro0 : pre43.length = 451 := plen43
lemma str_pro0 : ∀ ins ∈ b_pro0, straight ins := by
  simp only [b_pro0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_SQh0 : prog = pre44 ++ (b_SQh0 ++ suf45) := by rw [ps44, suf44]
lemma prelen_SQh0 : pre44.length = 460 := plen44
lemma get_SQh0 : prog[460]? = some (.core (.nblt 60 26 462)) := by
  have := get_single prog _ _ _ split_SQh0; rwa [prelen_SQh0] at this
lemma split_SQh1 : prog = pre45 ++ (b_SQh1 ++ suf46) := by rw [ps45, suf45]
lemma prelen_SQh1 : pre45.length = 461 := plen45
lemma get_SQh1 : prog[461]? = some (.core (.nblt 3 2 465)) := by
  have := get_single prog _ _ _ split_SQh1; rwa [prelen_SQh1] at this
lemma split_SQb0 : prog = pre46 ++ (b_SQb0 ++ suf47) := by rw [ps46, suf46]
lemma prelen_SQb0 : pre46.length = 462 := plen46
lemma str_SQb0 : ∀ ins ∈ b_SQb0, straight ins := by
  simp only [b_SQb0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_SQb1 : prog = pre47 ++ (b_SQb1 ++ suf48) := by rw [ps47, suf47]
lemma prelen_SQb1 : pre47.length = 464 := plen47
lemma get_SQb1 : prog[464]? = some (.core (.nblt 3 2 460)) := by
  have := get_single prog _ _ _ split_SQb1; rwa [prelen_SQb1] at this
lemma split_SQa0 : prog = pre48 ++ (b_SQa0 ++ suf49) := by rw [ps48, suf48]
lemma prelen_SQa0 : pre48.length = 465 := plen48
lemma str_SQa0 : ∀ ins ∈ b_SQa0, straight ins := by
  simp only [b_SQa0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_CPh0 : prog = pre49 ++ (b_CPh0 ++ suf50) := by rw [ps49, suf49]
lemma prelen_CPh0 : pre49.length = 472 := plen49
lemma get_CPh0 : prog[472]? = some (.core (.nblt 60 63 474)) := by
  have := get_single prog _ _ _ split_CPh0; rwa [prelen_CPh0] at this
lemma split_CPh1 : prog = pre50 ++ (b_CPh1 ++ suf51) := by rw [ps50, suf50]
lemma prelen_CPh1 : pre50.length = 473 := plen50
lemma get_CPh1 : prog[473]? = some (.core (.nblt 3 2 479)) := by
  have := get_single prog _ _ _ split_CPh1; rwa [prelen_CPh1] at this
lemma split_CPb0 : prog = pre51 ++ (b_CPb0 ++ suf52) := by rw [ps51, suf51]
lemma prelen_CPb0 : pre51.length = 474 := plen51
lemma str_CPb0 : ∀ ins ∈ b_CPb0, straight ins := by
  simp only [b_CPb0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_CPb1 : prog = pre52 ++ (b_CPb1 ++ suf53) := by rw [ps52, suf52]
lemma prelen_CPb1 : pre52.length = 478 := plen52
lemma get_CPb1 : prog[478]? = some (.core (.nblt 3 2 472)) := by
  have := get_single prog _ _ _ split_CPb1; rwa [prelen_CPb1] at this
lemma split_CPa0c0 : prog = pre53 ++ (b_CPa0c0 ++ suf54) := by rw [ps53, suf53]
lemma prelen_CPa0c0 : pre53.length = 479 := plen53
lemma str_CPa0c0 : ∀ ins ∈ b_CPa0c0, straight ins := by
  simp only [b_CPa0c0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_CPa0c1 : prog = pre54 ++ (b_CPa0c1 ++ suf55) := by rw [ps54, suf54]
lemma prelen_CPa0c1 : pre54.length = 519 := plen54
lemma str_CPa0c1 : ∀ ins ∈ b_CPa0c1, straight ins := by
  simp only [b_CPa0c1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_STh0 : prog = pre55 ++ (b_STh0 ++ suf56) := by rw [ps55, suf55]
lemma prelen_STh0 : pre55.length = 547 := plen55
lemma get_STh0 : prog[547]? = some (.core (.nblt 60 26 549)) := by
  have := get_single prog _ _ _ split_STh0; rwa [prelen_STh0] at this
lemma split_STh1 : prog = pre56 ++ (b_STh1 ++ suf57) := by rw [ps56, suf56]
lemma prelen_STh1 : pre56.length = 548 := plen56
lemma get_STh1 : prog[548]? = some (.core (.nblt 3 2 778)) := by
  have := get_single prog _ _ _ split_STh1; rwa [prelen_STh1] at this
lemma split_STb0c0 : prog = pre57 ++ (b_STb0c0 ++ suf58) := by rw [ps57, suf57]
lemma prelen_STb0c0 : pre57.length = 549 := plen57
lemma str_STb0c0 : ∀ ins ∈ b_STb0c0, straight ins := by
  simp only [b_STb0c0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_STb0c1 : prog = pre58 ++ (b_STb0c1 ++ suf59) := by rw [ps58, suf58]
lemma prelen_STb0c1 : pre58.length = 589 := plen58
lemma str_STb0c1 : ∀ ins ∈ b_STb0c1, straight ins := by
  simp only [b_STb0c1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_RSh0 : prog = pre59 ++ (b_RSh0 ++ suf60) := by rw [ps59, suf59]
lemma prelen_RSh0 : pre59.length = 628 := plen59
lemma get_RSh0 : prog[628]? = some (.core (.nblt 61 26 630)) := by
  have := get_single prog _ _ _ split_RSh0; rwa [prelen_RSh0] at this
lemma split_RSh1 : prog = pre60 ++ (b_RSh1 ++ suf61) := by rw [ps60, suf60]
lemma prelen_RSh1 : pre60.length = 629 := plen60
lemma get_RSh1 : prog[629]? = some (.core (.nblt 3 2 649)) := by
  have := get_single prog _ _ _ split_RSh1; rwa [prelen_RSh1] at this
lemma split_RSb0 : prog = pre61 ++ (b_RSb0 ++ suf62) := by rw [ps61, suf61]
lemma prelen_RSb0 : pre61.length = 630 := plen61
lemma str_RSb0 : ∀ ins ∈ b_RSb0, straight ins := by
  simp only [b_RSb0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_RSb1 : prog = pre62 ++ (b_RSb1 ++ suf63) := by rw [ps62, suf62]
lemma prelen_RSb1 : pre62.length = 648 := plen62
lemma get_RSb1 : prog[648]? = some (.core (.nblt 3 2 628)) := by
  have := get_single prog _ _ _ split_RSb1; rwa [prelen_RSb1] at this
lemma split_RSa0c0 : prog = pre63 ++ (b_RSa0c0 ++ suf64) := by rw [ps63, suf63]
lemma prelen_RSa0c0 : pre63.length = 649 := plen63
lemma str_RSa0c0 : ∀ ins ∈ b_RSa0c0, straight ins := by
  simp only [b_RSa0c0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_RSa0c1 : prog = pre64 ++ (b_RSa0c1 ++ suf65) := by rw [ps64, suf64]
lemma prelen_RSa0c1 : pre64.length = 689 := plen64
lemma str_RSa0c1 : ∀ ins ∈ b_RSa0c1, straight ins := by
  simp only [b_RSa0c1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_RSa0c2 : prog = pre65 ++ (b_RSa0c2 ++ suf66) := by rw [ps65, suf65]
lemma prelen_RSa0c2 : pre65.length = 729 := plen65
lemma str_RSa0c2 : ∀ ins ∈ b_RSa0c2, straight ins := by
  simp only [b_RSa0c2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_RSa0c3 : prog = pre66 ++ (b_RSa0c3 ++ suf67) := by rw [ps66, suf66]
lemma prelen_RSa0c3 : pre66.length = 769 := plen66
lemma str_RSa0c3 : ∀ ins ∈ b_RSa0c3, straight ins := by
  simp only [b_RSa0c3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_RSa1 : prog = pre67 ++ (b_RSa1 ++ suf68) := by rw [ps67, suf67]
lemma prelen_RSa1 : pre67.length = 777 := plen67
lemma get_RSa1 : prog[777]? = some (.core (.nblt 3 2 547)) := by
  have := get_single prog _ _ _ split_RSa1; rwa [prelen_RSa1] at this
lemma split_STa0c0 : prog = pre68 ++ (b_STa0c0 ++ suf69) := by rw [ps68, suf68]
lemma prelen_STa0c0 : pre68.length = 778 := plen68
lemma str_STa0c0 : ∀ ins ∈ b_STa0c0, straight ins := by
  simp only [b_STa0c0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_STa0c1 : prog = pre69 ++ (b_STa0c1 ++ suf70) := by rw [ps69, suf69]
lemma prelen_STa0c1 : pre69.length = 818 := plen69
lemma str_STa0c1 : ∀ ins ∈ b_STa0c1, straight ins := by
  simp only [b_STa0c1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_parB0c0 : prog = pre70 ++ (b_parB0c0 ++ suf71) := by rw [ps70, suf70]
lemma prelen_parB0c0 : pre70.length = 836 := plen70
lemma str_parB0c0 : ∀ ins ∈ b_parB0c0, straight ins := by
  simp only [b_parB0c0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_parB0c1 : prog = pre71 ++ (b_parB0c1 ++ suf72) := by rw [ps71, suf71]
lemma prelen_parB0c1 : pre71.length = 876 := plen71
lemma str_parB0c1 : ∀ ins ∈ b_parB0c1, straight ins := by
  simp only [b_parB0c1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_parC0 : prog = pre72 ++ (b_parC0 ++ suf73) := by rw [ps72, suf72]
lemma prelen_parC0 : pre72.length = 877 := plen72
lemma str_parC0 : ∀ ins ∈ b_parC0, straight ins := by
  simp only [b_parC0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_parD0 : prog = pre73 ++ (b_parD0 ++ suf74) := by rw [ps73, suf73]
lemma prelen_parD0 : pre73.length = 903 := plen73
lemma str_parD0 : ∀ ins ∈ b_parD0, straight ins := by
  simp only [b_parD0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_parE0 : prog = pre74 ++ (b_parE0 ++ suf75) := by rw [ps74, suf74]
lemma prelen_parE0 : pre74.length = 929 := plen74
lemma str_parE0 : ∀ ins ∈ b_parE0, straight ins := by
  simp only [b_parE0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_NMh0 : prog = pre75 ++ (b_NMh0 ++ suf76) := by rw [ps75, suf75]
lemma prelen_NMh0 : pre75.length = 967 := plen75
lemma get_NMh0 : prog[967]? = some (.core (.nblt 60 26 969)) := by
  have := get_single prog _ _ _ split_NMh0; rwa [prelen_NMh0] at this
lemma split_NMh1 : prog = pre76 ++ (b_NMh1 ++ suf77) := by rw [ps76, suf76]
lemma prelen_NMh1 : pre76.length = 968 := plen76
lemma get_NMh1 : prog[968]? = some (.core (.nblt 3 2 972)) := by
  have := get_single prog _ _ _ split_NMh1; rwa [prelen_NMh1] at this
lemma split_NMb0 : prog = pre77 ++ (b_NMb0 ++ suf78) := by rw [ps77, suf77]
lemma prelen_NMb0 : pre77.length = 969 := plen77
lemma str_NMb0 : ∀ ins ∈ b_NMb0, straight ins := by
  simp only [b_NMb0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_NMb1 : prog = pre78 ++ (b_NMb1 ++ suf79) := by rw [ps78, suf78]
lemma prelen_NMb1 : pre78.length = 971 := plen78
lemma get_NMb1 : prog[971]? = some (.core (.nblt 3 2 967)) := by
  have := get_single prog _ _ _ split_NMb1; rwa [prelen_NMb1] at this
lemma split_NMa0 : prog = pre79 ++ (b_NMa0 ++ suf80) := by rw [ps79, suf79]
lemma prelen_NMa0 : pre79.length = 972 := plen79
lemma str_NMa0 : ∀ ins ∈ b_NMa0, straight ins := by
  simp only [b_NMa0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_RXh0 : prog = pre80 ++ (b_RXh0 ++ suf81) := by rw [ps80, suf80]
lemma prelen_RXh0 : pre80.length = 974 := plen80
lemma get_RXh0 : prog[974]? = some (.core (.nblt 60 26 976)) := by
  have := get_single prog _ _ _ split_RXh0; rwa [prelen_RXh0] at this
lemma split_RXh1 : prog = pre81 ++ (b_RXh1 ++ suf82) := by rw [ps81, suf81]
lemma prelen_RXh1 : pre81.length = 975 := plen81
lemma get_RXh1 : prog[975]? = some (.core (.nblt 3 2 981)) := by
  have := get_single prog _ _ _ split_RXh1; rwa [prelen_RXh1] at this
lemma split_RXb0 : prog = pre82 ++ (b_RXb0 ++ suf83) := by rw [ps82, suf82]
lemma prelen_RXb0 : pre82.length = 976 := plen82
lemma str_RXb0 : ∀ ins ∈ b_RXb0, straight ins := by
  simp only [b_RXb0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_RXb1 : prog = pre83 ++ (b_RXb1 ++ suf84) := by rw [ps83, suf83]
lemma prelen_RXb1 : pre83.length = 980 := plen83
lemma get_RXb1 : prog[980]? = some (.core (.nblt 3 2 974)) := by
  have := get_single prog _ _ _ split_RXb1; rwa [prelen_RXb1] at this
lemma split_RXa0 : prog = pre84 ++ (b_RXa0 ++ suf85) := by rw [ps84, suf84]
lemma prelen_RXa0 : pre84.length = 981 := plen84
lemma str_RXa0 : ∀ ins ∈ b_RXa0, straight ins := by
  simp only [b_RXa0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_HMIh0 : prog = pre85 ++ (b_HMIh0 ++ suf86) := by rw [ps85, suf85]
lemma prelen_HMIh0 : pre85.length = 987 := plen85
lemma get_HMIh0 : prog[987]? = some (.core (.nblt 60 26 989)) := by
  have := get_single prog _ _ _ split_HMIh0; rwa [prelen_HMIh0] at this
lemma split_HMIh1 : prog = pre86 ++ (b_HMIh1 ++ suf87) := by rw [ps86, suf86]
lemma prelen_HMIh1 : pre86.length = 988 := plen86
lemma get_HMIh1 : prog[988]? = some (.core (.nblt 3 2 998)) := by
  have := get_single prog _ _ _ split_HMIh1; rwa [prelen_HMIh1] at this
lemma split_HMIb0 : prog = pre87 ++ (b_HMIb0 ++ suf88) := by rw [ps87, suf87]
lemma prelen_HMIb0 : pre87.length = 989 := plen87
lemma str_HMIb0 : ∀ ins ∈ b_HMIb0, straight ins := by
  simp only [b_HMIb0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_HMIb1 : prog = pre88 ++ (b_HMIb1 ++ suf89) := by rw [ps88, suf88]
lemma prelen_HMIb1 : pre88.length = 997 := plen88
lemma get_HMIb1 : prog[997]? = some (.core (.nblt 3 2 987)) := by
  have := get_single prog _ _ _ split_HMIb1; rwa [prelen_HMIb1] at this
lemma split_HMIa0 : prog = pre89 ++ (b_HMIa0 ++ suf90) := by rw [ps89, suf89]
lemma prelen_HMIa0 : pre89.length = 998 := plen89
lemma str_HMIa0 : ∀ ins ∈ b_HMIa0, straight ins := by
  simp only [b_HMIa0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_DLh0 : prog = pre90 ++ (b_DLh0 ++ suf91) := by rw [ps90, suf90]
lemma prelen_DLh0 : pre90.length = 1004 := plen90
lemma get_DLh0 : prog[1004]? = some (.core (.nblt 60 26 1006)) := by
  have := get_single prog _ _ _ split_DLh0; rwa [prelen_DLh0] at this
lemma split_DLh1 : prog = pre91 ++ (b_DLh1 ++ suf92) := by rw [ps91, suf91]
lemma prelen_DLh1 : pre91.length = 1005 := plen91
lemma get_DLh1 : prog[1005]? = some (.core (.nblt 3 2 1116)) := by
  have := get_single prog _ _ _ split_DLh1; rwa [prelen_DLh1] at this
end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
set_option linter.all false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15 TFIMPhaseDiagram.Classical.S15P
attribute [local instance] Classical.propDecidable
lemma split_DLb0c0 : prog = pre92 ++ (b_DLb0c0 ++ suf93) := by rw [ps92, suf92]
lemma prelen_DLb0c0 : pre92.length = 1006 := plen92
lemma str_DLb0c0 : ∀ ins ∈ b_DLb0c0, straight ins := by
  simp only [b_DLb0c0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_DLb0c1 : prog = pre93 ++ (b_DLb0c1 ++ suf94) := by rw [ps93, suf93]
lemma prelen_DLb0c1 : pre93.length = 1046 := plen93
lemma str_DLb0c1 : ∀ ins ∈ b_DLb0c1, straight ins := by
  simp only [b_DLb0c1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_PWh0 : prog = pre94 ++ (b_PWh0 ++ suf95) := by rw [ps94, suf94]
lemma prelen_PWh0 : pre94.length = 1049 := plen94
lemma get_PWh0 : prog[1049]? = some (.core (.nblt 59 27 1051)) := by
  have := get_single prog _ _ _ split_PWh0; rwa [prelen_PWh0] at this
lemma split_PWh1 : prog = pre95 ++ (b_PWh1 ++ suf96) := by rw [ps95, suf95]
lemma prelen_PWh1 : pre95.length = 1050 := plen95
lemma get_PWh1 : prog[1050]? = some (.core (.nblt 3 2 1089)) := by
  have := get_single prog _ _ _ split_PWh1; rwa [prelen_PWh1] at this
lemma split_PWb0 : prog = pre96 ++ (b_PWb0 ++ suf97) := by rw [ps96, suf96]
lemma prelen_PWb0 : pre96.length = 1051 := plen96
lemma str_PWb0 : ∀ ins ∈ b_PWb0, straight ins := by
  simp only [b_PWb0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_PWb1 : prog = pre97 ++ (b_PWb1 ++ suf98) := by rw [ps97, suf97]
lemma prelen_PWb1 : pre97.length = 1088 := plen97
lemma get_PWb1 : prog[1088]? = some (.core (.nblt 3 2 1049)) := by
  have := get_single prog _ _ _ split_PWb1; rwa [prelen_PWb1] at this
lemma split_PWa0 : prog = pre98 ++ (b_PWa0 ++ suf99) := by rw [ps98, suf98]
lemma prelen_PWa0 : pre98.length = 1089 := plen98
lemma str_PWa0 : ∀ ins ∈ b_PWa0, straight ins := by
  simp only [b_PWa0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_PWa1 : prog = pre99 ++ (b_PWa1 ++ suf100) := by rw [ps99, suf99]
lemma prelen_PWa1 : pre99.length = 1115 := plen99
lemma get_PWa1 : prog[1115]? = some (.core (.nblt 3 2 1004)) := by
  have := get_single prog _ _ _ split_PWa1; rwa [prelen_PWa1] at this
lemma split_DLa0 : prog = pre100 ++ (b_DLa0 ++ suf101) := by rw [ps100, suf100]
lemma prelen_DLa0 : pre100.length = 1116 := plen100
lemma str_DLa0 : ∀ ins ∈ b_DLa0, straight ins := by
  simp only [b_DLa0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_ELh0 : prog = pre101 ++ (b_ELh0 ++ suf102) := by rw [ps101, suf101]
lemma prelen_ELh0 : pre101.length = 1123 := plen101
lemma get_ELh0 : prog[1123]? = some (.core (.nblt 53 79 1125)) := by
  have := get_single prog _ _ _ split_ELh0; rwa [prelen_ELh0] at this
lemma split_ELh1 : prog = pre102 ++ (b_ELh1 ++ suf103) := by rw [ps102, suf102]
lemma prelen_ELh1 : pre102.length = 1124 := plen102
lemma get_ELh1 : prog[1124]? = some (.core (.nblt 3 2 1282)) := by
  have := get_single prog _ _ _ split_ELh1; rwa [prelen_ELh1] at this
lemma split_ELb0 : prog = pre103 ++ (b_ELb0 ++ suf104) := by rw [ps103, suf103]
lemma prelen_ELb0 : pre103.length = 1125 := plen103
lemma str_ELb0 : ∀ ins ∈ b_ELb0, straight ins := by
  simp only [b_ELb0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_RHh0 : prog = pre104 ++ (b_RHh0 ++ suf105) := by rw [ps104, suf104]
lemma prelen_RHh0 : pre104.length = 1126 := plen104
lemma get_RHh0 : prog[1126]? = some (.core (.nblt 54 45 1128)) := by
  have := get_single prog _ _ _ split_RHh0; rwa [prelen_RHh0] at this
lemma split_RHh1 : prog = pre105 ++ (b_RHh1 ++ suf106) := by rw [ps105, suf105]
lemma prelen_RHh1 : pre105.length = 1127 := plen105
lemma get_RHh1 : prog[1127]? = some (.core (.nblt 3 2 1185)) := by
  have := get_single prog _ _ _ split_RHh1; rwa [prelen_RHh1] at this
lemma split_RHb0 : prog = pre106 ++ (b_RHb0 ++ suf107) := by rw [ps106, suf106]
lemma prelen_RHb0 : pre106.length = 1128 := plen106
lemma str_RHb0 : ∀ ins ∈ b_RHb0, straight ins := by
  simp only [b_RHb0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_SGh0 : prog = pre107 ++ (b_SGh0 ++ suf108) := by rw [ps107, suf107]
lemma prelen_SGh0 : pre107.length = 1132 := plen107
lemma get_SGh0 : prog[1132]? = some (.core (.nblt 55 43 1134)) := by
  have := get_single prog _ _ _ split_SGh0; rwa [prelen_SGh0] at this
lemma split_SGh1 : prog = pre108 ++ (b_SGh1 ++ suf109) := by rw [ps108, suf108]
lemma prelen_SGh1 : pre108.length = 1133 := plen108
lemma get_SGh1 : prog[1133]? = some (.core (.nblt 3 2 1179)) := by
  have := get_single prog _ _ _ split_SGh1; rwa [prelen_SGh1] at this
lemma split_SGb0 : prog = pre109 ++ (b_SGb0 ++ suf110) := by rw [ps109, suf109]
lemma prelen_SGb0 : pre109.length = 1134 := plen109
lemma str_SGb0 : ∀ ins ∈ b_SGb0, straight ins := by
  simp only [b_SGb0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_JSh0 : prog = pre110 ++ (b_JSh0 ++ suf111) := by rw [ps110, suf110]
lemma prelen_JSh0 : pre110.length = 1147 := plen110
lemma get_JSh0 : prog[1147]? = some (.core (.nblt 56 44 1149)) := by
  have := get_single prog _ _ _ split_JSh0; rwa [prelen_JSh0] at this
lemma split_JSh1 : prog = pre111 ++ (b_JSh1 ++ suf112) := by rw [ps111, suf111]
lemma prelen_JSh1 : pre111.length = 1148 := plen111
lemma get_JSh1 : prog[1148]? = some (.core (.nblt 3 2 1167)) := by
  have := get_single prog _ _ _ split_JSh1; rwa [prelen_JSh1] at this
lemma split_JSb0 : prog = pre112 ++ (b_JSb0 ++ suf113) := by rw [ps112, suf112]
lemma prelen_JSb0 : pre112.length = 1149 := plen112
lemma str_JSb0 : ∀ ins ∈ b_JSb0, straight ins := by
  simp only [b_JSb0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_JSb1 : prog = pre113 ++ (b_JSb1 ++ suf114) := by rw [ps113, suf113]
lemma prelen_JSb1 : pre113.length = 1150 := plen113
lemma get_JSb1 : prog[1150]? = some (.core (.nblt 3 2 1353)) := by
  have := get_single prog _ _ _ split_JSb1; rwa [prelen_JSb1] at this
lemma split_cret00 : prog = pre114 ++ (b_cret00 ++ suf115) := by rw [ps114, suf114]
lemma prelen_cret00 : pre114.length = 1151 := plen114
lemma str_cret00 : ∀ ins ∈ b_cret00, straight ins := by
  simp only [b_cret00, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_cret01 : prog = pre115 ++ (b_cret01 ++ suf116) := by rw [ps115, suf115]
lemma prelen_cret01 : pre115.length = 1166 := plen115
lemma get_cret01 : prog[1166]? = some (.core (.nblt 3 2 1147)) := by
  have := get_single prog _ _ _ split_cret01; rwa [prelen_cret01] at this
lemma split_JSa0 : prog = pre116 ++ (b_JSa0 ++ suf117) := by rw [ps116, suf116]
lemma prelen_JSa0 : pre116.length = 1167 := plen116
lemma str_JSa0 : ∀ ins ∈ b_JSa0, straight ins := by
  simp only [b_JSa0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_JSa1 : prog = pre117 ++ (b_JSa1 ++ suf118) := by rw [ps117, suf117]
lemma prelen_JSa1 : pre117.length = 1178 := plen117
lemma get_JSa1 : prog[1178]? = some (.core (.nblt 3 2 1132)) := by
  have := get_single prog _ _ _ split_JSa1; rwa [prelen_JSa1] at this
lemma split_SGa0 : prog = pre118 ++ (b_SGa0 ++ suf119) := by rw [ps118, suf118]
lemma prelen_SGa0 : pre118.length = 1179 := plen118
lemma str_SGa0 : ∀ ins ∈ b_SGa0, straight ins := by
  simp only [b_SGa0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_SGa1 : prog = pre119 ++ (b_SGa1 ++ suf120) := by rw [ps119, suf119]
lemma prelen_SGa1 : pre119.length = 1184 := plen119
lemma get_SGa1 : prog[1184]? = some (.core (.nblt 3 2 1126)) := by
  have := get_single prog _ _ _ split_SGa1; rwa [prelen_SGa1] at this
lemma split_RHa0 : prog = pre120 ++ (b_RHa0 ++ suf121) := by rw [ps120, suf120]
lemma prelen_RHa0 : pre120.length = 1185 := plen120
lemma str_RHa0 : ∀ ins ∈ b_RHa0, straight ins := by
  simp only [b_RHa0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_BZh0 : prog = pre121 ++ (b_BZh0 ++ suf122) := by rw [ps121, suf121]
lemma prelen_BZh0 : pre121.length = 1186 := plen121
lemma get_BZh0 : prog[1186]? = some (.core (.nblt 85 87 1188)) := by
  have := get_single prog _ _ _ split_BZh0; rwa [prelen_BZh0] at this
lemma split_BZh1 : prog = pre122 ++ (b_BZh1 ++ suf123) := by rw [ps122, suf122]
lemma prelen_BZh1 : pre122.length = 1187 := plen122
lemma get_BZh1 : prog[1187]? = some (.core (.nblt 3 2 1193)) := by
  have := get_single prog _ _ _ split_BZh1; rwa [prelen_BZh1] at this
lemma split_BZb0 : prog = pre123 ++ (b_BZb0 ++ suf124) := by rw [ps123, suf123]
lemma prelen_BZb0 : pre123.length = 1188 := plen123
lemma str_BZb0 : ∀ ins ∈ b_BZb0, straight ins := by
  simp only [b_BZb0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_BZb1 : prog = pre124 ++ (b_BZb1 ++ suf125) := by rw [ps124, suf124]
lemma prelen_BZb1 : pre124.length = 1192 := plen124
lemma get_BZb1 : prog[1192]? = some (.core (.nblt 3 2 1186)) := by
  have := get_single prog _ _ _ split_BZb1; rwa [prelen_BZb1] at this
lemma split_BZa0 : prog = pre125 ++ (b_BZa0 ++ suf126) := by rw [ps125, suf125]
lemma prelen_BZa0 : pre125.length = 1193 := plen125
lemma str_BZa0 : ∀ ins ∈ b_BZa0, straight ins := by
  simp only [b_BZa0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_BCh0 : prog = pre126 ++ (b_BCh0 ++ suf127) := by rw [ps126, suf126]
lemma prelen_BCh0 : pre126.length = 1194 := plen126
lemma get_BCh0 : prog[1194]? = some (.core (.nblt 54 45 1196)) := by
  have := get_single prog _ _ _ split_BCh0; rwa [prelen_BCh0] at this
lemma split_BCh1 : prog = pre127 ++ (b_BCh1 ++ suf128) := by rw [ps127, suf127]
lemma prelen_BCh1 : pre127.length = 1195 := plen127
lemma get_BCh1 : prog[1195]? = some (.core (.nblt 3 2 1231)) := by
  have := get_single prog _ _ _ split_BCh1; rwa [prelen_BCh1] at this
lemma split_BCb0 : prog = pre128 ++ (b_BCb0 ++ suf129) := by rw [ps128, suf128]
lemma prelen_BCb0 : pre128.length = 1196 := plen128
lemma str_BCb0 : ∀ ins ∈ b_BCb0, straight ins := by
  simp only [b_BCb0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_BCb1 : prog = pre129 ++ (b_BCb1 ++ suf130) := by rw [ps129, suf129]
lemma prelen_BCb1 : pre129.length = 1230 := plen129
lemma get_BCb1 : prog[1230]? = some (.core (.nblt 3 2 1194)) := by
  have := get_single prog _ _ _ split_BCb1; rwa [prelen_BCb1] at this
lemma split_BCa0 : prog = pre130 ++ (b_BCa0 ++ suf131) := by rw [ps130, suf130]
lemma prelen_BCa0 : pre130.length = 1231 := plen130
lemma str_BCa0 : ∀ ins ∈ b_BCa0, straight ins := by
  simp only [b_BCa0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_SCh0 : prog = pre131 ++ (b_SCh0 ++ suf132) := by rw [ps131, suf131]
lemma prelen_SCh0 : pre131.length = 1237 := plen131
lemma get_SCh0 : prog[1237]? = some (.core (.nblt 85 52 1239)) := by
  have := get_single prog _ _ _ split_SCh0; rwa [prelen_SCh0] at this
lemma split_SCh1 : prog = pre132 ++ (b_SCh1 ++ suf133) := by rw [ps132, suf132]
lemma prelen_SCh1 : pre132.length = 1238 := plen132
lemma get_SCh1 : prog[1238]? = some (.core (.nblt 3 2 1263)) := by
  have := get_single prog _ _ _ split_SCh1; rwa [prelen_SCh1] at this
lemma split_SCb0 : prog = pre133 ++ (b_SCb0 ++ suf134) := by rw [ps133, suf133]
lemma prelen_SCb0 : pre133.length = 1239 := plen133
lemma str_SCb0 : ∀ ins ∈ b_SCb0, straight ins := by
  simp only [b_SCb0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_SCb1 : prog = pre134 ++ (b_SCb1 ++ suf135) := by rw [ps134, suf134]
lemma prelen_SCb1 : pre134.length = 1262 := plen134
lemma get_SCb1 : prog[1262]? = some (.core (.nblt 3 2 1237)) := by
  have := get_single prog _ _ _ split_SCb1; rwa [prelen_SCb1] at this
lemma split_SCa0 : prog = pre135 ++ (b_SCa0 ++ suf136) := by rw [ps135, suf135]
lemma prelen_SCa0 : pre135.length = 1263 := plen135
lemma str_SCa0 : ∀ ins ∈ b_SCa0, straight ins := by
  simp only [b_SCa0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_SCa1 : prog = pre136 ++ (b_SCa1 ++ suf137) := by rw [ps136, suf136]
lemma prelen_SCa1 : pre136.length = 1281 := plen136
lemma get_SCa1 : prog[1281]? = some (.core (.nblt 3 2 1123)) := by
  have := get_single prog _ _ _ split_SCa1; rwa [prelen_SCa1] at this
lemma split_ELa0 : prog = pre137 ++ (b_ELa0 ++ suf138) := by rw [ps137, suf137]
lemma prelen_ELa0 : pre137.length = 1282 := plen137
lemma str_ELa0 : ∀ ins ∈ b_ELa0, straight ins := by
  simp only [b_ELa0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
set_option linter.all false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15 TFIMPhaseDiagram.Classical.S15P
attribute [local instance] Classical.propDecidable
lemma split_MNh0 : prog = pre138 ++ (b_MNh0 ++ suf139) := by rw [ps138, suf138]
lemma prelen_MNh0 : pre138.length = 1286 := plen138
lemma get_MNh0 : prog[1286]? = some (.core (.nblt 56 47 1288)) := by
  have := get_single prog _ _ _ split_MNh0; rwa [prelen_MNh0] at this
lemma split_MNh1 : prog = pre139 ++ (b_MNh1 ++ suf140) := by rw [ps139, suf139]
lemma prelen_MNh1 : pre139.length = 1287 := plen139
lemma get_MNh1 : prog[1287]? = some (.core (.nblt 3 2 1311)) := by
  have := get_single prog _ _ _ split_MNh1; rwa [prelen_MNh1] at this
lemma split_MNb0 : prog = pre140 ++ (b_MNb0 ++ suf141) := by rw [ps140, suf140]
lemma prelen_MNb0 : pre140.length = 1288 := plen140
lemma str_MNb0 : ∀ ins ∈ b_MNb0, straight ins := by
  simp only [b_MNb0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_MNb1 : prog = pre141 ++ (b_MNb1 ++ suf142) := by rw [ps141, suf141]
lemma prelen_MNb1 : pre141.length = 1294 := plen141
lemma get_MNb1 : prog[1294]? = some (.core (.nblt 3 2 1353)) := by
  have := get_single prog _ _ _ split_MNb1; rwa [prelen_MNb1] at this
lemma split_cret10 : prog = pre142 ++ (b_cret10 ++ suf143) := by rw [ps142, suf142]
lemma prelen_cret10 : pre142.length = 1295 := plen142
lemma str_cret10 : ∀ ins ∈ b_cret10, straight ins := by
  simp only [b_cret10, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_cret11 : prog = pre143 ++ (b_cret11 ++ suf144) := by rw [ps143, suf143]
lemma prelen_cret11 : pre143.length = 1310 := plen143
lemma get_cret11 : prog[1310]? = some (.core (.nblt 3 2 1286)) := by
  have := get_single prog _ _ _ split_cret11; rwa [prelen_cret11] at this
lemma split_MNa0c0 : prog = pre144 ++ (b_MNa0c0 ++ suf145) := by rw [ps144, suf144]
lemma prelen_MNa0c0 : pre144.length = 1311 := plen144
lemma str_MNa0c0 : ∀ ins ∈ b_MNa0c0, straight ins := by
  simp only [b_MNa0c0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_MNa0c1 : prog = pre145 ++ (b_MNa0c1 ++ suf146) := by rw [ps145, suf145]
lemma prelen_MNa0c1 : pre145.length = 1351 := plen145
lemma str_MNa0c1 : ∀ ins ∈ b_MNa0c1, straight ins := by
  simp only [b_MNa0c1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_fin0 : prog = pre146 ++ (b_fin0 ++ suf147) := by rw [ps146, suf146]
lemma prelen_fin0 : pre146.length = 1352 := plen146
lemma get_fin0 : prog[1352]? = some (.core .halt) := by
  have := get_single prog _ _ _ split_fin0; rwa [prelen_fin0] at this
lemma split_chain0 : prog = pre147 ++ (b_chain0 ++ suf148) := by rw [ps147, suf147]
lemma prelen_chain0 : pre147.length = 1353 := plen147
lemma str_chain0 : ∀ ins ∈ b_chain0, straight ins := by
  simp only [b_chain0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_chh0 : prog = pre148 ++ (b_chh0 ++ suf149) := by rw [ps148, suf148]
lemma prelen_chh0 : pre148.length = 1354 := plen148
lemma get_chh0 : prog[1354]? = some (.core (.nblt 57 49 1356)) := by
  have := get_single prog _ _ _ split_chh0; rwa [prelen_chh0] at this
lemma split_chh1 : prog = pre149 ++ (b_chh1 ++ suf150) := by rw [ps149, suf149]
lemma prelen_chh1 : pre149.length = 1355 := plen149
lemma get_chh1 : prog[1355]? = some (.core (.nblt 3 2 1461)) := by
  have := get_single prog _ _ _ split_chh1; rwa [prelen_chh1] at this
lemma split_chb0c0 : prog = pre150 ++ (b_chb0c0 ++ suf151) := by rw [ps150, suf150]
lemma prelen_chb0c0 : pre150.length = 1356 := plen150
lemma str_chb0c0 : ∀ ins ∈ b_chb0c0, straight ins := by
  simp only [b_chb0c0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_chb0c1 : prog = pre151 ++ (b_chb0c1 ++ suf152) := by rw [ps151, suf151]
lemma prelen_chb0c1 : pre151.length = 1396 := plen151
lemma str_chb0c1 : ∀ ins ∈ b_chb0c1, straight ins := by
  simp only [b_chb0c1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_FL_h0 : prog = pre152 ++ (b_FL_h0 ++ suf153) := by rw [ps152, suf152]
lemma prelen_FL_h0 : pre152.length = 1427 := plen152
lemma get_FL_h0 : prog[1427]? = some (.core (.nblt 59 27 1429)) := by
  have := get_single prog _ _ _ split_FL_h0; rwa [prelen_FL_h0] at this
lemma split_FL_h1 : prog = pre153 ++ (b_FL_h1 ++ suf154) := by rw [ps153, suf153]
lemma prelen_FL_h1 : pre153.length = 1428 := plen153
lemma get_FL_h1 : prog[1428]? = some (.core (.nblt 3 2 1458)) := by
  have := get_single prog _ _ _ split_FL_h1; rwa [prelen_FL_h1] at this
lemma split_FL_b0 : prog = pre154 ++ (b_FL_b0 ++ suf155) := by rw [ps154, suf154]
lemma prelen_FL_b0 : pre154.length = 1429 := plen154
lemma str_FL_b0 : ∀ ins ∈ b_FL_b0, straight ins := by
  simp only [b_FL_b0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_FJh0 : prog = pre155 ++ (b_FJh0 ++ suf156) := by rw [ps155, suf155]
lemma prelen_FJh0 : pre155.length = 1431 := plen155
lemma get_FJh0 : prog[1431]? = some (.core (.nblt 61 26 1433)) := by
  have := get_single prog _ _ _ split_FJh0; rwa [prelen_FJh0] at this
lemma split_FJh1 : prog = pre156 ++ (b_FJh1 ++ suf157) := by rw [ps156, suf156]
lemma prelen_FJh1 : pre156.length = 1432 := plen156
lemma get_FJh1 : prog[1432]? = some (.core (.nblt 3 2 1443)) := by
  have := get_single prog _ _ _ split_FJh1; rwa [prelen_FJh1] at this
lemma split_FJb0 : prog = pre157 ++ (b_FJb0 ++ suf158) := by rw [ps157, suf157]
lemma prelen_FJb0 : pre157.length = 1433 := plen157
lemma str_FJb0 : ∀ ins ∈ b_FJb0, straight ins := by
  simp only [b_FJb0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_FJb1 : prog = pre158 ++ (b_FJb1 ++ suf159) := by rw [ps158, suf158]
lemma prelen_FJb1 : pre158.length = 1442 := plen158
lemma get_FJb1 : prog[1442]? = some (.core (.nblt 3 2 1431)) := by
  have := get_single prog _ _ _ split_FJb1; rwa [prelen_FJb1] at this
lemma split_FJa0 : prog = pre159 ++ (b_FJa0 ++ suf160) := by rw [ps159, suf159]
lemma prelen_FJa0 : pre159.length = 1443 := plen159
lemma str_FJa0 : ∀ ins ∈ b_FJa0, straight ins := by
  simp only [b_FJa0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_FJa1 : prog = pre160 ++ (b_FJa1 ++ suf161) := by rw [ps160, suf160]
lemma prelen_FJa1 : pre160.length = 1457 := plen160
lemma get_FJa1 : prog[1457]? = some (.core (.nblt 3 2 1427)) := by
  have := get_single prog _ _ _ split_FJa1; rwa [prelen_FJa1] at this
lemma split_FL_a0 : prog = pre161 ++ (b_FL_a0 ++ suf162) := by rw [ps161, suf161]
lemma prelen_FL_a0 : pre161.length = 1458 := plen161
lemma str_FL_a0 : ∀ ins ∈ b_FL_a0, straight ins := by
  simp only [b_FL_a0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_FL_a1 : prog = pre162 ++ (b_FL_a1 ++ suf163) := by rw [ps162, suf162]
lemma prelen_FL_a1 : pre162.length = 1460 := plen162
lemma get_FL_a1 : prog[1460]? = some (.core (.nblt 3 2 2)) := by
  have := get_single prog _ _ _ split_FL_a1; rwa [prelen_FL_a1] at this
lemma split_che0 : prog = pre163 ++ (b_che0 ++ suf164) := by rw [ps163, suf163]
lemma prelen_che0 : pre163.length = 1461 := plen163
lemma str_che0 : ∀ ins ∈ b_che0, straight ins := by
  simp only [b_che0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_WIh0 : prog = pre164 ++ (b_WIh0 ++ suf165) := by rw [ps164, suf164]
lemma prelen_WIh0 : pre164.length = 1465 := plen164
lemma get_WIh0 : prog[1465]? = some (.core (.nblt 60 26 1467)) := by
  have := get_single prog _ _ _ split_WIh0; rwa [prelen_WIh0] at this
lemma split_WIh1 : prog = pre165 ++ (b_WIh1 ++ suf166) := by rw [ps165, suf165]
lemma prelen_WIh1 : pre165.length = 1466 := plen165
lemma get_WIh1 : prog[1466]? = some (.core (.nblt 3 2 1500)) := by
  have := get_single prog _ _ _ split_WIh1; rwa [prelen_WIh1] at this
lemma split_WIb0 : prog = pre166 ++ (b_WIb0 ++ suf167) := by rw [ps166, suf166]
lemma prelen_WIb0 : pre166.length = 1467 := plen166
lemma str_WIb0 : ∀ ins ∈ b_WIb0, straight ins := by
  simp only [b_WIb0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_WJh0 : prog = pre167 ++ (b_WJh0 ++ suf168) := by rw [ps167, suf167]
lemma prelen_WJh0 : pre167.length = 1472 := plen167
lemma get_WJh0 : prog[1472]? = some (.core (.nblt 61 26 1474)) := by
  have := get_single prog _ _ _ split_WJh0; rwa [prelen_WJh0] at this
lemma split_WJh1 : prog = pre168 ++ (b_WJh1 ++ suf169) := by rw [ps168, suf168]
lemma prelen_WJh1 : pre168.length = 1473 := plen168
lemma get_WJh1 : prog[1473]? = some (.core (.nblt 3 2 1498)) := by
  have := get_single prog _ _ _ split_WJh1; rwa [prelen_WJh1] at this
lemma split_WJb0 : prog = pre169 ++ (b_WJb0 ++ suf170) := by rw [ps169, suf169]
lemma prelen_WJb0 : pre169.length = 1474 := plen169
lemma str_WJb0 : ∀ ins ∈ b_WJb0, straight ins := by
  simp only [b_WJb0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_WKh0 : prog = pre170 ++ (b_WKh0 ++ suf171) := by rw [ps170, suf170]
lemma prelen_WKh0 : pre170.length = 1478 := plen170
lemma get_WKh0 : prog[1478]? = some (.core (.nblt 59 27 1480)) := by
  have := get_single prog _ _ _ split_WKh0; rwa [prelen_WKh0] at this
lemma split_WKh1 : prog = pre171 ++ (b_WKh1 ++ suf172) := by rw [ps171, suf171]
lemma prelen_WKh1 : pre171.length = 1479 := plen171
lemma get_WKh1 : prog[1479]? = some (.core (.nblt 3 2 1488)) := by
  have := get_single prog _ _ _ split_WKh1; rwa [prelen_WKh1] at this
lemma split_WKb0 : prog = pre172 ++ (b_WKb0 ++ suf173) := by rw [ps172, suf172]
lemma prelen_WKb0 : pre172.length = 1480 := plen172
lemma str_WKb0 : ∀ ins ∈ b_WKb0, straight ins := by
  simp only [b_WKb0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_WKb1 : prog = pre173 ++ (b_WKb1 ++ suf174) := by rw [ps173, suf173]
lemma prelen_WKb1 : pre173.length = 1487 := plen173
lemma get_WKb1 : prog[1487]? = some (.core (.nblt 3 2 1478)) := by
  have := get_single prog _ _ _ split_WKb1; rwa [prelen_WKb1] at this
lemma split_WKa0 : prog = pre174 ++ (b_WKa0 ++ suf175) := by rw [ps174, suf174]
lemma prelen_WKa0 : pre174.length = 1488 := plen174
lemma str_WKa0 : ∀ ins ∈ b_WKa0, straight ins := by
  simp only [b_WKa0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_WKa1 : prog = pre175 ++ (b_WKa1 ++ suf176) := by rw [ps175, suf175]
lemma prelen_WKa1 : pre175.length = 1497 := plen175
lemma get_WKa1 : prog[1497]? = some (.core (.nblt 3 2 1472)) := by
  have := get_single prog _ _ _ split_WKa1; rwa [prelen_WKa1] at this
lemma split_WJa0 : prog = pre176 ++ (b_WJa0 ++ suf177) := by rw [ps176, suf176]
lemma prelen_WJa0 : pre176.length = 1498 := plen176
lemma str_WJa0 : ∀ ins ∈ b_WJa0, straight ins := by
  simp only [b_WJa0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_WJa1 : prog = pre177 ++ (b_WJa1 ++ suf178) := by rw [ps177, suf177]
lemma prelen_WJa1 : pre177.length = 1499 := plen177
lemma get_WJa1 : prog[1499]? = some (.core (.nblt 3 2 1465)) := by
  have := get_single prog _ _ _ split_WJa1; rwa [prelen_WJa1] at this
lemma split_WIa0 : prog = pre178 ++ (b_WIa0 ++ suf179) := by rw [ps178, suf178]
lemma prelen_WIa0 : pre178.length = 1500 := plen178
lemma str_WIa0 : ∀ ins ∈ b_WIa0, straight ins := by
  simp only [b_WIa0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_MS_h0 : prog = pre179 ++ (b_MS_h0 ++ suf180) := by rw [ps179, suf179]
lemma prelen_MS_h0 : pre179.length = 1513 := plen179
lemma get_MS_h0 : prog[1513]? = some (.core (.nblt 60 26 1515)) := by
  have := get_single prog _ _ _ split_MS_h0; rwa [prelen_MS_h0] at this
lemma split_MS_h1 : prog = pre180 ++ (b_MS_h1 ++ suf181) := by rw [ps180, suf180]
lemma prelen_MS_h1 : pre180.length = 1514 := plen180
lemma get_MS_h1 : prog[1514]? = some (.core (.nblt 3 2 1531)) := by
  have := get_single prog _ _ _ split_MS_h1; rwa [prelen_MS_h1] at this
lemma split_MS_b0 : prog = pre181 ++ (b_MS_b0 ++ suf182) := by rw [ps181, suf181]
lemma prelen_MS_b0 : pre181.length = 1515 := plen181
lemma str_MS_b0 : ∀ ins ∈ b_MS_b0, straight ins := by
  simp only [b_MS_b0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_MS_b1 : prog = pre182 ++ (b_MS_b1 ++ suf183) := by rw [ps182, suf182]
lemma prelen_MS_b1 : pre182.length = 1530 := plen182
lemma get_MS_b1 : prog[1530]? = some (.core (.nblt 3 2 1513)) := by
  have := get_single prog _ _ _ split_MS_b1; rwa [prelen_MS_b1] at this
lemma split_MS_a0 : prog = pre183 ++ (b_MS_a0 ++ suf184) := by rw [ps183, suf183]
lemma prelen_MS_a0 : pre183.length = 1531 := plen183
lemma str_MS_a0 : ∀ ins ∈ b_MS_a0, straight ins := by
  simp only [b_MS_a0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma split_MS_a1 : prog = pre184 ++ (b_MS_a1 ++ suf185) := by rw [ps184, suf184]
lemma prelen_MS_a1 : pre184.length = 1535 := plen184
lemma get_MS_a1 : prog[1535]? = some (.core (.nblt 68 2 1151)) := by
  have := get_single prog _ _ _ split_MS_a1; rwa [prelen_MS_a1] at this
lemma split_chd0 : prog = pre185 ++ (b_chd0 ++ suf186) := by rw [ps185, suf185]
lemma prelen_chd0 : pre185.length = 1536 := plen185
lemma get_chd0 : prog[1536]? = some (.core (.nblt 3 2 1295)) := by
  have := get_single prog _ _ _ split_chd0; rwa [prelen_chd0] at this

lemma S15P_split : S15P.prog = (S15P.b_start0 ++ S15P.b_start1) ++ (Scode ++ (S15P.b_after0 ++ S15P.b_mainJmp0 ++ S15P.b_pro0 ++ S15P.b_sqHead0 ++ S15P.b_sqHead1 ++ S15P.b_sqBody0 ++ S15P.b_sqJmp0 ++ S15P.b_lenPre0 ++ S15P.b_lenHead0 ++ S15P.b_lenHead1 ++ S15P.b_lenBody0 ++ S15P.b_lenTest0 ++ S15P.b_lenPar0 ++ S15P.b_lenPar1 ++ S15P.b_lenOrd0 ++ S15P.b_lenNext0 ++ S15P.b_lenJmp0 ++ S15P.b_mainPre0 ++ S15P.b_hbHead0 ++ S15P.b_hbHead1 ++ S15P.b_hbBody0 ++ S15P.b_hbJmp0 ++ S15P.b_mainInit0 ++ S15P.b_mainHead0 ++ S15P.b_mainHead1 ++ S15P.b_stage0 ++ S15P.b_stTest0 ++ S15P.b_stPar0 ++ S15P.b_stPar1 ++ S15P.b_stOrd0 ++ S15P.b_stCopyPre0 ++ S15P.b_stHead0 ++ S15P.b_stHead1 ++ S15P.b_stBody0 ++ S15P.b_stJmp0 ++ S15P.b_call0 ++ S15P.b_call1 ++ S15P.b_fin0)) := by
  unfold S15P.prog Scode; simp only [List.append_assoc]

lemma prog_agree : Agree prog := by
  intro k hk2 hk3
  have hS := Scode_len
  have h1 : prog = pre2 ++ (Scode ++ suf36) := by rw [ps2, suf2]
  have hl1 : pre2.length = 2 := plen2
  have hl2 : (S15P.b_start0 ++ S15P.b_start1).length = 2 := rfl
  have e1 : prog[k]? = Scode[k - 2]? := by
    rw [h1, List.getElem?_append_right (by rw [hl1]; omega), hl1, List.getElem?_append_left (by rw [hS]; omega)]
  have e2 : S15P.prog[k]? = Scode[k - 2]? := by
    rw [S15P_split, List.getElem?_append_right (by rw [hl2]; omega), hl2, List.getElem?_append_left (by rw [hS]; omega)]
  rw [e1, e2]

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

lemma blk {ω : Tape} {A is B : List RAMInstruction} (hP : prog = A ++ (is ++ B)) (hstr : ∀ ins ∈ is, straight ins)
    {a m : ℕ} (ha : A.length = a) (hm : is.length = m) (t : ℕ) (pre post : Regs → Prop)
    (h : ∀ R N, pre (R, N) → post ((runList is ω t ⟨a, R, N⟩).R, (runList is ω t ⟨a, R, N⟩).N)) :
    Spec prog ω t a pre m (a + m) post := by
  subst hm; exact Spec.block A is B hP hstr t a ha pre post h

lemma tau_const (t c : ℕ) (i : ℕ) : tau t (fun _ => c) i = t + i * (1 + c) := by
  induction i with
  | zero => simp [tau]
  | succ i ih => simp only [tau, ih]; ring

lemma loopTime_const (c : ℕ) (n : ℕ) : loopTime (fun _ => c) n = 2 + n * (1 + c) := by
  induction n with
  | zero => simp [loopTime]
  | succ n ih => simp only [loopTime, ih]; ring

section Layout
variable (n : ℕ)
def T2 : ℕ := QB0 n + 1 + n
def INB : ℕ := T2 n + 60
def JB : ℕ := INB n + 3
def HBS : ℕ := JB n + n * n
def EBS : ℕ := HBS n + n
def QB : ℕ := EBS n + n
def AE : ℕ := QB n + 1 + n
def FLF : ℕ := AE n + n
def FL0 : ℕ := FLF n + n
def ZF : ℕ := FL0 n + n
def HM : ℕ := ZF n + n
def XB : ℕ := HM n + n
end Layout

def ind0 (T : ℝ) : ℝ := (1 - T) * (2 - T) / 2
def ind2 (T : ℝ) : ℝ := (T - 1) * T / 2

structure PreST (n : ℕ) (inpf : ℕ → ℝ) (eps del tag : ℝ) (len : ℕ) (x : Regs) : Prop where
  n2 : x.2 2 = 1
  n3 : x.2 3 = 0
  n79 : x.2 79 = 2
  n80 : x.2 80 = 3
  n81 : x.2 81 = 4
  n82 : x.2 82 = 60
  n26 : x.2 26 = n
  n69 : x.2 69 = n * n
  n33 : x.2 33 = QB n
  n63 : x.2 63 = T2 n
  n29 : x.2 29 = INB n
  n28 : x.2 28 = len
  n30 : x.2 30 = JB n
  n31 : x.2 31 = HBS n
  n32 : x.2 32 = EBS n
  n35 : x.2 35 = AE n
  n36 : x.2 36 = FLF n
  n37 : x.2 37 = FL0 n
  n38 : x.2 38 = ZF n
  n39 : x.2 39 = HM n
  n40 : x.2 40 = XB n
  n70 : x.2 70 = 100
  n71 : x.2 71 = 100 + n
  n66 : x.2 66 = JB n
  n60 : x.2 60 = 0
  copy : ∀ a < T2 n, x.1 (INB n + a) = inpf a
  r10 : x.1 10 = eps
  r11 : x.1 11 = del
  r49 : x.1 49 = tag
  r50 : x.1 50 = ind0 tag
  r51 : x.1 51 = ind2 tag
  r34 : x.1 34 = 0
  r35 : x.1 35 = 0
  r36 : x.1 36 = 0
  r37 : x.1 37 = 0
  r38 : x.1 38 = 0
  r26 : x.1 26 = 0
  r25 : x.1 25 = 1
  r27 : x.1 27 = 1

end TFIMPhaseDiagram.Classical.M11

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

section Pro
variable {n : ℕ} (inpf : ℕ → ℝ) (hn : inpf 0 = n)

def PK (n : ℕ) (N : ℕ → ℕ) : Prop :=
  N 2 = 1 ∧ N 3 = 0 ∧ N 79 = 2 ∧ N 80 = 3 ∧ N 81 = 4 ∧ N 82 = 60 ∧ N 26 = n

def SQInv (n : ℕ) (inpf : ℕ → ℝ) (i : ℕ) (x : Regs) : Prop :=
  x.1 = inpf ∧ PK n x.2 ∧ x.2 69 = i * n ∧ x.2 60 = i

include hn in
lemma spec_pro (ω : Tape) :
    Spec prog ω 0 0 (fun x => x.1 = inpf ∧ x.2 = fun _ => 0) 11 460 (SQInv n inpf 0) := by
  have h1 : Spec prog ω 0 0 (fun x => x.1 = inpf ∧ x.2 = fun _ => 0) 1 1
      (fun x => x.1 = inpf ∧ x.2 = Function.update (fun _ => 0) 2 1) := by
    refine blk split_start0 str_start0 prelen_start0 len_start0 0 _ _ ?_
    rintro R N ⟨hR, rfl⟩
    dsimp only at hR; subst hR
    simp [b_start0, runList, stepI]
  have h2 : Spec prog ω 1 1 (fun x => x.1 = inpf ∧ x.2 = Function.update (fun _ => 0) 2 1) 1 451
      (fun x => x.1 = inpf ∧ x.2 = Function.update (fun _ => 0) 2 1) :=
    Spec.jmp 1 1 451 get_start1 _ (fun x hx => by rw [hx.2]; simp)
  have h3 : Spec prog ω 2 451 (fun x => x.1 = inpf ∧ x.2 = Function.update (fun _ => 0) 2 1) 9 460
      (SQInv n inpf 0) := by
    refine blk split_pro0 str_pro0 prelen_pro0 len_pro0 2 _ _ ?_
    rintro R N ⟨hR, rfl⟩
    dsimp only at hR; subst hR
    simp only [b_pro0, runList, stepI]
    refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      simp [Function.update_apply, hn]
  exact ((h1.seq h2).seq h3 :)

lemma spec_sq (ω : Tape) (t : ℕ) :
    Spec prog ω t 460 (SQInv n inpf 0) (2 + n * 4) 465 (SQInv n inpf n) := by
  have hinv : ∀ i ≤ n, ∀ x, SQInv n inpf i x → x.2 60 = i ∧ x.2 26 = n ∧ x.2 3 = 0 ∧ x.2 2 = 1 := by
    rintro i - x ⟨-, ⟨k2, k3, -, -, -, -, k26⟩, -, k60⟩
    exact ⟨k60, k26, k3, k2⟩
  have hbody : ∀ i < n, Spec prog ω (tau t (fun _ => 3) i + 1) 462 (SQInv n inpf i) 3 460 (SQInv n inpf (i + 1)) := by
    intro i hi
    have hb : Spec prog ω (tau t (fun _ => 3) i + 1) 462 (SQInv n inpf i) 2 464 (SQInv n inpf (i + 1)) := by
      refine blk split_SQb0 str_SQb0 prelen_SQb0 len_SQb0 _ _ _ ?_
      rintro R N ⟨hR, ⟨k2, k3, k79, k80, k81, k82, k26⟩, k69, k60⟩
      dsimp only at hR k2 k3 k79 k80 k81 k82 k26 k69 k60
      simp only [b_SQb0, runList, stepI]
      refine ⟨hR, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
        simp only [Function.update_apply] <;> simp [k2, k3, k79, k80, k81, k82, k26, k69, k60] <;> ring
    have hj : Spec prog ω (tau t (fun _ => 3) i + 1 + 2) 464 (SQInv n inpf (i + 1)) 1 460 (SQInv n inpf (i + 1)) :=
      Spec.jmp _ 464 460 get_SQb1 _ (fun x hx => ⟨hx.2.1.2.1, hx.2.1.1⟩)
    exact Spec.seq' hb hj (by norm_num)
  have := loop_gen (P := prog) (ω := ω) 460 465 60 26 462 get_SQh0 get_SQh1 n t (fun _ => 3) (SQInv n inpf)
    hinv hbody
  rwa [loopTime_const] at this

def CPInv (n : ℕ) (inpf : ℕ → ℝ) (i : ℕ) (x : Regs) : Prop :=
  PK n x.2 ∧ x.2 69 = n * n ∧ x.2 33 = QB0 n ∧ x.2 63 = T2 n ∧ x.2 29 = INB n ∧ x.2 60 = i ∧
    ∀ a, (i = 0 ∨ 1 ≤ a) → x.1 a = if INB n ≤ a ∧ a < INB n + i then inpf (a - INB n) else inpf a

lemma spec_sqa (ω : Tape) (t : ℕ) :
    Spec prog ω t 465 (SQInv n inpf n) 7 472 (CPInv n inpf 0) := by
  refine blk split_SQa0 str_SQa0 prelen_SQa0 len_SQa0 _ _ _ ?_
  rintro R N ⟨hR, ⟨k2, k3, k79, k80, k81, k82, k26⟩, k69, k60⟩
  dsimp only at hR k2 k3 k79 k80 k81 k82 k26 k69 k60
  simp only [b_SQa0, runList, stepI]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp only [Function.update_apply]; simp [k2, k3, k79, k80, k81, k82, k26, k69, k60, QB0, T2, INB]; done)
  · simp only [Function.update_apply]; simp [k2, k3, k79, k80, k81, k82, k26, k69, k60, QB0, T2, INB]; ring
  · simp only [Function.update_apply]; simp [k2, k3, k79, k80, k81, k82, k26, k69, k60, QB0, T2, INB]; ring
  · simp only [Function.update_apply]; simp [k2, k3, k79, k80, k81, k82, k26, k69, k60, QB0, T2, INB]; ring
  · intro a _; simp [hR]

lemma spec_cp (ω : Tape) (t : ℕ) :
    Spec prog ω t 472 (CPInv n inpf 0) (2 + T2 n * 6) 479 (CPInv n inpf (T2 n)) := by
  have hinv : ∀ i ≤ T2 n, ∀ x, CPInv n inpf i x → x.2 60 = i ∧ x.2 63 = T2 n ∧ x.2 3 = 0 ∧ x.2 2 = 1 := by
    rintro i - x ⟨⟨k2, k3, -, -, -, -, -⟩, -, -, k63, -, k60, -⟩
    exact ⟨k60, k63, k3, k2⟩
  have hbody : ∀ i < T2 n, Spec prog ω (tau t (fun _ => 5) i + 1) 474 (CPInv n inpf i) 5 472
      (CPInv n inpf (i + 1)) := by
    intro i hi
    have hb : Spec prog ω (tau t (fun _ => 5) i + 1) 474 (CPInv n inpf i) 4 478 (CPInv n inpf (i + 1)) := by
      refine blk split_CPb0 str_CPb0 prelen_CPb0 len_CPb0 _ _ _ ?_
      rintro R N ⟨⟨k2, k3, k79, k80, k81, k82, k26⟩, k69, k33, k63, k29, k60, hR⟩
      dsimp only at k2 k3 k79 k80 k81 k82 k26 k69 k33 k63 k29 k60 hR
      have hRi : R i = inpf i := by
        rw [hR i (by omega), if_neg (by simp only [INB]; omega)]
      simp only [b_CPb0, runList, stepI]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try (simp only [Function.update_apply]; simp [k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k60]; done)
      intro a ha
      simp only [Function.update_apply, k29, k60, hRi, ite_true]
      by_cases h1 : a = INB n + i
      · subst h1; simp
      · rw [if_neg h1, if_neg (by omega), hR a (by omega)]
        by_cases h2 : INB n ≤ a ∧ a < INB n + i
        · rw [if_pos h2, if_pos (by omega)]
        · rw [if_neg h2, if_neg (by omega)]
    have hj : Spec prog ω (tau t (fun _ => 5) i + 1 + 4) 478 (CPInv n inpf (i + 1)) 1 472 (CPInv n inpf (i + 1)) :=
      Spec.jmp _ 478 472 get_CPb1 _ (fun x hx => ⟨hx.1.2.1, hx.1.1⟩)
    exact Spec.seq' hb hj (by norm_num)
  have := loop_gen (P := prog) (ω := ω) 472 479 60 63 474 get_CPh0 get_CPh1 (T2 n) t (fun _ => 5) (CPInv n inpf)
    hinv hbody
  rwa [loopTime_const] at this

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma spec_cpa (ω : Tape) (t : ℕ) :
    Spec prog ω t 479 (CPInv n inpf (T2 n)) 68 547
      (PreST n inpf (inpf 1) (inpf 2) (inpf (QB0 n)) (QB0 n + 1 + ⌊(1 - ind0 (inpf (QB0 n))) * n⌋₊)) := by
  have hP : prog = pre53 ++ ((b_CPa0c0 ++ b_CPa0c1) ++ suf55) := by
    rw [split_CPa0c0, suf54, List.append_assoc]
  have hstr : ∀ ins ∈ b_CPa0c0 ++ b_CPa0c1, straight ins := by
    intro ins hins; rcases List.mem_append.1 hins with h | h
    · exact str_CPa0c0 ins h
    · exact str_CPa0c1 ins h
  refine blk hP hstr prelen_CPa0c0 (by rw [List.length_append, len_CPa0c0, len_CPa0c1]) _ _ _ ?_
  rintro R N ⟨⟨k2, k3, k79, k80, k81, k82, k26⟩, k69, k33, k63, k29, k60, hR⟩
  dsimp only at k2 k3 k79 k80 k81 k82 k26 k69 k33 k63 k29 k60 hR
  have hc : ∀ a < T2 n, R (INB n + a) = inpf a := by
    intro a ha
    rw [hR _ (Or.inr (by simp only [INB]; omega)), if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  have hT : R (INB n + QB0 n) = inpf (QB0 n) := hc _ (by unfold T2; omega)
  have hE : R (INB n + 1) = inpf 1 := hc _ (by simp only [T2, QB0]; omega)
  have hD : R (INB n + 2) = inpf 2 := hc _ (by simp only [T2, QB0]; omega)
  have hI : 64 ≤ INB n := by simp only [INB, T2, QB0]; omega
  simp (disch := omega) only [b_CPa0c0, b_CPa0c1, List.cons_append, List.nil_append, runList, stepI,
    Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, hT, hE, hD]
  constructor
  all_goals dsimp only
  all_goals simp (disch := omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82,
    k26, k69, k33, k63, k29, k60]
  all_goals try (simp [ind0, ind2, JB, HBS, EBS, QB, AE, FLF, FL0, ZF, HM, XB]; done)
  all_goals try (simp only [ind0, ind2, JB, HBS, EBS, QB, AE, FLF, FL0, ZF, HM, XB]; ring_nf; done)
  all_goals try (simp only [ind0, ind2, JB, HBS, EBS, QB, AE, FLF, FL0, ZF, HM, XB]; omega)
  exact hc

def Tpro (n : ℕ) : ℕ := 11 + (2 + n * 4) + 7 + (2 + T2 n * 6) + 68

include hn in
lemma spec_prologue (ω : Tape) :
    Spec prog ω 0 0 (fun x => x.1 = inpf ∧ x.2 = fun _ => 0) (Tpro n) 547
      (PreST n inpf (inpf 1) (inpf 2) (inpf (QB0 n)) (QB0 n + 1 + ⌊(1 - ind0 (inpf (QB0 n))) * n⌋₊)) :=
  ((((spec_pro inpf hn ω).seq (spec_sq inpf ω _)).seq (spec_sqa inpf ω _)).seq (spec_cp inpf ω _)).seq
    (spec_cpa inpf ω _)

end Pro

end TFIMPhaseDiagram.Classical.M11

end
end


