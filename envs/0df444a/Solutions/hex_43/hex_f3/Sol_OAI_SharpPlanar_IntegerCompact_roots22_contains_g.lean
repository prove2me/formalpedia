-- Prove2me | solution 1 for OAI.SharpPlanar.IntegerCompact.roots22_contains_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T03:30:42.873758+00:00
-- url     : https://prove2.me/submissions/5b628b63-f59a-4e50-bcad-8caf3fb66661

import Mathlib
import Definitions.hex_cc.hex_d2.Def_OAIQ098G023
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_27.hex_21.Def_OAIQ098G076
import Definitions.hex_4d.hex_d0.Def_OAIQ098G079
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Definitions.hex_b2.hex_0d.Def_OAIQ098G094
import Definitions.hex_25.hex_12.Def_OAIQ098G095
import Theorems.hex_4f.hex_9c.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_mul_contains_g
import Theorems.hex_72.hex_ec.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_rat_contains_g
import Theorems.hex_5b.hex_58.Thm_OAI_SharpPlanar_IntegerIntervals_CBox_scale_contains_g
import Theorems.hex_ff.hex_5e.Thm_OAI_SharpPlanar_IntegerIntervals_RBox_scale_contains_g
import Theorems.hex_20.hex_85.Thm_OAI_SharpPlanar_IntegerIntervals_exp_from_horner_g
import Theorems.hex_e1.hex_58.Thm_OAI_SharpPlanar_IntegerIntervals_horner_step_g
import Theorems.hex_a1.hex_6d.Thm_OAI_SharpPlanar_IntegerIntervals_piBounds_contains_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Intervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Integer interval arithmetic for a planar Fourier certificate

Real and complex interval operations with precision `10^30`, including checked
Taylor bounds for the complex exponential and rational Fourier kernels.
-/

namespace SharpPlanar
namespace IntegerIntervals

lemma power_mul {a b c : CBox} {z : ℂ} {j k : ℕ}
    (ha : a.Contains (z^j)) (hb : b.Contains (z^k)) (hc : a.MulCheck b c) :
    c.Contains (z^(j+k)) := by rw [pow_add]; exact CBox.mul_contains_g ha hb hc


end IntegerIntervals
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Roots
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Certified roots of unity

Integer enclosures for the 1024th roots of unity, obtained from a certified
Taylor approximation and repeated squaring.
-/

namespace SharpPlanar

lemma rootPhase_add (n m : ℕ) : rootPhase (n+m) = rootPhase n*rootPhase m := by
  unfold rootPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring


end SharpPlanar

namespace SharpPlanar
namespace IntegerRoots
open IntegerIntervals
lemma fact0_check : fact0.RatCheck 1 1 0 1 := by decide +kernel
lemma fact1_check : fact1.RatCheck 1 1 0 1 := by decide +kernel
lemma fact2_check : fact2.RatCheck 1 2 0 1 := by decide +kernel
lemma fact3_check : fact3.RatCheck 1 6 0 1 := by decide +kernel
lemma fact4_check : fact4.RatCheck 1 24 0 1 := by decide +kernel
lemma fact5_check : fact5.RatCheck 1 120 0 1 := by decide +kernel
lemma fact6_check : fact6.RatCheck 1 720 0 1 := by decide +kernel
lemma fact7_check : fact7.RatCheck 1 5040 0 1 := by decide +kernel
lemma fact8_check : fact8.RatCheck 1 40320 0 1 := by decide +kernel
lemma fact9_check : fact9.RatCheck 1 362880 0 1 := by decide +kernel
lemma fact10_check : fact10.RatCheck 1 3628800 0 1 := by decide +kernel
lemma fact11_check : fact11.RatCheck 1 39916800 0 1 := by decide +kernel
lemma fact12_check : fact12.RatCheck 1 479001600 0 1 := by decide +kernel
lemma fact13_check : fact13.RatCheck 1 6227020800 0 1 := by decide +kernel
lemma fact14_check : fact14.RatCheck 1 87178291200 0 1 := by decide +kernel
lemma fact15_check : fact15.RatCheck 1 1307674368000 0 1 := by decide +kernel
lemma fact16_check : fact16.RatCheck 1 20922789888000 0 1 := by decide +kernel
lemma fact17_check : fact17.RatCheck 1 355687428096000 0 1 := by decide +kernel
lemma fact18_check : fact18.RatCheck 1 6402373705728000 0 1 := by decide +kernel
lemma fact19_check : fact19.RatCheck 1 121645100408832000 0 1 := by decide +kernel
lemma fact20_check : fact20.RatCheck 1 2432902008176640000 0 1 := by decide +kernel
lemma fact21_check : fact21.RatCheck 1 51090942171709440000 0 1 := by decide +kernel
lemma fact22_check : fact22.RatCheck 1 1124000727777607680000 0 1 := by decide +kernel
lemma fact23_check : fact23.RatCheck 1 25852016738884976640000 0 1 := by decide +kernel
lemma fact24_check : fact24.RatCheck 1 620448401733239439360000 0 1 := by decide +kernel
lemma fact25_check : fact25.RatCheck 1 15511210043330985984000000 0 1 := by decide +kernel
lemma fact26_check : fact26.RatCheck 1 403291461126605635584000000 0 1 := by decide +kernel
lemma fact27_check : fact27.RatCheck 1 10888869450418352160768000000 0 1 := by decide +kernel
lemma fact28_check : fact28.RatCheck 1 304888344611713860501504000000 0 1 := by decide +kernel
lemma fact29_check : fact29.RatCheck 1 8841761993739701954543616000000 0 1 := by decide +kernel
lemma fact30_check : fact30.RatCheck 1 265252859812191058636308480000000 0 1 := by decide +kernel
lemma fact31_check : fact31.RatCheck 1 8222838654177922817725562880000000 0 1 := by decide +kernel
lemma fact32_check : fact32.RatCheck 1 263130836933693530167218012160000000 0 1 := by decide +kernel
lemma phaseInput_contains : phaseInput.Contains (Complex.I*Real.pi/512) := by
  constructor
  · norm_num [phaseInput,RBox.Contains,Complex.mul_re,Complex.I_re,Complex.I_im]
  · have hh := RBox.scale_contains_g piBounds_contains_g
      (c:=phaseInput.im) (m:=1) (n:=512) (by decide +kernel)
    simpa [div_eq_mul_inv,mul_comm] using hh
lemma small_contains : small.Contains ((1/2048:ℂ)*(Complex.I*Real.pi/512)) := by
  simpa using CBox.scale_contains_g phaseInput_contains (c:=small) (m:=1) (n:=2048) (by decide +kernel)
lemma h32 : poly32.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 32 0) := by
  simpa [expHorner,poly32,Nat.factorial] using CBox.rat_contains_g fact32_check
lemma h31 : poly31.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 31 1) := by
  exact horner_step_g small_contains h32 fact31_check (m:=mul31) (by decide +kernel) (by decide +kernel)
lemma h30 : poly30.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 30 2) := by
  exact horner_step_g small_contains h31 fact30_check (m:=mul30) (by decide +kernel) (by decide +kernel)
lemma h29 : poly29.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 29 3) := by
  exact horner_step_g small_contains h30 fact29_check (m:=mul29) (by decide +kernel) (by decide +kernel)
lemma h28 : poly28.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 28 4) := by
  exact horner_step_g small_contains h29 fact28_check (m:=mul28) (by decide +kernel) (by decide +kernel)
lemma h27 : poly27.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 27 5) := by
  exact horner_step_g small_contains h28 fact27_check (m:=mul27) (by decide +kernel) (by decide +kernel)
lemma h26 : poly26.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 26 6) := by
  exact horner_step_g small_contains h27 fact26_check (m:=mul26) (by decide +kernel) (by decide +kernel)
lemma h25 : poly25.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 25 7) := by
  exact horner_step_g small_contains h26 fact25_check (m:=mul25) (by decide +kernel) (by decide +kernel)
lemma h24 : poly24.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 24 8) := by
  exact horner_step_g small_contains h25 fact24_check (m:=mul24) (by decide +kernel) (by decide +kernel)
lemma h23 : poly23.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 23 9) := by
  exact horner_step_g small_contains h24 fact23_check (m:=mul23) (by decide +kernel) (by decide +kernel)
lemma h22 : poly22.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 22 10) := by
  exact horner_step_g small_contains h23 fact22_check (m:=mul22) (by decide +kernel) (by decide +kernel)
lemma h21 : poly21.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 21 11) := by
  exact horner_step_g small_contains h22 fact21_check (m:=mul21) (by decide +kernel) (by decide +kernel)
lemma h20 : poly20.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 20 12) := by
  exact horner_step_g small_contains h21 fact20_check (m:=mul20) (by decide +kernel) (by decide +kernel)
lemma h19 : poly19.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 19 13) := by
  exact horner_step_g small_contains h20 fact19_check (m:=mul19) (by decide +kernel) (by decide +kernel)
lemma h18 : poly18.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 18 14) := by
  exact horner_step_g small_contains h19 fact18_check (m:=mul18) (by decide +kernel) (by decide +kernel)
lemma h17 : poly17.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 17 15) := by
  exact horner_step_g small_contains h18 fact17_check (m:=mul17) (by decide +kernel) (by decide +kernel)
lemma h16 : poly16.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 16 16) := by
  exact horner_step_g small_contains h17 fact16_check (m:=mul16) (by decide +kernel) (by decide +kernel)
lemma h15 : poly15.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 15 17) := by
  exact horner_step_g small_contains h16 fact15_check (m:=mul15) (by decide +kernel) (by decide +kernel)
lemma h14 : poly14.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 14 18) := by
  exact horner_step_g small_contains h15 fact14_check (m:=mul14) (by decide +kernel) (by decide +kernel)
lemma h13 : poly13.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 13 19) := by
  exact horner_step_g small_contains h14 fact13_check (m:=mul13) (by decide +kernel) (by decide +kernel)
lemma h12 : poly12.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 12 20) := by
  exact horner_step_g small_contains h13 fact12_check (m:=mul12) (by decide +kernel) (by decide +kernel)
lemma h11 : poly11.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 11 21) := by
  exact horner_step_g small_contains h12 fact11_check (m:=mul11) (by decide +kernel) (by decide +kernel)
lemma h10 : poly10.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 10 22) := by
  exact horner_step_g small_contains h11 fact10_check (m:=mul10) (by decide +kernel) (by decide +kernel)
lemma h9 : poly9.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 9 23) := by
  exact horner_step_g small_contains h10 fact9_check (m:=mul9) (by decide +kernel) (by decide +kernel)
lemma h8 : poly8.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 8 24) := by
  exact horner_step_g small_contains h9 fact8_check (m:=mul8) (by decide +kernel) (by decide +kernel)
lemma h7 : poly7.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 7 25) := by
  exact horner_step_g small_contains h8 fact7_check (m:=mul7) (by decide +kernel) (by decide +kernel)
lemma h6 : poly6.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 6 26) := by
  exact horner_step_g small_contains h7 fact6_check (m:=mul6) (by decide +kernel) (by decide +kernel)
lemma h5 : poly5.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 5 27) := by
  exact horner_step_g small_contains h6 fact5_check (m:=mul5) (by decide +kernel) (by decide +kernel)
lemma h4 : poly4.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 4 28) := by
  exact horner_step_g small_contains h5 fact4_check (m:=mul4) (by decide +kernel) (by decide +kernel)
lemma h3 : poly3.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 3 29) := by
  exact horner_step_g small_contains h4 fact3_check (m:=mul3) (by decide +kernel) (by decide +kernel)
lemma h2 : poly2.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 2 30) := by
  exact horner_step_g small_contains h3 fact2_check (m:=mul2) (by decide +kernel) (by decide +kernel)
lemma h1 : poly1.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 1 31) := by
  exact horner_step_g small_contains h2 fact1_check (m:=mul1) (by decide +kernel) (by decide +kernel)
lemma h0 : poly0.Contains (expHorner ((1/2048:ℂ)*(Complex.I*Real.pi/512)) 0 32) := by
  exact horner_step_g small_contains h1 fact0_check (m:=mul0) (by decide +kernel) (by decide +kernel)
lemma sq0_contains : sq0.Contains (Complex.exp ((1/2048:ℂ)*(Complex.I*Real.pi/512)) ^ (2^0)) := by
  simpa using exp_from_horner_g small_contains (b:=poly0) (c:=sq0) (by decide +kernel) h0 (by decide +kernel)
lemma sq1_contains : sq1.Contains (Complex.exp ((1/2048:ℂ)*(Complex.I*Real.pi/512)) ^ (2^1)) := by
  exact power_mul sq0_contains sq0_contains (by decide +kernel)
lemma sq2_contains : sq2.Contains (Complex.exp ((1/2048:ℂ)*(Complex.I*Real.pi/512)) ^ (2^2)) := by
  exact power_mul sq1_contains sq1_contains (by decide +kernel)
lemma sq3_contains : sq3.Contains (Complex.exp ((1/2048:ℂ)*(Complex.I*Real.pi/512)) ^ (2^3)) := by
  exact power_mul sq2_contains sq2_contains (by decide +kernel)
lemma sq4_contains : sq4.Contains (Complex.exp ((1/2048:ℂ)*(Complex.I*Real.pi/512)) ^ (2^4)) := by
  exact power_mul sq3_contains sq3_contains (by decide +kernel)
lemma sq5_contains : sq5.Contains (Complex.exp ((1/2048:ℂ)*(Complex.I*Real.pi/512)) ^ (2^5)) := by
  exact power_mul sq4_contains sq4_contains (by decide +kernel)
lemma sq6_contains : sq6.Contains (Complex.exp ((1/2048:ℂ)*(Complex.I*Real.pi/512)) ^ (2^6)) := by
  exact power_mul sq5_contains sq5_contains (by decide +kernel)
lemma sq7_contains : sq7.Contains (Complex.exp ((1/2048:ℂ)*(Complex.I*Real.pi/512)) ^ (2^7)) := by
  exact power_mul sq6_contains sq6_contains (by decide +kernel)
lemma sq8_contains : sq8.Contains (Complex.exp ((1/2048:ℂ)*(Complex.I*Real.pi/512)) ^ (2^8)) := by
  exact power_mul sq7_contains sq7_contains (by decide +kernel)
lemma sq9_contains : sq9.Contains (Complex.exp ((1/2048:ℂ)*(Complex.I*Real.pi/512)) ^ (2^9)) := by
  exact power_mul sq8_contains sq8_contains (by decide +kernel)
lemma sq10_contains : sq10.Contains (Complex.exp ((1/2048:ℂ)*(Complex.I*Real.pi/512)) ^ (2^10)) := by
  exact power_mul sq9_contains sq9_contains (by decide +kernel)
lemma sq11_contains : sq11.Contains (Complex.exp ((1/2048:ℂ)*(Complex.I*Real.pi/512)) ^ (2^11)) := by
  exact power_mul sq10_contains sq10_contains (by decide +kernel)
lemma phase_contains : sq11.Contains (rootPhase 1) := by
  have hh := sq11_contains
  rw [← Complex.exp_nat_mul] at hh
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  unfold rootPhase
  congr 1
  norm_num
  ring
lemma root1_contains : root1.Contains (rootPhase 1) := phase_contains
lemma root2_contains : root2.Contains (rootPhase 2) := by
  have hh := CBox.mul_contains_g root1_contains root1_contains (c:=root2) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root4_contains : root4.Contains (rootPhase 4) := by
  have hh := CBox.mul_contains_g root2_contains root2_contains (c:=root4) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid5_contains : mid5.Contains (rootPhase 4) := root4_contains
lemma root5_contains : root5.Contains (rootPhase 5) := by
  have hh := CBox.mul_contains_g mid5_contains root1_contains (c:=root5) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root10_contains : root10.Contains (rootPhase 10) := by
  have hh := CBox.mul_contains_g root5_contains root5_contains (c:=root10) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid11_contains : mid11.Contains (rootPhase 10) := root10_contains
lemma root11_contains : root11.Contains (rootPhase 11) := by
  have hh := CBox.mul_contains_g mid11_contains root1_contains (c:=root11) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root22_contains : root22.Contains (rootPhase 22) := by
  have hh := CBox.mul_contains_g root11_contains root11_contains (c:=root22) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root44_contains : root44.Contains (rootPhase 44) := by
  have hh := CBox.mul_contains_g root22_contains root22_contains (c:=root44) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid45_contains : mid45.Contains (rootPhase 44) := root44_contains
lemma root45_contains : root45.Contains (rootPhase 45) := by
  have hh := CBox.mul_contains_g mid45_contains root1_contains (c:=root45) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root88_contains : root88.Contains (rootPhase 88) := by
  have hh := CBox.mul_contains_g root44_contains root44_contains (c:=root88) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid89_contains : mid89.Contains (rootPhase 88) := root88_contains
lemma root89_contains : root89.Contains (rootPhase 89) := by
  have hh := CBox.mul_contains_g mid89_contains root1_contains (c:=root89) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root90_contains : root90.Contains (rootPhase 90) := by
  have hh := CBox.mul_contains_g root45_contains root45_contains (c:=root90) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid91_contains : mid91.Contains (rootPhase 90) := root90_contains
lemma root91_contains : root91.Contains (rootPhase 91) := by
  have hh := CBox.mul_contains_g mid91_contains root1_contains (c:=root91) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root176_contains : root176.Contains (rootPhase 176) := by
  have hh := CBox.mul_contains_g root88_contains root88_contains (c:=root176) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid177_contains : mid177.Contains (rootPhase 176) := root176_contains
lemma root177_contains : root177.Contains (rootPhase 177) := by
  have hh := CBox.mul_contains_g mid177_contains root1_contains (c:=root177) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root178_contains : root178.Contains (rootPhase 178) := by
  have hh := CBox.mul_contains_g root89_contains root89_contains (c:=root178) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid179_contains : mid179.Contains (rootPhase 178) := root178_contains
lemma root179_contains : root179.Contains (rootPhase 179) := by
  have hh := CBox.mul_contains_g mid179_contains root1_contains (c:=root179) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root180_contains : root180.Contains (rootPhase 180) := by
  have hh := CBox.mul_contains_g root90_contains root90_contains (c:=root180) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid181_contains : mid181.Contains (rootPhase 180) := root180_contains
lemma root181_contains : root181.Contains (rootPhase 181) := by
  have hh := CBox.mul_contains_g mid181_contains root1_contains (c:=root181) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root182_contains : root182.Contains (rootPhase 182) := by
  have hh := CBox.mul_contains_g root91_contains root91_contains (c:=root182) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid183_contains : mid183.Contains (rootPhase 182) := root182_contains
lemma root183_contains : root183.Contains (rootPhase 183) := by
  have hh := CBox.mul_contains_g mid183_contains root1_contains (c:=root183) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root352_contains : root352.Contains (rootPhase 352) := by
  have hh := CBox.mul_contains_g root176_contains root176_contains (c:=root352) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid353_contains : mid353.Contains (rootPhase 352) := root352_contains
lemma root353_contains : root353.Contains (rootPhase 353) := by
  have hh := CBox.mul_contains_g mid353_contains root1_contains (c:=root353) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root354_contains : root354.Contains (rootPhase 354) := by
  have hh := CBox.mul_contains_g root177_contains root177_contains (c:=root354) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid355_contains : mid355.Contains (rootPhase 354) := root354_contains
lemma root355_contains : root355.Contains (rootPhase 355) := by
  have hh := CBox.mul_contains_g mid355_contains root1_contains (c:=root355) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root356_contains : root356.Contains (rootPhase 356) := by
  have hh := CBox.mul_contains_g root178_contains root178_contains (c:=root356) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid357_contains : mid357.Contains (rootPhase 356) := root356_contains
lemma root357_contains : root357.Contains (rootPhase 357) := by
  have hh := CBox.mul_contains_g mid357_contains root1_contains (c:=root357) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root358_contains : root358.Contains (rootPhase 358) := by
  have hh := CBox.mul_contains_g root179_contains root179_contains (c:=root358) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid359_contains : mid359.Contains (rootPhase 358) := root358_contains
lemma root359_contains : root359.Contains (rootPhase 359) := by
  have hh := CBox.mul_contains_g mid359_contains root1_contains (c:=root359) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root360_contains : root360.Contains (rootPhase 360) := by
  have hh := CBox.mul_contains_g root180_contains root180_contains (c:=root360) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid361_contains : mid361.Contains (rootPhase 360) := root360_contains
lemma root361_contains : root361.Contains (rootPhase 361) := by
  have hh := CBox.mul_contains_g mid361_contains root1_contains (c:=root361) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root362_contains : root362.Contains (rootPhase 362) := by
  have hh := CBox.mul_contains_g root181_contains root181_contains (c:=root362) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid363_contains : mid363.Contains (rootPhase 362) := root362_contains
lemma root363_contains : root363.Contains (rootPhase 363) := by
  have hh := CBox.mul_contains_g mid363_contains root1_contains (c:=root363) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root364_contains : root364.Contains (rootPhase 364) := by
  have hh := CBox.mul_contains_g root182_contains root182_contains (c:=root364) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid365_contains : mid365.Contains (rootPhase 364) := root364_contains
lemma root365_contains : root365.Contains (rootPhase 365) := by
  have hh := CBox.mul_contains_g mid365_contains root1_contains (c:=root365) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root366_contains : root366.Contains (rootPhase 366) := by
  have hh := CBox.mul_contains_g root183_contains root183_contains (c:=root366) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid367_contains : mid367.Contains (rootPhase 366) := root366_contains
lemma root367_contains : root367.Contains (rootPhase 367) := by
  have hh := CBox.mul_contains_g mid367_contains root1_contains (c:=root367) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root704_contains : root704.Contains (rootPhase 704) := by
  have hh := CBox.mul_contains_g root352_contains root352_contains (c:=root704) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid705_contains : mid705.Contains (rootPhase 704) := root704_contains
lemma root705_contains : root705.Contains (rootPhase 705) := by
  have hh := CBox.mul_contains_g mid705_contains root1_contains (c:=root705) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root706_contains : root706.Contains (rootPhase 706) := by
  have hh := CBox.mul_contains_g root353_contains root353_contains (c:=root706) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid707_contains : mid707.Contains (rootPhase 706) := root706_contains
lemma root707_contains : root707.Contains (rootPhase 707) := by
  have hh := CBox.mul_contains_g mid707_contains root1_contains (c:=root707) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root708_contains : root708.Contains (rootPhase 708) := by
  have hh := CBox.mul_contains_g root354_contains root354_contains (c:=root708) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid709_contains : mid709.Contains (rootPhase 708) := root708_contains
lemma root709_contains : root709.Contains (rootPhase 709) := by
  have hh := CBox.mul_contains_g mid709_contains root1_contains (c:=root709) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root710_contains : root710.Contains (rootPhase 710) := by
  have hh := CBox.mul_contains_g root355_contains root355_contains (c:=root710) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid711_contains : mid711.Contains (rootPhase 710) := root710_contains
lemma root711_contains : root711.Contains (rootPhase 711) := by
  have hh := CBox.mul_contains_g mid711_contains root1_contains (c:=root711) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root712_contains : root712.Contains (rootPhase 712) := by
  have hh := CBox.mul_contains_g root356_contains root356_contains (c:=root712) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid713_contains : mid713.Contains (rootPhase 712) := root712_contains
lemma root713_contains : root713.Contains (rootPhase 713) := by
  have hh := CBox.mul_contains_g mid713_contains root1_contains (c:=root713) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root714_contains : root714.Contains (rootPhase 714) := by
  have hh := CBox.mul_contains_g root357_contains root357_contains (c:=root714) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid715_contains : mid715.Contains (rootPhase 714) := root714_contains
lemma root715_contains : root715.Contains (rootPhase 715) := by
  have hh := CBox.mul_contains_g mid715_contains root1_contains (c:=root715) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root716_contains : root716.Contains (rootPhase 716) := by
  have hh := CBox.mul_contains_g root358_contains root358_contains (c:=root716) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid717_contains : mid717.Contains (rootPhase 716) := root716_contains
lemma root717_contains : root717.Contains (rootPhase 717) := by
  have hh := CBox.mul_contains_g mid717_contains root1_contains (c:=root717) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root718_contains : root718.Contains (rootPhase 718) := by
  have hh := CBox.mul_contains_g root359_contains root359_contains (c:=root718) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid719_contains : mid719.Contains (rootPhase 718) := root718_contains
lemma root719_contains : root719.Contains (rootPhase 719) := by
  have hh := CBox.mul_contains_g mid719_contains root1_contains (c:=root719) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root720_contains : root720.Contains (rootPhase 720) := by
  have hh := CBox.mul_contains_g root360_contains root360_contains (c:=root720) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid721_contains : mid721.Contains (rootPhase 720) := root720_contains
lemma root721_contains : root721.Contains (rootPhase 721) := by
  have hh := CBox.mul_contains_g mid721_contains root1_contains (c:=root721) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root722_contains : root722.Contains (rootPhase 722) := by
  have hh := CBox.mul_contains_g root361_contains root361_contains (c:=root722) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid723_contains : mid723.Contains (rootPhase 722) := root722_contains
lemma root723_contains : root723.Contains (rootPhase 723) := by
  have hh := CBox.mul_contains_g mid723_contains root1_contains (c:=root723) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root724_contains : root724.Contains (rootPhase 724) := by
  have hh := CBox.mul_contains_g root362_contains root362_contains (c:=root724) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid725_contains : mid725.Contains (rootPhase 724) := root724_contains
lemma root725_contains : root725.Contains (rootPhase 725) := by
  have hh := CBox.mul_contains_g mid725_contains root1_contains (c:=root725) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root726_contains : root726.Contains (rootPhase 726) := by
  have hh := CBox.mul_contains_g root363_contains root363_contains (c:=root726) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid727_contains : mid727.Contains (rootPhase 726) := root726_contains
lemma root727_contains : root727.Contains (rootPhase 727) := by
  have hh := CBox.mul_contains_g mid727_contains root1_contains (c:=root727) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root728_contains : root728.Contains (rootPhase 728) := by
  have hh := CBox.mul_contains_g root364_contains root364_contains (c:=root728) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid729_contains : mid729.Contains (rootPhase 728) := root728_contains
lemma root729_contains : root729.Contains (rootPhase 729) := by
  have hh := CBox.mul_contains_g mid729_contains root1_contains (c:=root729) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root730_contains : root730.Contains (rootPhase 730) := by
  have hh := CBox.mul_contains_g root365_contains root365_contains (c:=root730) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid731_contains : mid731.Contains (rootPhase 730) := root730_contains
lemma root731_contains : root731.Contains (rootPhase 731) := by
  have hh := CBox.mul_contains_g mid731_contains root1_contains (c:=root731) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root732_contains : root732.Contains (rootPhase 732) := by
  have hh := CBox.mul_contains_g root366_contains root366_contains (c:=root732) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid733_contains : mid733.Contains (rootPhase 732) := root732_contains
lemma root733_contains : root733.Contains (rootPhase 733) := by
  have hh := CBox.mul_contains_g mid733_contains root1_contains (c:=root733) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma root734_contains : root734.Contains (rootPhase 734) := by
  have hh := CBox.mul_contains_g root367_contains root367_contains (c:=root734) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
lemma mid735_contains : mid735.Contains (rootPhase 734) := root734_contains
lemma root735_contains : root735.Contains (rootPhase 735) := by
  have hh := CBox.mul_contains_g mid735_contains root1_contains (c:=root735) (by decide +kernel)
  simpa only [← rootPhase_add] using hh
end IntegerRoots
end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Fejer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Fejér quadrature enclosures

Certified nodes and weights for the 256-node cosine quadrature rule.
-/

namespace SharpPlanar.IntegerCompact
open IntegerIntervals
lemma roots22_contains_g_oai (j : Fin 32) : (roots22 j).Contains (rootPhase (704+j.val)) := by
  fin_cases j
  · exact IntegerRoots.root704_contains
  · exact IntegerRoots.root705_contains
  · exact IntegerRoots.root706_contains
  · exact IntegerRoots.root707_contains
  · exact IntegerRoots.root708_contains
  · exact IntegerRoots.root709_contains
  · exact IntegerRoots.root710_contains
  · exact IntegerRoots.root711_contains
  · exact IntegerRoots.root712_contains
  · exact IntegerRoots.root713_contains
  · exact IntegerRoots.root714_contains
  · exact IntegerRoots.root715_contains
  · exact IntegerRoots.root716_contains
  · exact IntegerRoots.root717_contains
  · exact IntegerRoots.root718_contains
  · exact IntegerRoots.root719_contains
  · exact IntegerRoots.root720_contains
  · exact IntegerRoots.root721_contains
  · exact IntegerRoots.root722_contains
  · exact IntegerRoots.root723_contains
  · exact IntegerRoots.root724_contains
  · exact IntegerRoots.root725_contains
  · exact IntegerRoots.root726_contains
  · exact IntegerRoots.root727_contains
  · exact IntegerRoots.root728_contains
  · exact IntegerRoots.root729_contains
  · exact IntegerRoots.root730_contains
  · exact IntegerRoots.root731_contains
  · exact IntegerRoots.root732_contains
  · exact IntegerRoots.root733_contains
  · exact IntegerRoots.root734_contains
  · exact IntegerRoots.root735_contains
end SharpPlanar.IntegerCompact


end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.IntegerCompact.roots22_contains_g_oai := @OAI.SharpPlanar.IntegerCompact.roots22_contains_g_oai
