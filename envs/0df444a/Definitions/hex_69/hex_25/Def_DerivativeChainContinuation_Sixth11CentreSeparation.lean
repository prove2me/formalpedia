-- Prove2me | Definitions.hex_69.hex_25.Def_DerivativeChainContinuation_Sixth11CentreSeparation
-- name    : DerivativeChainContinuation_Sixth11CentreSeparation
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:52:52.897026+00:00
-- url     : https://prove2.me/theorems/6925cbaf-ae05-4f8a-9133-6f732d710175
-- title:
--   Sixth11Centre Separation definitions
-- statement:
--   The finite branch-center data used in separation comparisons for derivative row 11. Separation inequalities are proved separately.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth11GapFast : Fin 25 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11GapThree : Fin 25 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11GapTwo : Fin 25 → ℝ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11CentreSeparation.lean, lines 11-33, SHA-256 582aa6a219de7ac44ca998c7ade7dc13dad6b79a1aeb0b3bdbd84b0872370b62. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11CentreSeparation.lean, lines 35-35, SHA-256 582aa6a219de7ac44ca998c7ade7dc13dad6b79a1aeb0b3bdbd84b0872370b62. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11CentreSeparation.lean, lines 36-39, SHA-256 582aa6a219de7ac44ca998c7ade7dc13dad6b79a1aeb0b3bdbd84b0872370b62. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11CentreSeparation.lean, lines 41-54, SHA-256 582aa6a219de7ac44ca998c7ade7dc13dad6b79a1aeb0b3bdbd84b0872370b62. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11CentreSeparation.lean, lines 56-56, SHA-256 582aa6a219de7ac44ca998c7ade7dc13dad6b79a1aeb0b3bdbd84b0872370b62. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11CentreSeparation.lean, lines 57-60, SHA-256 582aa6a219de7ac44ca998c7ade7dc13dad6b79a1aeb0b3bdbd84b0872370b62. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11CentreSeparation.lean, lines 62-75, SHA-256 582aa6a219de7ac44ca998c7ade7dc13dad6b79a1aeb0b3bdbd84b0872370b62. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11CentreSeparation.lean, lines 77-77, SHA-256 582aa6a219de7ac44ca998c7ade7dc13dad6b79a1aeb0b3bdbd84b0872370b62. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11CentreSeparation.lean, lines 78-81, SHA-256 582aa6a219de7ac44ca998c7ade7dc13dad6b79a1aeb0b3bdbd84b0872370b62. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11CentreSeparation.lean, lines 83-96, SHA-256 582aa6a219de7ac44ca998c7ade7dc13dad6b79a1aeb0b3bdbd84b0872370b62. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_85.hex_45.Def_DerivativeChainContinuation_Sixth11OneData
import Definitions.hex_ee.hex_73.Def_DerivativeChainContinuation_Sixth11ThreeData
import Definitions.hex_6c.hex_bc.Def_DerivativeChainContinuation_Sixth11TwoData
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators

theorem real_power_sum_gap_with_margin (n : ℕ) (c : Fin (n+1) → ℝ) (R δ : ℝ) (hR : 0≤R) (t : ℂ)
    (ht : ‖t‖≤R)
    (hc : δ+R*(∑ i : Fin n,|c i.succ| *R^i.val)≤|c 0|) :
    δ≤‖∑ i : Fin (n+1),(c i:ℂ)*t^i.val‖ := by
  let S : ℂ:=∑ i : Fin n,(c i.succ:ℂ)*t^i.val
  have he : (∑ i : Fin (n+1),(c i:ℂ)*t^i.val)=(c 0:ℂ)+t*S := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
    dsimp [S]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hs:=DerivativeChainPrivate.norm_real_power_sum_le (fun i : Fin n => c i.succ) t R hR ht
  change ‖S‖≤_ at hs
  have hm : ‖t*S‖≤R*(∑ i : Fin n,|c i.succ| *R^i.val) := by
    rw [norm_mul]
    exact mul_le_mul ht hs (norm_nonneg _) hR
  have hh:=norm_sub_le ((c 0:ℂ)+t*S) (t*S)
  rw [add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs] at hh
  rw [he]
  linarith

noncomputable def sixth11GapTwo : Fin 25 → ℝ := ![(118054350684186669499188960017255374941/85070591730234615865843651857942052864),(-254378418376778668591800223712160336303/340282366920938463463374607431768211456),(21897215366927853981494034688828461729/340282366920938463463374607431768211456),(1478483063697924025742268650797385593/340282366920938463463374607431768211456),(197959141682585101292478312799367337/170141183460469231731687303715884105728),(56696796741453816704316998731566565/340282366920938463463374607431768211456),(3692956873908425374679813764176519/170141183460469231731687303715884105728),(439095690517438394615764750379791/170141183460469231731687303715884105728),(11600269271129765337385333952121/42535295865117307932921825928971026432),(1988197794705039190796708535183/85070591730234615865843651857942052864),(49764578951148966263248903805/42535295865117307932921825928971026432),(-14936300574118263717937106191/170141183460469231731687303715884105728),(-767950663768782156669558675/21267647932558653966460912964485513216),(-2159686354386203914557719397/340282366920938463463374607431768211456),(-264712195731487790725672207/340282366920938463463374607431768211456),(-10285902303850872189234009/170141183460469231731687303715884105728),(280312332606749514161013/340282366920938463463374607431768211456),(236849846908358243404245/170141183460469231731687303715884105728),(108644801113552923877093/340282366920938463463374607431768211456),(16785851729476903057131/340282366920938463463374607431768211456),(234587640191478109841/42535295865117307932921825928971026432),(114314093922209060351/340282366920938463463374607431768211456),(-5390369577622080259/170141183460469231731687303715884105728),(-5038642727259175253/340282366920938463463374607431768211456),(-1018471321185365901/340282366920938463463374607431768211456)]
theorem sixth11_gap_Two_coeff (i : Fin 25) :
    sixth11GapTwo i=sixth11TwoPCoeffs i-sixth11OnePCoeffs i := by
  fin_cases i <;> norm_num [sixth11GapTwo,sixth11TwoPCoeffs,sixth11OnePCoeffs,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem sixth11_centres_separated_two (t : ℂ) (ht : ‖t‖≤5/4) :
    1/4≤‖sixth11TwoP t-sixth11OneP t‖ := by
  have he : sixth11TwoP t-sixth11OneP t=
      ∑ i : Fin 25,(sixth11GapTwo i:ℂ)*t^i.val := by
    unfold sixth11TwoP sixth11OneP
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [sixth11_gap_Two_coeff]
    push_cast
    ring
  rw [he]
  apply real_power_sum_gap_with_margin 24 sixth11GapTwo (5/4) (1/4) (by norm_num) t ht
  norm_num (config := {maxSteps := 1000000}) [sixth11GapTwo,Fin.sum_univ_succ]

noncomputable def sixth11GapThree : Fin 25 → ℝ := ![(118871731492130815114721024321022991053/10633823966279326983230456482242756608),(-728718101402024371489217354118988414107/170141183460469231731687303715884105728),(22467840512976900391731586929952608511/170141183460469231731687303715884105728),(5402614997815052367732170344918336229/340282366920938463463374607431768211456),(266622278490137595838153242708987383/340282366920938463463374607431768211456),(217635311997352129748699424934825/170141183460469231731687303715884105728),(-2741471509654584723814797265925629/340282366920938463463374607431768211456),(-62276761991249078904268634202243/42535295865117307932921825928971026432),(-15227781304632605249439259866715/85070591730234615865843651857942052864),(-5267631797086730902050291056007/340282366920938463463374607431768211456),(-21840772786697508829273784849/42535295865117307932921825928971026432),(48376106824882056271092177611/340282366920938463463374607431768211456),(13828878050852917055317205681/340282366920938463463374607431768211456),(1144311540874675869754083883/170141183460469231731687303715884105728),(275465533530877160083118061/340282366920938463463374607431768211456),(21466010280223918472090463/340282366920938463463374607431768211456),(-102931981270213501331919/170141183460469231731687303715884105728),(-14609001823194336114901/10633823966279326983230456482242756608),(-54063363040625083662365/170141183460469231731687303715884105728),(-8371353752361766018685/170141183460469231731687303715884105728),(-936554152469713504595/170141183460469231731687303715884105728),(-114014595425861908659/340282366920938463463374607431768211456),(5402855579008226335/170141183460469231731687303715884105728),(5040723474281430497/340282366920938463463374607431768211456),(1018644645061052445/340282366920938463463374607431768211456)]
theorem sixth11_gap_Three_coeff (i : Fin 25) :
    sixth11GapThree i=sixth11ThreePCoeffs i-sixth11OnePCoeffs i := by
  fin_cases i <;> norm_num [sixth11GapThree,sixth11ThreePCoeffs,sixth11OnePCoeffs,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem sixth11_centres_separated_three (t : ℂ) (ht : ‖t‖≤5/4) :
    1/4≤‖sixth11ThreeP t-sixth11OneP t‖ := by
  have he : sixth11ThreeP t-sixth11OneP t=
      ∑ i : Fin 25,(sixth11GapThree i:ℂ)*t^i.val := by
    unfold sixth11ThreeP sixth11OneP
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [sixth11_gap_Three_coeff]
    push_cast
    ring
  rw [he]
  apply real_power_sum_gap_with_margin 24 sixth11GapThree (5/4) (1/4) (by norm_num) t ht
  norm_num (config := {maxSteps := 1000000}) [sixth11GapThree,Fin.sum_univ_succ]

noncomputable def sixth11GapFast : Fin 25 → ℝ := ![(832919501252859851418579234550928553483/85070591730234615865843651857942052864),(-1203057784427270074386634484525816491911/340282366920938463463374607431768211456),(23038465659025946801969139171076755293/340282366920938463463374607431768211456),(981032983529282085497475423530237659/85070591730234615865843651857942052864),(-129296004875032606746803382889747291/340282366920938463463374607431768211456),(-56261526117459112444819599881696915/340282366920938463463374607431768211456),(-10127385257471435473174424794278667/340282366920938463463374607431768211456),(-688202738482434710232839287188763/170141183460469231731687303715884105728),(-38428319846892135924209927770957/85070591730234615865843651857942052864),(-13220422975906887665237125196739/340282366920938463463374607431768211456),(-35802675868923237546261344327/21267647932558653966460912964485513216),(78248707973118583706966389993/340282366920938463463374607431768211456),(26116088671153431562030144481/340282366920938463463374607431768211456),(4448309436135555654065887163/340282366920938463463374607431768211456),(135044432315591237702197567/85070591730234615865843651857942052864),(42037814887925662850558481/340282366920938463463374607431768211456),(-486176295147176516824851/340282366920938463463374607431768211456),(-470593876079467621242661/170141183460469231731687303715884105728),(-216771527194803091201823/340282366920938463463374607431768211456),(-33528559234200435094501/340282366920938463463374607431768211456),(-1874904713235625943959/170141183460469231731687303715884105728),(-114164344674035484505/170141183460469231731687303715884105728),(5396612578315153297/85070591730234615865843651857942052864),(5039683100770302875/170141183460469231731687303715884105728),(1018557983123209173/170141183460469231731687303715884105728)]
theorem sixth11_gap_Fast_coeff (i : Fin 25) :
    sixth11GapFast i=sixth11ThreePCoeffs i-sixth11TwoPCoeffs i := by
  fin_cases i <;> norm_num [sixth11GapFast,sixth11ThreePCoeffs,sixth11TwoPCoeffs,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem sixth11_centres_separated_fast (t : ℂ) (ht : ‖t‖≤5/4) :
    1/4≤‖sixth11ThreeP t-sixth11TwoP t‖ := by
  have he : sixth11ThreeP t-sixth11TwoP t=
      ∑ i : Fin 25,(sixth11GapFast i:ℂ)*t^i.val := by
    unfold sixth11ThreeP sixth11TwoP
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [sixth11_gap_Fast_coeff]
    push_cast
    ring
  rw [he]
  apply real_power_sum_gap_with_margin 24 sixth11GapFast (5/4) (1/4) (by norm_num) t ht
  norm_num (config := {maxSteps := 1000000}) [sixth11GapFast,Fin.sum_univ_succ]
end DerivativeChainContinuation


