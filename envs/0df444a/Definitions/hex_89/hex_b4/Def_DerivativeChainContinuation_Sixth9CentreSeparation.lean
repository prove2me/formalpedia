-- Prove2me | Definitions.hex_89.hex_b4.Def_DerivativeChainContinuation_Sixth9CentreSeparation
-- name    : DerivativeChainContinuation_Sixth9CentreSeparation
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:52:49.855831+00:00
-- url     : https://prove2.me/theorems/89b4aea1-8661-4576-bc3c-72867e8f2492
-- title:
--   Sixth9Centre Separation definitions
-- statement:
--   The finite branch-center data used in separation comparisons for derivative row 9. Separation inequalities are proved separately.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth9GapFast : Fin 25 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9GapThree : Fin 32 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9GapTwo : Fin 32 → ℝ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9CentreSeparation.lean, lines 11-33, SHA-256 bdcbaf958bf68b9b7d5a508f60da0c08a374ccd1a899a4f5101926498f50c7db. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9CentreSeparation.lean, lines 35-50, SHA-256 bdcbaf958bf68b9b7d5a508f60da0c08a374ccd1a899a4f5101926498f50c7db. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9CentreSeparation.lean, lines 52-52, SHA-256 bdcbaf958bf68b9b7d5a508f60da0c08a374ccd1a899a4f5101926498f50c7db. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9CentreSeparation.lean, lines 53-54, SHA-256 bdcbaf958bf68b9b7d5a508f60da0c08a374ccd1a899a4f5101926498f50c7db. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9CentreSeparation.lean, lines 56-56, SHA-256 bdcbaf958bf68b9b7d5a508f60da0c08a374ccd1a899a4f5101926498f50c7db. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9CentreSeparation.lean, lines 57-58, SHA-256 bdcbaf958bf68b9b7d5a508f60da0c08a374ccd1a899a4f5101926498f50c7db. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9CentreSeparation.lean, lines 60-60, SHA-256 bdcbaf958bf68b9b7d5a508f60da0c08a374ccd1a899a4f5101926498f50c7db. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9CentreSeparation.lean, lines 61-62, SHA-256 bdcbaf958bf68b9b7d5a508f60da0c08a374ccd1a899a4f5101926498f50c7db. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9CentreSeparation.lean, lines 64-76, SHA-256 bdcbaf958bf68b9b7d5a508f60da0c08a374ccd1a899a4f5101926498f50c7db. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9CentreSeparation.lean, lines 78-90, SHA-256 bdcbaf958bf68b9b7d5a508f60da0c08a374ccd1a899a4f5101926498f50c7db. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9CentreSeparation.lean, lines 92-105, SHA-256 bdcbaf958bf68b9b7d5a508f60da0c08a374ccd1a899a4f5101926498f50c7db. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_73.hex_cc.Def_DerivativeChainContinuation_Sixth9FastThreeData
import Definitions.hex_71.hex_c0.Def_DerivativeChainContinuation_Sixth9FastTwoData
import Definitions.hex_0f.hex_b5.Def_DerivativeChainContinuation_Sixth9PData
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators

theorem real_power_sum_gap (n : ℕ) (c : Fin (n+1) → ℝ) (t : ℂ)
    (ht : ‖t‖ ≤ 2)
    (hc : 1/2+2*(∑ i : Fin n,|c i.succ| *2^i.val) ≤ |c 0|) :
    1/2 ≤ ‖∑ i : Fin (n+1),(c i:ℂ)*t^i.val‖ := by
  let S : ℂ := ∑ i : Fin n,(c i.succ:ℂ)*t^i.val
  have he : (∑ i : Fin (n+1),(c i:ℂ)*t^i.val)=(c 0:ℂ)+t*S := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
    dsimp [S]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hs := DerivativeChainPrivate.norm_real_power_sum_le (fun i : Fin n => c i.succ) t 2 (by norm_num) ht
  change ‖S‖ ≤ _ at hs
  have hm : ‖t*S‖ ≤ 2*(∑ i : Fin n,|c i.succ| *2^i.val) := by
    rw [norm_mul]
    exact mul_le_mul ht hs (norm_nonneg _) (by norm_num)
  have hh := norm_sub_le ((c 0:ℂ)+t*S) (t*S)
  rw [add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs] at hh
  rw [he]
  linarith

theorem padded_real_power_sum (n m : ℕ) (c : Fin n → ℝ) (t : ℂ) :
    (∑ i : Fin (n+m),((if h : i.val<n then c ⟨i.val,h⟩ else 0):ℂ)*t^i.val)=
      ∑ i : Fin n,(c i:ℂ)*t^i.val := by
  rw [Fin.sum_univ_add]
  have hleft : (∑ i : Fin n,
      ((if h : (Fin.castAdd m i).val<n then c ⟨(Fin.castAdd m i).val,h⟩ else 0):ℂ)*t^(Fin.castAdd m i).val)=
      ∑ i : Fin n,(c i:ℂ)*t^i.val := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_castAdd,dif_pos i.is_lt]
  have hright : (∑ i : Fin m,
      ((if h : (Fin.natAdd n i).val<n then c ⟨(Fin.natAdd n i).val,h⟩ else 0):ℂ)*t^(Fin.natAdd n i).val)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp only [Fin.val_natAdd,dif_neg (show ¬n+i.val<n by omega),Complex.ofReal_zero,zero_mul]
  rw [hleft,hright,add_zero]

noncomputable def sixth9GapTwo : Fin 32 → ℝ := ![(1826685600731335754812810630473693279429/340282366920938463463374607431768211456),(-698774418771192454680705977032050177415/340282366920938463463374607431768211456),(27047400044470681525721740030772193527/340282366920938463463374607431768211456),(97470910164537353743407196106451163/85070591730234615865843651857942052864),(47545947284767846150702915784697059/85070591730234615865843651857942052864),(17538793403229084768154136581870413/340282366920938463463374607431768211456),(135446590452907028093005739370849/340282366920938463463374607431768211456),(-444187611612631542580689784284797/340282366920938463463374607431768211456),(-153993988439140866003291926054137/340282366920938463463374607431768211456),(-39490986658129200145701930914509/340282366920938463463374607431768211456),(-2236447029213994476384567593895/85070591730234615865843651857942052864),(-117982165089850915950451178053/21267647932558653966460912964485513216),(-379553611572273764427123641111/340282366920938463463374607431768211456),(-73529681578520010957121899223/340282366920938463463374607431768211456),(-6901918515369738193994601597/170141183460469231731687303715884105728),(-2518200417861629482143451855/340282366920938463463374607431768211456),(-872635863825825688611251/664613997892457936451903530140172288),(-77046171824361379884713409/340282366920938463463374607431768211456),(-12885837186768282674062317/340282366920938463463374607431768211456),(-2082144302282624821881829/340282366920938463463374607431768211456),(-161498534387198554487725/170141183460469231731687303715884105728),(-47607194377757881250471/340282366920938463463374607431768211456),(-6547917375751638751985/340282366920938463463374607431768211456),(-811229749066055812469/340282366920938463463374607431768211456),(-82999718403757349469/340282366920938463463374607431768211456),(-11884317225941742579/170141183460469231731687303715884105728),(-3570746182430625459/340282366920938463463374607431768211456),(-559200048860417001/340282366920938463463374607431768211456),(-95150884599067063/340282366920938463463374607431768211456),(-9039945854434173/170141183460469231731687303715884105728),(-3800804439043633/340282366920938463463374607431768211456),(-851008058000747/340282366920938463463374607431768211456)]
theorem sixth9_gap_Two_coeff (i : Fin 32) : sixth9GapTwo i=(if h : i.val<25 then sixth9FastTwoPCoeffs ⟨i.val,h⟩ else 0)-sixth9PCoeffs i := by
  fin_cases i <;> norm_num [sixth9GapTwo,sixth9FastTwoPCoeffs,sixth9PCoeffs]

noncomputable def sixth9GapThree : Fin 32 → ℝ := ![(52180794251588628170288540147891052144711/340282366920938463463374607431768211456),(-3938611805841062269251610577513218924801/170141183460469231731687303715884105728),(-43039970540118754007166312841856297533/170141183460469231731687303715884105728),(-4000598046119133232582069627994156381/340282366920938463463374607431768211456),(-156040626410142264827749811436773013/85070591730234615865843651857942052864),(-103672046463804279420928438280011671/340282366920938463463374607431768211456),(-8956162259245998152133767259230439/170141183460469231731687303715884105728),(-3134272192256039171437788718969753/340282366920938463463374607431768211456),(-554628554579112072606147326426557/340282366920938463463374607431768211456),(-98977803639197592390161278328939/340282366920938463463374607431768211456),(-8876285437698191896295174389299/170141183460469231731687303715884105728),(-199399003859140326239365249229/21267647932558653966460912964485513216),(-573016908769251614535511764349/340282366920938463463374607431768211456),(-51318215112747712711453160691/170141183460469231731687303715884105728),(-9150405899855029728267243951/170141183460469231731687303715884105728),(-3243685860845825710127178503/340282366920938463463374607431768211456),(-285408786979699441081734943/170141183460469231731687303715884105728),(-24911260312808490236694891/85070591730234615865843651857942052864),(-17244395444480870527243249/340282366920938463463374607431768211456),(-369711892391890053690181/42535295865117307932921825928971026432),(-502848464281455118315837/340282366920938463463374607431768211456),(-84804036797085959748331/340282366920938463463374607431768211456),(-14208805479244104056755/340282366920938463463374607431768211456),(-296421352088161511399/42535295865117307932921825928971026432),(-98953067332807319079/85070591730234615865843651857942052864),(-11884317225941742579/170141183460469231731687303715884105728),(-3570746182430625459/340282366920938463463374607431768211456),(-559200048860417001/340282366920938463463374607431768211456),(-95150884599067063/340282366920938463463374607431768211456),(-9039945854434173/170141183460469231731687303715884105728),(-3800804439043633/340282366920938463463374607431768211456),(-851008058000747/340282366920938463463374607431768211456)]
theorem sixth9_gap_Three_coeff (i : Fin 32) : sixth9GapThree i=(if h : i.val<25 then sixth9FastThreePCoeffs ⟨i.val,h⟩ else 0)-sixth9PCoeffs i := by
  fin_cases i <;> norm_num [sixth9GapThree,sixth9FastThreePCoeffs,sixth9PCoeffs]

noncomputable def sixth9GapFast : Fin 25 → ℝ := ![(25177054325428646207737864758708679432641/170141183460469231731687303715884105728),(-7178449192910932083822515177994387672187/340282366920938463463374607431768211456),(-113127341124708189540054365714484788593/340282366920938463463374607431768211456),(-4390481686777282647555698412419961033/340282366920938463463374607431768211456),(-25448321711863763872306590902683759/10633823966279326983230456482242756608),(-30302709966758341047270643715470521/85070591730234615865843651857942052864),(-18047771108944903332360540257831727/340282366920938463463374607431768211456),(-672521145160851907214274733671239/85070591730234615865843651857942052864),(-100158641534992801650713850093105/85070591730234615865843651857942052864),(-29743408490534196122229673707215/170141183460469231731687303715884105728),(-4403391379270202943526039201509/170141183460469231731687303715884105728),(-10177104846161176286114258897/2658455991569831745807614120560689152),(-96731648598488925054194061619/170141183460469231731687303715884105728),(-29106748646975414465784422159/340282366920938463463374607431768211456),(-1124243692242645767136321177/85070591730234615865843651857942052864),(-90685680373024528497965831/42535295865117307932921825928971026432),(-62014005840288064797254687/170141183460469231731687303715884105728),(-22598869426872581062066155/340282366920938463463374607431768211456),(-1089639564428146963295233/85070591730234615865843651857942052864),(-875550836852495607639619/340282366920938463463374607431768211456),(-179851395507058009340387/340282366920938463463374607431768211456),(-9299210604832019624465/85070591730234615865843651857942052864),(-3830444051746232652385/170141183460469231731687303715884105728),(-1560141067639236278723/340282366920938463463374607431768211456),(-312812550927471926847/340282366920938463463374607431768211456)]
theorem sixth9_gap_Fast_coeff (i : Fin 25) : sixth9GapFast i=sixth9FastThreePCoeffs i-sixth9FastTwoPCoeffs i := by
  fin_cases i <;> norm_num [sixth9GapFast,sixth9FastThreePCoeffs,sixth9FastTwoPCoeffs]

theorem sixth9_centres_separated_two (t : ℂ) (ht : ‖t‖ ≤ 2) :
    1/2 ≤ ‖sixth9FastTwoP t-sixth9P t‖ := by
  have he : sixth9FastTwoP t-sixth9P t=
      ∑ i : Fin 32,(sixth9GapTwo i:ℂ)*t^i.val := by
    unfold sixth9FastTwoP sixth9P
    rw [← padded_real_power_sum 25 7 sixth9FastTwoPCoeffs t,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [sixth9_gap_Two_coeff]
    by_cases hi : i.val<25 <;> simp only [hi,↓reduceDIte] <;> push_cast <;> ring
  rw [he]
  apply real_power_sum_gap 31 sixth9GapTwo t ht
  norm_num (config := {maxSteps := 1000000}) [sixth9GapTwo,Fin.sum_univ_succ]

theorem sixth9_centres_separated_three (t : ℂ) (ht : ‖t‖ ≤ 2) :
    1/2 ≤ ‖sixth9FastThreeP t-sixth9P t‖ := by
  have he : sixth9FastThreeP t-sixth9P t=
      ∑ i : Fin 32,(sixth9GapThree i:ℂ)*t^i.val := by
    unfold sixth9FastThreeP sixth9P
    rw [← padded_real_power_sum 25 7 sixth9FastThreePCoeffs t,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [sixth9_gap_Three_coeff]
    by_cases hi : i.val<25 <;> simp only [hi,↓reduceDIte] <;> push_cast <;> ring
  rw [he]
  apply real_power_sum_gap 31 sixth9GapThree t ht
  norm_num (config := {maxSteps := 1000000}) [sixth9GapThree,Fin.sum_univ_succ]

theorem sixth9_centres_separated_fast (t : ℂ) (ht : ‖t‖ ≤ 2) :
    1/2 ≤ ‖sixth9FastThreeP t-sixth9FastTwoP t‖ := by
  have he : sixth9FastThreeP t-sixth9FastTwoP t=
      ∑ i : Fin 25,(sixth9GapFast i:ℂ)*t^i.val := by
    unfold sixth9FastThreeP sixth9FastTwoP
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [sixth9_gap_Fast_coeff]
    push_cast
    ring
  rw [he]
  apply real_power_sum_gap 24 sixth9GapFast t ht
  norm_num (config := {maxSteps := 1000000}) [sixth9GapFast,Fin.sum_univ_succ]
end DerivativeChainContinuation


