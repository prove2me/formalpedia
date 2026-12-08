-- Prove2me | solution 1 for collatz_nonperiodic_units_have_many_ancestors_in_double_size_bands
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T20:03:46.266301+00:00
-- url     : https://prove2.me/submissions/b59acb33-658c-47ce-8587-a426ef657808

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped BigOperators
open Finset

private def F (x : ℕ) : ℕ := if x%2=0 then x/2 else (3*x+1)/2

private def oddPrev (z : ℕ) : ℕ := (2*z-1)/3

private def hasOddPrev (z : ℕ) : Prop := z%3=2 ∧ oddPrev z%3≠0

private instance (z : ℕ) : Decidable (hasOddPrev z) := by unfold hasOddPrev; infer_instance

private def children (z : ℕ) : Finset ℕ :=
  if hasOddPrev z then {2*z, oddPrev z} else {2*z}

private def weightWords : List ℕ := [0x140f08c00000f2492900014911db000036dc2c9000050c2f8c00025e0c2f0000b660bf80001ce06c10000ec62304000, 0x9900a5c0000ec89330000ef019900003dd8436000050721b400032188be000067f088800012cc61d0000c802214000, 0xe3907a0000113509b0000ec1152400057f02fb00003991ec00002b487ee0000a520cc00001d6042f0000e611770000, 0x1c150820000117903a000138618f00003e1831b000070d39700002b24fb80000c410c900001c6c5640000b5021f0000, 0xcfa08c0000154c9020000d6218c400043d85f500005615af00002714c660000710080800016184e800009e4259c000, 0x271008d00000ce0d2400015b41d0c000701c59200004061ad800023b08e00000b270c3c00014203ab0001704184c000, 0x183d0a6c0000d4cbd30001a871f080003a0840c000054d44ec0002958bfe00009190f5800028e85bc0000e521998000, 0xe6008b00000db8aba0000ed01d7c0006d8c58400003f940f80002a149d00000884083c00014f858400009a92f98000, 0x265f08a40000f58c4200014ec189c0005f0c37200003641d600002bb8953000084708fc0001e784a40000fde1814000, 0x146707f40000ec48ef0001ca623f40003cd02f200005a52e2000029cce030000dbc1010000283c6850000d762450000, 0xb5408980000f047fa0000efa17a40003c0041000005292b3000037bc87e00006310a6800016405490000a412dc8000, 0x119807a80000ee14f70000f1815b800058b832400003891d54000310486300008090b34000259c41700010131b2c000, 0x1d15096c0000e98cde000143e16a40003904380000067a48580002a1514200009ad0ba00001e0054a0000acc29cc000, 0x102808f800011988210000fd816700004fd0447000053044640003460c5000006ef08dc0001b544870000a3a23cc000, 0x1b690a300000c88d07000108f19a400076a845a000037916ac00024d88da00009500be800014b83d900014141da0000, 0x158f0ca00000eaca0d00018da1728000486c3460000592428c00031c4b91000083010b400025407420000eb31ad0000, 0xc6507e000012648990000fbc188000056c460f00003ca5c940002ac0cdc00007d5098c000150869b0000a28368c000, 0x147d09180000e94e140001ac819e800052c44840000391221400029888c7000080b0968000174050c0000dfa16e4000, 0x137608e40000e048e300017a621040003c1034c00006c8305800024e10f90000b000d6000021348230000f521fe8000, 0xab908a40000d6c87200010d518ec0003c50472000063129b40003cac8f100006c3086000013e04c20000a122618000, 0x1239076c0000f351930000e5615d40004f5c312000046426480002a6096300008eb0c4c0001d3041c0001351183c000, 0x27060ae40000e84cda000155e195400035dc31e0000815331800027e8eb900008bc0d340001b6c4da0000c5c22d4000, 0xc60084c00013908e60000e2715dc00055484eb00004ba30900002d44fde00006e8087400014cc4c40000b772120000, 0x1e3709000000cf0bc1000133f191c0008d8c4530000397196800024a89f900009430eac0001530401000127217dc000, 0x1e860b980000cf4ca20001d211ad400038a031500004e85c7c0002994ca900008ee132800022e452d00011a21d4c000, 0xc0a07ac0000fe4863000137518a000056dc52b0000457479c0002638b670000732088000017a457d0000aa52bb8000, 0x1cdc08000000d8518900014c916cc000766040100003bd1c88000267cb8700007a40a480001b084430000f1b193c000]

private def weight (r : ℕ) : ℕ :=
  ((weightWords[r/27]?.getD 0) >>> (14*(r%27))) % 16384

private def weightsPass (r : ℕ) : Prop :=
  r%3≠0 →
    (475 ≤ weight (r%729) ∧ weight (r%729) ≤ 10000) ∧
      10000*weight (r%729) ≤ 5946*weight ((2*r)%729) +
        (if hasOddPrev r then 13554*weight (oddPrev r%729) else 0)

private instance (r : ℕ) : Decidable (weightsPass r) := by unfold weightsPass; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem weightCheck (q : Fin 27) (r : Fin 81) : weightsPass (81*q.val+r.val) := by
  fin_cases q <;> revert r <;> decide

private theorem checkedResidue (r : Fin 2187) : weightsPass r.val := by
  let q : Fin 27 := ⟨r.val / 81, by omega⟩
  let a : Fin 81 := ⟨r.val % 81, Nat.mod_lt _ (by decide)⟩
  have h : 81*q.val+a.val=r.val := by dsimp [q, a]; omega
  simpa only [h] using weightCheck q a

private theorem residueData (z : ℕ) (hz : z%3 ≠ 0) :
    (475 ≤ weight (z%729) ∧ weight (z%729) ≤ 10000) ∧
      10000*weight (z%729) ≤ 5946*weight ((2*z)%729) +
        (if hasOddPrev z then 13554*weight (oddPrev z%729) else 0) := by
  let r := z % 2187
  have hr : r < 2187 := Nat.mod_lt _ (by decide)
  have hsame3 : r%3=z%3 := by dsimp [r]; omega
  have hsame729 : r%729=z%729 := by dsimp [r]; omega
  have hnext : (2*r)%729=(2*z)%729 := by dsimp [r]; omega
  have ranged := checkedResidue ⟨r,hr⟩ (by simpa only [hsame3] using hz)
  rw [hsame729,hnext] at ranged
  by_cases ho : z%3=2
  · have hoR : r%3=2 := hsame3.trans ho
    have hnextO : oddPrev r%729=oddPrev z%729 := by
      have hrpos : 0 < r := by omega
      unfold oddPrev
      dsimp [r] at *
      omega
    have hcase : hasOddPrev r ↔ hasOddPrev z := by
      unfold hasOddPrev
      have h3 : oddPrev r%3=oddPrev z%3 := by omega
      rw [hsame3,h3]
    simpa only [hcase,hnextO] using ranged
  · have hnr : ¬ hasOddPrev r := by
      intro h
      exact ho (hsame3.symm.trans h.1)
    have hnz : ¬ hasOddPrev z := fun h => ho h.1
    simpa only [if_neg hnr,if_neg hnz] using ranged

private theorem childData {z u : ℕ} (hz : 0 < z) (hunit : z%3 ≠ 0)
    (hu : u ∈ children z) : 0 < u ∧ u%3≠0 ∧ F u = z ∧ u ≤ 2*z := by
  have hD : 0 < 2*z ∧ (2*z)%3≠0 ∧ F (2*z)=z ∧ 2*z ≤ 2*z := by
    refine ⟨by omega,by omega,?_,le_rfl⟩
    rw [F, if_pos (by omega)]
    omega
  by_cases ho : hasOddPrev z
  · simp only [children, if_pos ho, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hD
    · have hpre : 3*oddPrev z+1=2*z := by
        obtain ⟨hz3, _⟩ := ho
        unfold oddPrev
        omega
      refine ⟨by omega,ho.2,?_,by omega⟩
      rw [F,if_neg (by omega),hpre]
      omega
  · have he : u = 2*z := by simpa only [children, if_neg ho, mem_singleton] using hu
    rwa [he]

private noncomputable def exponent : ℝ := 3/4

private noncomputable def invHeight (z : ℕ) : ℝ := ((z : ℝ)^exponent)⁻¹

private noncomputable def mass (z : ℕ) : ℝ := (weight (z%729) : ℝ) * invHeight z

private theorem massNonnegative (z : ℕ) : 0 ≤ mass z := by
  unfold mass invHeight
  positivity

private theorem exponentPositive : 0 < exponent := by norm_num [exponent]

private theorem fourthPow (x : ℝ) (hx : 0 ≤ x) : (x^exponent)^4=x^3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num [exponent]

private theorem numericalGain (q g : ℝ) (hq : 0 < q) (hg : 0 ≤ g)
    (hgain : g^4*q^3 ≤ 1) : g ≤ (q^exponent)⁻¹ := by
  rw [← one_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hq _)).mpr
  have h₄ : (g*q^exponent)^4 ≤ (1:ℝ)^4 := by
    rw [mul_pow, fourthPow q hq.le, one_pow]
    exact hgain
  exact (pow_le_pow_iff_left₀ (by positivity) zero_le_one (by decide : (4:ℕ) ≠ 0)).mp h₄

private theorem boundChildMass (z u : ℕ) (hz : 0 < z) (hu : 0 < u)
    (q g : ℝ) (hq : 0 < q) (hg : 0 ≤ g) (hgain : g^4*q^3 ≤ 1)
    (huq : (u:ℝ) ≤ q*z) :
    (weight (u%729) : ℝ) * g * invHeight z ≤ mass u := by
  rw [mul_assoc]
  unfold mass
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hqBound := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ u) huq exponentPositive.le
  have hqi := inv_le_inv₀ (Real.rpow_pos_of_pos (by positivity : 0 < q*(z:ℝ)) exponent)
    (Real.rpow_pos_of_pos (by positivity : (0:ℝ) < u) exponent)
  calc
    g * invHeight z ≤ (q^exponent)⁻¹ * invHeight z :=
      mul_le_mul_of_nonneg_right (numericalGain q g hq hg hgain) (by unfold invHeight; positivity)
    _ = ((q*(z:ℝ))^exponent)⁻¹ := by
      unfold invHeight
      rw [Real.mul_rpow hq.le (by positivity), mul_inv]
    _ ≤ invHeight u := hqi.mpr hqBound

private theorem childMassExpands (z : ℕ) (hz : 0 < z) (hunit : z%3 ≠ 0) :
    mass z ≤ ∑ u ∈ children z, mass u := by
  have hD := boundChildMass z (2*z) hz (by omega) 2 (5946/10000)
    (by norm_num) (by norm_num) (by norm_num) (by push_cast; rfl)
  have hweight := (residueData z hunit).2
  by_cases ho : hasOddPrev z
  · have hp : 3*oddPrev z+1=2*z := by
      obtain ⟨h, _⟩ := ho
      unfold oddPrev
      omega
    have hp' : 3*(oddPrev z:ℝ)+1=2*(z:ℝ) := by exact_mod_cast hp
    have hratio : (oddPrev z:ℝ) ≤ (2/3)*(z:ℝ) := by linarith
    have hA := boundChildMass z (oddPrev z) hz (by omega) (2/3) (13554/10000)
      (by norm_num) (by norm_num) (by norm_num) hratio
    have hw : (weight (z%729):ℝ) ≤
        (weight ((2*z)%729):ℝ)*(5946/10000) + (weight (oddPrev z%729):ℝ)*(13554/10000) := by
      rw [if_pos ho] at hweight
      have hcast : (10000:ℝ)*weight (z%729) ≤
          5946*weight ((2*z)%729)+13554*weight (oddPrev z%729) := by exact_mod_cast hweight
      linarith
    rw [children, if_pos ho, Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    exact ((mul_le_mul_of_nonneg_right hw (by unfold invHeight; positivity)).trans_eq
      (add_mul _ _ _)).trans (add_le_add hD hA)
  · have hw : (weight (z%729):ℝ) ≤ (weight ((2*z)%729):ℝ)*(5946/10000) := by
      rw [if_neg ho, add_zero] at hweight
      have hcast : (10000:ℝ)*weight (z%729) ≤ 5946*weight ((2*z)%729) := by
        exact_mod_cast hweight
      linarith
    rw [children, if_neg ho, Finset.sum_singleton]
    exact (mul_le_mul_of_nonneg_right hw (by unfold invHeight; positivity)).trans hD

private theorem massOfOuter (x X : ℕ) (hX : 0 < X) (hcut : X < x) (hunit : x%3≠0) :
    mass x ≤ 10000 * invHeight X := by
  have hw : (weight (x%729):ℝ) ≤ 10000 := by exact_mod_cast (residueData x hunit).1.2
  have hb := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ X)
    (by exact_mod_cast hcut.le : (X:ℝ) ≤ x) exponentPositive.le
  have hx : 0 < x := hX.trans hcut
  have hrec : invHeight x ≤ invHeight X := by
    unfold invHeight
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos (by positivity : (0:ℝ) < x) _)
      (Real.rpow_pos_of_pos (by positivity : (0:ℝ) < X) _)).mpr hb
  exact mul_le_mul hw hrec (by unfold invHeight; positivity) (by positivity)

theorem solution (y X : ℕ) (hy : 0 < y) (hyX : y ≤ X) (hunit : y%3≠0)
    (hnonperiodic : let step : ℕ → ℕ := fun x => if x%2=0 then x/2 else (3*x+1)/2
      ∀ t : ℕ, 0 < t → step^[t] y ≠ y) :
    let step : ℕ → ℕ := fun x => if x%2=0 then x/2 else (3*x+1)/2
    ∃ A : Finset ℕ,
      (∀ u ∈ A, X < u ∧ u ≤ 2*X ∧ u%3≠0 ∧ ∃ t : ℕ, step^[t] u=y) ∧
      (475:ℝ) * (X:ℝ)^(3/4:ℝ) ≤ 10000 * (A.card:ℝ) * (y:ℝ)^(3/4:ℝ) := by
  classical
  change (∀ t : ℕ, 0 < t → F^[t] y ≠ y) at hnonperiodic
  change ∃ A : Finset ℕ,
    (∀ u ∈ A, X < u ∧ u ≤ 2*X ∧ u%3≠0 ∧ ∃ t : ℕ, F^[t] u=y) ∧
    (475:ℝ)*(X:ℝ)^exponent ≤ 10000*(A.card:ℝ)*(y:ℝ)^exponent
  let S := (Finset.range (X+1)).filter (fun u => 0<u ∧ u%3≠0 ∧ ∃ t : ℕ, F^[t] u=y)
  let T := S.biUnion children
  let A := T.filter (fun u => X<u)
  have memS (u : ℕ) : u ∈ S ↔ u ≤ X ∧ 0<u ∧ u%3≠0 ∧ ∃ t : ℕ, F^[t] u=y := by
    simp [S]
  have memT (u : ℕ) : u ∈ T ↔ ∃ v ∈ S, u ∈ children v := Finset.mem_biUnion
  have hroot : y ∈ S := (memS y).mpr ⟨hyX,hy,hunit,0,rfl⟩
  have hclosure (u : ℕ) (hu : u ∈ T) :
      0<u ∧ u%3≠0 ∧ u ≤ 2*X ∧ ∃ t : ℕ, F^[t] u=y := by
    obtain ⟨v,hv,hc⟩ := (memT u).mp hu
    obtain ⟨hvX,hvpos,hvu,t,ht⟩ := (memS v).mp hv
    obtain ⟨hupos,huu,hs,hub⟩ := childData hvpos hvu hc
    exact ⟨hupos,huu,hub.trans (by omega),t+1,by rw [Function.iterate_succ_apply,hs,ht]⟩
  have hrootOut : y ∉ T := by
    intro hm
    obtain ⟨v,hv,hc⟩ := (memT y).mp hm
    obtain ⟨_,hvpos,hvu,t,ht⟩ := (memS v).mp hv
    have hs := (childData hvpos hvu hc).2.2.1
    exact hnonperiodic (t+1) (by omega) (by rw [Function.iterate_succ_apply,hs,ht])
  have hAdata : ∀ u ∈ A, X<u ∧ u≤2*X ∧ u%3≠0 ∧ ∃ t : ℕ, F^[t] u=y := by
    intro u hu
    obtain ⟨hat,hgt⟩ := Finset.mem_filter.mp hu
    obtain ⟨_,huu,hub,ht⟩ := hclosure u hat
    exact ⟨hgt,hub,huu,ht⟩
  have hdisjoint : (S : Set ℕ).PairwiseDisjoint children := by
    intro v hv w hw hneq
    apply Finset.disjoint_left.mpr
    intro u hc hd
    obtain ⟨_,hvpos,hvu,_,_⟩ := (memS v).mp hv
    obtain ⟨_,hwpos,hwu,_,_⟩ := (memS w).mp hw
    exact hneq ((childData hvpos hvu hc).2.2.1.symm.trans (childData hwpos hwu hd).2.2.1)
  have hspread : (∑ v ∈ S, mass v) ≤ ∑ u ∈ T, mass u := by
    rw [show T = S.biUnion children from rfl, Finset.sum_biUnion hdisjoint]
    apply Finset.sum_le_sum
    intro v hv
    obtain ⟨_,hvpos,hvu,_,_⟩ := (memS v).mp hv
    exact childMassExpands v hvpos hvu
  have hsubset : T ⊆ S.erase y ∪ A := by
    intro u hu
    apply Finset.mem_union.mpr
    by_cases hux : X<u
    · exact Or.inr (Finset.mem_filter.mpr ⟨hu,hux⟩)
    · obtain ⟨hupos,huu,_,hut⟩ := hclosure u hu
      have hun : u ≠ y := by intro h; exact hrootOut (h ▸ hu)
      exact Or.inl (Finset.mem_erase.mpr ⟨hun,(memS u).mpr ⟨by omega,hupos,huu,hut⟩⟩)
  have herr : Disjoint (S.erase y) A := by
    apply Finset.disjoint_left.mpr
    intro u hu ha
    have hle := ((memS u).mp (Finset.mem_erase.mp hu).2).1
    exact Nat.not_lt_of_ge hle (Finset.mem_filter.mp ha).2
  have hle := hspread.trans (Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (fun u _ _ => massNonnegative u))
  rw [Finset.sum_union herr] at hle
  have hrootMass := Finset.add_sum_erase S mass hroot
  have hcover : mass y ≤ ∑ u ∈ A, mass u := by linarith
  have hXp : 0 < X := hy.trans_le hyX
  have hupper : (∑ u ∈ A, mass u) ≤ (A.card:ℝ)*(10000*invHeight X) := by
    calc
      _ ≤ ∑ u ∈ A, (10000:ℝ)*invHeight X := by
        apply Finset.sum_le_sum
        intro u hu
        exact massOfOuter u X hXp (hAdata u hu).1 (hAdata u hu).2.2.1
      _ = _ := by simp
  have hlow : (475:ℝ)*invHeight y ≤ mass y := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (residueData y hunit).1.1)
      (by unfold invHeight; positivity)
  refine ⟨A,hAdata,?_⟩
  have hfinal := hlow.trans (hcover.trans hupper)
  have hxPow : 0 < (X:ℝ)^exponent := Real.rpow_pos_of_pos (by positivity) _
  have hyPow : 0 < (y:ℝ)^exponent := Real.rpow_pos_of_pos (by positivity) _
  unfold invHeight at hfinal
  have hprod := mul_le_mul_of_nonneg_right hfinal (show 0 ≤ (y:ℝ)^exponent * (X:ℝ)^exponent by positivity)
  calc
    (475:ℝ)*(X:ℝ)^exponent = (475*((y:ℝ)^exponent)⁻¹) * ((y:ℝ)^exponent*(X:ℝ)^exponent) := by
      field_simp [hyPow.ne']
    _ ≤ ((A.card:ℝ)*(10000*((X:ℝ)^exponent)⁻¹))*((y:ℝ)^exponent*(X:ℝ)^exponent) := hprod
    _ = 10000*(A.card:ℝ)*(y:ℝ)^exponent := by
      field_simp [hxPow.ne']

