-- Prove2me | solution 1 for Hlawka310.movingContactCell16Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:02:53.311787+00:00
-- url     : https://prove2.me/submissions/2325cfe7-f6ae-4090-9a9a-c03b541e88e3

import Definitions.hex_2f.hex_03.Def_Hlawka310ClippedReplayCore

set_option Elab.async false

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos

private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb

private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le

private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le

private theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]

private theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab

end HlawkaSchatten.Threshold

end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel

private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

private theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

private theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

private theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1

private theorem rational_rpow_lower {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (b.bounds.2:ℚ)≤(p:ℚ)*(a.bounds.1:ℚ)) :
    (y:ℝ)≤(x:ℝ)^(p:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (b.bounds.2:ℝ)≤(p:ℝ)*(a.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (LogWitness.real_pos hb) (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((LogWitness.sound hb).2.trans hs).trans (mul_le_mul_of_nonneg_left (LogWitness.sound ha).1 hp')

end HlawkaSchatten.Threshold

end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem RatInterval.contains_scale {x : ℝ} {I : RatInterval} (h : I.Contains x) (b : ℚ) :
    (I.scale b).Contains ((b:ℝ)*x) := by
  unfold RatInterval.Contains RatInterval.scale
  by_cases H : 0≤b
  · rw [if_pos H]
    have H' : (0:ℝ)≤b := by exact_mod_cast H
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left h.1 H',mul_le_mul_of_nonneg_left h.2 H'⟩
  · rw [if_neg H]
    have H' : (b:ℝ)≤0 := by exact_mod_cast (le_of_not_ge H)
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left h.2 H',mul_le_mul_of_nonpos_left h.1 H'⟩

end HlawkaSchatten.Threshold

end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem PowerIntervalCertificate.sound {c : PowerIntervalCertificate} {x lo hi : ℚ}
    (hc : c.Valid x lo hi) (hlo : 0<lo) {q : ℝ} (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
    c.values.Contains ((x:ℝ)^q) := by
  have hLo : (0:ℝ)<lo := by exact_mod_cast hlo
  have hq := hLo.trans_le hl
  have hHi : (0:ℝ)<hi := hq.trans_le hh
  by_cases hzero : x=0
  · rw [PowerIntervalCertificate.Valid,if_pos hzero] at hc
    rw [hzero,Rat.cast_zero,Real.zero_rpow hq.ne']
    exact ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩
  rw [PowerIntervalCertificate.Valid,if_neg hzero] at hc
  obtain ⟨ha,hb,hhigh,hlow⟩ := hc
  have hpos := LogWitness.real_pos ha
  have hplo : 0≤lowerPowerExponent x lo hi := by
    unfold lowerPowerExponent
    split
    · exact_mod_cast hHi.le
    · exact hlo.le
  have hphi : 0≤upperPowerExponent x lo hi := by
    unfold upperPowerExponent
    split
    · exact hlo.le
    · exact_mod_cast hHi.le
  have hleft : (x:ℝ)^((lowerPowerExponent x lo hi):ℝ)≤(x:ℝ)^q := by
    unfold lowerPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hq.le hh
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hl
  have hright : (x:ℝ)^q≤(x:ℝ)^((upperPowerExponent x lo hi):ℝ) := by
    unfold upperPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hLo.le hl
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hh
  refine ⟨?_,hright.trans (rational_rpow_upper _ _ ha hb hphi hhigh)⟩
  rcases hlow with h | ⟨h,test⟩
  · exact (show (c.values.lo:ℝ)≤0 by exact_mod_cast h).trans (Real.rpow_nonneg hpos.le _)
  · exact (rational_rpow_lower _ _ ha h hplo test).trans hleft

end HlawkaSchatten.Threshold

end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem RatInterval.point_contains (a : ℚ) : (RatInterval.point a).Contains (a:ℝ) :=
  ⟨le_rfl,le_rfl⟩

private theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

private theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩

private theorem RatInterval.contains_mulNonneg {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (h₁ : 0≤a.lo) (h₂ : 0≤b.lo) :
    (a.mulNonneg b).Contains (x*y) := by
  have h₁' : (0:ℝ)≤a.lo := by exact_mod_cast h₁
  have h₂' : (0:ℝ)≤b.lo := by exact_mod_cast h₂
  simp only [RatInterval.mulNonneg,RatInterval.Contains,Rat.cast_mul]
  exact ⟨mul_le_mul ha.1 hb.1 h₂' (h₁'.trans ha.1),
    mul_le_mul ha.2 hb.2 (h₂'.trans hb.1) (h₁'.trans (ha.1.trans ha.2))⟩

private theorem RatInterval.contains_mul {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.mul b).Contains (x*y) := by
  have lo := RatInterval.contains_scale hb a.lo
  have hi := RatInterval.contains_scale hb a.hi
  simp only [RatInterval.mul,RatInterval.Contains,Rat.cast_min,Rat.cast_max] at ⊢
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (lo.1.trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans (hi.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hi.1.trans (mul_le_mul_of_nonpos_right ha.2 hy)),
      (mul_le_mul_of_nonpos_right ha.1 hy).trans (lo.2.trans (le_max_left _ _))⟩

private theorem RatInterval.contains_reciprocal {a : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : 0<a.lo) : a.reciprocal.Contains (1/x) := by
  have h₁' : (0:ℝ)<a.lo := by exact_mod_cast h₁
  simp only [RatInterval.reciprocal,RatInterval.Contains,Rat.cast_div,Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le (h₁'.trans_le ha.1) ha.2,one_div_le_one_div_of_le h₁' ha.1⟩

private theorem RatInterval.contains_divPos {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hn : 0<b.lo) :
    (a.divPos b).Contains (x/y) := by
  simpa only [RatInterval.divPos,div_eq_mul_inv,one_mul] using
    RatInterval.contains_mul ha (RatInterval.contains_reciprocal hb hn)

private theorem RatInterval.contains_of_endpoints {a b : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : b.lo≤a.lo) (h₂ : a.hi≤b.hi) : b.Contains x := by
  exact ⟨(by exact_mod_cast h₁ : (b.lo:ℝ)≤a.lo).trans ha.1,
    ha.2.trans (by exact_mod_cast h₂)⟩

private theorem RatInterval.contains_rpow_of_certificates {a exponent : RatInterval} {x q : ℝ}
    (ha : a.Contains x) (he : exponent.Contains q) (hX : 0≤a.lo) (hE : 0<exponent.lo)
    {left right : PowerIntervalCertificate}
    (hl : left.Valid a.lo exponent.lo exponent.hi) (hr : right.Valid a.hi exponent.lo exponent.hi) :
    (⟨left.values.lo,right.values.hi⟩ : RatInterval).Contains (x^q) := by
  have h0 : (0:ℝ)≤a.lo := by exact_mod_cast hX
  have h1 : (0:ℝ)<exponent.lo := by exact_mod_cast hE
  have hq : 0≤q := h1.le.trans he.1
  have hl' := PowerIntervalCertificate.sound hl hE he.1 he.2
  have hr' := PowerIntervalCertificate.sound hr hE he.1 he.2
  exact ⟨hl'.1.trans (Real.rpow_le_rpow h0 ha.1 hq),
    (Real.rpow_le_rpow (h0.trans ha.1) ha.2 hq).trans hr'.2⟩

end HlawkaSchatten.Threshold

end

section

open Set

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 2700000

private noncomputable def minorWeightAxis (p A x : ℝ) : ℝ :=
  x^(p-2)/(x^p+A)^(2-1/p)

private noncomputable def minorWeightSignal (p A x : ℝ) : ℝ :=
  (p-2)*A-(p+1)*x^p

private noncomputable def logMinorWeightAxis (p A x : ℝ) : ℝ :=
  (p-2)*Real.log x-(2-1/p)*Real.log (x^p+A)

private theorem minorWeightAxis_pos {p A x : ℝ} (hA : 0<A) (hx : 0<x) :
    0<minorWeightAxis p A x := by
  exact div_pos (Real.rpow_pos_of_pos hx _)
    (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx _) hA.le) _)

private theorem minorWeightAxis_log {p A x : ℝ} (hA : 0<A) (hx : 0<x) :
    Real.log (minorWeightAxis p A x)=logMinorWeightAxis p A x := by
  have hBase := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx p) hA.le
  rw [minorWeightAxis,Real.log_div (Real.rpow_pos_of_pos hx _).ne'
    (Real.rpow_pos_of_pos hBase _).ne',Real.log_rpow hx,Real.log_rpow hBase]
  rfl

private theorem hasDerivAt_logMinorWeightAxis {p A x : ℝ} (hp : 2<p) (hA : 0<A) (hx : 0<x) :
    HasDerivAt (logMinorWeightAxis p A) (minorWeightSignal p A x/(x*(x^p+A))) x := by
  have hp₀ : 0<p := by linarith only [hp]
  have hBase := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx p) hA.le
  have hFirst := (Real.hasDerivAt_log hx.ne').const_mul (p-2)
  have hSecond := (((Real.hasDerivAt_rpow_const (p:=p) (Or.inl hx.ne')).add_const A).log
    hBase.ne').const_mul (2-1/p)
  have formula : (p-2)*x⁻¹-(2-1/p)*(p*x^(p-1)/(x^p+A)) =
      minorWeightSignal p A x/(x*(x^p+A)) := by
    rw [minorWeightSignal,Real.rpow_sub hx p 1,Real.rpow_one]
    field_simp [hx.ne',hp₀.ne',hBase.ne']
    ring
  rw [←formula]
  exact hFirst.sub hSecond

private theorem minorWeightSignal_anti {p A : ℝ} (hp : 2<p) {x y : ℝ} (hx : 0≤x) (hxy : x≤y) :
    minorWeightSignal p A y≤minorWeightSignal p A x := by
  unfold minorWeightSignal
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx hxy (by linarith only [hp])) (by linarith only [hp])) _

private theorem minorWeightAxis_increasing_to_endpoint {p A x u : ℝ} (hp : 2<p) (hA : 0<A)
    (hx : 0≤x) (hxu : x≤u) (hSignal : 0≤minorWeightSignal p A u) :
    minorWeightAxis p A x≤minorWeightAxis p A u := by
  rcases lt_or_eq_of_le hx with hx' | h0
  · have hu := hx'.trans_le hxu
    let f := logMinorWeightAxis p A
    let f' (z : ℝ) := minorWeightSignal p A z/(z*(z^p+A))
    have hD (z : ℝ) (hz : z∈Icc x u) : HasDerivAt f (f' z) z :=
      hasDerivAt_logMinorWeightAxis hp hA (hx'.trans_le hz.1)
    have mono : MonotoneOn f (Icc x u) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc x u)
      · intro z hz
        exact (hD z hz).continuousAt.continuousWithinAt
      · intro z hz
        exact (hD z (interior_subset hz)).hasDerivWithinAt
      · intro z hz
        have hz' : z∈Icc x u := interior_subset hz
        have hz₀ := hx'.trans_le hz'.1
        have sign := hSignal.trans (minorWeightSignal_anti hp hz₀.le hz'.2)
        exact div_nonneg sign (mul_nonneg hz₀.le (add_nonneg (Real.rpow_nonneg hz₀.le _) hA.le))
    have H := mono (left_mem_Icc.mpr hxu) (right_mem_Icc.mpr hxu) hxu
    apply (Real.log_le_log_iff (minorWeightAxis_pos hA hx') (minorWeightAxis_pos hA hu)).mp
    simpa only [f,minorWeightAxis_log hA hx',minorWeightAxis_log hA hu] using H
  · have hx₀ : x=0 := h0.symm
    have hu := hx.trans hxu
    rw [hx₀,minorWeightAxis,Real.zero_rpow (by linarith only [hp] : p-2≠0),zero_div]
    exact div_nonneg (Real.rpow_nonneg hu _) (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hu _) hA.le) _)

private theorem minorWeightAxis_decreasing_from_endpoint {p A l x : ℝ} (hp : 2<p) (hA : 0<A)
    (hl : 0≤l) (hlx : l≤x) (hSignal : minorWeightSignal p A l≤0) :
    minorWeightAxis p A x≤minorWeightAxis p A l := by
  have hl' : 0<l := by
    by_contra! bad
    have eq := le_antisymm bad hl
    rw [eq,minorWeightSignal,Real.zero_rpow (by linarith only [hp] : p≠0),mul_zero,sub_zero] at hSignal
    exact (not_lt_of_ge hSignal) (mul_pos (by linarith only [hp]) hA)
  have hx := hl'.trans_le hlx
  let f := logMinorWeightAxis p A
  let f' (z : ℝ) := minorWeightSignal p A z/(z*(z^p+A))
  have hD (z : ℝ) (hz : z∈Icc l x) : HasDerivAt f (f' z) z :=
    hasDerivAt_logMinorWeightAxis hp hA (hl'.trans_le hz.1)
  have anti : AntitoneOn f (Icc l x) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc l x)
    · intro z hz
      exact (hD z hz).continuousAt.continuousWithinAt
    · intro z hz
      exact (hD z (interior_subset hz)).hasDerivWithinAt
    · intro z hz
      have hz' : z∈Icc l x := interior_subset hz
      have hz₀ := hl'.trans_le hz'.1
      have sign := (minorWeightSignal_anti hp hl'.le hz'.1).trans hSignal
      exact div_nonpos_of_nonpos_of_nonneg sign (mul_nonneg hz₀.le (add_nonneg (Real.rpow_nonneg hz₀.le _) hA.le))
  have H := anti (left_mem_Icc.mpr hlx) (right_mem_Icc.mpr hlx) hlx
  apply (Real.log_le_log_iff (minorWeightAxis_pos hA hx) (minorWeightAxis_pos hA hl')).mp
  simpa only [f,minorWeightAxis_log hA hx,minorWeightAxis_log hA hl'] using H

private theorem minorWeightAxis_min_endpoints {p A l x u : ℝ} (hp : 2<p) (hA : 0<A)
    (hl : 0≤l) (hlx : l≤x) (hxu : x≤u) :
    min (minorWeightAxis p A l) (minorWeightAxis p A u)≤minorWeightAxis p A x := by
  rcases le_total 0 (minorWeightSignal p A x) with h | h
  · exact (min_le_left _ _).trans (minorWeightAxis_increasing_to_endpoint hp hA hl hlx h)
  · exact (min_le_right _ _).trans
      (minorWeightAxis_decreasing_from_endpoint hp hA (hl.trans hlx) hxu h)


end HlawkaSchatten.MiddlePrimal

end

section

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private noncomputable def minorWeight (p x y z : ℝ) : ℝ :=
  ((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p)

private theorem minorWeight_factor {p x y z : ℝ} (hx : 0≤x) (hy : 0≤y) :
    minorWeight p x y z=y^(p-2)*minorWeightAxis p (y^p+z^p) x := by
  simp only [minorWeight,minorWeightAxis,Real.mul_rpow hx hy,add_assoc]
  ring

private theorem minorWeight_swap (p x y z : ℝ) : minorWeight p x y z=minorWeight p y x z := by
  simp only [minorWeight,mul_comm x y,add_comm (x^p) (y^p)]

/-- Increasing the magnitude of the unused coordinate decreases this Hessian weight. -/
private theorem minorWeight_unused_anti {p x y z u : ℝ} (hp : 2<p) (hx : 0≤x) (hy : 0≤y)
    (hz : 0≤z) (hzu : z≤u) (hBase : 0<x^p+y^p+z^p) :
    minorWeight p x y u≤minorWeight p x y z := by
  have hp₀ : 0<p := by linarith only [hp]
  have hexp : 0≤2-1/p := by
    have h := (div_le_iff₀ hp₀).mpr (show (1:ℝ)≤2*p by linarith only [hp])
    linarith only [h]
  unfold minorWeight
  have hMass := add_le_add (le_refl (x^p+y^p)) (Real.rpow_le_rpow hz hzu hp₀.le)
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg (mul_nonneg hx hy) _)
    (Real.rpow_pos_of_pos hBase _) (Real.rpow_le_rpow hBase.le hMass hexp)

private theorem minorWeight_x_corner {p l x u y z lower : ℝ} (hp : 2<p)
    (hl : 0≤l) (hlx : l≤x) (hxu : x≤u) (hy : 0≤y) (hz : 0<z)
    (hL : lower≤minorWeight p l y z) (hU : lower≤minorWeight p u y z) :
    lower≤minorWeight p x y z := by
  have hA : 0<y^p+z^p := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hy _) (Real.rpow_pos_of_pos hz _)
  have H := mul_le_mul_of_nonneg_left (minorWeightAxis_min_endpoints hp hA hl hlx hxu)
    (Real.rpow_nonneg hy (p-2))
  rw [mul_min_of_nonneg _ _ (Real.rpow_nonneg hy _),←minorWeight_factor (hl.trans hlx) hy,
    ←minorWeight_factor hl hy,←minorWeight_factor ((hl.trans hlx).trans hxu) hy] at H
  exact (le_min hL hU).trans H

/-- The correlated lower bound evaluates the four corners with the largest unused magnitude. -/
private theorem minorWeight_lower_corners {p x y z lx ux ly uy uz lower : ℝ}
    (hp : 2<p) (hX₀ : 0≤lx) (hXl : lx≤x) (hXu : x≤ux)
    (hY₀ : 0≤ly) (hYl : ly≤y) (hYu : y≤uy) (hZ₀ : 0≤z) (hZu : z≤uz) (hUZ : 0<uz)
    (hBase : 0<x^p+y^p+z^p)
    (hLL : lower≤minorWeight p lx ly uz) (hLU : lower≤minorWeight p lx uy uz)
    (hUL : lower≤minorWeight p ux ly uz) (hUU : lower≤minorWeight p ux uy uz) :
    lower≤minorWeight p x y z := by
  have left : lower≤minorWeight p lx y uz := by
    rw [minorWeight_swap]
    exact minorWeight_x_corner hp hY₀ hYl hYu hX₀ hUZ
      (by rwa [minorWeight_swap]) (by rwa [minorWeight_swap])
  have right : lower≤minorWeight p ux y uz := by
    rw [minorWeight_swap]
    exact minorWeight_x_corner hp hY₀ hYl hYu (hX₀.trans (hXl.trans hXu)) hUZ
      (by rwa [minorWeight_swap]) (by rwa [minorWeight_swap])
  exact (minorWeight_x_corner hp hX₀ hXl hXu (hY₀.trans hYl) hUZ left right).trans
    (minorWeight_unused_anti hp (hX₀.trans hXl) (hY₀.trans hYl) hZ₀ hZu hBase)

private theorem minorWeight_upper_active_increasing {p x y z u : ℝ}
    (hp : 2<p) (hx : 0≤x) (hy : 0≤y) (hA : 0<y^p+z^p) (hxu : x≤u)
    (hSignal : 0≤minorWeightSignal p (y^p+z^p) u) :
    minorWeight p x y z≤minorWeight p u y z := by
  rw [minorWeight_factor hx hy,minorWeight_factor (hx.trans hxu) hy]
  exact mul_le_mul_of_nonneg_left (minorWeightAxis_increasing_to_endpoint hp hA hx hxu hSignal)
    (Real.rpow_nonneg hy _)

private theorem minorWeight_upper_active_decreasing {p x y z l : ℝ}
    (hp : 2<p) (hl : 0≤l) (hy : 0≤y) (hA : 0<y^p+z^p) (hlx : l≤x)
    (hSignal : minorWeightSignal p (y^p+z^p) l≤0) :
    minorWeight p x y z≤minorWeight p l y z := by
  rw [minorWeight_factor (hl.trans hlx) hy,minorWeight_factor hl hy]
  exact mul_le_mul_of_nonneg_left (minorWeightAxis_decreasing_from_endpoint hp hA hl hlx hSignal)
    (Real.rpow_nonneg hy _)

end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private structure EndpointPowers where
  lower : ℕ × ℕ
  upper : ℕ × ℕ

private def EndpointPowers.range (e : EndpointPowers) (a : RatInterval) : RatInterval :=
  ⟨(powerIntervalFromScaled a.lo e.lower).values.lo,(powerIntervalFromScaled a.hi e.upper).values.hi⟩

private def EndpointPowers.Valid (e : EndpointPowers) (a ex : RatInterval) : Prop :=
  0≤a.lo ∧ 0<ex.lo ∧ (powerIntervalFromScaled a.lo e.lower).Valid a.lo ex.lo ex.hi ∧
    (powerIntervalFromScaled a.hi e.upper).Valid a.hi ex.lo ex.hi

private instance endpointPowersValidDecidable (e : EndpointPowers) (a ex : RatInterval) : Decidable (e.Valid a ex) := by
  unfold EndpointPowers.Valid
  infer_instance

private theorem EndpointPowers.sound {e : EndpointPowers} {a ex : RatInterval} {x q : ℝ}
    (h : e.Valid a ex) (hx : a.Contains x) (hq : ex.Contains q) :
    (e.range a).Contains (x^q) :=
  RatInterval.contains_rpow_of_certificates hx hq h.1 h.2.1 h.2.2.1 h.2.2.2

private def weightExponent (p : RatInterval) : RatInterval := p.sub (RatInterval.point 2)
private def denExponent (p : RatInterval) : RatInterval := (RatInterval.point 2).sub p.reciprocal

end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private structure MinorBoxPowers where
  firstMoment : EndpointPowers
  secondMoment : EndpointPowers
  remainingMoment : EndpointPowers
  numerator : EndpointPowers
  denominator : EndpointPowers

private def MinorBoxPowers.mass (M : MinorBoxPowers) (x y z : RatInterval) : RatInterval :=
  ((M.firstMoment.range x).add (M.secondMoment.range y)).add (M.remainingMoment.range z)

private def MinorBoxPowers.range (M : MinorBoxPowers) (x y z : RatInterval) : RatInterval :=
  (M.numerator.range (x.mulNonneg y)).divPos (M.denominator.range (M.mass x y z))

private def MinorBoxPowers.Valid (M : MinorBoxPowers) (x y z p : RatInterval) : Prop :=
  2<p.lo ∧ M.firstMoment.Valid x p ∧ M.secondMoment.Valid y p ∧ M.remainingMoment.Valid z p ∧
  M.numerator.Valid (x.mulNonneg y) (weightExponent p) ∧
  M.denominator.Valid (M.mass x y z) (denExponent p) ∧ 0<(M.denominator.range (M.mass x y z)).lo

private instance instMinorBoxPowersValid (M : MinorBoxPowers) (x y z p : RatInterval) :
    Decidable (M.Valid x y z p) := by
  unfold MinorBoxPowers.Valid
  infer_instance

private theorem MinorBoxPowers.sound {M : MinorBoxPowers} {X Y Z P : RatInterval} {p x y z : ℝ}
    (checked : M.Valid X Y Z P) (hP : P.Contains p)
    (hX : X.Contains x) (hY : Y.Contains y) (hZ : Z.Contains z) :
    (M.range X Y Z).Contains (minorWeight p x y z) := by
  obtain ⟨hP0,hM1,hM2,hM3,hN,hD,hD0⟩ := checked
  have hP' : (0:ℚ)<P.lo := (by norm_num : (0:ℚ)<2).trans hP0
  have hProd := RatInterval.contains_mulNonneg hX hY hM1.1 hM2.1
  have hWeight := RatInterval.contains_sub hP (RatInterval.point_contains (2:ℚ))
  have hNum := EndpointPowers.sound hN hProd hWeight
  have hMass := RatInterval.contains_add (RatInterval.contains_add
    (EndpointPowers.sound hM1 hX hP) (EndpointPowers.sound hM2 hY hP))
    (EndpointPowers.sound hM3 hZ hP)
  have hExp := RatInterval.contains_sub (RatInterval.point_contains (2:ℚ))
    (RatInterval.contains_reciprocal hP hP')
  have hDen := EndpointPowers.sound hD hMass hExp
  simpa only [MinorBoxPowers.range,minorWeight,Rat.cast_ofNat] using
    (RatInterval.contains_divPos hNum hDen hD0)

private theorem minorWeight_upper_active_increasing' {p x y z u : ℝ}
    (hp : 2<p) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hxu : x≤u)
    (hSignal : 0≤minorWeightSignal p (y^p+z^p) u) :
    minorWeight p x y z≤minorWeight p u y z := by
  rcases lt_or_eq_of_le hy with hy' | eq
  · exact minorWeight_upper_active_increasing hp hx hy
      (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hy' _) (Real.rpow_nonneg hz _)) hxu hSignal
  · subst y
    simp [minorWeight,Real.zero_rpow (show p-2≠0 by linarith only [hp])]

private theorem minorWeight_upper_active_decreasing' {p x y z l : ℝ}
    (hp : 2<p) (hl : 0≤l) (hy : 0≤y) (hz : 0≤z) (hlx : l≤x)
    (hSignal : minorWeightSignal p (y^p+z^p) l≤0) :
    minorWeight p x y z≤minorWeight p l y z := by
  rcases lt_or_eq_of_le hy with hy' | eq
  · exact minorWeight_upper_active_decreasing hp hl hy
      (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hy' _) (Real.rpow_nonneg hz _)) hlx hSignal
  · subst y
    simp [minorWeight,Real.zero_rpow (show p-2≠0 by linarith only [hp])]


end HlawkaSchatten.MiddlePrimal

end

section

namespace HlawkaSchatten.Threshold

private theorem RatInterval.contains_log_of_witnesses {a out : RatInterval} {x : ℝ}
    (h : a.Contains x) (wLo wHi : LogWitness) (hLo : wLo.Valid a.lo) (hHi : wHi.Valid a.hi)
    (bLo : out.lo ≤ (wLo.bounds.1:ℚ)/logScale)
    (bHi : (wHi.bounds.2:ℚ)/logScale ≤ out.hi) : out.Contains (Real.log x) := by
  have hPos : 0<x := (LogWitness.real_pos hLo).trans_le h.1
  have hlo : (out.lo:ℝ) ≤ (wLo.bounds.1:ℝ)/logScale := by exact_mod_cast bLo
  have hhi : (wHi.bounds.2:ℝ)/logScale ≤ (out.hi:ℝ) := by exact_mod_cast bHi
  exact ⟨hlo.trans ((LogWitness.sound hLo).1.trans (Real.log_le_log (LogWitness.real_pos hLo) h.1)),
    (Real.log_le_log hPos h.2).trans ((LogWitness.sound hHi).2.trans hhi)⟩

end HlawkaSchatten.Threshold

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell16Weight0Corner0 : MinorBoxPowers := ⟨⟨(5106595541597,5110930585755),(5106595541597,5110930585755)⟩,⟨(9532481656266,9533057955590),(9532481656266,9533057955590)⟩,⟨(10482347615552,10482971904591),(10482347615552,10482971904591)⟩,⟨(7668764827526,7675738944214),(7668764827526,7675738944214)⟩,⟨(47168524813194,47185866614314),(47186028750297,47203381137216)⟩⟩
private theorem minor310Cell16Weight0Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1580618141/10000000000 : ℝ)≤minorWeight p (7583/9375 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (7583/9375:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1580618141/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight0Corner0.range
    (RatInterval.point (7583/9375:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight0Corner1 : MinorBoxPowers := ⟨⟨(5106595541597,5110930585755),(5106595541597,5110930585755)⟩,⟨(10482347615552,10482971904591),(10482347615552,10482971904591)⟩,⟨(10482347615552,10482971904591),(10482347615552,10482971904591)⟩,⟨(7942262555905,7948531443930),(7942262555905,7948531443930)⟩,⟨(50210501230045,50229705358721),(50228610777528,50247826126612)⟩⟩
private theorem minor310Cell16Weight0Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1580618141/10000000000 : ℝ)≤minorWeight p (7583/9375 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (7583/9375:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1580618141/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight0Corner1.range
    (RatInterval.point (7583/9375:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight0Corner2 : MinorBoxPowers := ⟨⟨(6160089533887,6163859026470),(6160089533887,6163859026470)⟩,⟨(9532481656266,9533057955590),(9532481656266,9533057955590)⟩,⟨(10482347615552,10482971904591),(10482347615552,10482971904591)⟩,⟨(8217827412449,8223353203634),(8217827412449,8223353203634)⟩,⟨(50547033484814,50566446376324),(50563196773571,50582619705139)⟩⟩
private theorem minor310Cell16Weight0Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1580618141/10000000000 : ℝ)≤minorWeight p (16091/18750 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (16091/18750:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1580618141/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight0Corner2.range
    (RatInterval.point (16091/18750:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight0Corner3 : MinorBoxPowers := ⟨⟨(6160089533887,6163859026470),(6160089533887,6163859026470)⟩,⟨(10482347615552,10482971904591),(10482347615552,10482971904591)⟩,⟨(10482347615552,10482971904591),(10482347615552,10482971904591)⟩,⟨(8510906830070,8515607681381),(8510906830070,8515607681381)⟩,⟨(53674096679761,53695474350602),(53690818764938,53712207060946)⟩⟩
private theorem minor310Cell16Weight0Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1580618141/10000000000 : ℝ)≤minorWeight p (16091/18750 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (16091/18750:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1580618141/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight0Corner3.range
    (RatInterval.point (16091/18750:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight0 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(7583/9375:ℚ), (16091/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1580618141/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight0Corner0Sound p hp) (minor310Cell16Weight0Corner1Sound p hp) (minor310Cell16Weight0Corner2Sound p hp) (minor310Cell16Weight0Corner3Sound p hp)


private def minor310Cell16Weight1Corner0 : MinorBoxPowers := ⟨⟨(9532481656266,9533057955590),(9532481656266,9533057955590)⟩,⟨(9532481656266,9533057955590),(9532481656266,9533057955590)⟩,⟨(6160089533887,6163859026470),(6160089533887,6163859026470)⟩,⟨(9653105094744,9654272313582),(9653105094744,9654272313582)⟩,⟨(47496638970139,47514179459335),(47512246607731,47529796561484)⟩⟩
private theorem minor310Cell16Weight1Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1927435919/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (16091/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (16091/18750:ℚ))
  have h0 : (((1927435919/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (16091/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight1Corner1 : MinorBoxPowers := ⟨⟨(9532481656266,9533057955590),(9532481656266,9533057955590)⟩,⟨(10482347615552,10482971904591),(10482347615552,10482971904591)⟩,⟨(6160089533887,6163859026470),(6160089533887,6163859026470)⟩,⟨(9997372049671,9997381048325),(9997372049671,9997381048325)⟩,⟨(50547033484814,50566446376324),(50563196773571,50582619705139)⟩⟩
private theorem minor310Cell16Weight1Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1927435919/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (16091/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (16091/18750:ℚ))
  have h0 : (((1927435919/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (16091/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight1Corner2 : MinorBoxPowers := ⟨⟨(10482347615552,10482971904591),(10482347615552,10482971904591)⟩,⟨(9532481656266,9533057955590),(9532481656266,9533057955590)⟩,⟨(6160089533887,6163859026470),(6160089533887,6163859026470)⟩,⟨(9997372049671,9997381048325),(9997372049671,9997381048325)⟩,⟨(50547033484814,50566446376324),(50563196773571,50582619705139)⟩⟩
private theorem minor310Cell16Weight1Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1927435919/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (16091/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (16091/18750:ℚ))
  have h0 : (((1927435919/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (16091/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight1Corner3 : MinorBoxPowers := ⟨⟨(10482347615552,10482971904591),(10482347615552,10482971904591)⟩,⟨(10482347615552,10482971904591),(10482347615552,10482971904591)⟩,⟨(6160089533887,6163859026470),(6160089533887,6163859026470)⟩,⟨(10352683721669,10353916891881),(10352683721669,10353916891881)⟩,⟨(53674096679761,53695474350602),(53690818764938,53712207060946)⟩⟩
private theorem minor310Cell16Weight1Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1927435919/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (16091/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (16091/18750:ℚ))
  have h0 : (((1927435919/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (16091/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight1 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(7583/9375:ℚ), (16091/18750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1927435919/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(7583/9375:ℚ), (16091/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight1Corner0Sound p hp) (minor310Cell16Weight1Corner1Sound p hp) (minor310Cell16Weight1Corner2Sound p hp) (minor310Cell16Weight1Corner3Sound p hp)


private theorem minor310Cell16Weight2First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(9511/75000:ℚ), (15461/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (15461/75000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (15461/75000 : ℝ)
  have h2 : (⟨(15461/75000:ℚ), (15461/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (15461/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(900962009/625000000000:ℚ), (4226042727/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9511/75000:ℚ) (14415392144,14534958680)) (right:=powerIntervalFromScaled (15461/75000:ℚ) (67190917509,67616683632)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(10680735311729/1250000000000:ℚ), (17135587546349/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (85445882493832,85677937731745)) (right:=powerIntervalFromScaled (197/100:ℚ) (85445882493832,85677937731745)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10682537235747/1250000000000:ℚ), (85745554415377/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(24868946684819/2500000000000:ℚ), (100150807557161/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(67190917509/10000000000000:ℚ), (4226042727/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15461/75000:ℚ) (67190917509,67616683632)) (right:=powerIntervalFromScaled (15461/75000:ℚ) (67190917509,67616683632)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(279782980507/10000000000000:ℚ), (281826337379/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(99193960401897/10000000000000:ℚ), (49935512288327/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (99193960401897/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight2Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((15461/75000 : ℝ)^p+(197/100 : ℝ)^p) (15461/75000 : ℝ) := by
  let v0 : ℝ := (15461/75000 : ℝ)
  have h0 : (⟨(15461/75000:ℚ), (15461/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (15461/75000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(67190917509/10000000000000:ℚ), (4226042727/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15461/75000:ℚ) (67190917509,67616683632)) (right:=powerIntervalFromScaled (15461/75000:ℚ) (67190917509,67616683632)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(10680735311729/1250000000000:ℚ), (17135587546349/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (85445882493832,85677937731745)) (right:=powerIntervalFromScaled (197/100:ℚ) (85445882493832,85677937731745)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(85513073411341/10000000000000:ℚ), (85745554415377/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(248843043627/25000000000:ℚ), (100150807557161/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(279782980507/10000000000000:ℚ), (281826337379/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(99255391113421/10000000000000:ℚ), (49935512288327/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (99255391113421/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell16Weight2Data : MinorBoxPowers := ⟨⟨(67190917509,67616683632),(67190917509,67616683632)⟩,⟨(67190917509,67616683632),(67190917509,67616683632)⟩,⟨(85445882493832,85677937731745),(85445882493832,85677937731745)⟩,⟨(249986108494,253164301102),(249986108494,253164301102)⟩,⟨(371591112311498,371909602002274),(373295645388121,373616001240878)⟩⟩

private theorem minor310Cell16Weight2 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(9511/75000:ℚ), (15461/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(9511/75000:ℚ), (15461/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(6812981/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(9511/75000:ℚ), (15461/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(9511/75000:ℚ), (15461/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight2First p hp y hy)
  have boundY : minorWeight p (15461/75000 : ℝ) y (197/100 : ℝ)≤minorWeight p (15461/75000 : ℝ) (15461/75000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (15461/75000 : ℝ) y,minorWeight_swap p (15461/75000 : ℝ) (15461/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(15461/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell16Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (15461/75000:ℚ)) (RatInterval.point_contains (15461/75000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell16Weight2Data.range (RatInterval.point (15461/75000:ℚ)) (RatInterval.point (15461/75000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((6812981/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell16Weight3First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(9511/75000 : ℝ)^p) (15461/75000 : ℝ) := by
  let v0 : ℝ := (9511/75000 : ℝ)
  have h0 : (⟨(9511/75000:ℚ), (9511/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9511/75000:ℚ)
  let v2 : ℝ := (15461/75000 : ℝ)
  have h2 : (⟨(15461/75000:ℚ), (15461/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (15461/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(10680735311729/1250000000000:ℚ), (47110471673159/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (85445882493832,85677937731745)) (right:=powerIntervalFromScaled (203/100:ℚ) (93954473663197,94220943346318)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(900962009/625000000000:ℚ), (363373967/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9511/75000:ℚ) (14415392144,14534958680)) (right:=powerIntervalFromScaled (9511/75000:ℚ) (14415392144,14534958680)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10682537235747/1250000000000:ℚ), (47117739152499/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(24868946684819/2500000000000:ℚ), (55033519330119/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(67190917509/10000000000000:ℚ), (4226042727/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15461/75000:ℚ) (67190917509,67616683632)) (right:=powerIntervalFromScaled (15461/75000:ℚ) (67190917509,67616683632)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(279782980507/10000000000000:ℚ), (281826337379/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(99193960401897/10000000000000:ℚ), (109787255679731/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (99193960401897/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight3Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((15461/75000 : ℝ)^p+(9511/75000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (15461/75000 : ℝ)
  have h0 : (⟨(15461/75000:ℚ), (15461/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (15461/75000:ℚ)
  let v2 : ℝ := (9511/75000 : ℝ)
  have h2 : (⟨(9511/75000:ℚ), (9511/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9511/75000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(67190917509/10000000000000:ℚ), (4226042727/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15461/75000:ℚ) (67190917509,67616683632)) (right:=powerIntervalFromScaled (15461/75000:ℚ) (67190917509,67616683632)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(900962009/625000000000:ℚ), (363373967/250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9511/75000:ℚ) (14415392144,14534958680)) (right:=powerIntervalFromScaled (9511/75000:ℚ) (14415392144,14534958680)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(81606309653/10000000000000:ℚ), (10268955289/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(23747436109/2500000000000:ℚ), (95953118221/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(10680735311729/1250000000000:ℚ), (17135587546349/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (85445882493832,85677937731745)) (right:=powerIntervalFromScaled (197/100:ℚ) (85445882493832,85677937731745)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(88949163676079/2500000000000:ℚ), (178552822232957/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-178505327360739/5000000000000:ℚ), (-71140140317219/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-71140140317219/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell16Weight3Data : MinorBoxPowers := ⟨⟨(67190917509,67616683632),(67190917509,67616683632)⟩,⟨(85445882493832,85677937731745),(85445882493832,85677937731745)⟩,⟨(14415392144,14534958680),(14415392144,14534958680)⟩,⟨(3490555037449,3503159569698),(3490555037449,3503159569698)⟩,⟨(371205313932593,371523381499568),(372906886924300,373226816992512)⟩⟩

private theorem minor310Cell16Weight3 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(9511/75000:ℚ), (15461/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(9511/75000:ℚ), (15461/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(9511/75000 : ℝ)^p) : minorWeight p x y z≤(1179657/125000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(9511/75000:ℚ), (15461/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(9511/75000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight3First p hp y hy)
  have boundY : minorWeight p (15461/75000 : ℝ) y (9511/75000 : ℝ)≤minorWeight p (15461/75000 : ℝ) (197/100 : ℝ) (9511/75000 : ℝ) := by
    rw [minorWeight_swap p (15461/75000 : ℝ) y,minorWeight_swap p (15461/75000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(15461/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell16Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (15461/75000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (9511/75000:ℚ))
  have exactUpper : ((minor310Cell16Weight3Data.range (RatInterval.point (15461/75000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (9511/75000:ℚ))).hi:ℝ)≤
      (((1179657/125000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell16Weight4Corner0 : MinorBoxPowers := ⟨⟨(13984432979303,13990363206094),(13984432979303,13990363206094)⟩,⟨(13984432979303,13990363206094),(13984432979303,13990363206094)⟩,⟨(18816264477673,18831307716966),(18816264477673,18831307716966)⟩,⟨(12798592509851,12809449531943),(12798592509851,12809449531943)⟩,⟨(134407757441775,134490543419621),(134537936617985,134620833661025)⟩⟩
private theorem minor310Cell16Weight4Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (861720291/10000000000 : ℝ)≤minorWeight p (41693/37500 : ℝ) (41693/37500 : ℝ) (45793/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41693/37500:ℚ))
    (RatInterval.point_contains (41693/37500:ℚ)) (RatInterval.point_contains (45793/37500:ℚ))
  have h0 : (((861720291/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight4Corner0.range
    (RatInterval.point (41693/37500:ℚ)) (RatInterval.point (41693/37500:ℚ))
    (RatInterval.point (45793/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight4Corner1 : MinorBoxPowers := ⟨⟨(13984432979303,13990363206094),(13984432979303,13990363206094)⟩,⟨(18816264477673,18831307716966),(18816264477673,18831307716966)⟩,⟨(18816264477673,18831307716966),(18816264477673,18831307716966)⟩,⟨(14275090102132,14292561082643),(14275090102132,14292561082643)⟩,⟨(158599866765621,158703777919187),(158786266682240,158890344188796)⟩⟩
private theorem minor310Cell16Weight4Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (861720291/10000000000 : ℝ)≤minorWeight p (41693/37500 : ℝ) (45793/37500 : ℝ) (45793/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41693/37500:ℚ))
    (RatInterval.point_contains (45793/37500:ℚ)) (RatInterval.point_contains (45793/37500:ℚ))
  have h0 : (((861720291/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight4Corner1.range
    (RatInterval.point (41693/37500:ℚ)) (RatInterval.point (45793/37500:ℚ))
    (RatInterval.point (45793/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight4Corner2 : MinorBoxPowers := ⟨⟨(18816264477673,18831307716966),(18816264477673,18831307716966)⟩,⟨(13984432979303,13990363206094),(13984432979303,13990363206094)⟩,⟨(18816264477673,18831307716966),(18816264477673,18831307716966)⟩,⟨(14275090102132,14292561082643),(14275090102132,14292561082643)⟩,⟨(158599866765621,158703777919187),(158786266682240,158890344188796)⟩⟩
private theorem minor310Cell16Weight4Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (861720291/10000000000 : ℝ)≤minorWeight p (45793/37500 : ℝ) (41693/37500 : ℝ) (45793/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (45793/37500:ℚ))
    (RatInterval.point_contains (41693/37500:ℚ)) (RatInterval.point_contains (45793/37500:ℚ))
  have h0 : (((861720291/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight4Corner2.range
    (RatInterval.point (45793/37500:ℚ)) (RatInterval.point (41693/37500:ℚ))
    (RatInterval.point (45793/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight4Corner3 : MinorBoxPowers := ⟨⟨(18816264477673,18831307716966),(18816264477673,18831307716966)⟩,⟨(18816264477673,18831307716966),(18816264477673,18831307716966)⟩,⟨(18816264477673,18831307716966),(18816264477673,18831307716966)⟩,⟨(15921922451016,15947391165534),(15921922451016,15947391165534)⟩,⟨(184393089927846,184520489220560),(184641402694262,184769032474412)⟩⟩
private theorem minor310Cell16Weight4Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (861720291/10000000000 : ℝ)≤minorWeight p (45793/37500 : ℝ) (45793/37500 : ℝ) (45793/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (45793/37500:ℚ))
    (RatInterval.point_contains (45793/37500:ℚ)) (RatInterval.point_contains (45793/37500:ℚ))
  have h0 : (((861720291/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight4Corner3.range
    (RatInterval.point (45793/37500:ℚ)) (RatInterval.point (45793/37500:ℚ))
    (RatInterval.point (45793/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight4 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41693/37500:ℚ), (45793/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41693/37500:ℚ), (45793/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41693/37500:ℚ), (45793/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (861720291/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41693/37500:ℚ), (45793/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight4Corner0Sound p hp) (minor310Cell16Weight4Corner1Sound p hp) (minor310Cell16Weight4Corner2Sound p hp) (minor310Cell16Weight4Corner3Sound p hp)


private def minor310Cell16Weight5Corner0 : MinorBoxPowers := ⟨⟨(4780635259433,4785092088835),(4780635259433,4785092088835)⟩,⟨(9080146471289,9081252834950),(9080146471289,9081252834950)⟩,⟨(10980370111346,10981668454457),(10980370111346,10981668454457)⟩,⟨(7351567326547,7359317532863),(7351567326547,7359317532863)⟩,⟨(46285739916912,46302549849110),(46307270986245,46324093843500)⟩⟩
private theorem minor310Cell16Weight5Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (23492401/156250000 : ℝ)≤minorWeight p (29707/37500 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (29707/37500:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((23492401/156250000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight5Corner0.range
    (RatInterval.point (29707/37500:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight5Corner1 : MinorBoxPowers := ⟨⟨(4780635259433,4785092088835),(4780635259433,4785092088835)⟩,⟨(10980370111346,10981668454457),(10980370111346,10981668454457)⟩,⟨(10980370111346,10981668454457),(10980370111346,10981668454457)⟩,⟨(7885412768037,7891830932199),(7885412768037,7891830932199)⟩,⟨(52402699402765,52423272877432),(52425977231159,52446565364536)⟩⟩
private theorem minor310Cell16Weight5Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (23492401/156250000 : ℝ)≤minorWeight p (29707/37500 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (29707/37500:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((23492401/156250000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight5Corner1.range
    (RatInterval.point (29707/37500:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight5Corner2 : MinorBoxPowers := ⟨⟨(6547128650130,6550630965449),(6547128650130,6550630965449)⟩,⟨(9080146471289,9081252834950),(9080146471289,9081252834950)⟩,⟨(10980370111346,10981668454457),(10980370111346,10981668454457)⟩,⟨(8255241043217,8260663486440),(8255241043217,8260663486440)⟩,⟨(51962161204255,51982457723027),(51981588397952,52001897111527)⟩⟩
private theorem minor310Cell16Weight5Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (23492401/156250000 : ℝ)≤minorWeight p (32807/37500 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (32807/37500:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((23492401/156250000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight5Corner2.range
    (RatInterval.point (32807/37500:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight5Corner3 : MinorBoxPowers := ⟨⟨(6547128650130,6550630965449),(6547128650130,6550630965449)⟩,⟨(10980370111346,10981668454457),(10980370111346,10981668454457)⟩,⟨(10980370111346,10981668454457),(10980370111346,10981668454457)⟩,⟨(8854708150511,8858397444011),(8854708150511,8858397444011)⟩,⟨(58362694658866,58387098483864),(58383722216853,58408139820411)⟩⟩
private theorem minor310Cell16Weight5Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (23492401/156250000 : ℝ)≤minorWeight p (32807/37500 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (32807/37500:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((23492401/156250000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight5Corner3.range
    (RatInterval.point (32807/37500:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight5 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(29707/37500:ℚ), (32807/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (23492401/156250000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight5Corner0Sound p hp) (minor310Cell16Weight5Corner1Sound p hp) (minor310Cell16Weight5Corner2Sound p hp) (minor310Cell16Weight5Corner3Sound p hp)


private def minor310Cell16Weight6Corner0 : MinorBoxPowers := ⟨⟨(9080146471289,9081252834950),(9080146471289,9081252834950)⟩,⟨(9080146471289,9081252834950),(9080146471289,9081252834950)⟩,⟨(6547128650130,6550630965449),(6547128650130,6550630965449)⟩,⟨(9313196606677,9315466263899),(9313196606677,9315466263899)⟩,⟨(45866915340225,45883474326664),(45884782424068,45901352097410)⟩⟩
private theorem minor310Cell16Weight6Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (366810433/2000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (32807/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (32807/37500:ℚ))
  have h0 : (((366810433/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (32807/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight6Corner1 : MinorBoxPowers := ⟨⟨(9080146471289,9081252834950),(9080146471289,9081252834950)⟩,⟨(10980370111346,10981668454457),(10980370111346,10981668454457)⟩,⟨(6547128650130,6550630965449),(6547128650130,6550630965449)⟩,⟨(9989488794904,9989524773324),(9989488794904,9989524773324)⟩,⟨(51962161204255,51982457723027),(51981588397952,52001897111527)⟩⟩
private theorem minor310Cell16Weight6Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (366810433/2000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (32807/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (32807/37500:ℚ))
  have h0 : (((366810433/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (32807/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight6Corner2 : MinorBoxPowers := ⟨⟨(10980370111346,10981668454457),(10980370111346,10981668454457)⟩,⟨(9080146471289,9081252834950),(9080146471289,9081252834950)⟩,⟨(6547128650130,6550630965449),(6547128650130,6550630965449)⟩,⟨(9989488794904,9989524773324),(9989488794904,9989524773324)⟩,⟨(51962161204255,51982457723027),(51981588397952,52001897111527)⟩⟩
private theorem minor310Cell16Weight6Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (366810433/2000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (32807/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (32807/37500:ℚ))
  have h0 : (((366810433/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (32807/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight6Corner3 : MinorBoxPowers := ⟨⟨(10980370111346,10981668454457),(10980370111346,10981668454457)⟩,⟨(10980370111346,10981668454457),(10980370111346,10981668454457)⟩,⟨(6547128650130,6550630965449),(6547128650130,6550630965449)⟩,⟨(10712357532071,10714890987268),(10712357532071,10714890987268)⟩,⟨(58362694658866,58387098483864),(58383722216853,58408139820411)⟩⟩
private theorem minor310Cell16Weight6Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (366810433/2000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (32807/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (32807/37500:ℚ))
  have h0 : (((366810433/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (32807/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight6 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(29707/37500:ℚ), (32807/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (366810433/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(29707/37500:ℚ), (32807/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight6Corner0Sound p hp) (minor310Cell16Weight6Corner1Sound p hp) (minor310Cell16Weight6Corner2Sound p hp) (minor310Cell16Weight6Corner3Sound p hp)


private theorem minor310Cell16Weight7First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(892/9375:ℚ), (4459/18750:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (4459/18750 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (4459/18750 : ℝ)
  have h2 : (⟨(4459/18750:ℚ), (4459/18750:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4459/18750:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1160328209/2000000000000:ℚ), (106270160797/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (892/9375:ℚ) (5801641045,5856488311)) (right:=powerIntervalFromScaled (4459/18750:ℚ) (105661380966,106270160797)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(81396301821171/10000000000000:ℚ), (40806174720033/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (81396301821171,81612349440066)) (right:=powerIntervalFromScaled (97/50:ℚ) (81396301821171,81612349440066)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10175262932777/1250000000000:ℚ), (81718619600863/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(94752048430019/10000000000000:ℚ), (5965459230863/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(52830690483/5000000000000:ℚ), (106270160797/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4459/18750:ℚ) (105661380966,106270160797)) (right:=powerIntervalFromScaled (4459/18750:ℚ) (105661380966,106270160797)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(219986995171/5000000000000:ℚ), (221467015101/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(94309114399817/10000000000000:ℚ), (47503686851733/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (94309114399817/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight7Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((4459/18750 : ℝ)^p+(97/50 : ℝ)^p) (4459/18750 : ℝ) := by
  let v0 : ℝ := (4459/18750 : ℝ)
  have h0 : (⟨(4459/18750:ℚ), (4459/18750:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4459/18750:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(52830690483/5000000000000:ℚ), (106270160797/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4459/18750:ℚ) (105661380966,106270160797)) (right:=powerIntervalFromScaled (4459/18750:ℚ) (105661380966,106270160797)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(81396301821171/10000000000000:ℚ), (40806174720033/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (81396301821171,81612349440066)) (right:=powerIntervalFromScaled (97/50:ℚ) (81396301821171,81612349440066)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(81501963202137/10000000000000:ℚ), (81718619600863/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(94868285167287/10000000000000:ℚ), (5965459230863/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(219986995171/5000000000000:ℚ), (221467015101/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(18885070227417/2000000000000:ℚ), (47503686851733/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (18885070227417/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell16Weight7Data : MinorBoxPowers := ⟨⟨(105661380966,106270160797),(105661380966,106270160797)⟩,⟨(105661380966,106270160797),(105661380966,106270160797)⟩,⟨(81396301821171,81612349440066),(81396301821171,81612349440066)⟩,⟨(349050097671,353083866920),(349050097671,353083866920)⟩,⟨(343007680605429,343295159789600),(344546848811441,344835983867332)⟩⟩

private theorem minor310Cell16Weight7 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(892/9375:ℚ), (4459/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(892/9375:ℚ), (4459/18750:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(4021/3906250 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(892/9375:ℚ), (4459/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(892/9375:ℚ), (4459/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight7First p hp y hy)
  have boundY : minorWeight p (4459/18750 : ℝ) y (97/50 : ℝ)≤minorWeight p (4459/18750 : ℝ) (4459/18750 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (4459/18750 : ℝ) y,minorWeight_swap p (4459/18750 : ℝ) (4459/18750 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(4459/18750 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell16Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (4459/18750:ℚ)) (RatInterval.point_contains (4459/18750:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell16Weight7Data.range (RatInterval.point (4459/18750:ℚ)) (RatInterval.point (4459/18750:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((4021/3906250:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell16Weight8First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(892/9375 : ℝ)^p) (4459/18750 : ℝ) := by
  let v0 : ℝ := (892/9375 : ℝ)
  have h0 : (⟨(892/9375:ℚ), (892/9375:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (892/9375:ℚ)
  let v2 : ℝ := (4459/18750 : ℝ)
  have h2 : (⟨(4459/18750:ℚ), (4459/18750:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4459/18750:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(81396301821171/10000000000000:ℚ), (49351613774827/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (81396301821171,81612349440066)) (right:=powerIntervalFromScaled (103/50:ℚ) (98418305924910,98703227549654)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1160328209/2000000000000:ℚ), (5856488311/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (892/9375:ℚ) (5801641045,5856488311)) (right:=powerIntervalFromScaled (892/9375:ℚ) (5801641045,5856488311)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10175262932777/1250000000000:ℚ), (19741816807593/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(94752048430019/10000000000000:ℚ), (14411526269543/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(52830690483/5000000000000:ℚ), (106270160797/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4459/18750:ℚ) (105661380966,106270160797)) (right:=powerIntervalFromScaled (4459/18750:ℚ) (105661380966,106270160797)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(219986995171/5000000000000:ℚ), (221467015101/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(94309114399817/10000000000000:ℚ), (57426118083001/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (94309114399817/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight8Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((4459/18750 : ℝ)^p+(892/9375 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (4459/18750 : ℝ)
  have h0 : (⟨(4459/18750:ℚ), (4459/18750:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4459/18750:ℚ)
  let v2 : ℝ := (892/9375 : ℝ)
  have h2 : (⟨(892/9375:ℚ), (892/9375:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (892/9375:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(52830690483/5000000000000:ℚ), (106270160797/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4459/18750:ℚ) (105661380966,106270160797)) (right:=powerIntervalFromScaled (4459/18750:ℚ) (105661380966,106270160797)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(1160328209/2000000000000:ℚ), (5856488311/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (892/9375:ℚ) (5801641045,5856488311)) (right:=powerIntervalFromScaled (892/9375:ℚ) (5801641045,5856488311)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(111463022011/10000000000000:ℚ), (28031662277/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(6487147881/500000000000:ℚ), (130963926159/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(81396301821171/10000000000000:ℚ), (40806174720033/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (81396301821171,81612349440066)) (right:=powerIntervalFromScaled (97/50:ℚ) (81396301821171,81612349440066)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(84733550195839/2500000000000:ℚ), (85040068116549/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-10625954047143/312500000000:ℚ), (-338803236857197/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-338803236857197/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell16Weight8Data : MinorBoxPowers := ⟨⟨(105661380966,106270160797),(105661380966,106270160797)⟩,⟨(81396301821171,81612349440066),(81396301821171,81612349440066)⟩,⟨(5801641045,5856488311),(5801641045,5856488311)⟩,⟨(4051317709931,4063873219061),(4051317709931,4063873219061)⟩,⟨(342301184966749,342587904635256),(343835141991208,344123511173733)⟩⟩

private theorem minor310Cell16Weight8 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(892/9375:ℚ), (4459/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(892/9375:ℚ), (4459/18750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(892/9375 : ℝ)^p) : minorWeight p x y z≤(118722149/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(892/9375:ℚ), (4459/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(892/9375 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight8First p hp y hy)
  have boundY : minorWeight p (4459/18750 : ℝ) y (892/9375 : ℝ)≤minorWeight p (4459/18750 : ℝ) (97/50 : ℝ) (892/9375 : ℝ) := by
    rw [minorWeight_swap p (4459/18750 : ℝ) y,minorWeight_swap p (4459/18750 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(4459/18750 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell16Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (4459/18750:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (892/9375:ℚ))
  have exactUpper : ((minor310Cell16Weight8Data.range (RatInterval.point (4459/18750:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (892/9375:ℚ))).hi:ℝ)≤
      (((118722149/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell16Weight9Corner0 : MinorBoxPowers := ⟨⟨(12210216976641,12213299835274),(12210216976641,12213299835274)⟩,⟨(12210216976641,12213299835274),(12210216976641,12213299835274)⟩,⟨(21186880457125,21207000051354),(21186880457125,21207000051354)⟩,⟨(11582681452845,11588531025764),(11582681452845,11588531025764)⟩,⟨(128758953394213,128836949177504),(128883941702556,128962042849542)⟩⟩
private theorem minor310Cell16Weight9Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (153958459/2000000000 : ℝ)≤minorWeight p (39943/37500 : ℝ) (39943/37500 : ℝ) (47543/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (39943/37500:ℚ))
    (RatInterval.point_contains (39943/37500:ℚ)) (RatInterval.point_contains (47543/37500:ℚ))
  have h0 : (((153958459/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight9Corner0.range
    (RatInterval.point (39943/37500:ℚ)) (RatInterval.point (39943/37500:ℚ))
    (RatInterval.point (47543/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight9Corner1 : MinorBoxPowers := ⟨⟨(12210216976641,12213299835274),(12210216976641,12213299835274)⟩,⟨(21186880457125,21207000051354),(21186880457125,21207000051354)⟩,⟨(21186880457125,21207000051354),(21186880457125,21207000051354)⟩,⟨(14186032247523,14203088777809),(14186032247523,14203088777809)⟩,⟨(174251597082953,174369651915880),(174484548922738,174602816858809)⟩⟩
private theorem minor310Cell16Weight9Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (153958459/2000000000 : ℝ)≤minorWeight p (39943/37500 : ℝ) (47543/37500 : ℝ) (47543/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (39943/37500:ℚ))
    (RatInterval.point_contains (47543/37500:ℚ)) (RatInterval.point_contains (47543/37500:ℚ))
  have h0 : (((153958459/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight9Corner1.range
    (RatInterval.point (39943/37500:ℚ)) (RatInterval.point (47543/37500:ℚ))
    (RatInterval.point (47543/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight9Corner2 : MinorBoxPowers := ⟨⟨(21186880457125,21207000051354),(21186880457125,21207000051354)⟩,⟨(12210216976641,12213299835274),(12210216976641,12213299835274)⟩,⟨(21186880457125,21207000051354),(21186880457125,21207000051354)⟩,⟨(14186032247523,14203088777809),(14186032247523,14203088777809)⟩,⟨(174251597082953,174369651915880),(174484548922738,174602816858809)⟩⟩
private theorem minor310Cell16Weight9Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (153958459/2000000000 : ℝ)≤minorWeight p (47543/37500 : ℝ) (39943/37500 : ℝ) (47543/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (47543/37500:ℚ))
    (RatInterval.point_contains (39943/37500:ℚ)) (RatInterval.point_contains (47543/37500:ℚ))
  have h0 : (((153958459/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight9Corner2.range
    (RatInterval.point (47543/37500:ℚ)) (RatInterval.point (39943/37500:ℚ))
    (RatInterval.point (47543/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight9Corner3 : MinorBoxPowers := ⟨⟨(21186880457125,21207000051354),(21186880457125,21207000051354)⟩,⟨(21186880457125,21207000051354),(21186880457125,21207000051354)⟩,⟨(21186880457125,21207000051354),(21186880457125,21207000051354)⟩,⟨(17374518305372,17407532532108),(17374518305372,17407532532108)⟩,⟨(225177177016176,225343424863429),(225537378345407,225703977620182)⟩⟩
private theorem minor310Cell16Weight9Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (153958459/2000000000 : ℝ)≤minorWeight p (47543/37500 : ℝ) (47543/37500 : ℝ) (47543/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (47543/37500:ℚ))
    (RatInterval.point_contains (47543/37500:ℚ)) (RatInterval.point_contains (47543/37500:ℚ))
  have h0 : (((153958459/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight9Corner3.range
    (RatInterval.point (47543/37500:ℚ)) (RatInterval.point (47543/37500:ℚ))
    (RatInterval.point (47543/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight9 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(39943/37500:ℚ), (47543/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(39943/37500:ℚ), (47543/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(39943/37500:ℚ), (47543/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (153958459/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(39943/37500:ℚ), (47543/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight9Corner0Sound p hp) (minor310Cell16Weight9Corner1Sound p hp) (minor310Cell16Weight9Corner2Sound p hp) (minor310Cell16Weight9Corner3Sound p hp)


private def minor310Cell16Weight10Corner0 : MinorBoxPowers := ⟨⟨(4469208659042,4473755646377),(4469208659042,4473755646377)⟩,⟨(8642724733917,8644316660857),(8642724733917,8644316660857)⟩,⟨(11494337450024,11496361407937),(11494337450024,11496361407937)⟩,⟨(7041879104331,7050341917360),(7041879104331,7050341917360)⟩,⟨(45551153061220,45567523452534),(45576602228542,45592987800682)⟩⟩
private theorem minor310Cell16Weight10Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (11144679/78125000 : ℝ)≤minorWeight p (4847/6250 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (4847/6250:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((11144679/78125000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight10Corner0.range
    (RatInterval.point (4847/6250:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight10Corner1 : MinorBoxPowers := ⟨⟨(4469208659042,4473755646377),(4469208659042,4473755646377)⟩,⟨(11494337450024,11496361407937),(11494337450024,11496361407937)⟩,⟨(11494337450024,11496361407937),(11494337450024,11496361407937)⟩,⟨(7822984216456,7829564692308),(7822984216456,7829564692308)⟩,⟨(54788691204993,54810779770455),(54817573990907,54839681049920)⟩⟩
private theorem minor310Cell16Weight10Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (11144679/78125000 : ℝ)≤minorWeight p (4847/6250 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (4847/6250:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((11144679/78125000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight10Corner1.range
    (RatInterval.point (4847/6250:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight10Corner2 : MinorBoxPowers := ⟨⟨(6950487944723,6953681104049),(6950487944723,6953681104049)⟩,⟨(8642724733917,8644316660857),(8642724733917,8644316660857)⟩,⟨(11494337450024,11496361407937),(11494337450024,11496361407937)⟩,⟨(8286994519071,8292328795016),(8286994519071,8292328795016)⟩,⟨(53550083069001,53571381980511),(53572752553501,53594065857005)⟩⟩
private theorem minor310Cell16Weight10Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (11144679/78125000 : ℝ)≤minorWeight p (2786/3125 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (2786/3125:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((11144679/78125000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight10Corner2.range
    (RatInterval.point (2786/3125:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight10Corner3 : MinorBoxPowers := ⟨⟨(6950487944723,6953681104049),(6950487944723,6953681104049)⟩,⟨(11494337450024,11496361407937),(11494337450024,11496361407937)⟩,⟨(11494337450024,11496361407937),(11494337450024,11496361407937)⟩,⟨(9206211348428,9208819304295),(9206211348428,9208819304295)⟩,⟨(63381291377352,63409033245045),(63407107329362,63434866618420)⟩⟩
private theorem minor310Cell16Weight10Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (11144679/78125000 : ℝ)≤minorWeight p (2786/3125 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (2786/3125:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((11144679/78125000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight10Corner3.range
    (RatInterval.point (2786/3125:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight10 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4847/6250:ℚ), (2786/3125:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (11144679/78125000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight10Corner0Sound p hp) (minor310Cell16Weight10Corner1Sound p hp) (minor310Cell16Weight10Corner2Sound p hp) (minor310Cell16Weight10Corner3Sound p hp)


private def minor310Cell16Weight11Corner0 : MinorBoxPowers := ⟨⟨(8642724733917,8644316660857),(8642724733917,8644316660857)⟩,⟨(8642724733917,8644316660857),(8642724733917,8644316660857)⟩,⟨(6950487944723,6953681104049),(6950487944723,6953681104049)⟩,⟨(8980238604827,8983547098570),(8980238604827,8983547098570)⟩,⟨(44402656624303,44418345458079),(44422332463540,44438032914848)⟩⟩
private theorem minor310Cell16Weight11Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1746524543/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (2786/3125 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (2786/3125:ℚ))
  have h0 : (((1746524543/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (2786/3125:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight11Corner1 : MinorBoxPowers := ⟨⟨(8642724733917,8644316660857),(8642724733917,8644316660857)⟩,⟨(11494337450024,11496361407937),(11494337450024,11496361407937)⟩,⟨(6950487944723,6953681104049),(6950487944723,6953681104049)⟩,⟨(9976352025465,9976432916177),(9976352025465,9976432916177)⟩,⟨(53550083069001,53571381980511),(53572752553501,53594065857005)⟩⟩
private theorem minor310Cell16Weight11Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1746524543/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (2786/3125 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (2786/3125:ℚ))
  have h0 : (((1746524543/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (2786/3125:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight11Corner2 : MinorBoxPowers := ⟨⟨(11494337450024,11496361407937),(11494337450024,11496361407937)⟩,⟨(8642724733917,8644316660857),(8642724733917,8644316660857)⟩,⟨(6950487944723,6953681104049),(6950487944723,6953681104049)⟩,⟨(9976352025465,9976432916177),(9976352025465,9976432916177)⟩,⟨(53550083069001,53571381980511),(53572752553501,53594065857005)⟩⟩
private theorem minor310Cell16Weight11Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1746524543/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (2786/3125 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (2786/3125:ℚ))
  have h0 : (((1746524543/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (2786/3125:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight11Corner3 : MinorBoxPowers := ⟨⟨(11494337450024,11496361407937),(11494337450024,11496361407937)⟩,⟨(11494337450024,11496361407937),(11494337450024,11496361407937)⟩,⟨(6950487944723,6953681104049),(6950487944723,6953681104049)⟩,⟨(11079055148138,11082957159126),(11079055148138,11082957159126)⟩,⟨(63381291377352,63409033245045),(63407107329362,63434866618420)⟩⟩
private theorem minor310Cell16Weight11Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1746524543/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (2786/3125 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (2786/3125:ℚ))
  have h0 : (((1746524543/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (2786/3125:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight11 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(4847/6250:ℚ), (2786/3125:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1746524543/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(4847/6250:ℚ), (2786/3125:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight11Corner0Sound p hp) (minor310Cell16Weight11Corner1Sound p hp) (minor310Cell16Weight11Corner2Sound p hp) (minor310Cell16Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell16Weight12First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(1587/25000:ℚ), (6737/25000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (6737/25000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (6737/25000 : ℝ)
  have h2 : (⟨(6737/25000:ℚ), (6737/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6737/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(804866331/5000000000000:ℚ), (157828696019/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1587/25000:ℚ) (1609732662,1627583241)) (right:=powerIntervalFromScaled (6737/25000:ℚ) (157003044678,157828696019)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(9684999150901/1250000000000:ℚ), (7768080320389/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (77479993207208,77680803203890)) (right:=powerIntervalFromScaled (191/100:ℚ) (77479993207208,77680803203890)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(7748160293987/1000000000000:ℚ), (77838631899909/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(11273573227751/1250000000000:ℚ), (45457761029547/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(78501522339/5000000000000:ℚ), (157828696019/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6737/25000:ℚ) (157003044678,157828696019)) (right:=powerIntervalFromScaled (6737/25000:ℚ) (157003044678,157828696019)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(653760678039/10000000000000:ℚ), (41114375313/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(89530755817/10000000000:ℚ), (18052352276211/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (89530755817/10000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight12Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((6737/25000 : ℝ)^p+(191/100 : ℝ)^p) (6737/25000 : ℝ) := by
  let v0 : ℝ := (6737/25000 : ℝ)
  have h0 : (⟨(6737/25000:ℚ), (6737/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6737/25000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(78501522339/5000000000000:ℚ), (157828696019/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6737/25000:ℚ) (157003044678,157828696019)) (right:=powerIntervalFromScaled (6737/25000:ℚ) (157003044678,157828696019)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(9684999150901/1250000000000:ℚ), (7768080320389/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (77479993207208,77680803203890)) (right:=powerIntervalFromScaled (191/100:ℚ) (77479993207208,77680803203890)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(38818498125943/5000000000000:ℚ), (77838631899909/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(18073892727439/2000000000000:ℚ), (45457761029547/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(653760678039/10000000000000:ℚ), (41114375313/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(89711633632187/10000000000000:ℚ), (18052352276211/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (89711633632187/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell16Weight12Data : MinorBoxPowers := ⟨⟨(157003044678,157828696019),(157003044678,157828696019)⟩,⟨(157003044678,157828696019),(157003044678,157828696019)⟩,⟨(77479993207208,77680803203890),(77479993207208,77680803203890)⟩,⟨(467422909480,472352025553),(467422909480,472352025553)⟩,⟨(316448958385265,316708129690483),(317837035437282,318097673512120)⟩⟩

private theorem minor310Cell16Weight12 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1587/25000:ℚ), (6737/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(1587/25000:ℚ), (6737/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(7463321/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(1587/25000:ℚ), (6737/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(1587/25000:ℚ), (6737/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight12First p hp y hy)
  have boundY : minorWeight p (6737/25000 : ℝ) y (191/100 : ℝ)≤minorWeight p (6737/25000 : ℝ) (6737/25000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (6737/25000 : ℝ) y,minorWeight_swap p (6737/25000 : ℝ) (6737/25000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(6737/25000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell16Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (6737/25000:ℚ)) (RatInterval.point_contains (6737/25000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell16Weight12Data.range (RatInterval.point (6737/25000:ℚ)) (RatInterval.point (6737/25000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((7463321/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell16Weight13First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(1587/25000 : ℝ)^p) (6737/25000 : ℝ) := by
  let v0 : ℝ := (1587/25000 : ℝ)
  have h0 : (⟨(1587/25000:ℚ), (1587/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1587/25000:ℚ)
  let v2 : ℝ := (6737/25000 : ℝ)
  have h2 : (⟨(6737/25000:ℚ), (6737/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6737/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(9684999150901/1250000000000:ℚ), (1614520115879/156250000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (77479993207208,77680803203890)) (right:=powerIntervalFromScaled (209/100:ℚ) (103025053626535,103329287416256)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(804866331/5000000000000:ℚ), (1627583241/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1587/25000:ℚ) (1609732662,1627583241)) (right:=powerIntervalFromScaled (1587/25000:ℚ) (1609732662,1627583241)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(7748160293987/1000000000000:ℚ), (103330914999497/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(11273573227751/1250000000000:ℚ), (120690508719413/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(78501522339/5000000000000:ℚ), (157828696019/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6737/25000:ℚ) (157003044678,157828696019)) (right:=powerIntervalFromScaled (6737/25000:ℚ) (157003044678,157828696019)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(653760678039/10000000000000:ℚ), (41114375313/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(89530755817/10000000000:ℚ), (60018374020687/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (89530755817/10000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight13Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((6737/25000 : ℝ)^p+(1587/25000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (6737/25000 : ℝ)
  have h0 : (⟨(6737/25000:ℚ), (6737/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6737/25000:ℚ)
  let v2 : ℝ := (1587/25000 : ℝ)
  have h2 : (⟨(1587/25000:ℚ), (1587/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1587/25000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(78501522339/5000000000000:ℚ), (157828696019/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6737/25000:ℚ) (157003044678,157828696019)) (right:=powerIntervalFromScaled (6737/25000:ℚ) (157003044678,157828696019)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(804866331/5000000000000:ℚ), (1627583241/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1587/25000:ℚ) (1609732662,1627583241)) (right:=powerIntervalFromScaled (1587/25000:ℚ) (1609732662,1627583241)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(7930638867/500000000000:ℚ), (7972813963/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(184625272823/10000000000000:ℚ), (5820154193/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(9684999150901/1250000000000:ℚ), (7768080320389/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (77479993207208,77680803203890)) (right:=powerIntervalFromScaled (191/100:ℚ) (77479993207208,77680803203890)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(161313345857407/5000000000000:ℚ), (161886793876907/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-323588962480991/10000000000000:ℚ), (-161220223390319/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-161220223390319/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell16Weight13Data : MinorBoxPowers := ⟨⟨(157003044678,157828696019),(157003044678,157828696019)⟩,⟨(77479993207208,77680803203890),(77479993207208,77680803203890)⟩,⟨(1609732662,1627583241),(1609732662,1627583241)⟩,⟨(4603646521596,4615892973654),(4603646521596,4615892973654)⟩,⟨(315385254339730,315643302614835),(316765901261074,317025407350202)⟩⟩

private theorem minor310Cell16Weight13 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1587/25000:ℚ), (6737/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1587/25000:ℚ), (6737/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(1587/25000 : ℝ)^p) : minorWeight p x y z≤(73178643/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(1587/25000:ℚ), (6737/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(1587/25000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight13First p hp y hy)
  have boundY : minorWeight p (6737/25000 : ℝ) y (1587/25000 : ℝ)≤minorWeight p (6737/25000 : ℝ) (191/100 : ℝ) (1587/25000 : ℝ) := by
    rw [minorWeight_swap p (6737/25000 : ℝ) y,minorWeight_swap p (6737/25000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(6737/25000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell16Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (6737/25000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (1587/25000:ℚ))
  have exactUpper : ((minor310Cell16Weight13Data.range (RatInterval.point (6737/25000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (1587/25000:ℚ))).hi:ℝ)≤
      (((73178643/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell16Weight14Corner0 : MinorBoxPowers := ⟨⟨(10596482524644,10597258695392),(10596482524644,10597258695392)⟩,⟨(10596482524644,10597258695392),(10596482524644,10597258695392)⟩,⟨(23754046433242,23780041982269),(23754046433242,23780041982269)⟩,⟨(10435504073725,10437032888520),(10435504073725,10437032888520)⟩,⟨(125635356188189,125710728234536),(125765049671354,125840530293322)⟩⟩
private theorem minor310Cell16Weight14Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (690481373/10000000000 : ℝ)≤minorWeight p (12731/12500 : ℝ) (12731/12500 : ℝ) (16431/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (12731/12500:ℚ))
    (RatInterval.point_contains (12731/12500:ℚ)) (RatInterval.point_contains (16431/12500:ℚ))
  have h0 : (((690481373/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight14Corner0.range
    (RatInterval.point (12731/12500:ℚ)) (RatInterval.point (12731/12500:ℚ))
    (RatInterval.point (16431/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight14Corner1 : MinorBoxPowers := ⟨⟨(10596482524644,10597258695392),(10596482524644,10597258695392)⟩,⟨(23754046433242,23780041982269),(23754046433242,23780041982269)⟩,⟨(23754046433242,23780041982269),(23754046433242,23780041982269)⟩,⟨(14043855483622,14060254368693),(14043855483622,14060254368693)⟩,⟨(193592125923916,193728115969106),(193888271026499,194024539384028)⟩⟩
private theorem minor310Cell16Weight14Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (690481373/10000000000 : ℝ)≤minorWeight p (12731/12500 : ℝ) (16431/12500 : ℝ) (16431/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (12731/12500:ℚ))
    (RatInterval.point_contains (16431/12500:ℚ)) (RatInterval.point_contains (16431/12500:ℚ))
  have h0 : (((690481373/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight14Corner1.range
    (RatInterval.point (12731/12500:ℚ)) (RatInterval.point (16431/12500:ℚ))
    (RatInterval.point (16431/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight14Corner2 : MinorBoxPowers := ⟨⟨(23754046433242,23780041982269),(23754046433242,23780041982269)⟩,⟨(10596482524644,10597258695392),(10596482524644,10597258695392)⟩,⟨(23754046433242,23780041982269),(23754046433242,23780041982269)⟩,⟨(14043855483622,14060254368693),(14043855483622,14060254368693)⟩,⟨(193592125923916,193728115969106),(193888271026499,194024539384028)⟩⟩
private theorem minor310Cell16Weight14Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (690481373/10000000000 : ℝ)≤minorWeight p (16431/12500 : ℝ) (12731/12500 : ℝ) (16431/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (16431/12500:ℚ))
    (RatInterval.point_contains (12731/12500:ℚ)) (RatInterval.point_contains (16431/12500:ℚ))
  have h0 : (((690481373/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight14Corner2.range
    (RatInterval.point (16431/12500:ℚ)) (RatInterval.point (12731/12500:ℚ))
    (RatInterval.point (16431/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight14Corner3 : MinorBoxPowers := ⟨⟨(23754046433242,23780041982269),(23754046433242,23780041982269)⟩,⟨(23754046433242,23780041982269),(23754046433242,23780041982269)⟩,⟨(23754046433242,23780041982269),(23754046433242,23780041982269)⟩,⟨(18899889785051,18941279099522),(18899889785051,18941279099522)⟩,⟨(273002655977948,273216682823166),(273505946194954,273720487079263)⟩⟩
private theorem minor310Cell16Weight14Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (690481373/10000000000 : ℝ)≤minorWeight p (16431/12500 : ℝ) (16431/12500 : ℝ) (16431/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (16431/12500:ℚ))
    (RatInterval.point_contains (16431/12500:ℚ)) (RatInterval.point_contains (16431/12500:ℚ))
  have h0 : (((690481373/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight14Corner3.range
    (RatInterval.point (16431/12500:ℚ)) (RatInterval.point (16431/12500:ℚ))
    (RatInterval.point (16431/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight14 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(12731/12500:ℚ), (16431/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(12731/12500:ℚ), (16431/12500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(12731/12500:ℚ), (16431/12500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (690481373/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(12731/12500:ℚ), (16431/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight14Corner0Sound p hp) (minor310Cell16Weight14Corner1Sound p hp) (minor310Cell16Weight14Corner2Sound p hp) (minor310Cell16Weight14Corner3Sound p hp)


private def minor310Cell16Weight15Corner0 : MinorBoxPowers := ⟨⟨(4171959238763,4176566735634),(4171959238763,4176566735634)⟩,⟨(8219947432831,8221982134884),(8219947432831,8221982134884)⟩,⟨(12024520239805,12027323189105),(12024520239805,12027323189105)⟩,⟨(6739655489534,6748768865470),(6739655489534,6748768865470)⟩,⟨(44960911563614,44976930816485),(44990203424472,45006240060127)⟩⟩
private theorem minor310Cell16Weight15Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (54008021/400000000 : ℝ)≤minorWeight p (28457/37500 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (28457/37500:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((54008021/400000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight15Corner0.range
    (RatInterval.point (28457/37500:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight15Corner1 : MinorBoxPowers := ⟨⟨(4171959238763,4176566735634),(4171959238763,4176566735634)⟩,⟨(12024520239805,12027323189105),(12024520239805,12027323189105)⟩,⟨(12024520239805,12027323189105),(12024520239805,12027323189105)⟩,⟨(7754996656885,7761751961382),(7754996656885,7761751961382)⟩,⟨(57377133655398,57400893706307),(57412105463614,57435888290015)⟩⟩
private theorem minor310Cell16Weight15Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (54008021/400000000 : ℝ)≤minorWeight p (28457/37500 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (28457/37500:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((54008021/400000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight15Corner1.range
    (RatInterval.point (28457/37500:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight15Corner2 : MinorBoxPowers := ⟨⟨(7370531138066,7373370971089),(7370531138066,7373370971089)⟩,⟨(8219947432831,8221982134884),(8219947432831,8221982134884)⟩,⟨(12024520239805,12027323189105),(12024520239805,12027323189105)⟩,⟨(8313078375777,8318339915883),(8313078375777,8318339915883)⟩,⟨(55317645845958,55340073669795),(55343546255457,55365990722070)⟩⟩
private theorem minor310Cell16Weight15Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (54008021/400000000 : ℝ)≤minorWeight p (34057/37500 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (34057/37500:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((54008021/400000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight15Corner2.range
    (RatInterval.point (34057/37500:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight15Corner3 : MinorBoxPowers := ⟨⟨(7370531138066,7373370971089),(7370531138066,7373370971089)⟩,⟨(12024520239805,12027323189105),(12024520239805,12027323189105)⟩,⟨(12024520239805,12027323189105),(12024520239805,12027323189105)⟩,⟨(9565458518272,9566913972694),(9565458518272,9566913972694)⟩,⟨(68747606073639,68779021442904),(68778727698079,68810164669115)⟩⟩
private theorem minor310Cell16Weight15Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (54008021/400000000 : ℝ)≤minorWeight p (34057/37500 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (34057/37500:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((54008021/400000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight15Corner3.range
    (RatInterval.point (34057/37500:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight15 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(28457/37500:ℚ), (34057/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (54008021/400000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight15Corner0Sound p hp) (minor310Cell16Weight15Corner1Sound p hp) (minor310Cell16Weight15Corner2Sound p hp) (minor310Cell16Weight15Corner3Sound p hp)


private def minor310Cell16Weight16Corner0 : MinorBoxPowers := ⟨⟨(8219947432831,8221982134884),(8219947432831,8221982134884)⟩,⟨(8219947432831,8221982134884),(8219947432831,8221982134884)⟩,⟨(7370531138066,7373370971089),(7370531138066,7373370971089)⟩,⟨(8654194787339,8658479702149),(8654194787339,8658479702149)⟩,⟨(43097784870773,43112707907504),(43118846342504,43133781666062)⟩⟩
private theorem minor310Cell16Weight16Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (832203353/5000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (34057/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (34057/37500:ℚ))
  have h0 : (((832203353/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (34057/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight16Corner1 : MinorBoxPowers := ⟨⟨(8219947432831,8221982134884),(8219947432831,8221982134884)⟩,⟨(12024520239805,12027323189105),(12024520239805,12027323189105)⟩,⟨(7370531138066,7373370971089),(7370531138066,7373370971089)⟩,⟨(9957964728030,9958108382492),(9957964728030,9958108382492)⟩,⟨(55317645845958,55340073669795),(55343546255457,55365990722070)⟩⟩
private theorem minor310Cell16Weight16Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (832203353/5000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (34057/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (34057/37500:ℚ))
  have h0 : (((832203353/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (34057/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight16Corner2 : MinorBoxPowers := ⟨⟨(12024520239805,12027323189105),(12024520239805,12027323189105)⟩,⟨(8219947432831,8221982134884),(8219947432831,8221982134884)⟩,⟨(7370531138066,7373370971089),(7370531138066,7373370971089)⟩,⟨(9957964728030,9958108382492),(9957964728030,9958108382492)⟩,⟨(55317645845958,55340073669795),(55343546255457,55365990722070)⟩⟩
private theorem minor310Cell16Weight16Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (832203353/5000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (34057/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (34057/37500:ℚ))
  have h0 : (((832203353/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (34057/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight16Corner3 : MinorBoxPowers := ⟨⟨(12024520239805,12027323189105),(12024520239805,12027323189105)⟩,⟨(12024520239805,12027323189105),(12024520239805,12027323189105)⟩,⟨(7370531138066,7373370971089),(7370531138066,7373370971089)⟩,⟨(11452809958408,11458149944785),(11452809958408,11458149944785)⟩,⟨(68747606073639,68779021442904),(68778727698079,68810164669115)⟩⟩
private theorem minor310Cell16Weight16Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (832203353/5000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (34057/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (34057/37500:ℚ))
  have h0 : (((832203353/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (34057/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight16 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(28457/37500:ℚ), (34057/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (832203353/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(28457/37500:ℚ), (34057/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight16Corner0Sound p hp) (minor310Cell16Weight16Corner1Sound p hp) (minor310Cell16Weight16Corner2Sound p hp) (minor310Cell16Weight16Corner3Sound p hp)


private theorem minor310Cell16Weight17First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(1193/37500:ℚ), (11293/37500:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (11293/37500 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (11293/37500 : ℝ)
  have h2 : (⟨(11293/37500:ℚ), (11293/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11293/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(36082437/2000000000000:ℚ), (224312658809/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1193/37500:ℚ) (180412185,182917575)) (right:=powerIntervalFromScaled (11293/37500:ℚ) (223238397027,224312658809)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(73694560825753/10000000000000:ℚ), (14776176229941/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (73694560825753,73880881149705)) (right:=powerIntervalFromScaled (47/25:ℚ) (73694560825753,73880881149705)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(36847370618969/5000000000000:ℚ), (37052596904257/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(85780678800959/10000000000000:ℚ), (17310973273669/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(223238397027/10000000000000:ℚ), (224312658809/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11293/37500:ℚ) (223238397027,224312658809)) (right:=powerIntervalFromScaled (11293/37500:ℚ) (223238397027,224312658809)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(46478234261/500000000000:ℚ), (233733790479/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(84845743639043/10000000000000:ℚ), (137000482693/16000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (84845743639043/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight17Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((11293/37500 : ℝ)^p+(47/25 : ℝ)^p) (11293/37500 : ℝ) := by
  let v0 : ℝ := (11293/37500 : ℝ)
  have h0 : (⟨(11293/37500:ℚ), (11293/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11293/37500:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(223238397027/10000000000000:ℚ), (224312658809/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11293/37500:ℚ) (223238397027,224312658809)) (right:=powerIntervalFromScaled (11293/37500:ℚ) (223238397027,224312658809)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(73694560825753/10000000000000:ℚ), (14776176229941/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (73694560825753,73880881149705)) (right:=powerIntervalFromScaled (47/25:ℚ) (73694560825753,73880881149705)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3695889961139/500000000000:ℚ), (37052596904257/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17208063659063/2000000000000:ℚ), (17310973273669/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(46478234261/500000000000:ℚ), (233733790479/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(85105383133399/10000000000000:ℚ), (137000482693/16000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (85105383133399/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell16Weight17Data : MinorBoxPowers := ⟨⟨(223238397027,224312658809),(223238397027,224312658809)⟩,⟨(223238397027,224312658809),(223238397027,224312658809)⟩,⟨(73694560825753,73880881149705),(73694560825753,73880881149705)⟩,⟨(605934316619,611780069723),(605934316619,611780069723)⟩,⟨(291830302538384,292063705609420),(293080608525473,293315308747436)⟩⟩

private theorem minor310Cell16Weight17 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1193/37500:ℚ), (11293/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(1193/37500:ℚ), (11293/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(5240889/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(1193/37500:ℚ), (11293/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(1193/37500:ℚ), (11293/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight17First p hp y hy)
  have boundY : minorWeight p (11293/37500 : ℝ) y (47/25 : ℝ)≤minorWeight p (11293/37500 : ℝ) (11293/37500 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (11293/37500 : ℝ) y,minorWeight_swap p (11293/37500 : ℝ) (11293/37500 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(11293/37500 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell16Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (11293/37500:ℚ)) (RatInterval.point_contains (11293/37500:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell16Weight17Data.range (RatInterval.point (11293/37500:ℚ)) (RatInterval.point (11293/37500:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((5240889/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell16Weight18First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(1193/37500 : ℝ)^p) (11293/37500 : ℝ) := by
  let v0 : ℝ := (1193/37500 : ℝ)
  have h0 : (⟨(1193/37500:ℚ), (1193/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1193/37500:ℚ)
  let v2 : ℝ := (11293/37500 : ℝ)
  have h2 : (⟨(11293/37500:ℚ), (11293/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11293/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(73694560825753/10000000000000:ℚ), (21620314298701/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (73694560825753,73880881149705)) (right:=powerIntervalFromScaled (53/25:ℚ) (107777142260306,108101571493505)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(36082437/2000000000000:ℚ), (7316703/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1193/37500:ℚ) (180412185,182917575)) (right:=powerIntervalFromScaled (1193/37500:ℚ) (180412185,182917575)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(36847370618969/5000000000000:ℚ), (2702543860277/250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(85780678800959/10000000000000:ℚ), (63131424576071/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(223238397027/10000000000000:ℚ), (224312658809/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11293/37500:ℚ) (223238397027,224312658809)) (right:=powerIntervalFromScaled (11293/37500:ℚ) (223238397027,224312658809)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(46478234261/500000000000:ℚ), (233733790479/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(84845743639043/10000000000000:ℚ), (62666642233461/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (84845743639043/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight18Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((11293/37500 : ℝ)^p+(1193/37500 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (11293/37500 : ℝ)
  have h0 : (⟨(11293/37500:ℚ), (11293/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11293/37500:ℚ)
  let v2 : ℝ := (1193/37500 : ℝ)
  have h2 : (⟨(1193/37500:ℚ), (1193/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1193/37500:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(223238397027/10000000000000:ℚ), (224312658809/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11293/37500:ℚ) (223238397027,224312658809)) (right:=powerIntervalFromScaled (11293/37500:ℚ) (223238397027,224312658809)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(36082437/2000000000000:ℚ), (7316703/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1193/37500:ℚ) (180412185,182917575)) (right:=powerIntervalFromScaled (1193/37500:ℚ) (180412185,182917575)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(55854702303/2500000000000:ℚ), (3507743381/156250000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(130029746961/5000000000000:ℚ), (262210833217/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(73694560825753/10000000000000:ℚ), (14776176229941/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (73694560825753,73880881149705)) (right:=powerIntervalFromScaled (47/25:ℚ) (73694560825753,73880881149705)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(61372830255687/2000000000000:ℚ), (307935512631971/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-307675453138049/10000000000000:ℚ), (-153300970222609/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-153300970222609/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell16Weight18Data : MinorBoxPowers := ⟨⟨(223238397027,224312658809),(223238397027,224312658809)⟩,⟨(73694560825753,73880881149705),(73694560825753,73880881149705)⟩,⟨(180412185,182917575),(180412185,182917575)⟩,⟨(5145518482426,5157240670141),(5145518482426,5157240670141)⟩,⟨(290353338069383,290585210476464),(291593971781480,291827129809840)⟩⟩

private theorem minor310Cell16Weight18 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1193/37500:ℚ), (11293/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1193/37500:ℚ), (11293/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(1193/37500 : ℝ)^p) : minorWeight p x y z≤(177619473/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(1193/37500:ℚ), (11293/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(1193/37500 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight18First p hp y hy)
  have boundY : minorWeight p (11293/37500 : ℝ) y (1193/37500 : ℝ)≤minorWeight p (11293/37500 : ℝ) (47/25 : ℝ) (1193/37500 : ℝ) := by
    rw [minorWeight_swap p (11293/37500 : ℝ) y,minorWeight_swap p (11293/37500 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(11293/37500 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell16Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (11293/37500:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (1193/37500:ℚ))
  have exactUpper : ((minor310Cell16Weight18Data.range (RatInterval.point (11293/37500:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (1193/37500:ℚ))).hi:ℝ)≤
      (((177619473/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell16Weight19Corner0 : MinorBoxPowers := ⟨⟨(9134030959360,9135075643032),(9134030959360,9135075643032)⟩,⟨(9134030959360,9135075643032),(9134030959360,9135075643032)⟩,⟨(26526208527482,26558943745975),(26526208527482,26558943745975)⟩,⟨(9353917718693,9356057506472),(9353917718693,9356057506472)⟩,⟨(124917248861145,124992020304440),(125080828438481,125155736608831)⟩⟩
private theorem minor310Cell16Weight19Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (621695803/10000000000 : ℝ)≤minorWeight p (36443/37500 : ℝ) (36443/37500 : ℝ) (51043/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (36443/37500:ℚ))
    (RatInterval.point_contains (36443/37500:ℚ)) (RatInterval.point_contains (51043/37500:ℚ))
  have h0 : (((621695803/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight19Corner0.range
    (RatInterval.point (36443/37500:ℚ)) (RatInterval.point (36443/37500:ℚ))
    (RatInterval.point (51043/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight19Corner1 : MinorBoxPowers := ⟨⟨(9134030959360,9135075643032),(9134030959360,9135075643032)⟩,⟨(26526208527482,26558943745975),(26526208527482,26558943745975)⟩,⟨(26526208527482,26558943745975),(26526208527482,26558943745975)⟩,⟨(13848788181156,13864292869369),(13848788181156,13864292869369)⟩,⟨(217039857353036,217198202938066),(217430923908572,217589647629552)⟩⟩
private theorem minor310Cell16Weight19Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (621695803/10000000000 : ℝ)≤minorWeight p (36443/37500 : ℝ) (51043/37500 : ℝ) (51043/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (36443/37500:ℚ))
    (RatInterval.point_contains (51043/37500:ℚ)) (RatInterval.point_contains (51043/37500:ℚ))
  have h0 : (((621695803/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight19Corner1.range
    (RatInterval.point (36443/37500:ℚ)) (RatInterval.point (51043/37500:ℚ))
    (RatInterval.point (51043/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight19Corner2 : MinorBoxPowers := ⟨⟨(26526208527482,26558943745975),(26526208527482,26558943745975)⟩,⟨(9134030959360,9135075643032),(9134030959360,9135075643032)⟩,⟨(26526208527482,26558943745975),(26526208527482,26558943745975)⟩,⟨(13848788181156,13864292869369),(13848788181156,13864292869369)⟩,⟨(217039857353036,217198202938066),(217430923908572,217589647629552)⟩⟩
private theorem minor310Cell16Weight19Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (621695803/10000000000 : ℝ)≤minorWeight p (51043/37500 : ℝ) (36443/37500 : ℝ) (51043/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (51043/37500:ℚ))
    (RatInterval.point_contains (36443/37500:ℚ)) (RatInterval.point_contains (51043/37500:ℚ))
  have h0 : (((621695803/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight19Corner2.range
    (RatInterval.point (51043/37500:ℚ)) (RatInterval.point (36443/37500:ℚ))
    (RatInterval.point (51043/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight19Corner3 : MinorBoxPowers := ⟨⟨(26526208527482,26558943745975),(26526208527482,26558943745975)⟩,⟨(26526208527482,26558943745975),(26526208527482,26558943745975)⟩,⟨(26526208527482,26558943745975),(26526208527482,26558943745975)⟩,⟨(20498905009287,20549530426534),(20498905009287,20549530426534)⟩,⟨(328769171704672,329041411447897),(329452677358023,329725645362482)⟩⟩
private theorem minor310Cell16Weight19Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (621695803/10000000000 : ℝ)≤minorWeight p (51043/37500 : ℝ) (51043/37500 : ℝ) (51043/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (51043/37500:ℚ))
    (RatInterval.point_contains (51043/37500:ℚ)) (RatInterval.point_contains (51043/37500:ℚ))
  have h0 : (((621695803/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight19Corner3.range
    (RatInterval.point (51043/37500:ℚ)) (RatInterval.point (51043/37500:ℚ))
    (RatInterval.point (51043/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight19 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(36443/37500:ℚ), (51043/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(36443/37500:ℚ), (51043/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(36443/37500:ℚ), (51043/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (621695803/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(36443/37500:ℚ), (51043/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight19Corner0Sound p hp) (minor310Cell16Weight19Corner1Sound p hp) (minor310Cell16Weight19Corner2Sound p hp) (minor310Cell16Weight19Corner3Sound p hp)


private def minor310Cell16Weight20Corner0 : MinorBoxPowers := ⟨⟨(3888531781927,3893172081353),(3888531781927,3893172081353)⟩,⟨(7811546265683,7813982646307),(7811546265683,7813982646307)⟩,⟨(12571189726725,12574826879816),(12571189726725,12574826879816)⟩,⟨(6444851288871,6454554633904),(6444851288871,6454554633904)⟩,⟨(44511710567630,44527463817940),(44544802337286,44560575146946)⟩⟩
private theorem minor310Cell16Weight20Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (127505219/1000000000 : ℝ)≤minorWeight p (6958/9375 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (6958/9375:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((127505219/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight20Corner0.range
    (RatInterval.point (6958/9375:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight20Corner1 : MinorBoxPowers := ⟨⟨(3888531781927,3893172081353),(3888531781927,3893172081353)⟩,⟨(12571189726725,12574826879816),(12571189726725,12574826879816)⟩,⟨(12571189726725,12574826879816),(12571189726725,12574826879816)⟩,⟨(7681471845989,7688413925970),(7681471845989,7688413925970)⟩,⟨(60177150288767,60202749600303),(60218745114415,60244371985075)⟩⟩
private theorem minor310Cell16Weight20Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (127505219/1000000000 : ℝ)≤minorWeight p (6958/9375 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (6958/9375:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((127505219/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight20Corner1.range
    (RatInterval.point (6958/9375:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight20Corner2 : MinorBoxPowers := ⟨⟨(7807623094811,7810063205619),(7807623094811,7810063205619)⟩,⟨(7811546265683,7813982646307),(7811546265683,7813982646307)⟩,⟨(12571189726725,12574826879816),(12571189726725,12574826879816)⟩,⟨(8333484875047,8338689315931),(8333484875047,8338689315931)⟩,⟨(57272268645078,57295960432658),(57301398068058,57325108813274)⟩⟩
private theorem minor310Cell16Weight20Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (127505219/1000000000 : ℝ)≤minorWeight p (17341/18750 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (17341/18750:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((127505219/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight20Corner2.range
    (RatInterval.point (17341/18750:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight20Corner3 : MinorBoxPowers := ⟨⟨(7807623094811,7810063205619),(7807623094811,7810063205619)⟩,⟨(12571189726725,12574826879816),(12571189726725,12574826879816)⟩,⟨(12571189726725,12574826879816),(12571189726725,12574826879816)⟩,⟨(9932491313988,9932721728651),(9932491313988,9932721728651)⟩,⟨(74480018512515,74515467651680),(74516998996341,74552474506514)⟩⟩
private theorem minor310Cell16Weight20Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (127505219/1000000000 : ℝ)≤minorWeight p (17341/18750 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (17341/18750:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((127505219/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight20Corner3.range
    (RatInterval.point (17341/18750:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight20 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6958/9375:ℚ), (17341/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (127505219/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight20Corner0Sound p hp) (minor310Cell16Weight20Corner1Sound p hp) (minor310Cell16Weight20Corner2Sound p hp) (minor310Cell16Weight20Corner3Sound p hp)


private def minor310Cell16Weight21Corner0 : MinorBoxPowers := ⟨⟨(7811546265683,7813982646307),(7811546265683,7813982646307)⟩,⟨(7811546265683,7813982646307),(7811546265683,7813982646307)⟩,⟨(7807623094811,7810063205619),(7807623094811,7810063205619)⟩,⟨(8335028471724,8340228586537),(8335028471724,8340228586537)⟩,⟨(41946748469426,41961003759523),(41968796754436,41983064765616)⟩⟩
private theorem minor310Cell16Weight21Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (396823013/2500000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (17341/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (17341/18750:ℚ))
  have h0 : (((396823013/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (17341/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight21Corner1 : MinorBoxPowers := ⟨⟨(7811546265683,7813982646307),(7811546265683,7813982646307)⟩,⟨(12571189726725,12574826879816),(12571189726725,12574826879816)⟩,⟨(7807623094811,7810063205619),(7807623094811,7810063205619)⟩,⟨(9934331091801,9934555247807),(9934331091801,9934555247807)⟩,⟨(57272268645078,57295960432658),(57301398068058,57325108813274)⟩⟩
private theorem minor310Cell16Weight21Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (396823013/2500000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (17341/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (17341/18750:ℚ))
  have h0 : (((396823013/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (17341/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight21Corner2 : MinorBoxPowers := ⟨⟨(12571189726725,12574826879816),(12571189726725,12574826879816)⟩,⟨(7811546265683,7813982646307),(7811546265683,7813982646307)⟩,⟨(7807623094811,7810063205619),(7807623094811,7810063205619)⟩,⟨(9934331091801,9934555247807),(9934331091801,9934555247807)⟩,⟨(57272268645078,57295960432658),(57301398068058,57325108813274)⟩⟩
private theorem minor310Cell16Weight21Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (396823013/2500000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (17341/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (17341/18750:ℚ))
  have h0 : (((396823013/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (17341/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight21Corner3 : MinorBoxPowers := ⟨⟨(12571189726725,12574826879816),(12571189726725,12574826879816)⟩,⟨(12571189726725,12574826879816),(12571189726725,12574826879816)⟩,⟨(7807623094811,7810063205619),(7807623094811,7810063205619)⟩,⟨(11833655030873,11840503553929),(11833655030873,11840503553929)⟩,⟨(74480018512515,74515467651680),(74516998996341,74552474506514)⟩⟩
private theorem minor310Cell16Weight21Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (396823013/2500000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (17341/18750 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (17341/18750:ℚ))
  have h0 : (((396823013/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (17341/18750:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight21 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(6958/9375:ℚ), (17341/18750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (396823013/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(6958/9375:ℚ), (17341/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight21Corner0Sound p hp) (minor310Cell16Weight21Corner1Sound p hp) (minor310Cell16Weight21Corner2Sound p hp) (minor310Cell16Weight21Corner3Sound p hp)


private theorem minor310Cell16Weight22First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(11/75000:ℚ), (24961/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (24961/75000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (24961/75000 : ℝ)
  have h2 : (⟨(24961/75000:ℚ), (24961/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (24961/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(3/5000000000000:ℚ), (7694547357/250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/75000:ℚ) (6,9)) (right:=powerIntervalFromScaled (24961/75000:ℚ) (306430416235,307781894280)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(14007523002913/2000000000000:ℚ), (70210171776191/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70037615014565,70210171776191)) (right:=powerIntervalFromScaled (37/20:ℚ) (70037615014565,70210171776191)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(70037615014571/10000000000000:ℚ), (70517953670471/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(509523649231/62500000000:ℚ), (82364969887111/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(61286083247/2000000000000:ℚ), (7694547357/250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24961/75000:ℚ) (306430416235,307781894280)) (right:=powerIntervalFromScaled (24961/75000:ℚ) (306430416235,307781894280)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(637988126601/5000000000000:ℚ), (4008859173/31250000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(100301186177/12500000000:ℚ), (81088993633909/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (100301186177/12500000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight22Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((24961/75000 : ℝ)^p+(37/20 : ℝ)^p) (24961/75000 : ℝ) := by
  let v0 : ℝ := (24961/75000 : ℝ)
  have h0 : (⟨(24961/75000:ℚ), (24961/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (24961/75000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(61286083247/2000000000000:ℚ), (7694547357/250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24961/75000:ℚ) (306430416235,307781894280)) (right:=powerIntervalFromScaled (24961/75000:ℚ) (306430416235,307781894280)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(14007523002913/2000000000000:ℚ), (70210171776191/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70037615014565,70210171776191)) (right:=powerIntervalFromScaled (37/20:ℚ) (70037615014565,70210171776191)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(175860113577/25000000000:ℚ), (70517953670471/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(81880468881451/10000000000000:ℚ), (82364969887111/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(637988126601/5000000000000:ℚ), (4008859173/31250000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(80597633946091/10000000000000:ℚ), (81088993633909/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (80597633946091/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell16Weight22Data : MinorBoxPowers := ⟨⟨(306430416235,307781894280),(306430416235,307781894280)⟩,⟨(306430416235,307781894280),(306430416235,307781894280)⟩,⟨(70037615014565,70210171776191),(70037615014565,70210171776191)⟩,⟨(765351388885,772117274374),(765351388885,772117274374)⟩,⟨(269068328602980,269278344711956),(270193258620749,270404420122603)⟩⟩

private theorem minor310Cell16Weight22 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(11/75000:ℚ), (24961/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(11/75000:ℚ), (24961/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(7173989/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(11/75000:ℚ), (24961/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(11/75000:ℚ), (24961/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight22First p hp y hy)
  have boundY : minorWeight p (24961/75000 : ℝ) y (37/20 : ℝ)≤minorWeight p (24961/75000 : ℝ) (24961/75000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (24961/75000 : ℝ) y,minorWeight_swap p (24961/75000 : ℝ) (24961/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(24961/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell16Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (24961/75000:ℚ)) (RatInterval.point_contains (24961/75000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell16Weight22Data.range (RatInterval.point (24961/75000:ℚ)) (RatInterval.point (24961/75000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((7173989/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell16Weight23First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(11/75000 : ℝ)^p) (24961/75000 : ℝ) := by
  let v0 : ℝ := (11/75000 : ℝ)
  have h0 : (⟨(11/75000:ℚ), (11/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11/75000:ℚ)
  let v2 : ℝ := (24961/75000 : ℝ)
  have h2 : (⟨(24961/75000:ℚ), (24961/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (24961/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(14007523002913/2000000000000:ℚ), (22604506848179/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70037615014565,70210171776191)) (right:=powerIntervalFromScaled (43/20:ℚ) (112677003035299,113022534240895)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(3/5000000000000:ℚ), (9/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/75000:ℚ) (6,9)) (right:=powerIntervalFromScaled (11/75000:ℚ) (6,9)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(70037615014571/10000000000000:ℚ), (14127816780113/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(509523649231/62500000000:ℚ), (4125322499793/312500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(61286083247/2000000000000:ℚ), (7694547357/250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24961/75000:ℚ) (306430416235,307781894280)) (right:=powerIntervalFromScaled (24961/75000:ℚ) (306430416235,307781894280)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(637988126601/5000000000000:ℚ), (4008859173/31250000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(100301186177/12500000000:ℚ), (65367171870087/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (100301186177/12500000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight23Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((24961/75000 : ℝ)^p+(11/75000 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (24961/75000 : ℝ)
  have h0 : (⟨(24961/75000:ℚ), (24961/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (24961/75000:ℚ)
  let v2 : ℝ := (11/75000 : ℝ)
  have h2 : (⟨(11/75000:ℚ), (11/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11/75000:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(61286083247/2000000000000:ℚ), (7694547357/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24961/75000:ℚ) (306430416235,307781894280)) (right:=powerIntervalFromScaled (24961/75000:ℚ) (306430416235,307781894280)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(3/5000000000000:ℚ), (9/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/75000:ℚ) (6,9)) (right:=powerIntervalFromScaled (11/75000:ℚ) (6,9)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(306430416241/10000000000000:ℚ), (307781894289/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(44585625563/1250000000000:ℚ), (35948925253/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(14007523002913/2000000000000:ℚ), (70210171776191/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70037615014565,70210171776191)) (right:=powerIntervalFromScaled (37/20:ℚ) (70037615014565,70210171776191)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(36454578615081/1250000000000:ℚ), (58527199192633/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-292279310958661/10000000000000:ℚ), (-145638569834059/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-145638569834059/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell16Weight23Data : MinorBoxPowers := ⟨⟨(306430416235,307781894280),(306430416235,307781894280)⟩,⟨(70037615014565,70210171776191),(70037615014565,70210171776191)⟩,⟨(6,9),(6,9)⟩,⟨(5675276380462,5686296827335),(5675276380462,5686296827335)⟩,⟨(267106043207623,267314064009827),(268218981778112,268428133829288)⟩⟩

private theorem minor310Cell16Weight23 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(11/75000:ℚ), (24961/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(11/75000:ℚ), (24961/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(11/75000 : ℝ)^p) : minorWeight p x y z≤(26610671/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(11/75000:ℚ), (24961/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(11/75000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight23First p hp y hy)
  have boundY : minorWeight p (24961/75000 : ℝ) y (11/75000 : ℝ)≤minorWeight p (24961/75000 : ℝ) (37/20 : ℝ) (11/75000 : ℝ) := by
    rw [minorWeight_swap p (24961/75000 : ℝ) y,minorWeight_swap p (24961/75000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(24961/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell16Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (24961/75000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (11/75000:ℚ))
  have exactUpper : ((minor310Cell16Weight23Data.range (RatInterval.point (24961/75000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (11/75000:ℚ))).hi:ℝ)≤
      (((26610671/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell16Weight24Corner0 : MinorBoxPowers := ⟨⟨(7815470785396,7817903432066),(7815470785396,7817903432066)⟩,⟨(7815470785396,7817903432066),(7815470785396,7817903432066)⟩,⟨(29511862199074,29552266507078),(29511862199074,29552266507078)⟩,⟨(8338116033194,8343307491906),(8338116033194,8343307491906)⟩,⟨(126558311231272,126634456637958),(126772100275539,126848425047991)⟩⟩
private theorem minor310Cell16Weight24Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (138346843/2500000000 : ℝ)≤minorWeight p (34693/37500 : ℝ) (34693/37500 : ℝ) (52793/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (34693/37500:ℚ))
    (RatInterval.point_contains (34693/37500:ℚ)) (RatInterval.point_contains (52793/37500:ℚ))
  have h0 : (((138346843/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight24Corner0.range
    (RatInterval.point (34693/37500:ℚ)) (RatInterval.point (34693/37500:ℚ))
    (RatInterval.point (52793/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight24Corner1 : MinorBoxPowers := ⟨⟨(7815470785396,7817903432066),(7815470785396,7817903432066)⟩,⟨(29511862199074,29552266507078),(29511862199074,29552266507078)⟩,⟨(29511862199074,29552266507078),(29511862199074,29552266507078)⟩,⟨(13601148773947,13615531954332),(13601148773947,13615531954332)⟩,⟨(245079320633736,245265184817041),(245593514338134,245779890551202)⟩⟩
private theorem minor310Cell16Weight24Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (138346843/2500000000 : ℝ)≤minorWeight p (34693/37500 : ℝ) (52793/37500 : ℝ) (52793/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (34693/37500:ℚ))
    (RatInterval.point_contains (52793/37500:ℚ)) (RatInterval.point_contains (52793/37500:ℚ))
  have h0 : (((138346843/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight24Corner1.range
    (RatInterval.point (34693/37500:ℚ)) (RatInterval.point (52793/37500:ℚ))
    (RatInterval.point (52793/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight24Corner2 : MinorBoxPowers := ⟨⟨(29511862199074,29552266507078),(29511862199074,29552266507078)⟩,⟨(7815470785396,7817903432066),(7815470785396,7817903432066)⟩,⟨(29511862199074,29552266507078),(29511862199074,29552266507078)⟩,⟨(13601148773947,13615531954332),(13601148773947,13615531954332)⟩,⟨(245079320633736,245265184817041),(245593514338134,245779890551202)⟩⟩
private theorem minor310Cell16Weight24Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (138346843/2500000000 : ℝ)≤minorWeight p (52793/37500 : ℝ) (34693/37500 : ℝ) (52793/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (52793/37500:ℚ))
    (RatInterval.point_contains (34693/37500:ℚ)) (RatInterval.point_contains (52793/37500:ℚ))
  have h0 : (((138346843/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight24Corner2.range
    (RatInterval.point (52793/37500:ℚ)) (RatInterval.point (34693/37500:ℚ))
    (RatInterval.point (52793/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight24Corner3 : MinorBoxPowers := ⟨⟨(29511862199074,29552266507078),(29511862199074,29552266507078)⟩,⟨(29511862199074,29552266507078),(29511862199074,29552266507078)⟩,⟨(29511862199074,29552266507078),(29511862199074,29552266507078)⟩,⟨(22172411618602,22233165101249),(22172411618602,22233165101249)⟩,⟨(393453857287105,393796420609679),(394361376572243,394704945531497)⟩⟩
private theorem minor310Cell16Weight24Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (138346843/2500000000 : ℝ)≤minorWeight p (52793/37500 : ℝ) (52793/37500 : ℝ) (52793/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (52793/37500:ℚ))
    (RatInterval.point_contains (52793/37500:ℚ)) (RatInterval.point_contains (52793/37500:ℚ))
  have h0 : (((138346843/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight24Corner3.range
    (RatInterval.point (52793/37500:ℚ)) (RatInterval.point (52793/37500:ℚ))
    (RatInterval.point (52793/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight24 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(34693/37500:ℚ), (52793/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(34693/37500:ℚ), (52793/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(34693/37500:ℚ), (52793/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (138346843/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(34693/37500:ℚ), (52793/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight24Corner0Sound p hp) (minor310Cell16Weight24Corner1Sound p hp) (minor310Cell16Weight24Corner2Sound p hp) (minor310Cell16Weight24Corner3Sound p hp)


private def minor310Cell16Weight25Corner0 : MinorBoxPowers := ⟨⟨(3618572380304,3623219678638),(3618572380304,3623219678638)⟩,⟨(7417253648489,7420052281266),(7417253648489,7420052281266)⟩,⟨(13134617787085,13139146211949),(13134617787085,13139146211949)⟩,⟨(6157420772095,6167654953546),(6157420772095,6167654953546)⟩,⟨(44200785559704,44216355318970),(44237666232585,44253257729781)⟩⟩
private theorem minor310Cell16Weight25Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1201495089/10000000000 : ℝ)≤minorWeight p (9069/12500 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (9069/12500:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1201495089/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight25Corner0.range
    (RatInterval.point (9069/12500:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight25Corner1 : MinorBoxPowers := ⟨⟨(3618572380304,3623219678638),(3618572380304,3623219678638)⟩,⟨(13134617787085,13139146211949),(13134617787085,13139146211949)⟩,⟨(13134617787085,13139146211949),(13134617787085,13139146211949)⟩,⟨(7602433602317,7609573781682),(7602433602317,7609573781682)⟩,⟨(63198322970906,63225941437649),(63247127414146,63274778784218)⟩⟩
private theorem minor310Cell16Weight25Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1201495089/10000000000 : ℝ)≤minorWeight p (9069/12500 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (9069/12500:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1201495089/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight25Corner1.range
    (RatInterval.point (9069/12500:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight25Corner2 : MinorBoxPowers := ⟨⟨(8262129806357,8264121539864),(8262129806357,8264121539864)⟩,⟨(7417253648489,7420052281266),(7417253648489,7420052281266)⟩,⟨(13134617787085,13139146211949),(13134617787085,13139146211949)⟩,⟨(8348207985418,8353371123711),(8348207985418,8353371123711)⟩,⟨(59421942806586,59447042937190),(59454308031099,59479429508160)⟩⟩
private theorem minor310Cell16Weight25Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1201495089/10000000000 : ℝ)≤minorWeight p (11769/12500 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (11769/12500:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1201495089/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight25Corner2.range
    (RatInterval.point (11769/12500:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight25Corner3 : MinorBoxPowers := ⟨⟨(8262129806357,8264121539864),(8262129806357,8264121539864)⟩,⟨(13134617787085,13139146211949),(13134617787085,13139146211949)⟩,⟨(13134617787085,13139146211949),(13134617787085,13139146211949)⟩,⟨(10306282431555,10307350960181),(10306282431555,10307350960181)⟩,⟨(80597582936314,80637452201712),(80641012964879,80680914013730)⟩⟩
private theorem minor310Cell16Weight25Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1201495089/10000000000 : ℝ)≤minorWeight p (11769/12500 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (11769/12500:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1201495089/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight25Corner3.range
    (RatInterval.point (11769/12500:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight25 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(9069/12500:ℚ), (11769/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1201495089/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight25Corner0Sound p hp) (minor310Cell16Weight25Corner1Sound p hp) (minor310Cell16Weight25Corner2Sound p hp) (minor310Cell16Weight25Corner3Sound p hp)


private def minor310Cell16Weight26Corner0 : MinorBoxPowers := ⟨⟨(7417253648489,7420052281266),(7417253648489,7420052281266)⟩,⟨(7417253648489,7420052281266),(7417253648489,7420052281266)⟩,⟨(8262129806357,8264121539864),(8262129806357,8264121539864)⟩,⟨(8022702584699,8028757880987),(8022702584699,8028757880987)⟩,⟨(40944528425260,40958208393952),(40967185725402,40980878636713)⟩⟩
private theorem minor310Cell16Weight26Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (15148097/100000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (11769/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (11769/12500:ℚ))
  have h0 : (((15148097/100000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (11769/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight26Corner1 : MinorBoxPowers := ⟨⟨(7417253648489,7420052281266),(7417253648489,7420052281266)⟩,⟨(13134617787085,13139146211949),(13134617787085,13139146211949)⟩,⟨(8262129806357,8264121539864),(8262129806357,8264121539864)⟩,⟨(9905456516424,9905778765316),(9905456516424,9905778765316)⟩,⟨(59421942806586,59447042937190),(59454308031099,59479429508160)⟩⟩
private theorem minor310Cell16Weight26Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (15148097/100000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (11769/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (11769/12500:ℚ))
  have h0 : (((15148097/100000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (11769/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight26Corner2 : MinorBoxPowers := ⟨⟨(13134617787085,13139146211949),(13134617787085,13139146211949)⟩,⟨(7417253648489,7420052281266),(7417253648489,7420052281266)⟩,⟨(8262129806357,8264121539864),(8262129806357,8264121539864)⟩,⟨(9905456516424,9905778765316),(9905456516424,9905778765316)⟩,⟨(59421942806586,59447042937190),(59454308031099,59479429508160)⟩⟩
private theorem minor310Cell16Weight26Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (15148097/100000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (11769/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (11769/12500:ℚ))
  have h0 : (((15148097/100000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (11769/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight26Corner3 : MinorBoxPowers := ⟨⟨(13134617787085,13139146211949),(13134617787085,13139146211949)⟩,⟨(13134617787085,13139146211949),(13134617787085,13139146211949)⟩,⟨(8262129806357,8264121539864),(8262129806357,8264121539864)⟩,⟨(12221623120524,12230051876275),(12221623120524,12230051876275)⟩,⟨(80597582936314,80637452201712),(80641012964879,80680914013730)⟩⟩
private theorem minor310Cell16Weight26Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (15148097/100000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (11769/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (11769/12500:ℚ))
  have h0 : (((15148097/100000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (11769/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight26 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(9069/12500:ℚ), (11769/12500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (15148097/100000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(9069/12500:ℚ), (11769/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight26Corner0Sound p hp) (minor310Cell16Weight26Corner1Sound p hp) (minor310Cell16Weight26Corner2Sound p hp) (minor310Cell16Weight26Corner3Sound p hp)


private theorem minor310Cell16Weight27First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (1139/3125:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (1139/3125 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (1139/3125 : ℝ)
  have h2 : (⟨(1139/3125:ℚ), (1139/3125:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1139/3125:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (410332195933/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (1139/3125:ℚ) (408678969103,410332195933)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(66506772357487/10000000000000:ℚ), (16666567509681/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66506772357487,66666270038724)) (right:=powerIntervalFromScaled (91/50:ℚ) (66506772357487,66666270038724)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(66506772357487/10000000000000:ℚ), (67076602234657/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(38706941512057/5000000000000:ℚ), (489659196313/62500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(408678969103/10000000000000:ℚ), (410332195933/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1139/3125:ℚ) (408678969103,410332195933)) (right:=powerIntervalFromScaled (1139/3125:ℚ) (408678969103,410332195933)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(106358701709/625000000000:ℚ), (1710264592649/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(15140723686293/2000000000000:ℚ), (4790233261421/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (15140723686293/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight27Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((1139/3125 : ℝ)^p+(91/50 : ℝ)^p) (1139/3125 : ℝ) := by
  let v0 : ℝ := (1139/3125 : ℝ)
  have h0 : (⟨(1139/3125:ℚ), (1139/3125:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1139/3125:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(408678969103/10000000000000:ℚ), (410332195933/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1139/3125:ℚ) (408678969103,410332195933)) (right:=powerIntervalFromScaled (1139/3125:ℚ) (408678969103,410332195933)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(66506772357487/10000000000000:ℚ), (16666567509681/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66506772357487,66666270038724)) (right:=powerIntervalFromScaled (91/50:ℚ) (66506772357487,66666270038724)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(6691545132659/1000000000000:ℚ), (67076602234657/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1557791706883/200000000000:ℚ), (489659196313/62500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(106358701709/625000000000:ℚ), (1710264592649/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(76179320751501/10000000000000:ℚ), (4790233261421/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (76179320751501/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell16Weight27Data : MinorBoxPowers := ⟨⟨(408678969103,410332195933),(408678969103,410332195933)⟩,⟨(408678969103,410332195933),(408678969103,410332195933)⟩,⟨(66506772357487,66666270038724),(66506772357487,66666270038724)⟩,⟨(946389185258,954061518481),(946389185258,954061518481)⟩,⟨(248080985481281,248269842293501),(249092040534298,249281907302907)⟩⟩

private theorem minor310Cell16Weight27 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (1139/3125:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (1139/3125:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(7691533/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (1139/3125:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (1139/3125:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight27First p hp y hy)
  have boundY : minorWeight p (1139/3125 : ℝ) y (91/50 : ℝ)≤minorWeight p (1139/3125 : ℝ) (1139/3125 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (1139/3125 : ℝ) y,minorWeight_swap p (1139/3125 : ℝ) (1139/3125 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(1139/3125 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell16Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (1139/3125:ℚ)) (RatInterval.point_contains (1139/3125:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell16Weight27Data.range (RatInterval.point (1139/3125:ℚ)) (RatInterval.point (1139/3125:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((7691533/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell16Weight28First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (1139/3125 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (1139/3125 : ℝ)
  have h2 : (⟨(1139/3125:ℚ), (1139/3125:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1139/3125:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(66506772357487/10000000000000:ℚ), (118094635960333/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66506772357487,66666270038724)) (right:=powerIntervalFromScaled (109/50:ℚ) (117727072809713,118094635960333)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(66506772357487/10000000000000:ℚ), (23618927192067/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(38706941512057/5000000000000:ℚ), (17241816850209/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(408678969103/10000000000000:ℚ), (410332195933/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1139/3125:ℚ) (408678969103,410332195933)) (right:=powerIntervalFromScaled (1139/3125:ℚ) (408678969103,410332195933)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(106358701709/625000000000:ℚ), (1710264592649/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(15140723686293/2000000000000:ℚ), (17029099446791/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (15140723686293/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight28Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((1139/3125 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (1139/3125 : ℝ)
  have h0 : (⟨(1139/3125:ℚ), (1139/3125:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1139/3125:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(408678969103/10000000000000:ℚ), (410332195933/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1139/3125:ℚ) (408678969103,410332195933)) (right:=powerIntervalFromScaled (1139/3125:ℚ) (408678969103,410332195933)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(408678969103/10000000000000:ℚ), (82066439187/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(95140464007/2000000000000:ℚ), (479268004853/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(66506772357487/10000000000000:ℚ), (16666567509681/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66506772357487,66666270038724)) (right:=powerIntervalFromScaled (91/50:ℚ) (66506772357487,66666270038724)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(11077368003863/400000000000:ℚ), (138932506760701/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-277389311201367/10000000000000:ℚ), (-138227466045861/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-138227466045861/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell16Weight28Data : MinorBoxPowers := ⟨⟨(408678969103,410332195933),(408678969103,410332195933)⟩,⟨(66506772357487,66666270038724),(66506772357487,66666270038724)⟩,⟨(0,2),(0,2)⟩,⟨(6191534048908,6201707586745),(6191534048908,6201707586745)⟩,⟨(245550349388591,245736682608539),(246546975071351,246734301408000)⟩⟩

private theorem minor310Cell16Weight28 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (1139/3125:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (1139/3125:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(252563583/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (1139/3125:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight28First p hp y hy)
  have boundY : minorWeight p (1139/3125 : ℝ) y (0 : ℝ)≤minorWeight p (1139/3125 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (1139/3125 : ℝ) y,minorWeight_swap p (1139/3125 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(1139/3125 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell16Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (1139/3125:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell16Weight28Data.range (RatInterval.point (1139/3125:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((252563583/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell16Weight29Corner0 : MinorBoxPowers := ⟨⟨(6633497826923,6636936518533),(6633497826923,6636936518533)⟩,⟨(6633497826923,6636936518533),(6633497826923,6636936518533)⟩,⟨(32719550825817,32768620900492),(32719550825817,32768620900492)⟩,⟨(7388523657883,7396185811456),(7388523657883,7396185811456)⟩,⟨(130566992612583,130646515340724),(130834595829491,130914345063291)⟩⟩
private theorem minor310Cell16Weight29Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (29782827/625000000 : ℝ)≤minorWeight p (10981/12500 : ℝ) (10981/12500 : ℝ) (18181/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (10981/12500:ℚ))
    (RatInterval.point_contains (10981/12500:ℚ)) (RatInterval.point_contains (18181/12500:ℚ))
  have h0 : (((29782827/625000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight29Corner0.range
    (RatInterval.point (10981/12500:ℚ)) (RatInterval.point (10981/12500:ℚ))
    (RatInterval.point (18181/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight29Corner1 : MinorBoxPowers := ⟨⟨(6633497826923,6636936518533),(6633497826923,6636936518533)⟩,⟨(32719550825817,32768620900492),(32719550825817,32768620900492)⟩,⟨(32719550825817,32768620900492),(32719550825817,32768620900492)⟩,⟨(13301350330604,13314396640027),(13301350330604,13314396640027)⟩,⟨(278251349631189,278470748013601),(278912054222823,279132130446912)⟩⟩
private theorem minor310Cell16Weight29Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (29782827/625000000 : ℝ)≤minorWeight p (10981/12500 : ℝ) (18181/12500 : ℝ) (18181/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (10981/12500:ℚ))
    (RatInterval.point_contains (18181/12500:ℚ)) (RatInterval.point_contains (18181/12500:ℚ))
  have h0 : (((29782827/625000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight29Corner1.range
    (RatInterval.point (10981/12500:ℚ)) (RatInterval.point (18181/12500:ℚ))
    (RatInterval.point (18181/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight29Corner2 : MinorBoxPowers := ⟨⟨(32719550825817,32768620900492),(32719550825817,32768620900492)⟩,⟨(6633497826923,6636936518533),(6633497826923,6636936518533)⟩,⟨(32719550825817,32768620900492),(32719550825817,32768620900492)⟩,⟨(13301350330604,13314396640027),(13301350330604,13314396640027)⟩,⟨(278251349631189,278470748013601),(278912054222823,279132130446912)⟩⟩
private theorem minor310Cell16Weight29Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (29782827/625000000 : ℝ)≤minorWeight p (18181/12500 : ℝ) (10981/12500 : ℝ) (18181/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (18181/12500:ℚ))
    (RatInterval.point_contains (10981/12500:ℚ)) (RatInterval.point_contains (18181/12500:ℚ))
  have h0 : (((29782827/625000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight29Corner2.range
    (RatInterval.point (18181/12500:ℚ)) (RatInterval.point (10981/12500:ℚ))
    (RatInterval.point (18181/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight29Corner3 : MinorBoxPowers := ⟨⟨(32719550825817,32768620900492),(32719550825817,32768620900492)⟩,⟨(32719550825817,32768620900492),(32719550825817,32768620900492)⟩,⟨(32719550825817,32768620900492),(32719550825817,32768620900492)⟩,⟨(23921237936380,23993041925061),(23921237936380,23993041925061)⟩,⟨(468115007927987,468541867415720),(469297810697836,469726029656277)⟩⟩
private theorem minor310Cell16Weight29Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (29782827/625000000 : ℝ)≤minorWeight p (18181/12500 : ℝ) (18181/12500 : ℝ) (18181/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (18181/12500:ℚ))
    (RatInterval.point_contains (18181/12500:ℚ)) (RatInterval.point_contains (18181/12500:ℚ))
  have h0 : (((29782827/625000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight29Corner3.range
    (RatInterval.point (18181/12500:ℚ)) (RatInterval.point (18181/12500:ℚ))
    (RatInterval.point (18181/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight29 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(10981/12500:ℚ), (18181/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(10981/12500:ℚ), (18181/12500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(10981/12500:ℚ), (18181/12500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (29782827/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(10981/12500:ℚ), (18181/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight29Corner0Sound p hp) (minor310Cell16Weight29Corner1Sound p hp) (minor310Cell16Weight29Corner2Sound p hp) (minor310Cell16Weight29Corner3Sound p hp)


private def minor310Cell16Weight30Corner0 : MinorBoxPowers := ⟨⟨(3361728458513,3366358816769),(3361728458513,3366358816769)⟩,⟨(7036802725317,7039925832206),(7036802725317,7039925832206)⟩,⟨(13715076920088,13720555559848),(13715076920088,13720555559848)⟩,⟨(5877317656319,5888025014037),(5877317656319,5888025014037)⟩,⟨(44025903624037,44041370405140),(44066593300951,44082084027242)⟩⟩
private theorem minor310Cell16Weight30Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1129880251/10000000000 : ℝ)≤minorWeight p (13291/18750 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (13291/18750:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1129880251/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight30Corner0.range
    (RatInterval.point (13291/18750:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight30Corner1 : MinorBoxPowers := ⟨⟨(3361728458513,3366358816769),(3361728458513,3366358816769)⟩,⟨(13715076920088,13720555559848),(13715076920088,13720555559848)⟩,⟨(13715076920088,13720555559848),(13715076920088,13720555559848)⟩,⟨(7517907874535,7525256799962),(7517907874535,7525256799962)⟩,⟨(66450683924793,66480514307589),(66507339993493,66537209247844)⟩⟩
private theorem minor310Cell16Weight30Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1129880251/10000000000 : ℝ)≤minorWeight p (13291/18750 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (13291/18750:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1129880251/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight30Corner1.range
    (RatInterval.point (13291/18750:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight30Corner2 : MinorBoxPowers := ⟨⟨(8734418373930,8735910782723),(8734418373930,8735910782723)⟩,⟨(7036802725317,7039925832206),(7036802725317,7039925832206)⟩,⟨(13715076920088,13720555559848),(13715076920088,13720555559848)⟩,⟨(8357243367445,8362381114956),(8357243367445,8362381114956)⟩,⟨(61775231148787,61801894143968),(61810846948098,61837533761810)⟩⟩
private theorem minor310Cell16Weight30Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1129880251/10000000000 : ℝ)≤minorWeight p (8983/9375 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (8983/9375:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1129880251/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight30Corner2.range
    (RatInterval.point (8983/9375:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight30Corner3 : MinorBoxPowers := ⟨⟨(8734418373930,8735910782723),(8734418373930,8735910782723)⟩,⟨(13715076920088,13720555559848),(13715076920088,13720555559848)⟩,⟨(13715076920088,13720555559848),(13715076920088,13720555559848)⟩,⟨(10687635531296,10690078262825),(10687635531296,10690078262825)⟩,⟨(87120042088820,87164745243275),(87170551474503,87215292525700)⟩⟩
private theorem minor310Cell16Weight30Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1129880251/10000000000 : ℝ)≤minorWeight p (8983/9375 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (8983/9375:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1129880251/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight30Corner3.range
    (RatInterval.point (8983/9375:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight30 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(13291/18750:ℚ), (8983/9375:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1129880251/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight30Corner0Sound p hp) (minor310Cell16Weight30Corner1Sound p hp) (minor310Cell16Weight30Corner2Sound p hp) (minor310Cell16Weight30Corner3Sound p hp)


private def minor310Cell16Weight31Corner0 : MinorBoxPowers := ⟨⟨(7036802725317,7039925832206),(7036802725317,7039925832206)⟩,⟨(7036802725317,7039925832206),(7036802725317,7039925832206)⟩,⟨(8734418373930,8735910782723),(8734418373930,8735910782723)⟩,⟨(7717179651584,7724031321667),(7717179651584,7724031321667)⟩,⟨(40086643802588,40099835920771),(40109550043934,40122755131979)⟩⟩
private theorem minor310Cell16Weight31Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (36165523/250000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (8983/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (8983/9375:ℚ))
  have h0 : (((36165523/250000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (8983/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight31Corner1 : MinorBoxPowers := ⟨⟨(7036802725317,7039925832206),(7036802725317,7039925832206)⟩,⟨(13715076920088,13720555559848),(13715076920088,13720555559848)⟩,⟨(8734418373930,8735910782723),(8734418373930,8735910782723)⟩,⟨(9871347622237,9871785375898),(9871347622237,9871785375898)⟩,⟨(61775231148787,61801894143968),(61810846948098,61837533761810)⟩⟩
private theorem minor310Cell16Weight31Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (36165523/250000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (8983/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (8983/9375:ℚ))
  have h0 : (((36165523/250000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (8983/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight31Corner2 : MinorBoxPowers := ⟨⟨(13715076920088,13720555559848),(13715076920088,13720555559848)⟩,⟨(7036802725317,7039925832206),(7036802725317,7039925832206)⟩,⟨(8734418373930,8735910782723),(8734418373930,8735910782723)⟩,⟨(9871347622237,9871785375898),(9871347622237,9871785375898)⟩,⟨(61775231148787,61801894143968),(61810846948098,61837533761810)⟩⟩
private theorem minor310Cell16Weight31Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (36165523/250000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (8983/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (8983/9375:ℚ))
  have h0 : (((36165523/250000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (8983/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight31Corner3 : MinorBoxPowers := ⟨⟨(13715076920088,13720555559848),(13715076920088,13720555559848)⟩,⟨(13715076920088,13720555559848),(13715076920088,13720555559848)⟩,⟨(8734418373930,8735910782723),(8734418373930,8735910782723)⟩,⟨(12616746676623,12626828488963),(12616746676623,12626828488963)⟩,⟨(87120042088820,87164745243275),(87170551474503,87215292525700)⟩⟩
private theorem minor310Cell16Weight31Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (36165523/250000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (8983/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (8983/9375:ℚ))
  have h0 : (((36165523/250000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (8983/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight31 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(13291/18750:ℚ), (8983/9375:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (36165523/250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(13291/18750:ℚ), (8983/9375:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight31Corner0Sound p hp) (minor310Cell16Weight31Corner1Sound p hp) (minor310Cell16Weight31Corner2Sound p hp) (minor310Cell16Weight31Corner3Sound p hp)


private theorem minor310Cell16Weight32First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (29711/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (29711/75000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (29711/75000 : ℝ)
  have h2 : (⟨(29711/75000:ℚ), (29711/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29711/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (267046202907/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (29711/75000:ℚ) (532117849015,534092405814)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(15774913942257/2500000000000:ℚ), (63246777436387/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63099655769028,63246777436387)) (right:=powerIntervalFromScaled (179/100:ℚ) (63099655769028,63246777436387)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15774913942257/2500000000000:ℚ), (63780869842201/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(18361999828787/2500000000000:ℚ), (74496055975691/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(106423569803/2000000000000:ℚ), (267046202907/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29711/75000:ℚ) (532117849015,534092405814)) (right:=powerIntervalFromScaled (29711/75000:ℚ) (532117849015,534092405814)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1107869361649/5000000000000:ℚ), (2226097147433/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14244380433543/2000000000000:ℚ), (72280317252393/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14244380433543/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight32Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((29711/75000 : ℝ)^p+(179/100 : ℝ)^p) (29711/75000 : ℝ) := by
  let v0 : ℝ := (29711/75000 : ℝ)
  have h0 : (⟨(29711/75000:ℚ), (29711/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29711/75000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(106423569803/2000000000000:ℚ), (267046202907/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29711/75000:ℚ) (532117849015,534092405814)) (right:=powerIntervalFromScaled (29711/75000:ℚ) (532117849015,534092405814)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(15774913942257/2500000000000:ℚ), (63246777436387/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63099655769028,63246777436387)) (right:=powerIntervalFromScaled (179/100:ℚ) (63099655769028,63246777436387)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(63631773618043/10000000000000:ℚ), (63780869842201/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(37033692245701/5000000000000:ℚ), (74496055975691/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1107869361649/5000000000000:ℚ), (2226097147433/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(71841287343969/10000000000000:ℚ), (72280317252393/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (71841287343969/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell16Weight32Data : MinorBoxPowers := ⟨⟨(532117849015,534092405814),(532117849015,534092405814)⟩,⟨(532117849015,534092405814),(532117849015,534092405814)⟩,⟨(63099655769028,63246777436387),(63099655769028,63246777436387)⟩,⟨(1149718792010,1158267263383),(1149718792010,1158267263383)⟩,⟨(228787675103351,228957451649069),(229695494783047,229866160715703)⟩⟩

private theorem minor310Cell16Weight32 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (29711/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (29711/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(50626297/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (29711/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (29711/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight32First p hp y hy)
  have boundY : minorWeight p (29711/75000 : ℝ) y (179/100 : ℝ)≤minorWeight p (29711/75000 : ℝ) (29711/75000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (29711/75000 : ℝ) y,minorWeight_swap p (29711/75000 : ℝ) (29711/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(29711/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell16Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (29711/75000:ℚ)) (RatInterval.point_contains (29711/75000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell16Weight32Data.range (RatInterval.point (29711/75000:ℚ)) (RatInterval.point (29711/75000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((50626297/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell16Weight33First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (29711/75000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (29711/75000 : ℝ)
  have h2 : (⟨(29711/75000:ℚ), (29711/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29711/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(15774913942257/2500000000000:ℚ), (123320342728223/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63099655769028,63246777436387)) (right:=powerIntervalFromScaled (221/100:ℚ) (122929794024889,123320342728223)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15774913942257/2500000000000:ℚ), (4932813709129/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(18361999828787/2500000000000:ℚ), (144038160306567/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(106423569803/2000000000000:ℚ), (267046202907/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29711/75000:ℚ) (532117849015,534092405814)) (right:=powerIntervalFromScaled (29711/75000:ℚ) (532117849015,534092405814)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1107869361649/5000000000000:ℚ), (2226097147433/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14244380433543/2000000000000:ℚ), (141822421583269/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14244380433543/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight33Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((29711/75000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (29711/75000 : ℝ)
  have h0 : (⟨(29711/75000:ℚ), (29711/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29711/75000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(106423569803/2000000000000:ℚ), (267046202907/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29711/75000:ℚ) (532117849015,534092405814)) (right:=powerIntervalFromScaled (29711/75000:ℚ) (532117849015,534092405814)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(106423569803/2000000000000:ℚ), (66761550727/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(619385176253/10000000000000:ℚ), (311909964997/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(15774913942257/2500000000000:ℚ), (63246777436387/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63099655769028,63246777436387)) (right:=powerIntervalFromScaled (179/100:ℚ) (63099655769028,63246777436387)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(32843370827779/1250000000000:ℚ), (131806284177431/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-262993183178609/10000000000000:ℚ), (-131061573346119/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-131061573346119/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell16Weight33Data : MinorBoxPowers := ⟨⟨(532117849015,534092405814),(532117849015,534092405814)⟩,⟨(63099655769028,63246777436387),(63099655769028,63246777436387)⟩,⟨(0,2),(0,2)⟩,⟨(6693112967147,6702322465427),(6693112967147,6702322465427)⟩,⟨(225601695421000,225768357460576),(226492557520088,226660089367869)⟩⟩

private theorem minor310Cell16Weight33 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (29711/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (29711/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(29708653/1000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (29711/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight33First p hp y hy)
  have boundY : minorWeight p (29711/75000 : ℝ) y (0 : ℝ)≤minorWeight p (29711/75000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (29711/75000 : ℝ) y,minorWeight_swap p (29711/75000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(29711/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell16Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (29711/75000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell16Weight33Data.range (RatInterval.point (29711/75000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((29708653/1000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell16Weight34Corner0 : MinorBoxPowers := ⟨⟨(5580099974019,5584211727814),(5580099974019,5584211727814)⟩,⟨(5580099974019,5584211727814),(5580099974019,5584211727814)⟩,⟨(36157864371588,36216665662284),(36157864371588,36216665662284)⟩,⟨(6503998760584,6513587368160),(6503998760584,6513587368160)⟩,⟨(136995994377825,137080994142154),(137322924128556,137408204354018)⟩⟩
private theorem minor310Cell16Weight34Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (8138389/200000000 : ℝ)≤minorWeight p (31193/37500 : ℝ) (31193/37500 : ℝ) (56293/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (31193/37500:ℚ))
    (RatInterval.point_contains (31193/37500:ℚ)) (RatInterval.point_contains (56293/37500:ℚ))
  have h0 : (((8138389/200000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight34Corner0.range
    (RatInterval.point (31193/37500:ℚ)) (RatInterval.point (31193/37500:ℚ))
    (RatInterval.point (56293/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight34Corner1 : MinorBoxPowers := ⟨⟨(5580099974019,5584211727814),(5580099974019,5584211727814)⟩,⟨(36157864371588,36216665662284),(36157864371588,36216665662284)⟩,⟨(36157864371588,36216665662284),(36157864371588,36216665662284)⟩,⟨(12949906725636,12961415603433),(12949906725636,12961415603433)⟩,⟨(317146793659522,317406702181392),(317981718835421,318242509878888)⟩⟩
private theorem minor310Cell16Weight34Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (8138389/200000000 : ℝ)≤minorWeight p (31193/37500 : ℝ) (56293/37500 : ℝ) (56293/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (31193/37500:ℚ))
    (RatInterval.point_contains (56293/37500:ℚ)) (RatInterval.point_contains (56293/37500:ℚ))
  have h0 : (((8138389/200000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight34Corner1.range
    (RatInterval.point (31193/37500:ℚ)) (RatInterval.point (56293/37500:ℚ))
    (RatInterval.point (56293/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight34Corner2 : MinorBoxPowers := ⟨⟨(36157864371588,36216665662284),(36157864371588,36216665662284)⟩,⟨(5580099974019,5584211727814),(5580099974019,5584211727814)⟩,⟨(36157864371588,36216665662284),(36157864371588,36216665662284)⟩,⟨(12949906725636,12961415603433),(12949906725636,12961415603433)⟩,⟨(317146793659522,317406702181392),(317981718835421,318242509878888)⟩⟩
private theorem minor310Cell16Weight34Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (8138389/200000000 : ℝ)≤minorWeight p (56293/37500 : ℝ) (31193/37500 : ℝ) (56293/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (56293/37500:ℚ))
    (RatInterval.point_contains (31193/37500:ℚ)) (RatInterval.point_contains (56293/37500:ℚ))
  have h0 : (((8138389/200000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight34Corner2.range
    (RatInterval.point (56293/37500:ℚ)) (RatInterval.point (31193/37500:ℚ))
    (RatInterval.point (56293/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight34Corner3 : MinorBoxPowers := ⟨⟨(36157864371588,36216665662284),(36157864371588,36216665662284)⟩,⟨(36157864371588,36216665662284),(36157864371588,36216665662284)⟩,⟨(36157864371588,36216665662284),(36157864371588,36216665662284)⟩,⟨(25746194028576,25830000993074),(25746194028576,25830000993074)⟩,⟨(553895796420548,554422983780270),(555413480271882,555942472628890)⟩⟩
private theorem minor310Cell16Weight34Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (8138389/200000000 : ℝ)≤minorWeight p (56293/37500 : ℝ) (56293/37500 : ℝ) (56293/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (56293/37500:ℚ))
    (RatInterval.point_contains (56293/37500:ℚ)) (RatInterval.point_contains (56293/37500:ℚ))
  have h0 : (((8138389/200000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight34Corner3.range
    (RatInterval.point (56293/37500:ℚ)) (RatInterval.point (56293/37500:ℚ))
    (RatInterval.point (56293/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight34 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(31193/37500:ℚ), (56293/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(31193/37500:ℚ), (56293/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(31193/37500:ℚ), (56293/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (8138389/200000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(31193/37500:ℚ), (56293/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight34Corner0Sound p hp) (minor310Cell16Weight34Corner1Sound p hp) (minor310Cell16Weight34Corner2Sound p hp) (minor310Cell16Weight34Corner3Sound p hp)


private def minor310Cell16Weight35Corner0 : MinorBoxPowers := ⟨⟨(3117648799451,3122240104016),(3117648799451,3122240104016)⟩,⟨(6669927378256,6673338807591),(6669927378256,6673338807591)⟩,⟨(14312840240663,14319329932961),(14312840240663,14319329932961)⟩,⟨(5604495089630,5615619447658),(5604495089630,5615619447658)⟩,⟨(43985353437957,44000796364831),(44029902818712,44045371952878)⟩⟩
private theorem minor310Cell16Weight35Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1060492349/10000000000 : ℝ)≤minorWeight p (25957/37500 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (25957/37500:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1060492349/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight35Corner0.range
    (RatInterval.point (25957/37500:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight35Corner1 : MinorBoxPowers := ⟨⟨(3117648799451,3122240104016),(3117648799451,3122240104016)⟩,⟨(14312840240663,14319329932961),(14312840240663,14319329932961)⟩,⟨(14312840240663,14319329932961),(14312840240663,14319329932961)⟩,⟨(7427922817558,7435490402609),(7427922817558,7435490402609)⟩,⟨(69944708036441,69976956717058),(70009916072394,70042210285096)⟩⟩
private theorem minor310Cell16Weight35Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1060492349/10000000000 : ℝ)≤minorWeight p (25957/37500 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (25957/37500:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1060492349/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight35Corner1.range
    (RatInterval.point (25957/37500:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight35Corner2 : MinorBoxPowers := ⟨⟨(9224856992206,9225796803812),(9224856992206,9225796803812)⟩,⟨(6669927378256,6673338807591),(6669927378256,6673338807591)⟩,⟨(14312840240663,14319329932961),(14312840240663,14319329932961)⟩,⟨(8360588363114,8365716702221),(8360588363114,8365716702221)⟩,⟨(64341266685985,64369658042294),(64380155145217,64408572884142)⟩⟩
private theorem minor310Cell16Weight35Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1060492349/10000000000 : ℝ)≤minorWeight p (36557/37500 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (36557/37500:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1060492349/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight35Corner2.range
    (RatInterval.point (36557/37500:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight35Corner3 : MinorBoxPowers := ⟨⟨(9224856992206,9225796803812),(9224856992206,9225796803812)⟩,⟨(14312840240663,14319329932961),(14312840240663,14319329932961)⟩,⟨(14312840240663,14319329932961),(14312840240663,14319329932961)⟩,⟨(11076820078368,11080713619592),(11076820078368,11080713619592)⟩,⟨(94067841311136,94117820882847),(94126100661163,94176125004769)⟩⟩
private theorem minor310Cell16Weight35Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1060492349/10000000000 : ℝ)≤minorWeight p (36557/37500 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (36557/37500:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1060492349/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight35Corner3.range
    (RatInterval.point (36557/37500:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight35 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(25957/37500:ℚ), (36557/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1060492349/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight35Corner0Sound p hp) (minor310Cell16Weight35Corner1Sound p hp) (minor310Cell16Weight35Corner2Sound p hp) (minor310Cell16Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell16Weight36Corner0 : MinorBoxPowers := ⟨⟨(6669927378256,6673338807591),(6669927378256,6673338807591)⟩,⟨(6669927378256,6673338807591),(6669927378256,6673338807591)⟩,⟨(9224856992206,9225796803812),(9224856992206,9225796803812)⟩,⟨(7418421785223,7426012240764),(7418421785223,7426012240764)⟩,⟨(39369156195399,39381943641420),(39391965722697,39404765986162)⟩⟩
private theorem minor310Cell16Weight36Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (691207981/5000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (36557/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (36557/37500:ℚ))
  have h0 : (((691207981/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (36557/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight36Corner1 : MinorBoxPowers := ⟨⟨(6669927378256,6673338807591),(6669927378256,6673338807591)⟩,⟨(14312840240663,14319329932961),(14312840240663,14319329932961)⟩,⟨(9224856992206,9225796803812),(9224856992206,9225796803812)⟩,⟨(9832012262922,9832582720484),(9832012262922,9832582720484)⟩,⟨(64341266685985,64369658042294),(64380155145217,64408572884142)⟩⟩
private theorem minor310Cell16Weight36Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (691207981/5000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (36557/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (36557/37500:ℚ))
  have h0 : (((691207981/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (36557/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight36Corner2 : MinorBoxPowers := ⟨⟨(14312840240663,14319329932961),(14312840240663,14319329932961)⟩,⟨(6669927378256,6673338807591),(6669927378256,6673338807591)⟩,⟨(9224856992206,9225796803812),(9224856992206,9225796803812)⟩,⟨(9832012262922,9832582720484),(9832012262922,9832582720484)⟩,⟨(64341266685985,64369658042294),(64380155145217,64408572884142)⟩⟩
private theorem minor310Cell16Weight36Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (691207981/5000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (36557/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (36557/37500:ℚ))
  have h0 : (((691207981/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (36557/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight36Corner3 : MinorBoxPowers := ⟨⟨(14312840240663,14319329932961),(14312840240663,14319329932961)⟩,⟨(14312840240663,14319329932961),(14312840240663,14319329932961)⟩,⟨(9224856992206,9225796803812),(9224856992206,9225796803812)⟩,⟨(13019057849708,13030866663692),(13019057849708,13030866663692)⟩,⟨(94067841311136,94117820882847),(94126100661163,94176125004769)⟩⟩
private theorem minor310Cell16Weight36Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (691207981/5000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (36557/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (36557/37500:ℚ))
  have h0 : (((691207981/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (36557/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight36 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(25957/37500:ℚ), (36557/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (691207981/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(25957/37500:ℚ), (36557/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight36Corner0Sound p hp) (minor310Cell16Weight36Corner1Sound p hp) (minor310Cell16Weight36Corner2Sound p hp) (minor310Cell16Weight36Corner3Sound p hp)


private theorem minor310Cell16Weight37First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (16043/37500:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (16043/37500 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (16043/37500 : ℝ)
  have h2 : (⟨(16043/37500:ℚ), (16043/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (16043/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (136244396891/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (16043/37500:ℚ) (678912292833,681221984455)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(29906947290747/5000000000000:ℚ), (59949302101601/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59813894581494,59949302101601)) (right:=powerIntervalFromScaled (44/25:ℚ) (59813894581494,59949302101601)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(29906947290747/5000000000000:ℚ), (7578815510757/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(69623373292859/10000000000000:ℚ), (35408226066257/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(678912292833/10000000000000:ℚ), (136244396891/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16043/37500:ℚ) (678912292833,681221984455)) (right:=powerIntervalFromScaled (16043/37500:ℚ) (678912292833,681221984455)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(706747696839/2500000000000:ℚ), (2839333231209/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(1335680801233/200000000000:ℚ), (33994730672579/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (1335680801233/200000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight37Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((16043/37500 : ℝ)^p+(44/25 : ℝ)^p) (16043/37500 : ℝ) := by
  let v0 : ℝ := (16043/37500 : ℝ)
  have h0 : (⟨(16043/37500:ℚ), (16043/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (16043/37500:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(678912292833/10000000000000:ℚ), (136244396891/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16043/37500:ℚ) (678912292833,681221984455)) (right:=powerIntervalFromScaled (16043/37500:ℚ) (678912292833,681221984455)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(29906947290747/5000000000000:ℚ), (59949302101601/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59813894581494,59949302101601)) (right:=powerIntervalFromScaled (44/25:ℚ) (59813894581494,59949302101601)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(60492806874327/10000000000000:ℚ), (7578815510757/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17603406800429/2500000000000:ℚ), (35408226066257/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(706747696839/2500000000000:ℚ), (2839333231209/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(67574293970507/10000000000000:ℚ), (33994730672579/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (67574293970507/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell16Weight37Data : MinorBoxPowers := ⟨⟨(678912292833,681221984455),(678912292833,681221984455)⟩,⟨(678912292833,681221984455),(678912292833,681221984455)⟩,⟨(59813894581494,59949302101601),(59813894581494,59949302101601)⟩,⟨(1375973537329,1385351716402),(1375973537329,1385351716402)⟩,⟨(211109415261349,211262047157420),(211923811753208,212077225963997)⟩⟩

private theorem minor310Cell16Weight37 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (16043/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (16043/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(65622451/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (16043/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (16043/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight37First p hp y hy)
  have boundY : minorWeight p (16043/37500 : ℝ) y (44/25 : ℝ)≤minorWeight p (16043/37500 : ℝ) (16043/37500 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (16043/37500 : ℝ) y,minorWeight_swap p (16043/37500 : ℝ) (16043/37500 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(16043/37500 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell16Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (16043/37500:ℚ)) (RatInterval.point_contains (16043/37500:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell16Weight37Data.range (RatInterval.point (16043/37500:ℚ)) (RatInterval.point (16043/37500:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((65622451/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell16Weight38First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (16043/37500 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (16043/37500 : ℝ)
  have h2 : (⟨(16043/37500:ℚ), (16043/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (16043/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(29906947290747/5000000000000:ℚ), (12870212632927/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59813894581494,59949302101601)) (right:=powerIntervalFromScaled (56/25:ℚ) (128287614640997,128702126329270)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(29906947290747/5000000000000:ℚ), (16087765791159/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(69623373292859/10000000000000:ℚ), (15032408355259/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(678912292833/10000000000000:ℚ), (136244396891/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16043/37500:ℚ) (678912292833,681221984455)) (right:=powerIntervalFromScaled (16043/37500:ℚ) (678912292833,681221984455)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(706747696839/2500000000000:ℚ), (2839333231209/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(1335680801233/200000000000:ℚ), (73748546382617/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (1335680801233/200000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight38Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((16043/37500 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (16043/37500 : ℝ)
  have h0 : (⟨(16043/37500:ℚ), (16043/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (16043/37500:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(678912292833/10000000000000:ℚ), (136244396891/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16043/37500:ℚ) (678912292833,681221984455)) (right:=powerIntervalFromScaled (16043/37500:ℚ) (678912292833,681221984455)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(678912292833/10000000000000:ℚ), (681221984457/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(790253908857/10000000000000:ℚ), (397833638923/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(29906947290747/5000000000000:ℚ), (59949302101601/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59813894581494,59949302101601)) (right:=powerIntervalFromScaled (44/25:ℚ) (59813894581494,59949302101601)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(249065057037341/10000000000000:ℚ), (249868691159473/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-31134804656327/1250000000000:ℚ), (-49653877951899/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-49653877951899/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell16Weight38Data : MinorBoxPowers := ⟨⟨(678912292833,681221984455),(678912292833,681221984455)⟩,⟨(59813894581494,59949302101601),(59813894581494,59949302101601)⟩,⟨(0,2),(0,2)⟩,⟨(7178998074165,7187150992372),(7178998074165,7187150992372)⟩,⟨(207178941097137,207327807883022),(207973810416075,208123437213248)⟩⟩

private theorem minor310Cell16Weight38 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (16043/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (16043/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(8672637/250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (16043/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight38First p hp y hy)
  have boundY : minorWeight p (16043/37500 : ℝ) y (0 : ℝ)≤minorWeight p (16043/37500 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (16043/37500 : ℝ) y,minorWeight_swap p (16043/37500 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(16043/37500 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell16Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (16043/37500:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell16Weight38Data.range (RatInterval.point (16043/37500:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((8672637/250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell16Weight39Corner0 : MinorBoxPowers := ⟨⟨(4647336361160,4651835016153),(4647336361160,4651835016153)⟩,⟨(4647336361160,4651835016153),(4647336361160,4651835016153)⟩,⟨(39835438132641,39905106341313),(39835438132641,39905106341313)⟩,⟨(5683358455476,5694366844645),(5683358455476,5694366844645)⟩,⟨(145945646346229,146038389034110),(146339371577446,146432457952060)⟩⟩
private theorem minor310Cell16Weight39Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (86234047/2500000000 : ℝ)≤minorWeight p (29443/37500 : ℝ) (29443/37500 : ℝ) (58043/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (29443/37500:ℚ))
    (RatInterval.point_contains (29443/37500:ℚ)) (RatInterval.point_contains (58043/37500:ℚ))
  have h0 : (((86234047/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight39Corner0.range
    (RatInterval.point (29443/37500:ℚ)) (RatInterval.point (29443/37500:ℚ))
    (RatInterval.point (58043/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight39Corner1 : MinorBoxPowers := ⟨⟨(4647336361160,4651835016153),(4647336361160,4651835016153)⟩,⟨(39835438132641,39905106341313),(39835438132641,39905106341313)⟩,⟨(39835438132641,39905106341313),(39835438132641,39905106341313)⟩,⟨(12547440709163,12557229443332),(12547440709163,12557229443332)⟩,⟨(362409954954147,362718425023483),(363451611371034,363761215476159)⟩⟩
private theorem minor310Cell16Weight39Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (86234047/2500000000 : ℝ)≤minorWeight p (29443/37500 : ℝ) (58043/37500 : ℝ) (58043/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (29443/37500:ℚ))
    (RatInterval.point_contains (58043/37500:ℚ)) (RatInterval.point_contains (58043/37500:ℚ))
  have h0 : (((86234047/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight39Corner1.range
    (RatInterval.point (29443/37500:ℚ)) (RatInterval.point (58043/37500:ℚ))
    (RatInterval.point (58043/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight39Corner2 : MinorBoxPowers := ⟨⟨(39835438132641,39905106341313),(39835438132641,39905106341313)⟩,⟨(4647336361160,4651835016153),(4647336361160,4651835016153)⟩,⟨(39835438132641,39905106341313),(39835438132641,39905106341313)⟩,⟨(12547440709163,12557229443332),(12547440709163,12557229443332)⟩,⟨(362409954954147,362718425023483),(363451611371034,363761215476159)⟩⟩
private theorem minor310Cell16Weight39Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (86234047/2500000000 : ℝ)≤minorWeight p (58043/37500 : ℝ) (29443/37500 : ℝ) (58043/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (58043/37500:ℚ))
    (RatInterval.point_contains (29443/37500:ℚ)) (RatInterval.point_contains (58043/37500:ℚ))
  have h0 : (((86234047/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight39Corner2.range
    (RatInterval.point (58043/37500:ℚ)) (RatInterval.point (29443/37500:ℚ))
    (RatInterval.point (58043/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight39Corner3 : MinorBoxPowers := ⟨⟨(39835438132641,39905106341313),(39835438132641,39905106341313)⟩,⟨(39835438132641,39905106341313),(39835438132641,39905106341313)⟩,⟨(39835438132641,39905106341313),(39835438132641,39905106341313)⟩,⟨(27648072673449,27744864683044),(27648072673449,27744864683044)⟩,⟨(652028029261062,652673844920566),(653949433161653,654597608373575)⟩⟩
private theorem minor310Cell16Weight39Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (86234047/2500000000 : ℝ)≤minorWeight p (58043/37500 : ℝ) (58043/37500 : ℝ) (58043/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (58043/37500:ℚ))
    (RatInterval.point_contains (58043/37500:ℚ)) (RatInterval.point_contains (58043/37500:ℚ))
  have h0 : (((86234047/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight39Corner3.range
    (RatInterval.point (58043/37500:ℚ)) (RatInterval.point (58043/37500:ℚ))
    (RatInterval.point (58043/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight39 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(29443/37500:ℚ), (58043/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(29443/37500:ℚ), (58043/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(29443/37500:ℚ), (58043/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (86234047/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(29443/37500:ℚ), (58043/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight39Corner0Sound p hp) (minor310Cell16Weight39Corner1Sound p hp) (minor310Cell16Weight39Corner2Sound p hp) (minor310Cell16Weight39Corner3Sound p hp)


private def minor310Cell16Weight40Corner0 : MinorBoxPowers := ⟨⟨(2885983570826,2890515493523),(2885983570826,2890515493523)⟩,⟨(6316362237694,6320027441933),(6316362237694,6320027441933)⟩,⟨(14928181472471,14935744968657),(14928181472471,14935744968657)⟩,⟨(5338905633970,5350392312490),(5338905633970,5350392312490)⟩,⟨(44077934033395,44093431435103),(44126424071882,44141950023751)⟩⟩
private theorem minor310Cell16Weight40Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (19871091/200000000 : ℝ)≤minorWeight p (2111/3125 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (2111/3125:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((19871091/200000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight40Corner0.range
    (RatInterval.point (2111/3125:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight40Corner1 : MinorBoxPowers := ⟨⟨(2885983570826,2890515493523),(2885983570826,2890515493523)⟩,⟨(14928181472471,14935744968657),(14928181472471,14935744968657)⟩,⟨(14928181472471,14935744968657),(14928181472471,14935744968657)⟩,⟨(7332508877362,7340304244778),(7332508877362,7340304244778)⟩,⟨(73691305496831,73726193240234),(73765827220984,73800767922684)⟩⟩
private theorem minor310Cell16Weight40Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (19871091/200000000 : ℝ)≤minorWeight p (2111/3125 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (2111/3125:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((19871091/200000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight40Corner1.range
    (RatInterval.point (2111/3125:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight40Corner2 : MinorBoxPowers := ⟨⟨(9733814933466,9734146518010),(9733814933466,9734146518010)⟩,⟨(6316362237694,6320027441933),(6316362237694,6320027441933)⟩,⟨(14928181472471,14935744968657),(14928181472471,14935744968657)⟩,⟨(8358241989367,8363376928553),(8358241989367,8363376928553)⟩,⟨(67129750923565,67160047963556),(67171940807467,67202266894411)⟩⟩
private theorem minor310Cell16Weight40Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (19871091/200000000 : ℝ)≤minorWeight p (6197/6250 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (6197/6250:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((19871091/200000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight40Corner2.range
    (RatInterval.point (6197/6250:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight40Corner3 : MinorBoxPowers := ⟨⟨(9733814933466,9734146518010),(9733814933466,9734146518010)⟩,⟨(14928181472471,14935744968657),(14928181472471,14935744968657)⟩,⟨(14928181472471,14935744968657),(14928181472471,14935744968657)⟩,⟨(11473874733637,11479297029758),(11473874733637,11479297029758)⟩,⟨(101462142708843,101517871391168),(101528865132496,101584646288234)⟩⟩
private theorem minor310Cell16Weight40Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (19871091/200000000 : ℝ)≤minorWeight p (6197/6250 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (6197/6250:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((19871091/200000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight40Corner3.range
    (RatInterval.point (6197/6250:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight40 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2111/3125:ℚ), (6197/6250:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (19871091/200000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight40Corner0Sound p hp) (minor310Cell16Weight40Corner1Sound p hp) (minor310Cell16Weight40Corner2Sound p hp) (minor310Cell16Weight40Corner3Sound p hp)


private def minor310Cell16Weight41Corner0 : MinorBoxPowers := ⟨⟨(6316362237694,6320027441933),(6316362237694,6320027441933)⟩,⟨(6316362237694,6320027441933),(6316362237694,6320027441933)⟩,⟨(9733814933466,9734146518010),(9733814933466,9734146518010)⟩,⟨(7126390674424,7134663555099),(7126390674424,7134663555099)⟩,⟨(38788673087898,38801135400457),(38811051357101,38823526165939)⟩⟩
private theorem minor310Cell16Weight41Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (20654863/156250000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (6197/6250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (6197/6250:ℚ))
  have h0 : (((20654863/156250000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (6197/6250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight41Corner1 : MinorBoxPowers := ⟨⟨(6316362237694,6320027441933),(6316362237694,6320027441933)⟩,⟨(14928181472471,14935744968657),(14928181472471,14935744968657)⟩,⟨(9733814933466,9734146518010),(9733814933466,9734146518010)⟩,⟨(9787459540638,9788179654846),(9787459540638,9788179654846)⟩,⟨(67129750923565,67160047963556),(67171940807467,67202266894411)⟩⟩
private theorem minor310Cell16Weight41Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (20654863/156250000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (6197/6250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (6197/6250:ℚ))
  have h0 : (((20654863/156250000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (6197/6250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight41Corner2 : MinorBoxPowers := ⟨⟨(14928181472471,14935744968657),(14928181472471,14935744968657)⟩,⟨(6316362237694,6320027441933),(6316362237694,6320027441933)⟩,⟨(9733814933466,9734146518010),(9733814933466,9734146518010)⟩,⟨(9787459540638,9788179654846),(9787459540638,9788179654846)⟩,⟨(67129750923565,67160047963556),(67171940807467,67202266894411)⟩⟩
private theorem minor310Cell16Weight41Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (20654863/156250000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (6197/6250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (6197/6250:ℚ))
  have h0 : (((20654863/156250000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (6197/6250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight41Corner3 : MinorBoxPowers := ⟨⟨(14928181472471,14935744968657),(14928181472471,14935744968657)⟩,⟨(14928181472471,14935744968657),(14928181472471,14935744968657)⟩,⟨(9733814933466,9734146518010),(9733814933466,9734146518010)⟩,⟨(13428588498339,13442199373582),(13428588498339,13442199373582)⟩,⟨(101462142708843,101517871391168),(101528865132496,101584646288234)⟩⟩
private theorem minor310Cell16Weight41Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (20654863/156250000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (6197/6250 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (6197/6250:ℚ))
  have h0 : (((20654863/156250000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (6197/6250:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight41 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(2111/3125:ℚ), (6197/6250:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (20654863/156250000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(2111/3125:ℚ), (6197/6250:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight41Corner0Sound p hp) (minor310Cell16Weight41Corner1Sound p hp) (minor310Cell16Weight41Corner2Sound p hp) (minor310Cell16Weight41Corner3Sound p hp)


private theorem minor310Cell16Weight42First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (11487/25000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (11487/25000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (11487/25000 : ℝ)
  have h2 : (⟨(11487/25000:ℚ), (11487/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11487/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (170781788469/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (11487/25000:ℚ) (851256866460,853908942345)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(14161781158701/2500000000000:ℚ), (56771458892509/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56647124634804,56771458892509)) (right:=powerIntervalFromScaled (173/100:ℚ) (56647124634804,56771458892509)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(14161781158701/2500000000000:ℚ), (28812683917427/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(65937253074911/10000000000000:ℚ), (6730642963111/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(42562843323/500000000000:ℚ), (170781788469/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11487/25000:ℚ) (851256866460,853908942345)) (right:=powerIntervalFromScaled (11487/25000:ℚ) (851256866460,853908942345)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3544633591939/10000000000000:ℚ), (1779546235847/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(62378160603217/10000000000000:ℚ), (63761796039171/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (62378160603217/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight42Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((11487/25000 : ℝ)^p+(173/100 : ℝ)^p) (11487/25000 : ℝ) := by
  let v0 : ℝ := (11487/25000 : ℝ)
  have h0 : (⟨(11487/25000:ℚ), (11487/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11487/25000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(42562843323/500000000000:ℚ), (170781788469/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11487/25000:ℚ) (851256866460,853908942345)) (right:=powerIntervalFromScaled (11487/25000:ℚ) (851256866460,853908942345)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(14161781158701/2500000000000:ℚ), (56771458892509/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56647124634804,56771458892509)) (right:=powerIntervalFromScaled (173/100:ℚ) (56647124634804,56771458892509)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3593648843829/625000000000:ℚ), (28812683917427/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(66928116067471/10000000000000:ℚ), (6730642963111/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(3544633591939/10000000000000:ℚ), (1779546235847/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(63369023595777/10000000000000:ℚ), (63761796039171/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (63369023595777/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell16Weight42Data : MinorBoxPowers := ⟨⟨(851256866460,853908942345),(851256866460,853908942345)⟩,⟨(851256866460,853908942345),(851256866460,853908942345)⟩,⟨(56647124634804,56771458892509),(56647124634804,56771458892509)⟩,⟨(1625753907676,1635899703365),(1625753907676,1635899703365)⟩,⟨(194969045138862,195106330099350),(195699038139550,195837010554151)⟩⟩

private theorem minor310Cell16Weight42 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (11487/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (11487/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(20976403/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (11487/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (11487/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight42First p hp y hy)
  have boundY : minorWeight p (11487/25000 : ℝ) y (173/100 : ℝ)≤minorWeight p (11487/25000 : ℝ) (11487/25000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (11487/25000 : ℝ) y,minorWeight_swap p (11487/25000 : ℝ) (11487/25000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(11487/25000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell16Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (11487/25000:ℚ)) (RatInterval.point_contains (11487/25000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell16Weight42Data.range (RatInterval.point (11487/25000:ℚ)) (RatInterval.point (11487/25000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((20976403/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell16Weight43First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (11487/25000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (11487/25000 : ℝ)
  have h2 : (⟨(11487/25000:ℚ), (11487/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11487/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(14161781158701/2500000000000:ℚ), (33560616047981/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56647124634804,56771458892509)) (right:=powerIntervalFromScaled (227/100:ℚ) (133802988074332,134242464191924)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(14161781158701/2500000000000:ℚ), (67121232095963/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(65937253074911/10000000000000:ℚ), (15679519817617/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(42562843323/500000000000:ℚ), (170781788469/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11487/25000:ℚ) (851256866460,853908942345)) (right:=powerIntervalFromScaled (11487/25000:ℚ) (851256866460,853908942345)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3544633591939/10000000000000:ℚ), (1779546235847/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(62378160603217/10000000000000:ℚ), (153250564584231/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (62378160603217/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight43Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((11487/25000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (11487/25000 : ℝ)
  have h0 : (⟨(11487/25000:ℚ), (11487/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11487/25000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(42562843323/500000000000:ℚ), (170781788469/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11487/25000:ℚ) (851256866460,853908942345)) (right:=powerIntervalFromScaled (11487/25000:ℚ) (851256866460,853908942345)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(42562843323/500000000000:ℚ), (853908942347/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(990862992559/10000000000000:ℚ), (498682822331/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(14161781158701/2500000000000:ℚ), (56771458892509/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56647124634804,56771458892509)) (right:=powerIntervalFromScaled (173/100:ℚ) (56647124634804,56771458892509)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(235878626979323/10000000000000:ℚ), (118311720331989/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-235632577671419/10000000000000:ℚ), (-234881261334661/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-234881261334661/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell16Weight43Data : MinorBoxPowers := ⟨⟨(851256866460,853908942345),(851256866460,853908942345)⟩,⟨(56647124634804,56771458892509),(56647124634804,56771458892509)⟩,⟨(0,2),(0,2)⟩,⟨(7648305938178,7655331484273),(7648305938178,7655331484273)⟩,⟨(190203194959651,190336007834722),(190911099528387,191044574898862)⟩⟩

private theorem minor310Cell16Weight43 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (11487/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (11487/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(402481751/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (11487/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight43First p hp y hy)
  have boundY : minorWeight p (11487/25000 : ℝ) y (0 : ℝ)≤minorWeight p (11487/25000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (11487/25000 : ℝ) y,minorWeight_swap p (11487/25000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(11487/25000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell16Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (11487/25000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell16Weight43Data.range (RatInterval.point (11487/25000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((402481751/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell16Weight44Corner0 : MinorBoxPowers := ⟨⟨(3827340683555,3831984704449),(3827340683555,3831984704449)⟩,⟨(3827340683555,3831984704449),(3827340683555,3831984704449)⟩,⟨(43760951555704,43842694084494),(43760951555704,43842694084494)⟩,⟨(4925374888741,4937334848898),(4925374888741,4937334848898)⟩,⟨(157559552446819,157662536125721),(158029584393057,158132986919883)⟩⟩
private theorem minor310Cell16Weight44Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (290464267/10000000000 : ℝ)≤minorWeight p (9231/12500 : ℝ) (9231/12500 : ℝ) (19931/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (9231/12500:ℚ))
    (RatInterval.point_contains (9231/12500:ℚ)) (RatInterval.point_contains (19931/12500:ℚ))
  have h0 : (((290464267/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight44Corner0.range
    (RatInterval.point (9231/12500:ℚ)) (RatInterval.point (9231/12500:ℚ))
    (RatInterval.point (19931/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight44Corner1 : MinorBoxPowers := ⟨⟨(3827340683555,3831984704449),(3827340683555,3831984704449)⟩,⟨(43760951555704,43842694084494),(43760951555704,43842694084494)⟩,⟨(43760951555704,43842694084494),(43760951555704,43842694084494)⟩,⟨(12094694294507,12102601312507),(12094694294507,12102601312507)⟩,⟨(414737883307330,415104160160303),(416024095231350,416391813553376)⟩⟩
private theorem minor310Cell16Weight44Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (290464267/10000000000 : ℝ)≤minorWeight p (9231/12500 : ℝ) (19931/12500 : ℝ) (19931/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (9231/12500:ℚ))
    (RatInterval.point_contains (19931/12500:ℚ)) (RatInterval.point_contains (19931/12500:ℚ))
  have h0 : (((290464267/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight44Corner1.range
    (RatInterval.point (9231/12500:ℚ)) (RatInterval.point (19931/12500:ℚ))
    (RatInterval.point (19931/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight44Corner2 : MinorBoxPowers := ⟨⟨(43760951555704,43842694084494),(43760951555704,43842694084494)⟩,⟨(3827340683555,3831984704449),(3827340683555,3831984704449)⟩,⟨(43760951555704,43842694084494),(43760951555704,43842694084494)⟩,⟨(12094694294507,12102601312507),(12094694294507,12102601312507)⟩,⟨(414737883307330,415104160160303),(416024095231350,416391813553376)⟩⟩
private theorem minor310Cell16Weight44Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (290464267/10000000000 : ℝ)≤minorWeight p (19931/12500 : ℝ) (9231/12500 : ℝ) (19931/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (19931/12500:ℚ))
    (RatInterval.point_contains (9231/12500:ℚ)) (RatInterval.point_contains (19931/12500:ℚ))
  have h0 : (((290464267/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight44Corner2.range
    (RatInterval.point (19931/12500:ℚ)) (RatInterval.point (9231/12500:ℚ))
    (RatInterval.point (19931/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight44Corner3 : MinorBoxPowers := ⟨⟨(43760951555704,43842694084494),(43760951555704,43842694084494)⟩,⟨(43760951555704,43842694084494),(43760951555704,43842694084494)⟩,⟨(43760951555704,43842694084494),(43760951555704,43842694084494)⟩,⟨(29627650251493,29738438563177),(29627650251493,29738438563177)⟩,⟨(763835942513370,764621177890145),(766240119412047,767028397543465)⟩⟩
private theorem minor310Cell16Weight44Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (290464267/10000000000 : ℝ)≤minorWeight p (19931/12500 : ℝ) (19931/12500 : ℝ) (19931/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (19931/12500:ℚ))
    (RatInterval.point_contains (19931/12500:ℚ)) (RatInterval.point_contains (19931/12500:ℚ))
  have h0 : (((290464267/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight44Corner3.range
    (RatInterval.point (19931/12500:ℚ)) (RatInterval.point (19931/12500:ℚ))
    (RatInterval.point (19931/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight44 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(9231/12500:ℚ), (19931/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(9231/12500:ℚ), (19931/12500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(9231/12500:ℚ), (19931/12500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (290464267/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(9231/12500:ℚ), (19931/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight44Corner0Sound p hp) (minor310Cell16Weight44Corner1Sound p hp) (minor310Cell16Weight44Corner2Sound p hp) (minor310Cell16Weight44Corner3Sound p hp)


private def minor310Cell16Weight45Corner0 : MinorBoxPowers := ⟨⟨(2666384352848,2670838310336),(2666384352848,2670838310336)⟩,⟨(5975842692920,5979728706117),(5975842692920,5979728706117)⟩,⟨(15561374941079,15570076925219),(15561374941079,15570076925219)⟩,⟨(5080501247236,5092297074808),(5080501247236,5092297074808)⟩,⟨(44302942372731,44318572362369),(44355484090914,44371145080247)⟩⟩
private theorem minor310Cell16Weight45Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (232308509/2500000000 : ℝ)≤minorWeight p (24707/37500 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (24707/37500:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((232308509/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight45Corner0.range
    (RatInterval.point (24707/37500:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight45Corner1 : MinorBoxPowers := ⟨⟨(2666384352848,2670838310336),(2666384352848,2670838310336)⟩,⟨(15561374941079,15570076925219),(15561374941079,15570076925219)⟩,⟨(15561374941079,15570076925219),(15561374941079,15570076925219)⟩,⟨(7231698885288,7239730307306),(7231698885288,7239730307306)⟩,⟨(77701814824811,77739577548878),(77786476497237,77824300450244)⟩⟩
private theorem minor310Cell16Weight45Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (232308509/2500000000 : ℝ)≤minorWeight p (24707/37500 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (24707/37500:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((232308509/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight45Corner1.range
    (RatInterval.point (24707/37500:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight45Corner2 : MinorBoxPowers := ⟨⟨(10261327870498,10261662532243),(10261327870498,10261662532243)⟩,⟨(5975842692920,5979728706117),(5975842692920,5979728706117)⟩,⟨(15561374941079,15570076925219),(15561374941079,15570076925219)⟩,⟨(8350204935724,8355362465160),(8350204935724,8355362465160)⟩,⟨(70149708595278,70182100467857),(70197721567712,70230146997684)⟩⟩
private theorem minor310Cell16Weight45Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (232308509/2500000000 : ℝ)≤minorWeight p (37807/37500 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (37807/37500:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((232308509/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight45Corner2.range
    (RatInterval.point (37807/37500:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight45Corner3 : MinorBoxPowers := ⟨⟨(10261327870498,10261662532243),(10261327870498,10261662532243)⟩,⟨(15561374941079,15570076925219),(15561374941079,15570076925219)⟩,⟨(15561374941079,15570076925219),(15561374941079,15570076925219)⟩,⟨(11878837777706,11885868103756),(11878837777706,11885868103756)⟩,⟨(109323350664002,109385331559552),(109402271399037,109464315758660)⟩⟩
private theorem minor310Cell16Weight45Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (232308509/2500000000 : ℝ)≤minorWeight p (37807/37500 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (37807/37500:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((232308509/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight45Corner3.range
    (RatInterval.point (37807/37500:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight45 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(24707/37500:ℚ), (37807/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (232308509/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight45Corner0Sound p hp) (minor310Cell16Weight45Corner1Sound p hp) (minor310Cell16Weight45Corner2Sound p hp) (minor310Cell16Weight45Corner3Sound p hp)


private def minor310Cell16Weight46Corner0 : MinorBoxPowers := ⟨⟨(5975842692920,5979728706117),(5975842692920,5979728706117)⟩,⟨(5975842692920,5979728706117),(5975842692920,5979728706117)⟩,⟨(10261327870498,10261662532243),(10261327870498,10261662532243)⟩,⟨(6841047571851,6849947754217),(6841047571851,6849947754217)⟩,⟨(38341377242412,38353590424365),(38364943229570,38377169506332)⟩⟩
private theorem minor310Cell16Weight46Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (316207389/2500000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (37807/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (37807/37500:ℚ))
  have h0 : (((316207389/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (37807/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight46Corner1 : MinorBoxPowers := ⟨⟨(5975842692920,5979728706117),(5975842692920,5979728706117)⟩,⟨(15561374941079,15570076925219),(15561374941079,15570076925219)⟩,⟨(10261327870498,10261662532243),(10261327870498,10261662532243)⟩,⟨(9737699823708,9738586266894),(9737699823708,9738586266894)⟩,⟨(70149708595278,70182100467857),(70197721567712,70230146997684)⟩⟩
private theorem minor310Cell16Weight46Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (316207389/2500000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (37807/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (37807/37500:ℚ))
  have h0 : (((316207389/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (37807/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight46Corner2 : MinorBoxPowers := ⟨⟨(15561374941079,15570076925219),(15561374941079,15570076925219)⟩,⟨(5975842692920,5979728706117),(5975842692920,5979728706117)⟩,⟨(10261327870498,10261662532243),(10261327870498,10261662532243)⟩,⟨(9737699823708,9738586266894),(9737699823708,9738586266894)⟩,⟨(70149708595278,70182100467857),(70197721567712,70230146997684)⟩⟩
private theorem minor310Cell16Weight46Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (316207389/2500000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (37807/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (37807/37500:ℚ))
  have h0 : (((316207389/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (37807/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight46Corner3 : MinorBoxPowers := ⟨⟨(15561374941079,15570076925219),(15561374941079,15570076925219)⟩,⟨(15561374941079,15570076925219),(15561374941079,15570076925219)⟩,⟨(10261327870498,10261662532243),(10261327870498,10261662532243)⟩,⟨(13845370195610,13860859299800),(13845370195610,13860859299800)⟩,⟨(109323350664002,109385331559552),(109402271399037,109464315758660)⟩⟩
private theorem minor310Cell16Weight46Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (316207389/2500000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (37807/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (37807/37500:ℚ))
  have h0 : (((316207389/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (37807/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight46 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(24707/37500:ℚ), (37807/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (316207389/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(24707/37500:ℚ), (37807/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight46Corner0Sound p hp) (minor310Cell16Weight46Corner1Sound p hp) (minor310Cell16Weight46Corner2Sound p hp) (minor310Cell16Weight46Corner3Sound p hp)


private theorem minor310Cell16Weight47First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (9209/18750:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (9209/18750 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (9209/18750 : ℝ)
  have h2 : (⟨(9209/18750:ℚ), (9209/18750:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9209/18750:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (32949001747/312500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (9209/18750:ℚ) (1051373640643,1054368055904)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(5359698836911/1000000000000:ℚ), (53710869488239/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53596988369110,53710869488239)) (right:=powerIntervalFromScaled (17/10:ℚ) (53596988369110,53710869488239)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(5359698836911/1000000000000:ℚ), (54765237544143/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15596723615411/2500000000000:ℚ), (1599144936289/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1051373640643/10000000000000:ℚ), (32949001747/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9209/18750:ℚ) (1051373640643,1054368055904)) (right:=powerIntervalFromScaled (9209/18750:ℚ) (1051373640643,1054368055904)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4377919839637/10000000000000:ℚ), (274662878563/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14498072101159/2500000000000:ℚ), (59587877611923/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14498072101159/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight47Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((9209/18750 : ℝ)^p+(17/10 : ℝ)^p) (9209/18750 : ℝ) := by
  let v0 : ℝ := (9209/18750 : ℝ)
  have h0 : (⟨(9209/18750:ℚ), (9209/18750:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9209/18750:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1051373640643/10000000000000:ℚ), (32949001747/312500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9209/18750:ℚ) (1051373640643,1054368055904)) (right:=powerIntervalFromScaled (9209/18750:ℚ) (1051373640643,1054368055904)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(5359698836911/1000000000000:ℚ), (53710869488239/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53596988369110,53710869488239)) (right:=powerIntervalFromScaled (17/10:ℚ) (53596988369110,53710869488239)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(54648362009753/10000000000000:ℚ), (54765237544143/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7951336672419/1250000000000:ℚ), (1599144936289/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(4377919839637/10000000000000:ℚ), (274662878563/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(7402010915293/1250000000000:ℚ), (59587877611923/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (7402010915293/1250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell16Weight47Data : MinorBoxPowers := ⟨⟨(1051373640643,1054368055904),(1051373640643,1054368055904)⟩,⟨(1051373640643,1054368055904),(1051373640643,1054368055904)⟩,⟨(53596988369110,53710869488239),(53596988369110,53710869488239)⟩,⟨(1899631512267,1910467595202),(1899631512267,1910467595202)⟩,⟨(180291473854453,180415077525313),(180945325992394,181069533265793)⟩⟩

private theorem minor310Cell16Weight47 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (9209/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (9209/18750:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(105965499/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (9209/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (9209/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight47First p hp y hy)
  have boundY : minorWeight p (9209/18750 : ℝ) y (17/10 : ℝ)≤minorWeight p (9209/18750 : ℝ) (9209/18750 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (9209/18750 : ℝ) y,minorWeight_swap p (9209/18750 : ℝ) (9209/18750 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(9209/18750 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell16Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (9209/18750:ℚ)) (RatInterval.point_contains (9209/18750:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell16Weight47Data.range (RatInterval.point (9209/18750:ℚ)) (RatInterval.point (9209/18750:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((105965499/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell16Weight48First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (9209/18750 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (9209/18750 : ℝ)
  have h2 : (⟨(9209/18750:ℚ), (9209/18750:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9209/18750:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(5359698836911/1000000000000:ℚ), (69971919662709/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53596988369110,53710869488239)) (right:=powerIntervalFromScaled (23/10:ℚ) (139478373136144,139943839325418)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(5359698836911/1000000000000:ℚ), (6997191966271/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15596723615411/2500000000000:ℚ), (163454404332091/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1051373640643/10000000000000:ℚ), (32949001747/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9209/18750:ℚ) (1051373640643,1054368055904)) (right:=powerIntervalFromScaled (9209/18750:ℚ) (1051373640643,1054368055904)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4377919839637/10000000000000:ℚ), (274662878563/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14498072101159/2500000000000:ℚ), (79538242246227/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14498072101159/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight48Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((9209/18750 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (9209/18750 : ℝ)
  have h0 : (⟨(9209/18750:ℚ), (9209/18750:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9209/18750:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1051373640643/10000000000000:ℚ), (32949001747/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9209/18750:ℚ) (1051373640643,1054368055904)) (right:=powerIntervalFromScaled (9209/18750:ℚ) (1051373640643,1054368055904)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1051373640643/10000000000000:ℚ), (527184027953/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(305949729427/2500000000000:ℚ), (1231501889299/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(5359698836911/1000000000000:ℚ), (53710869488239/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53596988369110,53710869488239)) (right:=powerIntervalFromScaled (17/10:ℚ) (53596988369110,53710869488239)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(111588929784487/5000000000000:ℚ), (223866904026981/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-222643105109273/10000000000000:ℚ), (-8877854307187/400000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-8877854307187/400000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell16Weight48Data : MinorBoxPowers := ⟨⟨(1051373640643,1054368055904),(1051373640643,1054368055904)⟩,⟨(53596988369110,53710869488239),(53596988369110,53710869488239)⟩,⟨(0,2),(0,2)⟩,⟨(8100261191021,8106107937752),(8100261191021,8106107937752)⟩,⟨(174597849813804,174716221423618),(175227110406789,175346058126170)⟩⟩

private theorem minor310Cell16Weight48 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (9209/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (9209/18750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(116068267/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (9209/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight48First p hp y hy)
  have boundY : minorWeight p (9209/18750 : ℝ) y (0 : ℝ)≤minorWeight p (9209/18750 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (9209/18750 : ℝ) y,minorWeight_swap p (9209/18750 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(9209/18750 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell16Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (9209/18750:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell16Weight48Data.range (RatInterval.point (9209/18750:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((116068267/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell16Weight49Corner0 : MinorBoxPowers := ⟨⟨(3112324873983,3116915064383),(3112324873983,3116915064383)⟩,⟨(3112324873983,3116915064383),(3112324873983,3116915064383)⟩,⟨(47943127121731,48038224489398),(47943127121731,48038224489398)⟩,⟨(4228770689727,4241253433266),(4228770689727,4241253433266)⟩,⟨(172020041852806,172136059028053),(172578053391648,172694579452999)⟩⟩
private theorem minor310Cell16Weight49Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (121542937/5000000000 : ℝ)≤minorWeight p (25943/37500 : ℝ) (25943/37500 : ℝ) (61543/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (25943/37500:ℚ))
    (RatInterval.point_contains (25943/37500:ℚ)) (RatInterval.point_contains (61543/37500:ℚ))
  have h0 : (((121542937/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight49Corner0.range
    (RatInterval.point (25943/37500:ℚ)) (RatInterval.point (25943/37500:ℚ))
    (RatInterval.point (61543/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight49Corner1 : MinorBoxPowers := ⟨⟨(3112324873983,3116915064383),(3112324873983,3116915064383)⟩,⟨(47943127121731,48038224489398),(47943127121731,48038224489398)⟩,⟨(47943127121731,48038224489398),(47943127121731,48038224489398)⟩,⟨(11592542049419,11598430519012),(11592542049419,11598430519012)⟩,⟨(474879900603641,475314544929902),(476454354572269,476890814025545)⟩⟩
private theorem minor310Cell16Weight49Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (121542937/5000000000 : ℝ)≤minorWeight p (25943/37500 : ℝ) (61543/37500 : ℝ) (61543/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (25943/37500:ℚ))
    (RatInterval.point_contains (61543/37500:ℚ)) (RatInterval.point_contains (61543/37500:ℚ))
  have h0 : (((121542937/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight49Corner1.range
    (RatInterval.point (25943/37500:ℚ)) (RatInterval.point (61543/37500:ℚ))
    (RatInterval.point (61543/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight49Corner2 : MinorBoxPowers := ⟨⟨(47943127121731,48038224489398),(47943127121731,48038224489398)⟩,⟨(3112324873983,3116915064383),(3112324873983,3116915064383)⟩,⟨(47943127121731,48038224489398),(47943127121731,48038224489398)⟩,⟨(11592542049419,11598430519012),(11592542049419,11598430519012)⟩,⟨(474879900603641,475314544929902),(476454354572269,476890814025545)⟩⟩
private theorem minor310Cell16Weight49Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (121542937/5000000000 : ℝ)≤minorWeight p (61543/37500 : ℝ) (25943/37500 : ℝ) (61543/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (61543/37500:ℚ))
    (RatInterval.point_contains (25943/37500:ℚ)) (RatInterval.point_contains (61543/37500:ℚ))
  have h0 : (((121542937/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight49Corner2.range
    (RatInterval.point (61543/37500:ℚ)) (RatInterval.point (25943/37500:ℚ))
    (RatInterval.point (61543/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight49Corner3 : MinorBoxPowers := ⟨⟨(47943127121731,48038224489398),(47943127121731,48038224489398)⟩,⟨(47943127121731,48038224489398),(47943127121731,48038224489398)⟩,⟨(47943127121731,48038224489398),(47943127121731,48038224489398)⟩,⟨(31685687564332,31811512227672),(31685687564332,31811512227672)⟩,⟨(890740036590439,891688209310109),(893717286430491,894669335842881)⟩⟩
private theorem minor310Cell16Weight49Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (121542937/5000000000 : ℝ)≤minorWeight p (61543/37500 : ℝ) (61543/37500 : ℝ) (61543/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (61543/37500:ℚ))
    (RatInterval.point_contains (61543/37500:ℚ)) (RatInterval.point_contains (61543/37500:ℚ))
  have h0 : (((121542937/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight49Corner3.range
    (RatInterval.point (61543/37500:ℚ)) (RatInterval.point (61543/37500:ℚ))
    (RatInterval.point (61543/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight49 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(25943/37500:ℚ), (61543/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(25943/37500:ℚ), (61543/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(25943/37500:ℚ), (61543/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (121542937/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(25943/37500:ℚ), (61543/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight49Corner0Sound p hp) (minor310Cell16Weight49Corner1Sound p hp) (minor310Cell16Weight49Corner2Sound p hp) (minor310Cell16Weight49Corner3Sound p hp)


private def minor310Cell16Weight50Corner0 : MinorBoxPowers := ⟨⟨(2458504167179,2462863279656),(2458504167179,2462863279656)⟩,⟨(5648104903057,5652180318071),(5648104903057,5652180318071)⟩,⟨(16212695567302,16222602675008),(16212695567302,16222602675008)⟩,⟨(4829233264556,4841286590661),(4829233264556,4841286590661)⟩,⟨(44660159809081,44676000847927),(44716894265804,44732768886672)⟩⟩
private theorem minor310Cell16Weight50Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (867647897/10000000000 : ℝ)≤minorWeight p (12041/18750 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (12041/18750:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((867647897/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight50Corner0.range
    (RatInterval.point (12041/18750:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight50Corner1 : MinorBoxPowers := ⟨⟨(2458504167179,2462863279656),(2458504167179,2462863279656)⟩,⟨(16212695567302,16222602675008),(16212695567302,16222602675008)⟩,⟨(16212695567302,16222602675008),(16212695567302,16222602675008)⟩,⟨(7125528162853,7133802999313),(7125528162853,7133802999313)⟩,⟨(81987996305837,82028885858375),(82083691996214,82124651977146)⟩⟩
private theorem minor310Cell16Weight50Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (867647897/10000000000 : ℝ)≤minorWeight p (12041/18750 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (12041/18750:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((867647897/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight50Corner1.range
    (RatInterval.point (12041/18750:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight50Corner2 : MinorBoxPowers := ⟨⟨(10807709822267,10808771170428),(10807709822267,10808771170428)⟩,⟨(5648104903057,5652180318071),(5648104903057,5652180318071)⟩,⟨(16212695567302,16222602675008),(16212695567302,16222602675008)⟩,⟨(8336479565947,8341675613047),(8336479565947,8341675613047)⟩,⟨(73411685297475,73446374490395),(73468621904802,73503351506367)⟩⟩
private theorem minor310Cell16Weight50Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (867647897/10000000000 : ℝ)≤minorWeight p (9608/9375 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (9608/9375:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((867647897/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight50Corner2.range
    (RatInterval.point (9608/9375:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight50Corner3 : MinorBoxPowers := ⟨⟨(10807709822267,10808771170428),(10807709822267,10808771170428)⟩,⟨(16212695567302,16222602675008),(16212695567302,16222602675008)⟩,⟨(16212695567302,16222602675008),(16212695567302,16222602675008)⟩,⟨(12291747119956,12300466072366),(12291747119956,12300466072366)⟩,⟨(117673705112856,117742474008150),(117769402635334,117838250157392)⟩⟩
private theorem minor310Cell16Weight50Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (867647897/10000000000 : ℝ)≤minorWeight p (9608/9375 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (9608/9375:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((867647897/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight50Corner3.range
    (RatInterval.point (9608/9375:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight50 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(12041/18750:ℚ), (9608/9375:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (867647897/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight50Corner0Sound p hp) (minor310Cell16Weight50Corner1Sound p hp) (minor310Cell16Weight50Corner2Sound p hp) (minor310Cell16Weight50Corner3Sound p hp)


private def minor310Cell16Weight51Corner0 : MinorBoxPowers := ⟨⟨(5648104903057,5652180318071),(5648104903057,5652180318071)⟩,⟨(5648104903057,5652180318071),(5648104903057,5652180318071)⟩,⟨(10807709822267,10808771170428),(10807709822267,10808771170428)⟩,⟨(6562353281369,6571826887924),(6562353281369,6571826887924)⟩,⟨(38024816566057,38036854179896),(38051506641151,38063559033558)⟩⟩
private theorem minor310Cell16Weight51Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1210933989/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (9608/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (9608/9375:ℚ))
  have h0 : (((1210933989/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (9608/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight51Corner1 : MinorBoxPowers := ⟨⟨(5648104903057,5652180318071),(5648104903057,5652180318071)⟩,⟨(16212695567302,16222602675008),(16212695567302,16222602675008)⟩,⟨(10807709822267,10808771170428),(10807709822267,10808771170428)⟩,⟨(9682744766996,9683813896595),(9682744766996,9683813896595)⟩,⟨(73411685297475,73446374490395),(73468621904802,73503351506367)⟩⟩
private theorem minor310Cell16Weight51Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1210933989/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (9608/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (9608/9375:ℚ))
  have h0 : (((1210933989/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (9608/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight51Corner2 : MinorBoxPowers := ⟨⟨(16212695567302,16222602675008),(16212695567302,16222602675008)⟩,⟨(5648104903057,5652180318071),(5648104903057,5652180318071)⟩,⟨(10807709822267,10808771170428),(10807709822267,10808771170428)⟩,⟨(9682744766996,9683813896595),(9682744766996,9683813896595)⟩,⟨(73411685297475,73446374490395),(73468621904802,73503351506367)⟩⟩
private theorem minor310Cell16Weight51Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1210933989/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (9608/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (9608/9375:ℚ))
  have h0 : (((1210933989/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (9608/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight51Corner3 : MinorBoxPowers := ⟨⟨(16212695567302,16222602675008),(16212695567302,16222602675008)⟩,⟨(16212695567302,16222602675008),(16212695567302,16222602675008)⟩,⟨(10807709822267,10808771170428),(10807709822267,10808771170428)⟩,⟨(14269434235430,14286878837959),(14269434235430,14286878837959)⟩,⟨(117673705112856,117742474008150),(117769402635334,117838250157392)⟩⟩
private theorem minor310Cell16Weight51Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1210933989/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (9608/9375 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (9608/9375:ℚ))
  have h0 : (((1210933989/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (9608/9375:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight51 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(12041/18750:ℚ), (9608/9375:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1210933989/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(12041/18750:ℚ), (9608/9375:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight51Corner0Sound p hp) (minor310Cell16Weight51Corner1Sound p hp) (minor310Cell16Weight51Corner2Sound p hp) (minor310Cell16Weight51Corner3Sound p hp)


private theorem minor310Cell16Weight52First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (39211/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (39211/75000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (39211/75000 : ℝ)
  have h2 : (⟨(39211/75000:ℚ), (39211/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (39211/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (256967862329/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (39211/75000:ℚ) (1281510599618,1284839311645)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(25330567460181/5000000000000:ℚ), (6345645310899/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50661134920362,50765162487192)) (right:=powerIntervalFromScaled (167/100:ℚ) (50661134920362,50765162487192)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(25330567460181/5000000000000:ℚ), (52050001798837/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(58969561047301/10000000000000:ℚ), (30397201050521/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(640755299809/5000000000000:ℚ), (256967862329/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (39211/75000:ℚ) (1281510599618,1284839311645)) (right:=powerIntervalFromScaled (39211/75000:ℚ) (1281510599618,1284839311645)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5336210136809/10000000000000:ℚ), (5355210250937/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(13403587699091/2500000000000:ℚ), (55458191964233/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (13403587699091/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight52Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((39211/75000 : ℝ)^p+(167/100 : ℝ)^p) (39211/75000 : ℝ) := by
  let v0 : ℝ := (39211/75000 : ℝ)
  have h0 : (⟨(39211/75000:ℚ), (39211/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (39211/75000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(640755299809/5000000000000:ℚ), (256967862329/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (39211/75000:ℚ) (1281510599618,1284839311645)) (right:=powerIntervalFromScaled (39211/75000:ℚ) (1281510599618,1284839311645)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(25330567460181/5000000000000:ℚ), (6345645310899/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50661134920362,50765162487192)) (right:=powerIntervalFromScaled (167/100:ℚ) (50661134920362,50765162487192)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(2597132275999/500000000000:ℚ), (52050001798837/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7557654923157/1250000000000:ℚ), (30397201050521/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(5336210136809/10000000000000:ℚ), (5355210250937/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(55106029134319/10000000000000:ℚ), (55458191964233/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (55106029134319/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell16Weight52Data : MinorBoxPowers := ⟨⟨(1281510599618,1284839311645),(1281510599618,1284839311645)⟩,⟨(1281510599618,1284839311645),(1281510599618,1284839311645)⟩,⟨(50661134920362,50765162487192),(50661134920362,50765162487192)⟩,⟨(2198152332298,2209586524171),(2198152332298,2209586524171)⟩,⟨(167003972757444,167115434906982),(167589225113917,167701216902113)⟩⟩

private theorem minor310Cell16Weight52 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (39211/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (39211/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(132307423/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (39211/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (39211/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight52First p hp y hy)
  have boundY : minorWeight p (39211/75000 : ℝ) y (167/100 : ℝ)≤minorWeight p (39211/75000 : ℝ) (39211/75000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (39211/75000 : ℝ) y,minorWeight_swap p (39211/75000 : ℝ) (39211/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(39211/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell16Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (39211/75000:ℚ)) (RatInterval.point_contains (39211/75000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell16Weight52Data.range (RatInterval.point (39211/75000:ℚ)) (RatInterval.point (39211/75000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((132307423/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell16Weight53First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (39211/75000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (39211/75000 : ℝ)
  have h2 : (⟨(39211/75000:ℚ), (39211/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (39211/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(25330567460181/5000000000000:ℚ), (145808740258327/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50661134920362,50765162487192)) (right:=powerIntervalFromScaled (233/100:ℚ) (145316233972968,145808740258327)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(25330567460181/5000000000000:ℚ), (145808740258329/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(58969561047301/10000000000000:ℚ), (170304608621729/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(640755299809/5000000000000:ℚ), (256967862329/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (39211/75000:ℚ) (1281510599618,1284839311645)) (right:=powerIntervalFromScaled (39211/75000:ℚ) (1281510599618,1284839311645)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5336210136809/10000000000000:ℚ), (5355210250937/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(13403587699091/2500000000000:ℚ), (4124209962123/250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (13403587699091/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight53Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((39211/75000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (39211/75000 : ℝ)
  have h0 : (⟨(39211/75000:ℚ), (39211/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (39211/75000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(640755299809/5000000000000:ℚ), (256967862329/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (39211/75000:ℚ) (1281510599618,1284839311645)) (right:=powerIntervalFromScaled (39211/75000:ℚ) (1281510599618,1284839311645)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(640755299809/5000000000000:ℚ), (1284839311647/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(298335667591/2000000000000:ℚ), (375173079001/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(25330567460181/5000000000000:ℚ), (6345645310899/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50661134920362,50765162487192)) (right:=powerIntervalFromScaled (167/100:ℚ) (50661134920362,50765162487192)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(210952965808387/10000000000000:ℚ), (211589197246617/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-105048759454331/5000000000000:ℚ), (-209452273492383/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-209452273492383/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell16Weight53Data : MinorBoxPowers := ⟨⟨(1281510599618,1284839311645),(1281510599618,1284839311645)⟩,⟨(50661134920362,50765162487192),(50661134920362,50765162487192)⟩,⟨(0,2),(0,2)⟩,⟨(8534178675405,8538812529846),(8534178675405,8538812529846)⟩,⟨(160288632641378,160394052827281),(160846897939091,160952817905056)⟩⟩

private theorem minor310Cell16Weight53 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (39211/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (39211/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(532714791/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (39211/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight53First p hp y hy)
  have boundY : minorWeight p (39211/75000 : ℝ) y (0 : ℝ)≤minorWeight p (39211/75000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (39211/75000 : ℝ) y,minorWeight_swap p (39211/75000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(39211/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell16Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (39211/75000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell16Weight53Data.range (RatInterval.point (39211/75000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((532714791/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell16Weight54Corner0 : MinorBoxPowers := ⟨⟨(2494583204614,2498960320017),(2494583204614,2498960320017)⟩,⟨(2494583204614,2498960320017),(2494583204614,2498960320017)⟩,⟨(52390729289834,52500536518583),(52390729289834,52500536518583)⟩,⟨(3592213636835,3604830837368),(3592213636835,3604830837368)⟩,⟨(189543641469980,189675837661541),(190203616405001,190336429674298)⟩⟩
private theorem minor310Cell16Weight54Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (37745939/2000000000 : ℝ)≤minorWeight p (24193/37500 : ℝ) (24193/37500 : ℝ) (63293/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (24193/37500:ℚ))
    (RatInterval.point_contains (24193/37500:ℚ)) (RatInterval.point_contains (63293/37500:ℚ))
  have h0 : (((37745939/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight54Corner0.range
    (RatInterval.point (24193/37500:ℚ)) (RatInterval.point (24193/37500:ℚ))
    (RatInterval.point (63293/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight54Corner1 : MinorBoxPowers := ⟨⟨(2494583204614,2498960320017),(2494583204614,2498960320017)⟩,⟨(52390729289834,52500536518583),(52390729289834,52500536518583)⟩,⟨(52390729289834,52500536518583),(52390729289834,52500536518583)⟩,⟨(11042008114532,11045769937328),(11042008114532,11045769937328)⟩,⟨(543637357656795,544152370558632),(545550185548517,546067465088742)⟩⟩
private theorem minor310Cell16Weight54Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (37745939/2000000000 : ℝ)≤minorWeight p (24193/37500 : ℝ) (63293/37500 : ℝ) (63293/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (24193/37500:ℚ))
    (RatInterval.point_contains (63293/37500:ℚ)) (RatInterval.point_contains (63293/37500:ℚ))
  have h0 : (((37745939/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight54Corner1.range
    (RatInterval.point (24193/37500:ℚ)) (RatInterval.point (63293/37500:ℚ))
    (RatInterval.point (63293/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight54Corner2 : MinorBoxPowers := ⟨⟨(52390729289834,52500536518583),(52390729289834,52500536518583)⟩,⟨(2494583204614,2498960320017),(2494583204614,2498960320017)⟩,⟨(52390729289834,52500536518583),(52390729289834,52500536518583)⟩,⟨(11042008114532,11045769937328),(11042008114532,11045769937328)⟩,⟨(543637357656795,544152370558632),(545550185548517,546067465088742)⟩⟩
private theorem minor310Cell16Weight54Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (37745939/2000000000 : ℝ)≤minorWeight p (63293/37500 : ℝ) (24193/37500 : ℝ) (63293/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (63293/37500:ℚ))
    (RatInterval.point_contains (24193/37500:ℚ)) (RatInterval.point_contains (63293/37500:ℚ))
  have h0 : (((37745939/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight54Corner2.range
    (RatInterval.point (63293/37500:ℚ)) (RatInterval.point (24193/37500:ℚ))
    (RatInterval.point (63293/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight54Corner3 : MinorBoxPowers := ⟨⟨(52390729289834,52500536518583),(52390729289834,52500536518583)⟩,⟨(52390729289834,52500536518583),(52390729289834,52500536518583)⟩,⟨(52390729289834,52500536518583),(52390729289834,52500536518583)⟩,⟨(33822930590133,33964860067676),(33822930590133,33964860067676)⟩,⟨(1034260949159753,1035398551500961),(1037913913695451,1039056402157026)⟩⟩
private theorem minor310Cell16Weight54Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (37745939/2000000000 : ℝ)≤minorWeight p (63293/37500 : ℝ) (63293/37500 : ℝ) (63293/37500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (63293/37500:ℚ))
    (RatInterval.point_contains (63293/37500:ℚ)) (RatInterval.point_contains (63293/37500:ℚ))
  have h0 : (((37745939/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight54Corner3.range
    (RatInterval.point (63293/37500:ℚ)) (RatInterval.point (63293/37500:ℚ))
    (RatInterval.point (63293/37500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight54 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(24193/37500:ℚ), (63293/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(24193/37500:ℚ), (63293/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(24193/37500:ℚ), (63293/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (37745939/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(24193/37500:ℚ), (63293/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight54Corner0Sound p hp) (minor310Cell16Weight54Corner1Sound p hp) (minor310Cell16Weight54Corner2Sound p hp) (minor310Cell16Weight54Corner3Sound p hp)


private def minor310Cell16Weight55Corner0 : MinorBoxPowers := ⟨⟨(2261997507218,2266246556397),(2261997507218,2266246556397)⟩,⟨(5332885808350,5337120753768),(5332885808350,5337120753768)⟩,⟨(16882418860708,16893599697794),(16882418860708,16893599697794)⟩,⟨(4585052378707,4597313086600),(4585052378707,4597313086600)⟩,⟨(45149837520886,45165968968233),(45210935930771,45227103701818)⟩⟩
private theorem minor310Cell16Weight55Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (161773823/2000000000 : ℝ)≤minorWeight p (7819/12500 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (7819/12500:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((161773823/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight55Corner0.range
    (RatInterval.point (7819/12500:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight55Corner1 : MinorBoxPowers := ⟨⟨(2261997507218,2266246556397),(2261997507218,2266246556397)⟩,⟨(16882418860708,16893599697794),(16882418860708,16893599697794)⟩,⟨(16882418860708,16893599697794),(16882418860708,16893599697794)⟩,⟨(7014034638191,7022559272206),(7014034638191,7022559272206)⟩,⟨(86562025872174,86606310815113),(86669720836670,86714086426543)⟩⟩
private theorem minor310Cell16Weight55Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (161773823/2000000000 : ℝ)≤minorWeight p (7819/12500 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (7819/12500:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((161773823/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight55Corner1.range
    (RatInterval.point (7819/12500:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight55Corner2 : MinorBoxPowers := ⟨⟨(11373662336042,11375513262865),(11373662336042,11375513262865)⟩,⟨(5332885808350,5337120753768),(5332885808350,5337120753768)⟩,⟨(16882418860708,16893599697794),(16882418860708,16893599697794)⟩,⟨(8317069923798,8322320308638),(8317069923798,8322320308638)⟩,⟨(76928255615755,76965459903130),(76994860011374,77032112308518)⟩⟩
private theorem minor310Cell16Weight55Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (161773823/2000000000 : ℝ)≤minorWeight p (13019/12500 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (13019/12500:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((161773823/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight55Corner2.range
    (RatInterval.point (13019/12500:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight55Corner3 : MinorBoxPowers := ⟨⟨(11373662336042,11375513262865),(11373662336042,11375513262865)⟩,⟨(16882418860708,16893599697794),(16882418860708,16893599697794)⟩,⟨(16882418860708,16893599697794),(16882418860708,16893599697794)⟩,⟨(12712640307235,12723129795573),(12712640307235,12723129795573)⟩,⟨(126537994260012,126614122625523),(126652314377701,126728538641059)⟩⟩
private theorem minor310Cell16Weight55Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (161773823/2000000000 : ℝ)≤minorWeight p (13019/12500 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (13019/12500:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((161773823/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight55Corner3.range
    (RatInterval.point (13019/12500:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight55 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(7819/12500:ℚ), (13019/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (161773823/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight55Corner0Sound p hp) (minor310Cell16Weight55Corner1Sound p hp) (minor310Cell16Weight55Corner2Sound p hp) (minor310Cell16Weight55Corner3Sound p hp)


private def minor310Cell16Weight56Corner0 : MinorBoxPowers := ⟨⟨(5332885808350,5337120753768),(5332885808350,5337120753768)⟩,⟨(5332885808350,5337120753768),(5332885808350,5337120753768)⟩,⟨(11373662336042,11375513262865),(11373662336042,11375513262865)⟩,⟨(6290268144783,6300262553231),(6290268144783,6300262553231)⟩,⟨(37838197848535,37850132253977),(37868040773973,37879991669240)⟩⟩
private theorem minor310Cell16Weight56Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1160023763/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (13019/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (13019/12500:ℚ))
  have h0 : (((1160023763/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (13019/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight56Corner1 : MinorBoxPowers := ⟨⟨(5332885808350,5337120753768),(5332885808350,5337120753768)⟩,⟨(16882418860708,16893599697794),(16882418860708,16893599697794)⟩,⟨(11373662336042,11375513262865),(11373662336042,11375513262865)⟩,⟨(9622607335068,9623875158620),(9622607335068,9623875158620)⟩,⟨(76928255615755,76965459903130),(76994860011374,77032112308518)⟩⟩
private theorem minor310Cell16Weight56Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1160023763/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (13019/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (13019/12500:ℚ))
  have h0 : (((1160023763/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (13019/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight56Corner2 : MinorBoxPowers := ⟨⟨(16882418860708,16893599697794),(16882418860708,16893599697794)⟩,⟨(5332885808350,5337120753768),(5332885808350,5337120753768)⟩,⟨(11373662336042,11375513262865),(11373662336042,11375513262865)⟩,⟨(9622607335068,9623875158620),(9622607335068,9623875158620)⟩,⟨(76928255615755,76965459903130),(76994860011374,77032112308518)⟩⟩
private theorem minor310Cell16Weight56Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1160023763/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (13019/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (13019/12500:ℚ))
  have h0 : (((1160023763/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (13019/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight56Corner3 : MinorBoxPowers := ⟨⟨(16882418860708,16893599697794),(16882418860708,16893599697794)⟩,⟨(16882418860708,16893599697794),(16882418860708,16893599697794)⟩,⟨(11373662336042,11375513262865),(11373662336042,11375513262865)⟩,⟨(14700811638586,14720290104281),(14700811638586,14720290104281)⟩,⟨(126537994260012,126614122625523),(126652314377701,126728538641059)⟩⟩
private theorem minor310Cell16Weight56Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (1160023763/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (13019/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (13019/12500:ℚ))
  have h0 : (((1160023763/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (13019/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight56 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(7819/12500:ℚ), (13019/12500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1160023763/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(7819/12500:ℚ), (13019/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight56Corner0Sound p hp) (minor310Cell16Weight56Corner1Sound p hp) (minor310Cell16Weight56Corner2Sound p hp) (minor310Cell16Weight56Corner3Sound p hp)


private theorem minor310Cell16Weight57First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (6931/12500:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (6931/12500 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (6931/12500 : ℝ)
  have h2 : (⟨(6931/12500:ℚ), (6931/12500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6931/12500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1547586536323/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (6931/12500:ℚ) (1543940239591,1547586536323)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(11959305054743/2500000000000:ℚ), (47931973508499/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47837220218972,47931973508499)) (right:=powerIntervalFromScaled (41/25:ℚ) (47837220218972,47931973508499)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(11959305054743/2500000000000:ℚ), (24739780022411/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(55682524334883/10000000000000:ℚ), (57792126132353/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1543940239591/10000000000000:ℚ), (1547586536323/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6931/12500:ℚ) (1543940239591,1547586536323)) (right:=powerIntervalFromScaled (6931/12500:ℚ) (1543940239591,1547586536323)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(803620894707/1250000000000:ℚ), (1290068136679/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(1538505739109/312500000000:ℚ), (51363158974697/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (1538505739109/312500000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight57Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((6931/12500 : ℝ)^p+(41/25 : ℝ)^p) (6931/12500 : ℝ) := by
  let v0 : ℝ := (6931/12500 : ℝ)
  have h0 : (⟨(6931/12500:ℚ), (6931/12500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6931/12500:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1543940239591/10000000000000:ℚ), (1547586536323/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6931/12500:ℚ) (1543940239591,1547586536323)) (right:=powerIntervalFromScaled (6931/12500:ℚ) (1543940239591,1547586536323)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(11959305054743/2500000000000:ℚ), (47931973508499/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47837220218972,47931973508499)) (right:=powerIntervalFromScaled (41/25:ℚ) (47837220218972,47931973508499)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(49381160458563/10000000000000:ℚ), (24739780022411/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(57479670773767/10000000000000:ℚ), (57792126132353/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(803620894707/1250000000000:ℚ), (1290068136679/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(12757332522593/2500000000000:ℚ), (51363158974697/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (12757332522593/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell16Weight57Data : MinorBoxPowers := ⟨⟨(1543940239591,1547586536323),(1543940239591,1547586536323)⟩,⟨(1543940239591,1547586536323),(1543940239591,1547586536323)⟩,⟨(47837220218972,47931973508499),(47837220218972,47931973508499)⟩,⟨(2521839421314,2533765055323),(2521839421314,2533765055323)⟩,⟨(155036512308284,155137253401947),(155560019632433,155661225246116)⟩⟩

private theorem minor310Cell16Weight57 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (6931/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (6931/12500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(20428777/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (6931/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (6931/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight57First p hp y hy)
  have boundY : minorWeight p (6931/12500 : ℝ) y (41/25 : ℝ)≤minorWeight p (6931/12500 : ℝ) (6931/12500 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (6931/12500 : ℝ) y,minorWeight_swap p (6931/12500 : ℝ) (6931/12500 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(6931/12500 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell16Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (6931/12500:ℚ)) (RatInterval.point_contains (6931/12500:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell16Weight57Data.range (RatInterval.point (6931/12500:ℚ)) (RatInterval.point (6931/12500:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((20428777/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell16Weight58First (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (6931/12500 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (6931/12500 : ℝ)
  have h2 : (⟨(6931/12500:ℚ), (6931/12500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6931/12500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(11959305054743/2500000000000:ℚ), (151839660978601/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47837220218972,47931973508499)) (right:=powerIntervalFromScaled (59/25:ℚ) (151319040008373,151839660978601)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(11959305054743/2500000000000:ℚ), (151839660978603/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(55682524334883/10000000000000:ℚ), (177348724023009/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1543940239591/10000000000000:ℚ), (1547586536323/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6931/12500:ℚ) (1543940239591,1547586536323)) (right:=powerIntervalFromScaled (6931/12500:ℚ) (1543940239591,1547586536323)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(803620894707/1250000000000:ℚ), (1290068136679/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(1538505739109/312500000000:ℚ), (170919756865353/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (1538505739109/312500000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell16Weight58Second (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((6931/12500 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (6931/12500 : ℝ)
  have h0 : (⟨(6931/12500:ℚ), (6931/12500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6931/12500:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(291/250:ℚ), (146/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1041/250:ℚ), (521/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1543940239591/10000000000000:ℚ), (1547586536323/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6931/12500:ℚ) (1543940239591,1547586536323)) (right:=powerIntervalFromScaled (6931/12500:ℚ) (1543940239591,1547586536323)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1543940239591/10000000000000:ℚ), (61903461453/400000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1797146438883/10000000000000:ℚ), (451895268607/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(11959305054743/2500000000000:ℚ), (47931973508499/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47837220218972,47931973508499)) (right:=powerIntervalFromScaled (41/25:ℚ) (47837220218972,47931973508499)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(199194184991799/10000000000000:ℚ), (3121569774741/156250000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-197983319144541/10000000000000:ℚ), (-197386603917371/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-197386603917371/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell16Weight58Data : MinorBoxPowers := ⟨⟨(1543940239591,1547586536323),(1543940239591,1547586536323)⟩,⟨(47837220218972,47931973508499),(47837220218972,47931973508499)⟩,⟨(0,2),(0,2)⟩,⟨(8949449653217,8952852103767),(8949449653217,8952852103767)⟩,⟨(147203669157617,147297510866533),(147697950408166,147792224625021)⟩⟩

private theorem minor310Cell16Weight58 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (6931/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (6931/12500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(304097451/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (6931/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell16Weight58First p hp y hy)
  have boundY : minorWeight p (6931/12500 : ℝ) y (0 : ℝ)≤minorWeight p (6931/12500 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (6931/12500 : ℝ) y,minorWeight_swap p (6931/12500 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(6931/12500 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell16Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell16Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (6931/12500:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell16Weight58Data.range (RatInterval.point (6931/12500:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((304097451/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell16Weight59Corner0 : MinorBoxPowers := ⟨⟨(1966496895000,1970539144323),(1966496895000,1970539144323)⟩,⟨(1966496895000,1970539144323),(1966496895000,1970539144323)⟩,⟨(57112563496518,57238511470655),(57112563496518,57238511470655)⟩,⟨(3014310338491,3026715257128),(3014310338491,3026715257128)⟩,⟨(210376748762871,210528677491325),(211155156842596,211307832658610)⟩⟩
private theorem minor310Cell16Weight59Corner0Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (71325097/5000000000 : ℝ)≤minorWeight p (7481/12500 : ℝ) (7481/12500 : ℝ) (21681/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (7481/12500:ℚ))
    (RatInterval.point_contains (7481/12500:ℚ)) (RatInterval.point_contains (21681/12500:ℚ))
  have h0 : (((71325097/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight59Corner0.range
    (RatInterval.point (7481/12500:ℚ)) (RatInterval.point (7481/12500:ℚ))
    (RatInterval.point (21681/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight59Corner1 : MinorBoxPowers := ⟨⟨(1966496895000,1970539144323),(1966496895000,1970539144323)⟩,⟨(57112563496518,57238511470655),(57112563496518,57238511470655)⟩,⟨(57112563496518,57238511470655),(57112563496518,57238511470655)⟩,⟨(10444288122388,10445848426961),(10444288122388,10445848426961)⟩,⟨(621863616337770,622472567725001),(624172011298293,624783771742568)⟩⟩
private theorem minor310Cell16Weight59Corner1Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (71325097/5000000000 : ℝ)≤minorWeight p (7481/12500 : ℝ) (21681/12500 : ℝ) (21681/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (7481/12500:ℚ))
    (RatInterval.point_contains (21681/12500:ℚ)) (RatInterval.point_contains (21681/12500:ℚ))
  have h0 : (((71325097/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight59Corner1.range
    (RatInterval.point (7481/12500:ℚ)) (RatInterval.point (21681/12500:ℚ))
    (RatInterval.point (21681/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight59Corner2 : MinorBoxPowers := ⟨⟨(57112563496518,57238511470655),(57112563496518,57238511470655)⟩,⟨(1966496895000,1970539144323),(1966496895000,1970539144323)⟩,⟨(57112563496518,57238511470655),(57112563496518,57238511470655)⟩,⟨(10444288122388,10445848426961),(10444288122388,10445848426961)⟩,⟨(621863616337770,622472567725001),(624172011298293,624783771742568)⟩⟩
private theorem minor310Cell16Weight59Corner2Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (71325097/5000000000 : ℝ)≤minorWeight p (21681/12500 : ℝ) (7481/12500 : ℝ) (21681/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (21681/12500:ℚ))
    (RatInterval.point_contains (7481/12500:ℚ)) (RatInterval.point_contains (21681/12500:ℚ))
  have h0 : (((71325097/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight59Corner2.range
    (RatInterval.point (21681/12500:ℚ)) (RatInterval.point (7481/12500:ℚ))
    (RatInterval.point (21681/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell16Weight59Corner3 : MinorBoxPowers := ⟨⟨(57112563496518,57238511470655),(57112563496518,57238511470655)⟩,⟨(57112563496518,57238511470655),(57112563496518,57238511470655)⟩,⟨(57112563496518,57238511470655),(57112563496518,57238511470655)⟩,⟨(36040111182129,36199241984344),(36040111182129,36199241984344)⟩,⟨(1196023365418316,1197380126256674),(1200468186214202,1201831045710689)⟩⟩
private theorem minor310Cell16Weight59Corner3Sound (p : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p) :
    (71325097/5000000000 : ℝ)≤minorWeight p (21681/12500 : ℝ) (21681/12500 : ℝ) (21681/12500 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell16Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (21681/12500:ℚ))
    (RatInterval.point_contains (21681/12500:ℚ)) (RatInterval.point_contains (21681/12500:ℚ))
  have h0 : (((71325097/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell16Weight59Corner3.range
    (RatInterval.point (21681/12500:ℚ)) (RatInterval.point (21681/12500:ℚ))
    (RatInterval.point (21681/12500:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell16Weight59 (p x y z : ℝ) (hp : (⟨(791/250:ℚ), (396/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(7481/12500:ℚ), (21681/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(7481/12500:ℚ), (21681/12500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(7481/12500:ℚ), (21681/12500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (71325097/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(791/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(7481/12500:ℚ), (21681/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell16Weight59Corner0Sound p hp) (minor310Cell16Weight59Corner1Sound p hp) (minor310Cell16Weight59Corner2Sound p hp) (minor310Cell16Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((7583/9375 : ℚ) : ℝ) ≤ x ∧ x ≤ ((16091/18750 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1580618141/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((7583/9375 : ℚ) : ℝ) ≤ z ∧ z ≤ ((16091/18750 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1927435919/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((9511/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((15461/75000 : ℚ) : ℝ))) (hy : (((9511/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((15461/75000 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(6812981/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((9511/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((15461/75000 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((9511/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((15461/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(9511/75000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(1179657/125000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((41693/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((45793/37500 : ℚ) : ℝ))) (hy : (((41693/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((45793/37500 : ℚ) : ℝ))) (hz : (((41693/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((45793/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (861720291/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((29707/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((32807/37500 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (23492401/156250000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((29707/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((32807/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (366810433/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((892/9375 : ℚ) : ℝ) ≤ x ∧ x ≤ ((4459/18750 : ℚ) : ℝ))) (hy : (((892/9375 : ℚ) : ℝ) ≤ y ∧ y ≤ ((4459/18750 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(4021/3906250 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((892/9375 : ℚ) : ℝ) ≤ x ∧ x ≤ ((4459/18750 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((892/9375 : ℚ) : ℝ) ≤ z ∧ z ≤ ((4459/18750 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(892/9375 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(118722149/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((39943/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((47543/37500 : ℚ) : ℝ))) (hy : (((39943/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((47543/37500 : ℚ) : ℝ))) (hz : (((39943/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((47543/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (153958459/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((4847/6250 : ℚ) : ℝ) ≤ x ∧ x ≤ ((2786/3125 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (11144679/78125000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((4847/6250 : ℚ) : ℝ) ≤ z ∧ z ≤ ((2786/3125 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1746524543/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((1587/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((6737/25000 : ℚ) : ℝ))) (hy : (((1587/25000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((6737/25000 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(7463321/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((1587/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((6737/25000 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((1587/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((6737/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(1587/25000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(73178643/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((12731/12500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((16431/12500 : ℚ) : ℝ))) (hy : (((12731/12500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((16431/12500 : ℚ) : ℝ))) (hz : (((12731/12500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((16431/12500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (690481373/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((28457/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((34057/37500 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (54008021/400000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((28457/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((34057/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (832203353/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((1193/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((11293/37500 : ℚ) : ℝ))) (hy : (((1193/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((11293/37500 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(5240889/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((1193/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((11293/37500 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((1193/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((11293/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(1193/37500 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(177619473/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((36443/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((51043/37500 : ℚ) : ℝ))) (hy : (((36443/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((51043/37500 : ℚ) : ℝ))) (hz : (((36443/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((51043/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (621695803/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((6958/9375 : ℚ) : ℝ) ≤ x ∧ x ≤ ((17341/18750 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (127505219/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((6958/9375 : ℚ) : ℝ) ≤ z ∧ z ≤ ((17341/18750 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (396823013/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((11/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((24961/75000 : ℚ) : ℝ))) (hy : (((11/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((24961/75000 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(7173989/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((11/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((24961/75000 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((11/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((24961/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(11/75000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(26610671/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((34693/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((52793/37500 : ℚ) : ℝ))) (hy : (((34693/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((52793/37500 : ℚ) : ℝ))) (hz : (((34693/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((52793/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (138346843/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((9069/12500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((11769/12500 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1201495089/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((9069/12500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((11769/12500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (15148097/100000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1139/3125 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((1139/3125 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(7691533/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1139/3125 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1139/3125 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(252563583/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((10981/12500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((18181/12500 : ℚ) : ℝ))) (hy : (((10981/12500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((18181/12500 : ℚ) : ℝ))) (hz : (((10981/12500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((18181/12500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (29782827/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((13291/18750 : ℚ) : ℝ) ≤ x ∧ x ≤ ((8983/9375 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1129880251/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((13291/18750 : ℚ) : ℝ) ≤ z ∧ z ≤ ((8983/9375 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (36165523/250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((29711/75000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((29711/75000 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(50626297/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((29711/75000 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((29711/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(29708653/1000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((31193/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((56293/37500 : ℚ) : ℝ))) (hy : (((31193/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56293/37500 : ℚ) : ℝ))) (hz : (((31193/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56293/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (8138389/200000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((25957/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((36557/37500 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1060492349/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((25957/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((36557/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (691207981/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((16043/37500 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((16043/37500 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(65622451/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((16043/37500 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((16043/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(8672637/250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((29443/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((58043/37500 : ℚ) : ℝ))) (hy : (((29443/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((58043/37500 : ℚ) : ℝ))) (hz : (((29443/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((58043/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (86234047/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((2111/3125 : ℚ) : ℝ) ≤ x ∧ x ≤ ((6197/6250 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (19871091/200000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((2111/3125 : ℚ) : ℝ) ≤ z ∧ z ≤ ((6197/6250 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (20654863/156250000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((11487/25000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((11487/25000 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(20976403/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((11487/25000 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((11487/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(402481751/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((9231/12500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((19931/12500 : ℚ) : ℝ))) (hy : (((9231/12500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((19931/12500 : ℚ) : ℝ))) (hz : (((9231/12500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((19931/12500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (290464267/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((24707/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((37807/37500 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (232308509/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((24707/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((37807/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (316207389/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((9209/18750 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((9209/18750 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(105965499/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((9209/18750 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((9209/18750 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(116068267/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((25943/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((61543/37500 : ℚ) : ℝ))) (hy : (((25943/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((61543/37500 : ℚ) : ℝ))) (hz : (((25943/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((61543/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (121542937/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((12041/18750 : ℚ) : ℝ) ≤ x ∧ x ≤ ((9608/9375 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (867647897/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((12041/18750 : ℚ) : ℝ) ≤ z ∧ z ≤ ((9608/9375 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1210933989/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((39211/75000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((39211/75000 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(132307423/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((39211/75000 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((39211/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(532714791/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((24193/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((63293/37500 : ℚ) : ℝ))) (hy : (((24193/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((63293/37500 : ℚ) : ℝ))) (hz : (((24193/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((63293/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (37745939/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((7819/12500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((13019/12500 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (161773823/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((7819/12500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((13019/12500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1160023763/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((6931/12500 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((6931/12500 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(20428777/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((6931/12500 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((6931/12500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(304097451/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((791/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((396/125 : ℚ) : ℝ)))
    (hx : (((7481/12500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((21681/12500 : ℚ) : ℝ))) (hy : (((7481/12500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((21681/12500 : ℚ) : ℝ))) (hz : (((7481/12500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((21681/12500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (71325097/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell16Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell16Weight59⟩

#print axioms solution
