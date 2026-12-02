-- Prove2me | solution 1 for Hlawka310.movingContactCell5Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:55:44.457807+00:00
-- url     : https://prove2.me/submissions/1836c4a4-d2d8-455b-8a3b-ff625c822d49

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

private def minor310Cell5Weight0Corner0 : MinorBoxPowers := ⟨⟨(5347407493527,5351695170544),(5347407493527,5351695170544)⟩,⟨(9538822865393,9539399548083),(9538822865393,9539399548083)⟩,⟨(10475482889421,10476106769623),(10475482889421,10476106769623)⟩,⟨(7848914496910,7855682838463),(7848914496910,7855682838463)⟩,⟨(47732343421914,47750577300445),(47749692479024,47767937226624)⟩⟩
private theorem minor310Cell5Weight0Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (1596931171/10000000000 : ℝ)≤minorWeight p (245527/300000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (245527/300000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1596931171/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight0Corner0.range
    (RatInterval.point (245527/300000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight0Corner1 : MinorBoxPowers := ⟨⟨(5347407493527,5351695170544),(5347407493527,5351695170544)⟩,⟨(10475482889421,10476106769623),(10475482889421,10476106769623)⟩,⟨(10475482889421,10476106769623),(10475482889421,10476106769623)⟩,⟨(8118113267258,8124138718267),(8118113267258,8124138718267)⟩,⟨(50730037019176,50750171348090),(50747971796436,50768117628444)⟩⟩
private theorem minor310Cell5Weight0Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (1596931171/10000000000 : ℝ)≤minorWeight p (245527/300000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (245527/300000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1596931171/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight0Corner1.range
    (RatInterval.point (245527/300000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight0Corner2 : MinorBoxPowers := ⟨⟨(6420298548764,6423942304167),(6420298548764,6423942304167)⟩,⟨(9538822865393,9539399548083),(9538822865393,9539399548083)⟩,⟨(10475482889421,10476106769623),(10475482889421,10476106769623)⟩,⟨(8382655701501,8387920239340),(8382655701501,8387920239340)⟩,⟨(51172169346979,51192587703498),(51187919958357,51208348450411)⟩⟩
private theorem minor310Cell5Weight0Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (1596931171/10000000000 : ℝ)≤minorWeight p (260327/300000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (260327/300000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1596931171/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight0Corner2.range
    (RatInterval.point (260327/300000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight0Corner3 : MinorBoxPowers := ⟨⟨(6420298548764,6423942304167),(6420298548764,6423942304167)⟩,⟨(10475482889421,10476106769623),(10475482889421,10476106769623)⟩,⟨(10475482889421,10476106769623),(10475482889421,10476106769623)⟩,⟨(8670160503342,8674564513795),(8670160503342,8674564513795)⟩,⟨(54253918275570,54276341872300),(54270203088406,54292637397271)⟩⟩
private theorem minor310Cell5Weight0Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (1596931171/10000000000 : ℝ)≤minorWeight p (260327/300000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (260327/300000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1596931171/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight0Corner3.range
    (RatInterval.point (260327/300000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight0 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(245527/300000:ℚ), (260327/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1596931171/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight0Corner0Sound p hp) (minor310Cell5Weight0Corner1Sound p hp) (minor310Cell5Weight0Corner2Sound p hp) (minor310Cell5Weight0Corner3Sound p hp)


private def minor310Cell5Weight1Corner0 : MinorBoxPowers := ⟨⟨(9538822865393,9539399548083),(9538822865393,9539399548083)⟩,⟨(9538822865393,9539399548083),(9538822865393,9539399548083)⟩,⟨(6420298548764,6423942304167),(6420298548764,6423942304167)⟩,⟨(9665952267225,9667121039498),(9665952267225,9667121039498)⟩,⟨(48163741585298,48182246187972),(48178961077212,48197475248189)⟩⟩
private theorem minor310Cell5Weight1Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (238041681/1250000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (260327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (260327/300000:ℚ))
  have h0 : (((238041681/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (260327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight1Corner1 : MinorBoxPowers := ⟨⟨(9538822865393,9539399548083),(9538822865393,9539399548083)⟩,⟨(10475482889421,10476106769623),(10475482889421,10476106769623)⟩,⟨(6420298548764,6423942304167),(6420298548764,6423942304167)⟩,⟨(9997471035280,9997480034024),(9997471035280,9997480034024)⟩,⟨(51172169346979,51192587703498),(51187919958357,51208348450411)⟩⟩
private theorem minor310Cell5Weight1Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (238041681/1250000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (260327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (260327/300000:ℚ))
  have h0 : (((238041681/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (260327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight1Corner2 : MinorBoxPowers := ⟨⟨(10475482889421,10476106769623),(10475482889421,10476106769623)⟩,⟨(9538822865393,9539399548083),(9538822865393,9539399548083)⟩,⟨(6420298548764,6423942304167),(6420298548764,6423942304167)⟩,⟨(9997471035280,9997480034024),(9997471035280,9997480034024)⟩,⟨(51172169346979,51192587703498),(51187919958357,51208348450411)⟩⟩
private theorem minor310Cell5Weight1Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (238041681/1250000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (260327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (260327/300000:ℚ))
  have h0 : (((238041681/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (260327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight1Corner3 : MinorBoxPowers := ⟨⟨(10475482889421,10476106769623),(10475482889421,10476106769623)⟩,⟨(10475482889421,10476106769623),(10475482889421,10476106769623)⟩,⟨(6420298548764,6423942304167),(6420298548764,6423942304167)⟩,⟨(10339128539128,10340360094701),(10339128539128,10340360094701)⟩,⟨(54253918275570,54276341872300),(54270203088406,54292637397271)⟩⟩
private theorem minor310Cell5Weight1Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (238041681/1250000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (260327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (260327/300000:ℚ))
  have h0 : (((238041681/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (260327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight1 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(245527/300000:ℚ), (260327/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (238041681/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(245527/300000:ℚ), (260327/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight1Corner0Sound p hp) (minor310Cell5Weight1Corner1Sound p hp) (minor310Cell5Weight1Corner2Sound p hp) (minor310Cell5Weight1Corner3Sound p hp)


private theorem minor310Cell5Weight2First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(35173/300000:ℚ), (58973/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (58973/300000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (58973/300000 : ℝ)
  have h2 : (⟨(58973/300000:ℚ), (58973/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (58973/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(12354677219/10000000000000:ℚ), (31245662673/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35173/300000:ℚ) (12354677219,12461061829)) (right:=powerIntervalFromScaled (58973/300000:ℚ) (62086026130,62491325346)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(82934384451723/10000000000000:ℚ), (83159618924741/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (82934384451723,83159618924741)) (right:=powerIntervalFromScaled (197/100:ℚ) (82934384451723,83159618924741)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(41473369564471/5000000000000:ℚ), (83222110250087/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(18580069564883/2000000000000:ℚ), (46770825960549/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(6208602613/1000000000000:ℚ), (31245662673/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (58973/300000:ℚ) (62086026130,62491325346)) (right:=powerIntervalFromScaled (58973/300000:ℚ) (62086026130,62491325346)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(51158885531/2000000000000:ℚ), (257714225727/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(2895082299959/312500000000:ℚ), (93285857493443/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (2895082299959/312500000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight2Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((58973/300000 : ℝ)^p+(197/100 : ℝ)^p) (58973/300000 : ℝ) := by
  let v0 : ℝ := (58973/300000 : ℝ)
  have h0 : (⟨(58973/300000:ℚ), (58973/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (58973/300000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(6208602613/1000000000000:ℚ), (31245662673/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (58973/300000:ℚ) (62086026130,62491325346)) (right:=powerIntervalFromScaled (58973/300000:ℚ) (62086026130,62491325346)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(82934384451723/10000000000000:ℚ), (83159618924741/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (82934384451723,83159618924741)) (right:=powerIntervalFromScaled (197/100:ℚ) (82934384451723,83159618924741)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(82996470477853/10000000000000:ℚ), (83222110250087/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(18591209387039/2000000000000:ℚ), (46770825960549/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(51158885531/2000000000000:ℚ), (257714225727/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(23174583177367/2500000000000:ℚ), (93285857493443/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (23174583177367/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell5Weight2Data : MinorBoxPowers := ⟨⟨(62086026130,62491325346),(62086026130,62491325346)⟩,⟨(62086026130,62491325346),(62086026130,62491325346)⟩,⟨(82934384451723,83159618924741),(82934384451723,83159618924741)⟩,⟨(258142707441,261524033013),(258142707441,261524033013)⟩,⟨(350021142268443,350325363923588),(351622479819995,351928485807677)⟩⟩

private theorem minor310Cell5Weight2 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(35173/300000:ℚ), (58973/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(35173/300000:ℚ), (58973/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(466979/625000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(35173/300000:ℚ), (58973/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(35173/300000:ℚ), (58973/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight2First p hp y hy)
  have boundY : minorWeight p (58973/300000 : ℝ) y (197/100 : ℝ)≤minorWeight p (58973/300000 : ℝ) (58973/300000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (58973/300000 : ℝ) y,minorWeight_swap p (58973/300000 : ℝ) (58973/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(58973/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell5Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (58973/300000:ℚ)) (RatInterval.point_contains (58973/300000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell5Weight2Data.range (RatInterval.point (58973/300000:ℚ)) (RatInterval.point (58973/300000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((466979/625000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell5Weight3First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(35173/300000 : ℝ)^p) (58973/300000 : ℝ) := by
  let v0 : ℝ := (35173/300000 : ℝ)
  have h0 : (⟨(35173/300000:ℚ), (35173/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35173/300000:ℚ)
  let v2 : ℝ := (58973/300000 : ℝ)
  have h2 : (⟨(58973/300000:ℚ), (58973/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (58973/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(82934384451723/10000000000000:ℚ), (4566543791987/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (82934384451723,83159618924741)) (right:=powerIntervalFromScaled (203/100:ℚ) (91072579661844,91330875839740)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(12354677219/10000000000000:ℚ), (12461061829/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35173/300000:ℚ) (12354677219,12461061829)) (right:=powerIntervalFromScaled (35173/300000:ℚ) (12354677219,12461061829)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(41473369564471/5000000000000:ℚ), (91343336901569/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(18580069564883/2000000000000:ℚ), (25667477669341/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(6208602613/1000000000000:ℚ), (31245662673/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (58973/300000:ℚ) (62086026130,62491325346)) (right:=powerIntervalFromScaled (58973/300000:ℚ) (62086026130,62491325346)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(51158885531/2000000000000:ℚ), (257714225727/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(2895082299959/312500000000:ℚ), (102414116249709/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (2895082299959/312500000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight3Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((58973/300000 : ℝ)^p+(35173/300000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (58973/300000 : ℝ)
  have h0 : (⟨(58973/300000:ℚ), (58973/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (58973/300000:ℚ)
  let v2 : ℝ := (35173/300000 : ℝ)
  have h2 : (⟨(35173/300000:ℚ), (35173/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35173/300000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(6208602613/1000000000000:ℚ), (31245662673/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (58973/300000:ℚ) (62086026130,62491325346)) (right:=powerIntervalFromScaled (58973/300000:ℚ) (62086026130,62491325346)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(12354677219/10000000000000:ℚ), (12461061829/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35173/300000:ℚ) (12354677219,12461061829)) (right:=powerIntervalFromScaled (35173/300000:ℚ) (12354677219,12461061829)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(74440703349/10000000000000:ℚ), (2998095487/400000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(333494351/40000000000:ℚ), (16849296637/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(82934384451723/10000000000000:ℚ), (83159618924741/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (82934384451723,83159618924741)) (right:=powerIntervalFromScaled (197/100:ℚ) (82934384451723,83159618924741)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(170844831970549/5000000000000:ℚ), (5358597944463/156250000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-171433447428941/5000000000000:ℚ), (-341605417457913/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-341605417457913/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell5Weight3Data : MinorBoxPowers := ⟨⟨(62086026130,62491325346),(62086026130,62491325346)⟩,⟨(82934384451723,83159618924741),(82934384451723,83159618924741)⟩,⟨(12354677219,12461061829),(12354677219,12461061829)⟩,⟨(3442785526757,3455874604103),(3442785526757,3455874604103)⟩,⟨(349669234810217,349973064583118),(351267803042479,351573413668129)⟩⟩

private theorem minor310Cell5Weight3 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(35173/300000:ℚ), (58973/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(35173/300000:ℚ), (58973/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(35173/300000 : ℝ)^p) : minorWeight p x y z≤(24708169/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(35173/300000:ℚ), (58973/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(35173/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight3First p hp y hy)
  have boundY : minorWeight p (58973/300000 : ℝ) y (35173/300000 : ℝ)≤minorWeight p (58973/300000 : ℝ) (197/100 : ℝ) (35173/300000 : ℝ) := by
    rw [minorWeight_swap p (58973/300000 : ℝ) y,minorWeight_swap p (58973/300000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(58973/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell5Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (58973/300000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (35173/300000:ℚ))
  have exactUpper : ((minor310Cell5Weight3Data.range (RatInterval.point (58973/300000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (35173/300000:ℚ))).hi:ℝ)≤
      (((24708169/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell5Weight4Corner0 : MinorBoxPowers := ⟨⟨(13548953117545,13554229971550),(13548953117545,13554229971550)⟩,⟨(13548953117545,13554229971550),(13548953117545,13554229971550)⟩,⟨(18199305301588,18213282093550),(18199305301588,18213282093550)⟩,⟨(12436596868752,12446286013732),(12436596868752,12446286013732)⟩,⟨(126433924700675,126512332535261),(126548939873571,126627447169190)⟩⟩
private theorem minor310Cell5Weight4Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (110834679/1250000000 : ℝ)≤minorWeight p (330673/300000 : ℝ) (330673/300000 : ℝ) (363473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (330673/300000:ℚ))
    (RatInterval.point_contains (330673/300000:ℚ)) (RatInterval.point_contains (363473/300000:ℚ))
  have h0 : (((110834679/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight4Corner0.range
    (RatInterval.point (330673/300000:ℚ)) (RatInterval.point (330673/300000:ℚ))
    (RatInterval.point (363473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight4Corner1 : MinorBoxPowers := ⟨⟨(13548953117545,13554229971550),(13548953117545,13554229971550)⟩,⟨(18199305301588,18213282093550),(18199305301588,18213282093550)⟩,⟨(18199305301588,18213282093550),(18199305301588,18213282093550)⟩,⟨(13826230326807,13842237642625),(13826230326807,13842237642625)⟩,⟨(148986126029545,149084498716670),(149152636835459,149251160203510)⟩⟩
private theorem minor310Cell5Weight4Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (110834679/1250000000 : ℝ)≤minorWeight p (330673/300000 : ℝ) (363473/300000 : ℝ) (363473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (330673/300000:ℚ))
    (RatInterval.point_contains (363473/300000:ℚ)) (RatInterval.point_contains (363473/300000:ℚ))
  have h0 : (((110834679/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight4Corner1.range
    (RatInterval.point (330673/300000:ℚ)) (RatInterval.point (363473/300000:ℚ))
    (RatInterval.point (363473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight4Corner2 : MinorBoxPowers := ⟨⟨(18199305301588,18213282093550),(18199305301588,18213282093550)⟩,⟨(13548953117545,13554229971550),(13548953117545,13554229971550)⟩,⟨(18199305301588,18213282093550),(18199305301588,18213282093550)⟩,⟨(13826230326807,13842237642625),(13826230326807,13842237642625)⟩,⟨(148986126029545,149084498716670),(149152636835459,149251160203510)⟩⟩
private theorem minor310Cell5Weight4Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (110834679/1250000000 : ℝ)≤minorWeight p (363473/300000 : ℝ) (330673/300000 : ℝ) (363473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (363473/300000:ℚ))
    (RatInterval.point_contains (330673/300000:ℚ)) (RatInterval.point_contains (363473/300000:ℚ))
  have h0 : (((110834679/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight4Corner2.range
    (RatInterval.point (363473/300000:ℚ)) (RatInterval.point (330673/300000:ℚ))
    (RatInterval.point (363473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight4Corner3 : MinorBoxPowers := ⟨⟨(18199305301588,18213282093550),(18199305301588,18213282093550)⟩,⟨(18199305301588,18213282093550),(18199305301588,18213282093550)⟩,⟨(18199305301588,18213282093550),(18199305301588,18213282093550)⟩,⟨(15371137865717,15394756535685),(15371137865717,15394756535685)⟩,⟨(173012607154897,173133169117812),(173235820638385,173356592761295)⟩⟩
private theorem minor310Cell5Weight4Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (110834679/1250000000 : ℝ)≤minorWeight p (363473/300000 : ℝ) (363473/300000 : ℝ) (363473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (363473/300000:ℚ))
    (RatInterval.point_contains (363473/300000:ℚ)) (RatInterval.point_contains (363473/300000:ℚ))
  have h0 : (((110834679/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight4Corner3.range
    (RatInterval.point (363473/300000:ℚ)) (RatInterval.point (363473/300000:ℚ))
    (RatInterval.point (363473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight4 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(330673/300000:ℚ), (363473/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(330673/300000:ℚ), (363473/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(330673/300000:ℚ), (363473/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (110834679/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(330673/300000:ℚ), (363473/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight4Corner0Sound p hp) (minor310Cell5Weight4Corner1Sound p hp) (minor310Cell5Weight4Corner2Sound p hp) (minor310Cell5Weight4Corner3Sound p hp)


private def minor310Cell5Weight5Corner0 : MinorBoxPowers := ⟨⟨(5014515976283,5018949767023),(5014515976283,5018949767023)⟩,⟨(9092323888461,9093431735870),(9092323888461,9093431735870)⟩,⟨(10966098464218,10967395119818),(10966098464218,10967395119818)⟩,⟨(7538332494187,7545917135820),(7538332494187,7545917135820)⟩,⟨(46823089908611,46840756317292),(46844539524620,46862219270724)⟩⟩
private theorem minor310Cell5Weight5Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (1524674129/10000000000 : ℝ)≤minorWeight p (240527/300000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (240527/300000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1524674129/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight5Corner0.range
    (RatInterval.point (240527/300000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight5Corner1 : MinorBoxPowers := ⟨⟨(5014515976283,5018949767023),(5014515976283,5018949767023)⟩,⟨(10966098464218,10967395119818),(10966098464218,10967395119818)⟩,⟨(10966098464218,10967395119818),(10966098464218,10967395119818)⟩,⟨(8064415585301,8070591785819),(8064415585301,8070591785819)⟩,⟨(52848049600824,52869552962873),(52871197660324,52892716100934)⟩⟩
private theorem minor310Cell5Weight5Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (1524674129/10000000000 : ℝ)≤minorWeight p (240527/300000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (240527/300000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1524674129/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight5Corner1.range
    (RatInterval.point (240527/300000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight5Corner2 : MinorBoxPowers := ⟨⟨(6813440055156,6816788169281),(6813440055156,6816788169281)⟩,⟨(9092323888461,9093431735870),(9092323888461,9093431735870)⟩,⟨(10966098464218,10967395119818),(10966098464218,10967395119818)⟩,⟨(8417390684107,8422553091799),(8417390684107,8422553091799)⟩,⟨(52601738273620,52623081343130),(52620651955371,52642007323397)⟩⟩
private theorem minor310Cell5Weight5Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (1524674129/10000000000 : ℝ)≤minorWeight p (265327/300000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (265327/300000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1524674129/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight5Corner2.range
    (RatInterval.point (265327/300000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight5Corner3 : MinorBoxPowers := ⟨⟨(6813440055156,6816788169281),(6813440055156,6816788169281)⟩,⟨(10966098464218,10967395119818),(10966098464218,10967395119818)⟩,⟨(10966098464218,10967395119818),(10966098464218,10967395119818)⟩,⟨(9004821248311,9008181056697),(9004821248311,9008181056697)⟩,⟨(58906834926881,58932366485197),(58927284845449,58952830267256)⟩⟩
private theorem minor310Cell5Weight5Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (1524674129/10000000000 : ℝ)≤minorWeight p (265327/300000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (265327/300000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1524674129/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight5Corner3.range
    (RatInterval.point (265327/300000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight5 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(240527/300000:ℚ), (265327/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1524674129/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight5Corner0Sound p hp) (minor310Cell5Weight5Corner1Sound p hp) (minor310Cell5Weight5Corner2Sound p hp) (minor310Cell5Weight5Corner3Sound p hp)


private def minor310Cell5Weight6Corner0 : MinorBoxPowers := ⟨⟨(9092323888461,9093431735870),(9092323888461,9093431735870)⟩,⟨(9092323888461,9093431735870),(9092323888461,9093431735870)⟩,⟨(6813440055156,6816788169281),(6813440055156,6816788169281)⟩,⟨(9338193280106,9340469029101),(9338193280106,9340469029101)⟩,⟨(46588566944275,46606087682989),(46605983180283,46623514726892)⟩⟩
private theorem minor310Cell5Weight6Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (906193051/5000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (265327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (265327/300000:ℚ))
  have h0 : (((906193051/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (265327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight6Corner1 : MinorBoxPowers := ⟨⟨(9092323888461,9093431735870),(9092323888461,9093431735870)⟩,⟨(10966098464218,10967395119818),(10966098464218,10967395119818)⟩,⟨(6813440055156,6816788169281),(6813440055156,6816788169281)⟩,⟨(9989884564620,9989920544465),(9989884564620,9989920544465)⟩,⟨(52601738273620,52623081343130),(52620651955371,52642007323397)⟩⟩
private theorem minor310Cell5Weight6Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (906193051/5000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (265327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (265327/300000:ℚ))
  have h0 : (((906193051/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (265327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight6Corner2 : MinorBoxPowers := ⟨⟨(10966098464218,10967395119818),(10966098464218,10967395119818)⟩,⟨(9092323888461,9093431735870),(9092323888461,9093431735870)⟩,⟨(6813440055156,6816788169281),(6813440055156,6816788169281)⟩,⟨(9989884564620,9989920544465),(9989884564620,9989920544465)⟩,⟨(52601738273620,52623081343130),(52620651955371,52642007323397)⟩⟩
private theorem minor310Cell5Weight6Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (906193051/5000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (265327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (265327/300000:ℚ))
  have h0 : (((906193051/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (265327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight6Corner3 : MinorBoxPowers := ⟨⟨(10966098464218,10967395119818),(10966098464218,10967395119818)⟩,⟨(10966098464218,10967395119818),(10966098464218,10967395119818)⟩,⟨(6813440055156,6816788169281),(6813440055156,6816788169281)⟩,⟨(10684529028871,10687055902672),(10684529028871,10687055902672)⟩,⟨(58906834926881,58932366485197),(58927284845449,58952830267256)⟩⟩
private theorem minor310Cell5Weight6Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (906193051/5000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (265327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (265327/300000:ℚ))
  have h0 : (((906193051/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (265327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight6 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(240527/300000:ℚ), (265327/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (906193051/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(240527/300000:ℚ), (265327/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight6Corner0Sound p hp) (minor310Cell5Weight6Corner1Sound p hp) (minor310Cell5Weight6Corner2Sound p hp) (minor310Cell5Weight6Corner3Sound p hp)


private theorem minor310Cell5Weight7First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(25673/300000:ℚ), (68473/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (68473/300000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (68473/300000 : ℝ)
  have h2 : (⟨(68473/300000:ℚ), (68473/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (68473/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(4620384981/10000000000000:ℚ), (6224179277/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25673/300000:ℚ) (4620384981,4666043060)) (right:=powerIntervalFromScaled (68473/300000:ℚ) (99000107991,99586868432)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(79057194298951/10000000000000:ℚ), (19816758324759/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (79057194298951,79267033299036)) (right:=powerIntervalFromScaled (97/50:ℚ) (79057194298951,79267033299036)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(19765453670983/2500000000000:ℚ), (19841655041867/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(88549232446003/10000000000000:ℚ), (17841616213647/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(99000107991/10000000000000:ℚ), (6224179277/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (68473/300000:ℚ) (99000107991,99586868432)) (right:=powerIntervalFromScaled (68473/300000:ℚ) (99000107991,99586868432)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(203940222461/5000000000000:ℚ), (205348122707/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(88138536200589/10000000000000:ℚ), (88800200623313/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (88138536200589/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight7Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((68473/300000 : ℝ)^p+(97/50 : ℝ)^p) (68473/300000 : ℝ) := by
  let v0 : ℝ := (68473/300000 : ℝ)
  have h0 : (⟨(68473/300000:ℚ), (68473/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (68473/300000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(99000107991/10000000000000:ℚ), (6224179277/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (68473/300000:ℚ) (99000107991,99586868432)) (right:=powerIntervalFromScaled (68473/300000:ℚ) (99000107991,99586868432)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(79057194298951/10000000000000:ℚ), (19816758324759/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (79057194298951,79267033299036)) (right:=powerIntervalFromScaled (97/50:ℚ) (79057194298951,79267033299036)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(39578097203471/5000000000000:ℚ), (19841655041867/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3546197509431/400000000000:ℚ), (17841616213647/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(203940222461/5000000000000:ℚ), (205348122707/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(88244241490361/10000000000000:ℚ), (88800200623313/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (88244241490361/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell5Weight7Data : MinorBoxPowers := ⟨⟨(99000107991,99586868432),(99000107991,99586868432)⟩,⟨(99000107991,99586868432),(99000107991,99586868432)⟩,⟨(79057194298951,79267033299036),(79057194298951,79267033299036)⟩,⟨(361142775680,365436351964),(361142775680,365436351964)⟩,⟨(323523294873175,323798257201260),(324971250626808,325247798476436)⟩⟩

private theorem minor310Cell5Weight7 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(25673/300000:ℚ), (68473/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(25673/300000:ℚ), (68473/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(11295519/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(25673/300000:ℚ), (68473/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(25673/300000:ℚ), (68473/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight7First p hp y hy)
  have boundY : minorWeight p (68473/300000 : ℝ) y (97/50 : ℝ)≤minorWeight p (68473/300000 : ℝ) (68473/300000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (68473/300000 : ℝ) y,minorWeight_swap p (68473/300000 : ℝ) (68473/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(68473/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell5Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (68473/300000:ℚ)) (RatInterval.point_contains (68473/300000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell5Weight7Data.range (RatInterval.point (68473/300000:ℚ)) (RatInterval.point (68473/300000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((11295519/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell5Weight8First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(25673/300000 : ℝ)^p) (68473/300000 : ℝ) := by
  let v0 : ℝ := (25673/300000 : ℝ)
  have h0 : (⟨(25673/300000:ℚ), (25673/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25673/300000:ℚ)
  let v2 : ℝ := (68473/300000 : ℝ)
  have h2 : (⟨(68473/300000:ℚ), (68473/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (68473/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(79057194298951/10000000000000:ℚ), (9561393597839/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (79057194298951,79267033299036)) (right:=powerIntervalFromScaled (103/50:ℚ) (95337932055687,95613935978390)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(4620384981/10000000000000:ℚ), (233302153/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25673/300000:ℚ) (4620384981,4666043060)) (right:=powerIntervalFromScaled (25673/300000:ℚ) (4620384981,4666043060)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(19765453670983/2500000000000:ℚ), (1912372040429/200000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(88549232446003/10000000000000:ℚ), (10747530867211/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(99000107991/10000000000000:ℚ), (6224179277/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (68473/300000:ℚ) (99000107991,99586868432)) (right:=powerIntervalFromScaled (68473/300000:ℚ) (99000107991,99586868432)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(203940222461/5000000000000:ℚ), (205348122707/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(88138536200589/10000000000000:ℚ), (26766857056797/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (88138536200589/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight8Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((68473/300000 : ℝ)^p+(25673/300000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (68473/300000 : ℝ)
  have h0 : (⟨(68473/300000:ℚ), (68473/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (68473/300000:ℚ)
  let v2 : ℝ := (25673/300000 : ℝ)
  have h2 : (⟨(25673/300000:ℚ), (25673/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25673/300000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(99000107991/10000000000000:ℚ), (6224179277/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (68473/300000:ℚ) (99000107991,99586868432)) (right:=powerIntervalFromScaled (68473/300000:ℚ) (99000107991,99586868432)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(4620384981/10000000000000:ℚ), (233302153/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25673/300000:ℚ) (4620384981,4666043060)) (right:=powerIntervalFromScaled (25673/300000:ℚ) (4620384981,4666043060)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(25905123243/2500000000000:ℚ), (26063227873/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1813358627/156250000000:ℚ), (58590136259/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(79057194298951/10000000000000:ℚ), (19816758324759/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (79057194298951,79267033299036)) (right:=powerIntervalFromScaled (97/50:ℚ) (79057194298951,79267033299036)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(162857820255839/5000000000000:ℚ), (13075889813009/400000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-326781190373097/10000000000000:ℚ), (-8139961505979/250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-8139961505979/250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell5Weight8Data : MinorBoxPowers := ⟨⟨(99000107991,99586868432),(99000107991,99586868432)⟩,⟨(79057194298951,79267033299036),(79057194298951,79267033299036)⟩,⟨(4620384981,4666043060),(4620384981,4666043060)⟩,⟨(4002474837067,4015538654986),(4002474837067,4015538654986)⟩,⟨(322876513583143,323150768193036),(324319585690487,324595419766785)⟩⟩

private theorem minor310Cell5Weight8 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(25673/300000:ℚ), (68473/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(25673/300000:ℚ), (68473/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(25673/300000 : ℝ)^p) : minorWeight p x y z≤(12436763/1000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(25673/300000:ℚ), (68473/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(25673/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight8First p hp y hy)
  have boundY : minorWeight p (68473/300000 : ℝ) y (25673/300000 : ℝ)≤minorWeight p (68473/300000 : ℝ) (97/50 : ℝ) (25673/300000 : ℝ) := by
    rw [minorWeight_swap p (68473/300000 : ℝ) y,minorWeight_swap p (68473/300000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(68473/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell5Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (68473/300000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (25673/300000:ℚ))
  have exactUpper : ((minor310Cell5Weight8Data.range (RatInterval.point (68473/300000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (25673/300000:ℚ))).hi:ℝ)≤
      (((12436763/1000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell5Weight9Corner0 : MinorBoxPowers := ⟨⟨(11838266671292,11840828144157),(11838266671292,11840828144157)⟩,⟨(11838266671292,11840828144157),(11838266671292,11840828144157)⟩,⟨(20476968895698,20495793138953),(20476968895698,20495793138953)⟩,⟨(11288002863098,11292888213615),(11288002863098,11292888213615)⟩,⟨(121118563958957,121192403566031),(121228910011866,121302843883231)⟩⟩
private theorem minor310Cell5Weight9Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (791394693/10000000000 : ℝ)≤minorWeight p (316673/300000 : ℝ) (316673/300000 : ℝ) (377473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (316673/300000:ℚ))
    (RatInterval.point_contains (316673/300000:ℚ)) (RatInterval.point_contains (377473/300000:ℚ))
  have h0 : (((791394693/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight9Corner0.range
    (RatInterval.point (316673/300000:ℚ)) (RatInterval.point (316673/300000:ℚ))
    (RatInterval.point (377473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight9Corner1 : MinorBoxPowers := ⟨⟨(11838266671292,11840828144157),(11838266671292,11840828144157)⟩,⟨(20476968895698,20495793138953),(20476968895698,20495793138953)⟩,⟨(20476968895698,20495793138953),(20476968895698,20495793138953)⟩,⟨(13741841974443,13757450779746),(13741841974443,13757450779746)⟩,⟨(163510900740344,163622583169538),(163720119007093,163831995528854)⟩⟩
private theorem minor310Cell5Weight9Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (791394693/10000000000 : ℝ)≤minorWeight p (316673/300000 : ℝ) (377473/300000 : ℝ) (377473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (316673/300000:ℚ))
    (RatInterval.point_contains (377473/300000:ℚ)) (RatInterval.point_contains (377473/300000:ℚ))
  have h0 : (((791394693/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight9Corner1.range
    (RatInterval.point (316673/300000:ℚ)) (RatInterval.point (377473/300000:ℚ))
    (RatInterval.point (377473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight9Corner2 : MinorBoxPowers := ⟨⟨(20476968895698,20495793138953),(20476968895698,20495793138953)⟩,⟨(11838266671292,11840828144157),(11838266671292,11840828144157)⟩,⟨(20476968895698,20495793138953),(20476968895698,20495793138953)⟩,⟨(13741841974443,13757450779746),(13741841974443,13757450779746)⟩,⟨(163510900740344,163622583169538),(163720119007093,163831995528854)⟩⟩
private theorem minor310Cell5Weight9Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (791394693/10000000000 : ℝ)≤minorWeight p (377473/300000 : ℝ) (316673/300000 : ℝ) (377473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (377473/300000:ℚ))
    (RatInterval.point_contains (316673/300000:ℚ)) (RatInterval.point_contains (377473/300000:ℚ))
  have h0 : (((791394693/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight9Corner2.range
    (RatInterval.point (377473/300000:ℚ)) (RatInterval.point (316673/300000:ℚ))
    (RatInterval.point (377473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight9Corner3 : MinorBoxPowers := ⟨⟨(20476968895698,20495793138953),(20476968895698,20495793138953)⟩,⟨(20476968895698,20495793138953),(20476968895698,20495793138953)⟩,⟨(20476968895698,20495793138953),(20476968895698,20495793138953)⟩,⟨(16729108163844,16759880056986),(16729108163844,16759880056986)⟩,⟨(210904445276046,211061625169431),(211230169372217,211387671729135)⟩⟩
private theorem minor310Cell5Weight9Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (791394693/10000000000 : ℝ)≤minorWeight p (377473/300000 : ℝ) (377473/300000 : ℝ) (377473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (377473/300000:ℚ))
    (RatInterval.point_contains (377473/300000:ℚ)) (RatInterval.point_contains (377473/300000:ℚ))
  have h0 : (((791394693/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight9Corner3.range
    (RatInterval.point (377473/300000:ℚ)) (RatInterval.point (377473/300000:ℚ))
    (RatInterval.point (377473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight9 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(316673/300000:ℚ), (377473/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(316673/300000:ℚ), (377473/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(316673/300000:ℚ), (377473/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (791394693/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(316673/300000:ℚ), (377473/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight9Corner0Sound p hp) (minor310Cell5Weight9Corner1Sound p hp) (minor310Cell5Weight9Corner2Sound p hp) (minor310Cell5Weight9Corner3Sound p hp)


private def minor310Cell5Weight10Corner0 : MinorBoxPowers := ⟨⟨(4696002809875,4700549931407),(4696002809875,4700549931407)⟩,⟨(8660252066315,8661847221662),(8660252066315,8661847221662)⟩,⟨(11472097416473,11474117458293),(11472097416473,11474117458293)⟩,⟨(7234578718951,7242917780819),(7234578718951,7242917780819)⟩,⟨(46058515154559,46075707726296),(46083948341123,46101156625188)⟩⟩
private theorem minor310Cell5Weight10Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (362531423/2500000000 : ℝ)≤minorWeight p (78509/100000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (78509/100000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((362531423/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight10Corner0.range
    (RatInterval.point (78509/100000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight10Corner1 : MinorBoxPowers := ⟨⟨(4696002809875,4700549931407),(4696002809875,4700549931407)⟩,⟨(11472097416473,11474117458293),(11472097416473,11474117458293)⟩,⟨(11472097416473,11474117458293),(11472097416473,11474117458293)⟩,⟨(8005273373981,8011614140128),(8005273373981,8011614140128)⟩,⟨(55152180934993,55175197183345),(55180961274673,55203996571042)⟩⟩
private theorem minor310Cell5Weight10Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (362531423/2500000000 : ℝ)≤minorWeight p (78509/100000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (78509/100000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((362531423/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight10Corner1.range
    (RatInterval.point (78509/100000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight10Corner2 : MinorBoxPowers := ⟨⟨(7222636582765,7225646163990),(7222636582765,7225646163990)⟩,⟨(8660252066315,8661847221662),(8660252066315,8661847221662)⟩,⟨(11472097416473,11474117458293),(11472097416473,11474117458293)⟩,⟨(8446624986793,8451701043566),(8446624986793,8451701043566)⟩,⟨(54199738997483,54222126963742),(54221785742336,54244188205824)⟩⟩
private theorem minor310Cell5Weight10Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (362531423/2500000000 : ℝ)≤minorWeight p (90109/100000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (90109/100000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((362531423/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight10Corner2.range
    (RatInterval.point (90109/100000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight10Corner3 : MinorBoxPowers := ⟨⟨(7222636582765,7225646163990),(7222636582765,7225646163990)⟩,⟨(11472097416473,11474117458293),(11472097416473,11474117458293)⟩,⟨(11472097416473,11474117458293),(11472097416473,11474117458293)⟩,⟨(9346438090396,9348686487660),(9346438090396,9348686487660)⟩,⟨(63879863153469,63908815778483),(63904936593566,63933906713505)⟩⟩
private theorem minor310Cell5Weight10Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (362531423/2500000000 : ℝ)≤minorWeight p (90109/100000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (90109/100000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((362531423/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight10Corner3.range
    (RatInterval.point (90109/100000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight10 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(78509/100000:ℚ), (90109/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (362531423/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight10Corner0Sound p hp) (minor310Cell5Weight10Corner1Sound p hp) (minor310Cell5Weight10Corner2Sound p hp) (minor310Cell5Weight10Corner3Sound p hp)


private def minor310Cell5Weight11Corner0 : MinorBoxPowers := ⟨⟨(8660252066315,8661847221662),(8660252066315,8661847221662)⟩,⟨(8660252066315,8661847221662),(8660252066315,8661847221662)⟩,⟨(7222636582765,7225646163990),(7222636582765,7225646163990)⟩,⟨(9016699150334,9020021076847),(9016699150334,9020021076847)⟩,⟨(45173388288649,45190036191925),(45192555132768,45209214785862)⟩⟩
private theorem minor310Cell5Weight11Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (431548147/2500000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (90109/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (90109/100000:ℚ))
  have h0 : (((431548147/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (90109/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight11Corner1 : MinorBoxPowers := ⟨⟨(8660252066315,8661847221662),(8660252066315,8661847221662)⟩,⟨(11472097416473,11474117458293),(11472097416473,11474117458293)⟩,⟨(7222636582765,7225646163990),(7222636582765,7225646163990)⟩,⟨(9977241859333,9977322757260),(9977241859333,9977322757260)⟩,⟨(54199738997483,54222126963742),(54221785742336,54244188205824)⟩⟩
private theorem minor310Cell5Weight11Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (431548147/2500000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (90109/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (90109/100000:ℚ))
  have h0 : (((431548147/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (90109/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight11Corner2 : MinorBoxPowers := ⟨⟨(11472097416473,11474117458293),(11472097416473,11474117458293)⟩,⟨(8660252066315,8661847221662),(8660252066315,8661847221662)⟩,⟨(7222636582765,7225646163990),(7222636582765,7225646163990)⟩,⟨(9977241859333,9977322757260),(9977241859333,9977322757260)⟩,⟨(54199738997483,54222126963742),(54221785742336,54244188205824)⟩⟩
private theorem minor310Cell5Weight11Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (431548147/2500000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (90109/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (90109/100000:ℚ))
  have h0 : (((431548147/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (90109/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight11Corner3 : MinorBoxPowers := ⟨⟨(11472097416473,11474117458293),(11472097416473,11474117458293)⟩,⟨(11472097416473,11474117458293),(11472097416473,11474117458293)⟩,⟨(7222636582765,7225646163990),(7222636582765,7225646163990)⟩,⟨(11036223591321,11040110517159),(11036223591321,11040110517159)⟩,⟨(63879863153469,63908815778483),(63904936593566,63933906713505)⟩⟩
private theorem minor310Cell5Weight11Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (431548147/2500000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (90109/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (90109/100000:ℚ))
  have h0 : (((431548147/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (90109/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight11 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(78509/100000:ℚ), (90109/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (431548147/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(78509/100000:ℚ), (90109/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight11Corner0Sound p hp) (minor310Cell5Weight11Corner1Sound p hp) (minor310Cell5Weight11Corner2Sound p hp) (minor310Cell5Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell5Weight12First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(5391/100000:ℚ), (25991/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (25991/100000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (25991/100000 : ℝ)
  have h2 : (⟨(25991/100000:ℚ), (25991/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25991/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1090774539/10000000000000:ℚ), (18670576989/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5391/100000:ℚ) (1090774539,1103591421)) (right:=powerIntervalFromScaled (25991/100000:ℚ) (148561754036,149364615912)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(3765252539861/500000000000:ℚ), (18432671839/2441406250:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (75305050797220,75500223852544)) (right:=powerIntervalFromScaled (191/100:ℚ) (75305050797220,75500223852544)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(75306141571759/10000000000000:ℚ), (9456198558557/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8434287856037/1000000000000:ℚ), (17006027487709/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(37140438509/2500000000000:ℚ), (18670576989/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25991/100000:ℚ) (148561754036,149364615912)) (right:=powerIntervalFromScaled (25991/100000:ℚ) (148561754036,149364615912)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(153018606657/2500000000000:ℚ), (307989838011/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(20931724721087/2500000000000:ℚ), (84418063011917/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (20931724721087/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight12Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((25991/100000 : ℝ)^p+(191/100 : ℝ)^p) (25991/100000 : ℝ) := by
  let v0 : ℝ := (25991/100000 : ℝ)
  have h0 : (⟨(25991/100000:ℚ), (25991/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25991/100000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(37140438509/2500000000000:ℚ), (18670576989/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25991/100000:ℚ) (148561754036,149364615912)) (right:=powerIntervalFromScaled (25991/100000:ℚ) (148561754036,149364615912)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(3765252539861/500000000000:ℚ), (18432671839/2441406250:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (75305050797220,75500223852544)) (right:=powerIntervalFromScaled (191/100:ℚ) (75305050797220,75500223852544)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9431701568907/1250000000000:ℚ), (9456198558557/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(42254023028703/5000000000000:ℚ), (17006027487709/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(153018606657/2500000000000:ℚ), (307989838011/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(10486508297673/1250000000000:ℚ), (84418063011917/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (10486508297673/1250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell5Weight12Data : MinorBoxPowers := ⟨⟨(148561754036,149364615912),(148561754036,149364615912)⟩,⟨(148561754036,149364615912),(148561754036,149364615912)⟩,⟨(75305050797220,75500223852544),(75305050797220,75500223852544)⟩,⟨(483639852239,488881379181),(483639852239,488881379181)⟩,⟨(298873266335094,299121485967495),(300180916295686,300430542447250)⟩⟩

private theorem minor310Cell5Weight12 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5391/100000:ℚ), (25991/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(5391/100000:ℚ), (25991/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(8178741/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(5391/100000:ℚ), (25991/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(5391/100000:ℚ), (25991/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight12First p hp y hy)
  have boundY : minorWeight p (25991/100000 : ℝ) y (191/100 : ℝ)≤minorWeight p (25991/100000 : ℝ) (25991/100000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (25991/100000 : ℝ) y,minorWeight_swap p (25991/100000 : ℝ) (25991/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(25991/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell5Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (25991/100000:ℚ)) (RatInterval.point_contains (25991/100000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell5Weight12Data.range (RatInterval.point (25991/100000:ℚ)) (RatInterval.point (25991/100000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((8178741/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell5Weight13First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(5391/100000 : ℝ)^p) (25991/100000 : ℝ) := by
  let v0 : ℝ := (5391/100000 : ℝ)
  have h0 : (⟨(5391/100000:ℚ), (5391/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5391/100000:ℚ)
  let v2 : ℝ := (25991/100000 : ℝ)
  have h2 : (⟨(25991/100000:ℚ), (25991/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25991/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(3765252539861/500000000000:ℚ), (20006309977531/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (75305050797220,75500223852544)) (right:=powerIntervalFromScaled (209/100:ℚ) (99737025670223,100031549887655)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1090774539/10000000000000:ℚ), (1103591421/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5391/100000:ℚ) (1090774539,1103591421)) (right:=powerIntervalFromScaled (5391/100000:ℚ) (1090774539,1103591421)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(75306141571759/10000000000000:ℚ), (25008163369769/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8434287856037/1000000000000:ℚ), (56218351255241/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(37140438509/2500000000000:ℚ), (18670576989/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25991/100000:ℚ) (148561754036,149364615912)) (right:=powerIntervalFromScaled (25991/100000:ℚ) (148561754036,149364615912)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(153018606657/2500000000000:ℚ), (307989838011/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(20931724721087/2500000000000:ℚ), (55912314041927/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (20931724721087/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight13Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((25991/100000 : ℝ)^p+(5391/100000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (25991/100000 : ℝ)
  have h0 : (⟨(25991/100000:ℚ), (25991/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25991/100000:ℚ)
  let v2 : ℝ := (5391/100000 : ℝ)
  have h2 : (⟨(5391/100000:ℚ), (5391/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5391/100000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(37140438509/2500000000000:ℚ), (18670576989/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25991/100000:ℚ) (148561754036,149364615912)) (right:=powerIntervalFromScaled (25991/100000:ℚ) (148561754036,149364615912)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(1090774539/10000000000000:ℚ), (1103591421/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5391/100000:ℚ) (1090774539,1103591421)) (right:=powerIntervalFromScaled (5391/100000:ℚ) (1090774539,1103591421)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(5986101143/400000000000:ℚ), (150468207333/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(41902708001/2500000000000:ℚ), (169126265043/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(3765252539861/500000000000:ℚ), (18432671839/2441406250:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (75305050797220,75500223852544)) (right:=powerIntervalFromScaled (191/100:ℚ) (75305050797220,75500223852544)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(155128404642273/5000000000000:ℚ), (77840730791973/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-19449707020993/625000000000:ℚ), (-310087683019503/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-310087683019503/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell5Weight13Data : MinorBoxPowers := ⟨⟨(148561754036,149364615912),(148561754036,149364615912)⟩,⟨(75305050797220,75500223852544),(75305050797220,75500223852544)⟩,⟨(1090774539,1103591421),(1090774539,1103591421)⟩,⟨(4551374214258,4564141700497),(4551374214258,4564141700497)⟩,⟨(297894795072621,298141963168277),(299195465820976,299444031884122)⟩⟩

private theorem minor310Cell5Weight13 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5391/100000:ℚ), (25991/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(5391/100000:ℚ), (25991/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(5391/100000 : ℝ)^p) : minorWeight p x y z≤(19151651/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(5391/100000:ℚ), (25991/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(5391/100000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight13First p hp y hy)
  have boundY : minorWeight p (25991/100000 : ℝ) y (5391/100000 : ℝ)≤minorWeight p (25991/100000 : ℝ) (191/100 : ℝ) (5391/100000 : ℝ) := by
    rw [minorWeight_swap p (25991/100000 : ℝ) y,minorWeight_swap p (25991/100000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(25991/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell5Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (25991/100000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (5391/100000:ℚ))
  have exactUpper : ((minor310Cell5Weight13Data.range (RatInterval.point (25991/100000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (5391/100000:ℚ))).hi:ℝ)≤
      (((19151651/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell5Weight14Corner0 : MinorBoxPowers := ⟨⟨(10280626259113,10280991044420),(10280626259113,10280991044420)⟩,⟨(10280626259113,10280991044420),(10280626259113,10280991044420)⟩,⟨(22940947181777,22965381656001),(22940947181777,22965381656001)⟩,⟨(10200687326497,10201411237039),(10200687326497,10201411237039)⟩,⟨(118133046532066,118204345135262),(118247836164784,118319232128438)⟩⟩
private theorem minor310Cell5Weight14Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (709281843/10000000000 : ℝ)≤minorWeight p (100891/100000 : ℝ) (100891/100000 : ℝ) (130491/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (100891/100000:ℚ))
    (RatInterval.point_contains (100891/100000:ℚ)) (RatInterval.point_contains (130491/100000:ℚ))
  have h0 : (((709281843/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight14Corner0.range
    (RatInterval.point (100891/100000:ℚ)) (RatInterval.point (100891/100000:ℚ))
    (RatInterval.point (130491/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight14Corner1 : MinorBoxPowers := ⟨⟨(10280626259113,10280991044420),(10280626259113,10280991044420)⟩,⟨(22940947181777,22965381656001),(22940947181777,22965381656001)⟩,⟨(22940947181777,22965381656001),(22940947181777,22965381656001)⟩,⟨(13607080191707,13622056466580),(13607080191707,13622056466580)⟩,⟨(181420325336067,181548851185158),(181687507910599,181816288424365)⟩⟩
private theorem minor310Cell5Weight14Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (709281843/10000000000 : ℝ)≤minorWeight p (100891/100000 : ℝ) (130491/100000 : ℝ) (130491/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (100891/100000:ℚ))
    (RatInterval.point_contains (130491/100000:ℚ)) (RatInterval.point_contains (130491/100000:ℚ))
  have h0 : (((709281843/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight14Corner1.range
    (RatInterval.point (100891/100000:ℚ)) (RatInterval.point (130491/100000:ℚ))
    (RatInterval.point (130491/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight14Corner2 : MinorBoxPowers := ⟨⟨(22940947181777,22965381656001),(22940947181777,22965381656001)⟩,⟨(10280626259113,10280991044420),(10280626259113,10280991044420)⟩,⟨(22940947181777,22965381656001),(22940947181777,22965381656001)⟩,⟨(13607080191707,13622056466580),(13607080191707,13622056466580)⟩,⟨(181420325336067,181548851185158),(181687507910599,181816288424365)⟩⟩
private theorem minor310Cell5Weight14Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (709281843/10000000000 : ℝ)≤minorWeight p (130491/100000 : ℝ) (100891/100000 : ℝ) (130491/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (130491/100000:ℚ))
    (RatInterval.point_contains (100891/100000:ℚ)) (RatInterval.point_contains (130491/100000:ℚ))
  have h0 : (((709281843/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight14Corner2.range
    (RatInterval.point (130491/100000:ℚ)) (RatInterval.point (100891/100000:ℚ))
    (RatInterval.point (130491/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight14Corner3 : MinorBoxPowers := ⟨⟨(22940947181777,22965381656001),(22940947181777,22965381656001)⟩,⟨(22940947181777,22965381656001),(22940947181777,22965381656001)⟩,⟨(22940947181777,22965381656001),(22940947181777,22965381656001)⟩,⟨(18150995655223,18189681610420),(18150995655223,18189681610420)⟩,⟨(255247302501942,255449440773042),(255704060978529,255906672769461)⟩⟩
private theorem minor310Cell5Weight14Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (709281843/10000000000 : ℝ)≤minorWeight p (130491/100000 : ℝ) (130491/100000 : ℝ) (130491/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (130491/100000:ℚ))
    (RatInterval.point_contains (130491/100000:ℚ)) (RatInterval.point_contains (130491/100000:ℚ))
  have h0 : (((709281843/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight14Corner3.range
    (RatInterval.point (130491/100000:ℚ)) (RatInterval.point (130491/100000:ℚ))
    (RatInterval.point (130491/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight14 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(100891/100000:ℚ), (130491/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(100891/100000:ℚ), (130491/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(100891/100000:ℚ), (130491/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (709281843/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(100891/100000:ℚ), (130491/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight14Corner0Sound p hp) (minor310Cell5Weight14Corner1Sound p hp) (minor310Cell5Weight14Corner2Sound p hp) (minor310Cell5Weight14Corner3Sound p hp)


private def minor310Cell5Weight15Corner0 : MinorBoxPowers := ⟨⟨(4391532477627,4396162089234),(4391532477627,4396162089234)⟩,⟨(8242356876946,8244397126059),(8242356876946,8244397126059)⟩,⟨(11993730876783,11996526648996),(11993730876783,11996526648996)⟩,⟨(6937623363042,6946656193203),(6937623363042,6946656193203)⟩,⟨(45434837918315,45451646268696),(45464170452905,45480996827144)⟩⟩
private theorem minor310Cell5Weight15Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (687982721/5000000000 : ℝ)≤minorWeight p (230527/300000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (230527/300000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((687982721/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight15Corner0.range
    (RatInterval.point (230527/300000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight15Corner1 : MinorBoxPowers := ⟨⟨(4391532477627,4396162089234),(4391532477627,4396162089234)⟩,⟨(11993730876783,11996526648996),(11993730876783,11996526648996)⟩,⟨(11993730876783,11996526648996),(11993730876783,11996526648996)⟩,⟨(7940700277154,7947218949419),(7940700277154,7947218949419)⟩,⟨(57650443601495,57675126774966),(57685320310802,57710026945274)⟩⟩
private theorem minor310Cell5Weight15Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (687982721/5000000000 : ℝ)≤minorWeight p (230527/300000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (230527/300000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((687982721/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight15Corner1.range
    (RatInterval.point (230527/300000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight15Corner2 : MinorBoxPowers := ⟨⟨(7648228592259,7650854618443),(7648228592259,7650854618443)⟩,⟨(8242356876946,8244397126059),(8242356876946,8244397126059)⟩,⟨(11993730876783,11996526648996),(11993730876783,11996526648996)⟩,⟨(8470352249154,8475357957452),(8470352249154,8475357957452)⟩,⟨(55972720021256,55996280769071),(55997878860261,56021456349862)⟩⟩
private theorem minor310Cell5Weight15Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (687982721/5000000000 : ℝ)≤minorWeight p (275327/300000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (275327/300000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((687982721/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight15Corner2.range
    (RatInterval.point (275327/300000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight15Corner3 : MinorBoxPowers := ⟨⟨(7648228592259,7650854618443),(7648228592259,7650854618443)⟩,⟨(11993730876783,11996526648996),(11993730876783,11996526648996)⟩,⟨(11993730876783,11996526648996),(11993730876783,11996526648996)⟩,⟨(9695038910697,9696107521268),(9695038910697,9696107521268)⟩,⟨(69189690772061,69222400586436),(69219877951415,69252609418373)⟩⟩
private theorem minor310Cell5Weight15Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (687982721/5000000000 : ℝ)≤minorWeight p (275327/300000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (275327/300000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((687982721/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight15Corner3.range
    (RatInterval.point (275327/300000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight15 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(230527/300000:ℚ), (275327/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (687982721/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight15Corner0Sound p hp) (minor310Cell5Weight15Corner1Sound p hp) (minor310Cell5Weight15Corner2Sound p hp) (minor310Cell5Weight15Corner3Sound p hp)


private def minor310Cell5Weight16Corner0 : MinorBoxPowers := ⟨⟨(8242356876946,8244397126059),(8242356876946,8244397126059)⟩,⟨(8242356876946,8244397126059),(8242356876946,8244397126059)⟩,⟨(7648228592259,7650854618443),(7648228592259,7650854618443)⟩,⟨(8701445710149,8705754020108),(8701445710149,8705754020108)⟩,⟨(43912589930181,43928469336225),(43933087103810,43948978933445)⟩⟩
private theorem minor310Cell5Weight16Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (102832173/625000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (275327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (275327/300000:ℚ))
  have h0 : (((102832173/625000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (275327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight16Corner1 : MinorBoxPowers := ⟨⟨(8242356876946,8244397126059),(8242356876946,8244397126059)⟩,⟨(11993730876783,11996526648996),(11993730876783,11996526648996)⟩,⟨(7648228592259,7650854618443),(7648228592259,7650854618443)⟩,⟨(9959545041073,9959688718334),(9959545041073,9959688718334)⟩,⟨(55972720021256,55996280769071),(55997878860261,56021456349862)⟩⟩
private theorem minor310Cell5Weight16Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (102832173/625000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (275327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (275327/300000:ℚ))
  have h0 : (((102832173/625000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (275327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight16Corner2 : MinorBoxPowers := ⟨⟨(11993730876783,11996526648996),(11993730876783,11996526648996)⟩,⟨(8242356876946,8244397126059),(8242356876946,8244397126059)⟩,⟨(7648228592259,7650854618443),(7648228592259,7650854618443)⟩,⟨(9959545041073,9959688718334),(9959545041073,9959688718334)⟩,⟨(55972720021256,55996280769071),(55997878860261,56021456349862)⟩⟩
private theorem minor310Cell5Weight16Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (102832173/625000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (275327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (275327/300000:ℚ))
  have h0 : (((102832173/625000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (275327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight16Corner3 : MinorBoxPowers := ⟨⟨(11993730876783,11996526648996),(11993730876783,11996526648996)⟩,⟨(11993730876783,11996526648996),(11993730876783,11996526648996)⟩,⟨(7648228592259,7650854618443),(7648228592259,7650854618443)⟩,⟨(11394234105049,11399546779853),(11394234105049,11399546779853)⟩,⟨(69189690772061,69222400586436),(69219877951415,69252609418373)⟩⟩
private theorem minor310Cell5Weight16Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (102832173/625000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (275327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (275327/300000:ℚ))
  have h0 : (((102832173/625000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (275327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight16 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(230527/300000:ℚ), (275327/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (102832173/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(230527/300000:ℚ), (275327/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight16Corner0Sound p hp) (minor310Cell5Weight16Corner1Sound p hp) (minor310Cell5Weight16Corner2Sound p hp) (minor310Cell5Weight16Corner3Sound p hp)


private theorem minor310Cell5Weight17First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(6673/300000:ℚ), (87473/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (87473/300000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (87473/300000 : ℝ)
  have h2 : (⟨(87473/300000:ℚ), (87473/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (87473/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(2145371/312500000000:ℚ), (1710482437/80000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6673/300000:ℚ) (68651872,69704947)) (right:=powerIntervalFromScaled (87473/300000:ℚ) (212758854468,213810304625)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(35837895109583/5000000000000:ℚ), (898212581627/125000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (71675790219166,71857006530160)) (right:=powerIntervalFromScaled (47/25:ℚ) (71675790219166,71857006530160)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(35837929435519/5000000000000:ℚ), (14414163366957/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(40138480967781/5000000000000:ℚ), (81007598122299/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(53189713617/2500000000000:ℚ), (1710482437/80000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (87473/300000:ℚ) (212758854468,213810304625)) (right:=powerIntervalFromScaled (87473/300000:ℚ) (212758854468,213810304625)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(109570810051/1250000000000:ℚ), (440876848137/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(9924401029911/1250000000000:ℚ), (80131031641891/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9924401029911/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight17Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((87473/300000 : ℝ)^p+(47/25 : ℝ)^p) (87473/300000 : ℝ) := by
  let v0 : ℝ := (87473/300000 : ℝ)
  have h0 : (⟨(87473/300000:ℚ), (87473/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (87473/300000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(53189713617/2500000000000:ℚ), (1710482437/80000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (87473/300000:ℚ) (212758854468,213810304625)) (right:=powerIntervalFromScaled (87473/300000:ℚ) (212758854468,213810304625)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(35837895109583/5000000000000:ℚ), (898212581627/125000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (71675790219166,71857006530160)) (right:=powerIntervalFromScaled (47/25:ℚ) (71675790219166,71857006530160)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(35944274536817/5000000000000:ℚ), (14414163366957/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8051517496247/1000000000000:ℚ), (81007598122299/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(109570810051/1250000000000:ℚ), (440876848137/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(19908355316549/2500000000000:ℚ), (80131031641891/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (19908355316549/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell5Weight17Data : MinorBoxPowers := ⟨⟨(212758854468,213810304625),(212758854468,213810304625)⟩,⟨(212758854468,213810304625),(212758854468,213810304625)⟩,⟨(71675790219166,71857006530160),(71675790219166,71857006530160)⟩,⟨(626273765644,632479126970),(626273765644,632479126970)⟩,⟨(275997093975533,276220939870399),(277176656379447,277401748030861)⟩⟩

private theorem minor310Cell5Weight17 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6673/300000:ℚ), (87473/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(6673/300000:ℚ), (87473/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(2864519/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(6673/300000:ℚ), (87473/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(6673/300000:ℚ), (87473/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight17First p hp y hy)
  have boundY : minorWeight p (87473/300000 : ℝ) y (47/25 : ℝ)≤minorWeight p (87473/300000 : ℝ) (87473/300000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (87473/300000 : ℝ) y,minorWeight_swap p (87473/300000 : ℝ) (87473/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(87473/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell5Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (87473/300000:ℚ)) (RatInterval.point_contains (87473/300000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell5Weight17Data.range (RatInterval.point (87473/300000:ℚ)) (RatInterval.point (87473/300000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((2864519/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell5Weight18First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(6673/300000 : ℝ)^p) (87473/300000 : ℝ) := by
  let v0 : ℝ := (6673/300000 : ℝ)
  have h0 : (⟨(6673/300000:ℚ), (6673/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6673/300000:ℚ)
  let v2 : ℝ := (87473/300000 : ℝ)
  have h2 : (⟨(87473/300000:ℚ), (87473/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (87473/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(35837895109583/5000000000000:ℚ), (52292961019863/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (71675790219166,71857006530160)) (right:=powerIntervalFromScaled (53/25:ℚ) (104272043804451,104585922039726)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(2145371/312500000000:ℚ), (69704947/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6673/300000:ℚ) (68651872,69704947)) (right:=powerIntervalFromScaled (6673/300000:ℚ) (68651872,69704947)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(35837929435519/5000000000000:ℚ), (104585991744673/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(40138480967781/5000000000000:ℚ), (117554654721013/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(53189713617/2500000000000:ℚ), (1710482437/80000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (87473/300000:ℚ) (212758854468,213810304625)) (right:=powerIntervalFromScaled (87473/300000:ℚ) (212758854468,213810304625)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(109570810051/1250000000000:ℚ), (440876848137/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(9924401029911/1250000000000:ℚ), (23335617648121/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9924401029911/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight18Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((87473/300000 : ℝ)^p+(6673/300000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (87473/300000 : ℝ)
  have h0 : (⟨(87473/300000:ℚ), (87473/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (87473/300000:ℚ)
  let v2 : ℝ := (6673/300000 : ℝ)
  have h2 : (⟨(6673/300000:ℚ), (6673/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6673/300000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(53189713617/2500000000000:ℚ), (1710482437/80000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (87473/300000:ℚ) (212758854468,213810304625)) (right:=powerIntervalFromScaled (87473/300000:ℚ) (212758854468,213810304625)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(2145371/312500000000:ℚ), (69704947/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6673/300000:ℚ) (68651872,69704947)) (right:=powerIntervalFromScaled (6673/300000:ℚ) (68651872,69704947)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(10641375317/500000000000:ℚ), (53470002393/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(2383668071/100000000000:ℚ), (240401130759/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(35837895109583/5000000000000:ℚ), (898212581627/125000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (71675790219166,71857006530160)) (right:=powerIntervalFromScaled (47/25:ℚ) (71675790219166,71857006530160)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(295304255702963/10000000000000:ℚ), (14816914746519/500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-3701249101541/125000000000:ℚ), (-73765963643051/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-73765963643051/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell5Weight18Data : MinorBoxPowers := ⟨⟨(212758854468,213810304625),(212758854468,213810304625)⟩,⟨(71675790219166,71857006530160),(71675790219166,71857006530160)⟩,⟨(68651872,69704947),(68651872,69704947)⟩,⟨(5087864450082,5100114072706),(5087864450082,5100114072706)⟩,⟨(274631096372022,274853501154109),(275801545322894,276025184814417)⟩⟩

private theorem minor310Cell5Weight18 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6673/300000:ℚ), (87473/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(6673/300000:ℚ), (87473/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(6673/300000 : ℝ)^p) : minorWeight p x y z≤(37141563/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(6673/300000:ℚ), (87473/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(6673/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight18First p hp y hy)
  have boundY : minorWeight p (87473/300000 : ℝ) y (6673/300000 : ℝ)≤minorWeight p (87473/300000 : ℝ) (47/25 : ℝ) (6673/300000 : ℝ) := by
    rw [minorWeight_swap p (87473/300000 : ℝ) y,minorWeight_swap p (87473/300000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(87473/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell5Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (87473/300000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (6673/300000:ℚ))
  have exactUpper : ((minor310Cell5Weight18Data.range (RatInterval.point (87473/300000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (6673/300000:ℚ))).hi:ℝ)≤
      (((37141563/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell5Weight19Corner0 : MinorBoxPowers := ⟨⟨(8867109295171,8868474506457),(8867109295171,8868474506457)⟩,⟨(8867109295171,8868474506457),(8867109295171,8868474506457)⟩,⟨(25598996387830,25629864007315),(25598996387830,25629864007315)⟩,⟨(9171164422716,9173988689475),(9171164422716,9173988689475)⟩,⟨(117363365916695,117434012410307),(117516233951819,117587009864428)⟩⟩
private theorem minor310Cell5Weight19Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (638140609/10000000000 : ℝ)≤minorWeight p (288673/300000 : ℝ) (288673/300000 : ℝ) (405473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (288673/300000:ℚ))
    (RatInterval.point_contains (288673/300000:ℚ)) (RatInterval.point_contains (405473/300000:ℚ))
  have h0 : (((638140609/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight19Corner0.range
    (RatInterval.point (288673/300000:ℚ)) (RatInterval.point (288673/300000:ℚ))
    (RatInterval.point (405473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight19Corner1 : MinorBoxPowers := ⟨⟨(8867109295171,8868474506457),(8867109295171,8868474506457)⟩,⟨(25598996387830,25629864007315),(25598996387830,25629864007315)⟩,⟨(25598996387830,25629864007315),(25598996387830,25629864007315)⟩,⟨(13422106115937,13436221986901),(13422106115937,13436221986901)⟩,⟨(203088828860950,203238308715727),(203447278318018,203597109733022)⟩⟩
private theorem minor310Cell5Weight19Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (638140609/10000000000 : ℝ)≤minorWeight p (288673/300000 : ℝ) (405473/300000 : ℝ) (405473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (288673/300000:ℚ))
    (RatInterval.point_contains (405473/300000:ℚ)) (RatInterval.point_contains (405473/300000:ℚ))
  have h0 : (((638140609/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight19Corner1.range
    (RatInterval.point (288673/300000:ℚ)) (RatInterval.point (405473/300000:ℚ))
    (RatInterval.point (405473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight19Corner2 : MinorBoxPowers := ⟨⟨(25598996387830,25629864007315),(25598996387830,25629864007315)⟩,⟨(8867109295171,8868474506457),(8867109295171,8868474506457)⟩,⟨(25598996387830,25629864007315),(25598996387830,25629864007315)⟩,⟨(13422106115937,13436221986901),(13422106115937,13436221986901)⟩,⟨(203088828860950,203238308715727),(203447278318018,203597109733022)⟩⟩
private theorem minor310Cell5Weight19Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (638140609/10000000000 : ℝ)≤minorWeight p (405473/300000 : ℝ) (288673/300000 : ℝ) (405473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (405473/300000:ℚ))
    (RatInterval.point_contains (288673/300000:ℚ)) (RatInterval.point_contains (405473/300000:ℚ))
  have h0 : (((638140609/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight19Corner2.range
    (RatInterval.point (405473/300000:ℚ)) (RatInterval.point (288673/300000:ℚ))
    (RatInterval.point (405473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight19Corner3 : MinorBoxPowers := ⟨⟨(25598996387830,25629864007315),(25598996387830,25629864007315)⟩,⟨(25598996387830,25629864007315),(25598996387830,25629864007315)⟩,⟨(25598996387830,25629864007315),(25598996387830,25629864007315)⟩,⟨(19637361532201,19684748082161),(19637361532201,19684748082161)⟩,⟨(306848654229583,307105473795184),(307470322886357,307727814950460)⟩⟩
private theorem minor310Cell5Weight19Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (638140609/10000000000 : ℝ)≤minorWeight p (405473/300000 : ℝ) (405473/300000 : ℝ) (405473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (405473/300000:ℚ))
    (RatInterval.point_contains (405473/300000:ℚ)) (RatInterval.point_contains (405473/300000:ℚ))
  have h0 : (((638140609/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight19Corner3.range
    (RatInterval.point (405473/300000:ℚ)) (RatInterval.point (405473/300000:ℚ))
    (RatInterval.point (405473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight19 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(288673/300000:ℚ), (405473/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(288673/300000:ℚ), (405473/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(288673/300000:ℚ), (405473/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (638140609/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(288673/300000:ℚ), (405473/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight19Corner0Sound p hp) (minor310Cell5Weight19Corner1Sound p hp) (minor310Cell5Weight19Corner2Sound p hp) (minor310Cell5Weight19Corner3Sound p hp)


private def minor310Cell5Weight20Corner0 : MinorBoxPowers := ⟨⟨(4100770345034,4105453514852),(4100770345034,4105453514852)⟩,⟨(7838388285836,7840833038346),(7838388285836,7840833038346)⟩,⟨(12531250408713,12534876006382),(12531250408713,12534876006382)⟩,⟨(6647436225918,6657103412628),(6647436225918,6657103412628)⟩,⟨(44948785466815,44965295830593),(44981964895596,44998495560140)⟩⟩
private theorem minor310Cell5Weight20Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (8141759/62500000 : ℝ)≤minorWeight p (225527/300000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (225527/300000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((8141759/62500000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight20Corner0.range
    (RatInterval.point (225527/300000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight20Corner1 : MinorBoxPowers := ⟨⟨(4100770345034,4105453514852),(4100770345034,4105453514852)⟩,⟨(12531250408713,12534876006382),(12531250408713,12534876006382)⟩,⟨(12531250408713,12534876006382),(12531250408713,12534876006382)⟩,⟨(7870711355747,7877420750251),(7870711355747,7877420750251)⟩,⟨(60351281851965,60377796869618),(60392766427580,60419309816082)⟩⟩
private theorem minor310Cell5Weight20Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (8141759/62500000 : ℝ)≤minorWeight p (225527/300000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (225527/300000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((8141759/62500000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight20Corner1.range
    (RatInterval.point (225527/300000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight20Corner2 : MinorBoxPowers := ⟨⟨(8090557326135,8092752614637),(8090557326135,8092752614637)⟩,⟨(7838388285836,7840833038346),(7838388285836,7840833038346)⟩,⟨(12531250408713,12534876006382),(12531250408713,12534876006382)⟩,⟨(8488567331732,8493518874456),(8488567331732,8493518874456)⟩,⟨(57927756327008,57952626186611),(57956014545538,57980903446743)⟩⟩
private theorem minor310Cell5Weight20Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (8141759/62500000 : ℝ)≤minorWeight p (280327/300000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (280327/300000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((8141759/62500000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight20Corner2.range
    (RatInterval.point (280327/300000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight20Corner3 : MinorBoxPowers := ⟨⟨(8090557326135,8092752614637),(8090557326135,8092752614637)⟩,⟨(12531250408713,12534876006382),(12531250408713,12534876006382)⟩,⟨(12531250408713,12534876006382),(12531250408713,12534876006382)⟩,⟨(10050470554108,10050651261822),(10050470554108,10050651261822)⟩,⟨(74853602210983,74890429521122),(74889426536885,74926280232460)⟩⟩
private theorem minor310Cell5Weight20Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (8141759/62500000 : ℝ)≤minorWeight p (280327/300000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (280327/300000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((8141759/62500000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight20Corner3.range
    (RatInterval.point (280327/300000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight20 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(225527/300000:ℚ), (280327/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (8141759/62500000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight20Corner0Sound p hp) (minor310Cell5Weight20Corner1Sound p hp) (minor310Cell5Weight20Corner2Sound p hp) (minor310Cell5Weight20Corner3Sound p hp)


private def minor310Cell5Weight21Corner0 : MinorBoxPowers := ⟨⟨(7838388285836,7840833038346),(7838388285836,7840833038346)⟩,⟨(7838388285836,7840833038346),(7838388285836,7840833038346)⟩,⟨(8090557326135,8092752614637),(8090557326135,8092752614637)⟩,⟨(8392408504607,8397644418069),(8392408504607,8397644418069)⟩,⟨(42801045221694,42816254439187),(42822475202261,42837697274482)⟩⟩
private theorem minor310Cell5Weight21Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (784676763/5000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (280327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (280327/300000:ℚ))
  have h0 : (((784676763/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (280327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight21Corner1 : MinorBoxPowers := ⟨⟨(7838388285836,7840833038346),(7838388285836,7840833038346)⟩,⟨(12531250408713,12534876006382),(12531250408713,12534876006382)⟩,⟨(8090557326135,8092752614637),(8090557326135,8092752614637)⟩,⟨(9936797086030,9937021297678),(9936797086030,9937021297678)⟩,⟨(57927756327008,57952626186611),(57956014545538,57980903446743)⟩⟩
private theorem minor310Cell5Weight21Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (784676763/5000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (280327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (280327/300000:ℚ))
  have h0 : (((784676763/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (280327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight21Corner2 : MinorBoxPowers := ⟨⟨(12531250408713,12534876006382),(12531250408713,12534876006382)⟩,⟨(7838388285836,7840833038346),(7838388285836,7840833038346)⟩,⟨(8090557326135,8092752614637),(8090557326135,8092752614637)⟩,⟨(9936797086030,9937021297678),(9936797086030,9937021297678)⟩,⟨(57927756327008,57952626186611),(57956014545538,57980903446743)⟩⟩
private theorem minor310Cell5Weight21Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (784676763/5000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (280327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (280327/300000:ℚ))
  have h0 : (((784676763/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (280327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight21Corner3 : MinorBoxPowers := ⟨⟨(12531250408713,12534876006382),(12531250408713,12534876006382)⟩,⟨(12531250408713,12534876006382),(12531250408713,12534876006382)⟩,⟨(8090557326135,8092752614637),(8090557326135,8092752614637)⟩,⟨(11758582211222,11765387287184),(11758582211222,11765387287184)⟩,⟨(74853602210983,74890429521122),(74889426536885,74926280232460)⟩⟩
private theorem minor310Cell5Weight21Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (784676763/5000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (280327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (280327/300000:ℚ))
  have h0 : (((784676763/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (280327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight21 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(225527/300000:ℚ), (280327/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (784676763/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(225527/300000:ℚ), (280327/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight21Corner0Sound p hp) (minor310Cell5Weight21Corner1Sound p hp) (minor310Cell5Weight21Corner2Sound p hp) (minor310Cell5Weight21Corner3Sound p hp)


private theorem minor310Cell5Weight22First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (96973/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (96973/300000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (96973/300000 : ℝ)
  have h2 : (⟨(96973/300000:ℚ), (96973/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (96973/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (2359512411/80000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (96973/300000:ℚ) (293609698706,294939051375)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(68167252912119/10000000000000:ℚ), (68335201526717/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (68167252912119,68335201526717)) (right:=powerIntervalFromScaled (37/20:ℚ) (68167252912119,68335201526717)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(68167252912119/10000000000000:ℚ), (17157535144523/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(76347323261573/10000000000000:ℚ), (4821267375611/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(146804849353/5000000000000:ℚ), (2359512411/80000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (96973/300000:ℚ) (293609698706,294939051375)) (right:=powerIntervalFromScaled (96973/300000:ℚ) (293609698706,294939051375)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(302417989667/2500000000000:ℚ), (1216328647871/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(37565497306851/5000000000000:ℚ), (18982651512777/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (37565497306851/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight22Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((96973/300000 : ℝ)^p+(37/20 : ℝ)^p) (96973/300000 : ℝ) := by
  let v0 : ℝ := (96973/300000 : ℝ)
  have h0 : (⟨(96973/300000:ℚ), (96973/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (96973/300000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(146804849353/5000000000000:ℚ), (2359512411/80000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (96973/300000:ℚ) (293609698706,294939051375)) (right:=powerIntervalFromScaled (96973/300000:ℚ) (293609698706,294939051375)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(68167252912119/10000000000000:ℚ), (68335201526717/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (68167252912119,68335201526717)) (right:=powerIntervalFromScaled (37/20:ℚ) (68167252912119,68335201526717)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(2738434504433/400000000000:ℚ), (17157535144523/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(19169041531031/2500000000000:ℚ), (4821267375611/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(302417989667/2500000000000:ℚ), (1216328647871/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(75459837476253/10000000000000:ℚ), (18982651512777/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (75459837476253/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell5Weight22Data : MinorBoxPowers := ⟨⟨(293609698706,294939051375),(293609698706,294939051375)⟩,⟨(293609698706,294939051375),(293609698706,294939051375)⟩,⟨(68167252912119,68335201526717),(68167252912119,68335201526717)⟩,⟨(789627906096,796794360571),(789627906096,796794360571)⟩,⟨(254821587099486,255023284213000),(255884445704682,256087244554786)⟩⟩

private theorem minor310Cell5Weight22 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (96973/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (96973/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(7817179/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (96973/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (96973/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight22First p hp y hy)
  have boundY : minorWeight p (96973/300000 : ℝ) y (37/20 : ℝ)≤minorWeight p (96973/300000 : ℝ) (96973/300000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (96973/300000 : ℝ) y,minorWeight_swap p (96973/300000 : ℝ) (96973/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(96973/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell5Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (96973/300000:ℚ)) (RatInterval.point_contains (96973/300000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell5Weight22Data.range (RatInterval.point (96973/300000:ℚ)) (RatInterval.point (96973/300000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((7817179/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell5Weight23First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (96973/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (96973/300000 : ℝ)
  have h2 : (⟨(96973/300000:ℚ), (96973/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (96973/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(68167252912119/10000000000000:ℚ), (21855852166857/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (68167252912119,68335201526717)) (right:=powerIntervalFromScaled (43/20:ℚ) (108945173521552,109279260834285)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(68167252912119/10000000000000:ℚ), (109279260834287/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(76347323261573/10000000000000:ℚ), (122829889177739/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(146804849353/5000000000000:ℚ), (2359512411/80000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (96973/300000:ℚ) (293609698706,294939051375)) (right:=powerIntervalFromScaled (96973/300000:ℚ) (293609698706,294939051375)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(302417989667/2500000000000:ℚ), (1216328647871/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(37565497306851/5000000000000:ℚ), (121620217219071/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (37565497306851/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight23Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((96973/300000 : ℝ)^p+(0 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (96973/300000 : ℝ)
  have h0 : (⟨(96973/300000:ℚ), (96973/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (96973/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(146804849353/5000000000000:ℚ), (2359512411/80000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (96973/300000:ℚ) (293609698706,294939051375)) (right:=powerIntervalFromScaled (96973/300000:ℚ) (293609698706,294939051375)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(146804849353/5000000000000:ℚ), (294939051377/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(6576857251/200000000000:ℚ), (82877873437/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(68167252912119/10000000000000:ℚ), (68335201526717/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (68167252912119,68335201526717)) (right:=powerIntervalFromScaled (37/20:ℚ) (68167252912119,68335201526717)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(28084908199793/1000000000000:ℚ), (281814371096181/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-281485528233631/10000000000000:ℚ), (-140258785252091/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-140258785252091/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell5Weight23Data : MinorBoxPowers := ⟨⟨(293609698706,294939051375),(293609698706,294939051375)⟩,⟨(68167252912119,68335201526717),(68167252912119,68335201526717)⟩,⟨(0,2),(0,2)⟩,⟨(5610638233213,5622189265715),(5610638233213,5622189265715)⟩,⟨(252996634813930,253196442752739),(254048146464684,254249042527520)⟩⟩

private theorem minor310Cell5Weight23 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (96973/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (96973/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(55555969/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (96973/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight23First p hp y hy)
  have boundY : minorWeight p (96973/300000 : ℝ) y (0 : ℝ)≤minorWeight p (96973/300000 : ℝ) (37/20 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (96973/300000 : ℝ) y,minorWeight_swap p (96973/300000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(96973/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell5Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (96973/300000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell5Weight23Data.range (RatInterval.point (96973/300000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((55555969/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell5Weight24Corner0 : MinorBoxPowers := ⟨⟨(7591617066508,7594295897230),(7591617066508,7594295897230)⟩,⟨(7591617066508,7594295897230),(7591617066508,7594295897230)⟩,⟨(28458906112095,28497091307879),(28458906112095,28497091307879)⟩,⟨(8201432635294,8207221685450),(8201432635294,8207221685450)⟩,⟨(118771978565778,118843819434169),(118971068241674,119043078250569)⟩⟩
private theorem minor310Cell5Weight24Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (574345557/10000000000 : ℝ)≤minorWeight p (274673/300000 : ℝ) (274673/300000 : ℝ) (419473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (274673/300000:ℚ))
    (RatInterval.point_contains (274673/300000:ℚ)) (RatInterval.point_contains (419473/300000:ℚ))
  have h0 : (((574345557/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight24Corner0.range
    (RatInterval.point (274673/300000:ℚ)) (RatInterval.point (274673/300000:ℚ))
    (RatInterval.point (419473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight24Corner1 : MinorBoxPowers := ⟨⟨(7591617066508,7594295897230),(7591617066508,7594295897230)⟩,⟨(28458906112095,28497091307879),(28458906112095,28497091307879)⟩,⟨(28458906112095,28497091307879),(28458906112095,28497091307879)⟩,⟨(13187144661571,13200180817910),(13187144661571,13200180817910)⟩,⟨(228955870887763,229131101883852),(229427264423286,229602971592835)⟩⟩
private theorem minor310Cell5Weight24Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (574345557/10000000000 : ℝ)≤minorWeight p (274673/300000 : ℝ) (419473/300000 : ℝ) (419473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (274673/300000:ℚ))
    (RatInterval.point_contains (419473/300000:ℚ)) (RatInterval.point_contains (419473/300000:ℚ))
  have h0 : (((574345557/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight24Corner1.range
    (RatInterval.point (274673/300000:ℚ)) (RatInterval.point (419473/300000:ℚ))
    (RatInterval.point (419473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight24Corner2 : MinorBoxPowers := ⟨⟨(28458906112095,28497091307879),(28458906112095,28497091307879)⟩,⟨(7591617066508,7594295897230),(7591617066508,7594295897230)⟩,⟨(28458906112095,28497091307879),(28458906112095,28497091307879)⟩,⟨(13187144661571,13200180817910),(13187144661571,13200180817910)⟩,⟨(228955870887763,229131101883852),(229427264423286,229602971592835)⟩⟩
private theorem minor310Cell5Weight24Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (574345557/10000000000 : ℝ)≤minorWeight p (419473/300000 : ℝ) (274673/300000 : ℝ) (419473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (419473/300000:ℚ))
    (RatInterval.point_contains (274673/300000:ℚ)) (RatInterval.point_contains (419473/300000:ℚ))
  have h0 : (((574345557/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight24Corner2.range
    (RatInterval.point (419473/300000:ℚ)) (RatInterval.point (274673/300000:ℚ))
    (RatInterval.point (419473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight24Corner3 : MinorBoxPowers := ⟨⟨(28458906112095,28497091307879),(28458906112095,28497091307879)⟩,⟨(28458906112095,28497091307879),(28458906112095,28497091307879)⟩,⟨(28458906112095,28497091307879),(28458906112095,28497091307879)⟩,⟨(21188751929725,21245650775160),(21188751929725,21245650775160)⟩,⟨(366583302004713,366906063606185),(367409766294284,367733457918325)⟩⟩
private theorem minor310Cell5Weight24Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (574345557/10000000000 : ℝ)≤minorWeight p (419473/300000 : ℝ) (419473/300000 : ℝ) (419473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (419473/300000:ℚ))
    (RatInterval.point_contains (419473/300000:ℚ)) (RatInterval.point_contains (419473/300000:ℚ))
  have h0 : (((574345557/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight24Corner3.range
    (RatInterval.point (419473/300000:ℚ)) (RatInterval.point (419473/300000:ℚ))
    (RatInterval.point (419473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight24 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(274673/300000:ℚ), (419473/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(274673/300000:ℚ), (419473/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(274673/300000:ℚ), (419473/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (574345557/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(274673/300000:ℚ), (419473/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight24Corner0Sound p hp) (minor310Cell5Weight24Corner1Sound p hp) (minor310Cell5Weight24Corner2Sound p hp) (minor310Cell5Weight24Corner3Sound p hp)


private def minor310Cell5Weight25Corner0 : MinorBoxPowers := ⟨⟨(3823382676502,3828092347600),(3823382676502,3828092347600)⟩,⟨(7448096752762,7450907023071),(7448096752762,7450907023071)⟩,⟨(13084908003403,13089419289815),(13084908003403,13089419289815)⟩,⟨(6363986702812,6374230087139),(6363986702812,6374230087139)⟩,⟨(44597587348222,44613883200158),(44634592143738,44650910566427)⟩⟩
private theorem minor310Cell5Weight25Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (615347949/5000000000 : ℝ)≤minorWeight p (73509/100000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (73509/100000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((615347949/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight25Corner0.range
    (RatInterval.point (73509/100000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight25Corner1 : MinorBoxPowers := ⟨⟨(3823382676502,3828092347600),(3823382676502,3828092347600)⟩,⟨(13084908003403,13089419289815),(13084908003403,13089419289815)⟩,⟨(13084908003403,13089419289815),(13084908003403,13089419289815)⟩,⟨(7795323131473,7802235489911),(7795323131473,7802235489911)⟩,⟨(63263563442622,63292086805066),(63312217225678,63340774423069)⟩⟩
private theorem minor310Cell5Weight25Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (615347949/5000000000 : ℝ)≤minorWeight p (73509/100000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (73509/100000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((615347949/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight25Corner1.range
    (RatInterval.point (73509/100000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight25Corner2 : MinorBoxPowers := ⟨⟨(8549964796267,8551679974385),(8549964796267,8551679974385)⟩,⟨(7448096752762,7450907023071),(7448096752762,7450907023071)⟩,⟨(13084908003403,13089419289815),(13084908003403,13089419289815)⟩,⟨(8501266302797,8506180000956),(8501266302797,8506180000956)⟩,⟨(60072448563581,60098773071357),(60103800954138,60130146867337)⟩⟩
private theorem minor310Cell5Weight25Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (615347949/5000000000 : ℝ)≤minorWeight p (95109/100000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (95109/100000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((615347949/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight25Corner2.range
    (RatInterval.point (95109/100000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight25Corner3 : MinorBoxPowers := ⟨⟨(8549964796267,8551679974385),(8549964796267,8551679974385)⟩,⟨(13084908003403,13089419289815),(13084908003403,13089419289815)⟩,⟨(13084908003403,13089419289815),(13084908003403,13089419289815)⟩,⟨(10411801673260,10413302376596),(10411801673260,10413302376596)⟩,⟨(80889490232877,80930820730148),(80931509722356,80972871964994)⟩⟩
private theorem minor310Cell5Weight25Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (615347949/5000000000 : ℝ)≤minorWeight p (95109/100000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (95109/100000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((615347949/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight25Corner3.range
    (RatInterval.point (95109/100000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight25 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(73509/100000:ℚ), (95109/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (615347949/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight25Corner0Sound p hp) (minor310Cell5Weight25Corner1Sound p hp) (minor310Cell5Weight25Corner2Sound p hp) (minor310Cell5Weight25Corner3Sound p hp)


private def minor310Cell5Weight26Corner0 : MinorBoxPowers := ⟨⟨(7448096752762,7450907023071),(7448096752762,7450907023071)⟩,⟨(7448096752762,7450907023071),(7448096752762,7450907023071)⟩,⟨(8549964796267,8551679974385),(8549964796267,8551679974385)⟩,⟨(8089562783494,8095668543863),(8089562783494,8095668543863)⟩,⟨(41834122492094,41848754452931),(41856107392143,41870752417816)⟩⟩
private theorem minor310Cell5Weight26Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (187243101/1250000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (95109/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (95109/100000:ℚ))
  have h0 : (((187243101/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (95109/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight26Corner1 : MinorBoxPowers := ⟨⟨(7448096752762,7450907023071),(7448096752762,7450907023071)⟩,⟨(13084908003403,13089419289815),(13084908003403,13089419289815)⟩,⟨(8549964796267,8551679974385),(8549964796267,8551679974385)⟩,⟨(9909001830850,9909324195080),(9909001830850,9909324195080)⟩,⟨(60072448563581,60098773071357),(60103800954138,60130146867337)⟩⟩
private theorem minor310Cell5Weight26Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (187243101/1250000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (95109/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (95109/100000:ℚ))
  have h0 : (((187243101/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (95109/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight26Corner2 : MinorBoxPowers := ⟨⟨(13084908003403,13089419289815),(13084908003403,13089419289815)⟩,⟨(7448096752762,7450907023071),(7448096752762,7450907023071)⟩,⟨(8549964796267,8551679974385),(8549964796267,8551679974385)⟩,⟨(9909001830850,9909324195080),(9909001830850,9909324195080)⟩,⟨(60072448563581,60098773071357),(60103800954138,60130146867337)⟩⟩
private theorem minor310Cell5Weight26Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (187243101/1250000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (95109/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (95109/100000:ℚ))
  have h0 : (((187243101/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (95109/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight26Corner3 : MinorBoxPowers := ⟨⟨(13084908003403,13089419289815),(13084908003403,13089419289815)⟩,⟨(13084908003403,13089419289815),(13084908003403,13089419289815)⟩,⟨(8549964796267,8551679974385),(8549964796267,8551679974385)⟩,⟨(12129289319485,12137654396374),(12129289319485,12137654396374)⟩,⟨(80889490232877,80930820730148),(80931509722356,80972871964994)⟩⟩
private theorem minor310Cell5Weight26Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (187243101/1250000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (95109/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (95109/100000:ℚ))
  have h0 : (((187243101/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (95109/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight26 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(73509/100000:ℚ), (95109/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (187243101/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(73509/100000:ℚ), (95109/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight26Corner0Sound p hp) (minor310Cell5Weight26Corner1Sound p hp) (minor310Cell5Weight26Corner2Sound p hp) (minor310Cell5Weight26Corner3Sound p hp)


private theorem minor310Cell5Weight27First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (35491/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (35491/100000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (35491/100000 : ℝ)
  have h2 : (⟨(35491/100000:ℚ), (35491/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35491/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (394792503199/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (35491/100000:ℚ) (393160039569,394792503199)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(16194320838819/2500000000000:ℚ), (16233158336587/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64777283355276,64932633346348)) (right:=powerIntervalFromScaled (91/50:ℚ) (64777283355276,64932633346348)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(16194320838819/2500000000000:ℚ), (65327425849547/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(72550557357909/10000000000000:ℚ), (73428026654891/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(393160039569/10000000000000:ℚ), (394792503199/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35491/100000:ℚ) (393160039569,394792503199)) (right:=powerIntervalFromScaled (35491/100000:ℚ) (393160039569,394792503199)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(101238710189/625000000000:ℚ), (1628124283193/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(17730608268679/2500000000000:ℚ), (71808207291867/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (17730608268679/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight27Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((35491/100000 : ℝ)^p+(91/50 : ℝ)^p) (35491/100000 : ℝ) := by
  let v0 : ℝ := (35491/100000 : ℝ)
  have h0 : (⟨(35491/100000:ℚ), (35491/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35491/100000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(393160039569/10000000000000:ℚ), (394792503199/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35491/100000:ℚ) (393160039569,394792503199)) (right:=powerIntervalFromScaled (35491/100000:ℚ) (393160039569,394792503199)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(16194320838819/2500000000000:ℚ), (16233158336587/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64777283355276,64932633346348)) (right:=powerIntervalFromScaled (91/50:ℚ) (64777283355276,64932633346348)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(13034088678969/2000000000000:ℚ), (65327425849547/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(36495448301113/5000000000000:ℚ), (73428026654891/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(101238710189/625000000000:ℚ), (1628124283193/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(71362772319033/10000000000000:ℚ), (71808207291867/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (71362772319033/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell5Weight27Data : MinorBoxPowers := ⟨⟨(393160039569,394792503199),(393160039569,394792503199)⟩,⟨(393160039569,394792503199),(393160039569,394792503199)⟩,⟨(64777283355276,64932633346348),(64777283355276,64932633346348)⟩,⟨(974239637539,982346832740),(974239637539,982346832740)⟩,⟨(235274428614880,235456061781431),(236231158536116,236413764738957)⟩⟩

private theorem minor310Cell5Weight27 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (35491/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (35491/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(8350647/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (35491/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (35491/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight27First p hp y hy)
  have boundY : minorWeight p (35491/100000 : ℝ) y (91/50 : ℝ)≤minorWeight p (35491/100000 : ℝ) (35491/100000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (35491/100000 : ℝ) y,minorWeight_swap p (35491/100000 : ℝ) (35491/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(35491/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell5Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (35491/100000:ℚ)) (RatInterval.point_contains (35491/100000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell5Weight27Data.range (RatInterval.point (35491/100000:ℚ)) (RatInterval.point (35491/100000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((8350647/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell5Weight28First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (35491/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (35491/100000 : ℝ)
  have h2 : (⟨(35491/100000:ℚ), (35491/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35491/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(16194320838819/2500000000000:ℚ), (28528444637441/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64777283355276,64932633346348)) (right:=powerIntervalFromScaled (109/50:ℚ) (113758605601968,114113778549764)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(16194320838819/2500000000000:ℚ), (57056889274883/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(72550557357909/10000000000000:ℚ), (128263887089937/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(393160039569/10000000000000:ℚ), (394792503199/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35491/100000:ℚ) (393160039569,394792503199)) (right:=powerIntervalFromScaled (35491/100000:ℚ) (393160039569,394792503199)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(101238710189/625000000000:ℚ), (1628124283193/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(17730608268679/2500000000000:ℚ), (126644067726913/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (17730608268679/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight28Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((35491/100000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (35491/100000 : ℝ)
  have h0 : (⟨(35491/100000:ℚ), (35491/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35491/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(393160039569/10000000000000:ℚ), (394792503199/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35491/100000:ℚ) (393160039569,394792503199)) (right:=powerIntervalFromScaled (35491/100000:ℚ) (393160039569,394792503199)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(393160039569/10000000000000:ℚ), (394792503201/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(440339244317/10000000000000:ℚ), (221873386799/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(16194320838819/2500000000000:ℚ), (16233158336587/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64777283355276,64932633346348)) (right:=powerIntervalFromScaled (91/50:ℚ) (64777283355276,64932633346348)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(266882407423737/10000000000000:ℚ), (13389108996017/500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-267341840676023/10000000000000:ℚ), (-266438660650139/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-266438660650139/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell5Weight28Data : MinorBoxPowers := ⟨⟨(393160039569,394792503199),(393160039569,394792503199)⟩,⟨(64777283355276,64932633346348),(64777283355276,64932633346348)⟩,⟨(0,2),(0,2)⟩,⟨(6118615149384,6129321179057),(6118615149384,6129321179057)⟩,⟨(232909752252843,233088984530721),(233852770258184,234032959294650)⟩⟩

private theorem minor310Cell5Weight28 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (35491/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (35491/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(131581463/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (35491/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight28First p hp y hy)
  have boundY : minorWeight p (35491/100000 : ℝ) y (0 : ℝ)≤minorWeight p (35491/100000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (35491/100000 : ℝ) y,minorWeight_swap p (35491/100000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(35491/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell5Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (35491/100000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell5Weight28Data.range (RatInterval.point (35491/100000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((131581463/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell5Weight29Corner0 : MinorBoxPowers := ⟨⟨(6446993923028,6450618557709),(6446993923028,6450618557709)⟩,⟨(6446993923028,6450618557709),(6446993923028,6450618557709)⟩,⟨(31528498306210,31574948370831),(31528498306210,31574948370831)⟩,⟨(7291474143493,7299675286477),(7291474143493,7299675286477)⟩,⟨(122360347546124,122435249373293),(122608867769650,122683982551838)⟩⟩
private theorem minor310Cell5Weight29Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (495645137/10000000000 : ℝ)≤minorWeight p (86891/100000 : ℝ) (86891/100000 : ℝ) (144491/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (86891/100000:ℚ))
    (RatInterval.point_contains (86891/100000:ℚ)) (RatInterval.point_contains (144491/100000:ℚ))
  have h0 : (((495645137/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight29Corner0.range
    (RatInterval.point (86891/100000:ℚ)) (RatInterval.point (86891/100000:ℚ))
    (RatInterval.point (144491/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight29Corner1 : MinorBoxPowers := ⟨⟨(6446993923028,6450618557709),(6446993923028,6450618557709)⟩,⟨(31528498306210,31574948370831),(31528498306210,31574948370831)⟩,⟨(31528498306210,31574948370831),(31528498306210,31574948370831)⟩,⟨(12902487982366,12914236207681),(12902487982366,12914236207681)⟩,⟨(259504302970102,259710862162204),(260109860064484,260317049525653)⟩⟩
private theorem minor310Cell5Weight29Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (495645137/10000000000 : ℝ)≤minorWeight p (86891/100000 : ℝ) (144491/100000 : ℝ) (144491/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (86891/100000:ℚ))
    (RatInterval.point_contains (144491/100000:ℚ)) (RatInterval.point_contains (144491/100000:ℚ))
  have h0 : (((495645137/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight29Corner1.range
    (RatInterval.point (86891/100000:ℚ)) (RatInterval.point (144491/100000:ℚ))
    (RatInterval.point (144491/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight29Corner2 : MinorBoxPowers := ⟨⟨(31528498306210,31574948370831),(31528498306210,31574948370831)⟩,⟨(6446993923028,6450618557709),(6446993923028,6450618557709)⟩,⟨(31528498306210,31574948370831),(31528498306210,31574948370831)⟩,⟨(12902487982366,12914236207681),(12902487982366,12914236207681)⟩,⟨(259504302970102,259710862162204),(260109860064484,260317049525653)⟩⟩
private theorem minor310Cell5Weight29Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (495645137/10000000000 : ℝ)≤minorWeight p (144491/100000 : ℝ) (86891/100000 : ℝ) (144491/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (144491/100000:ℚ))
    (RatInterval.point_contains (86891/100000:ℚ)) (RatInterval.point_contains (144491/100000:ℚ))
  have h0 : (((495645137/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight29Corner2.range
    (RatInterval.point (144491/100000:ℚ)) (RatInterval.point (86891/100000:ℚ))
    (RatInterval.point (144491/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight29Corner3 : MinorBoxPowers := ⟨⟨(31528498306210,31574948370831),(31528498306210,31574948370831)⟩,⟨(31528498306210,31574948370831),(31528498306210,31574948370831)⟩,⟨(31528498306210,31574948370831),(31528498306210,31574948370831)⟩,⟨(22805698829309,22872946340562),(22805698829309,22872946340562)⟩,⟨(435396371517793,435798039163392),(436474230203979,436877156157193)⟩⟩
private theorem minor310Cell5Weight29Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (495645137/10000000000 : ℝ)≤minorWeight p (144491/100000 : ℝ) (144491/100000 : ℝ) (144491/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (144491/100000:ℚ))
    (RatInterval.point_contains (144491/100000:ℚ)) (RatInterval.point_contains (144491/100000:ℚ))
  have h0 : (((495645137/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight29Corner3.range
    (RatInterval.point (144491/100000:ℚ)) (RatInterval.point (144491/100000:ℚ))
    (RatInterval.point (144491/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight29 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(86891/100000:ℚ), (144491/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(86891/100000:ℚ), (144491/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(86891/100000:ℚ), (144491/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (495645137/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(86891/100000:ℚ), (144491/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight29Corner0Sound p hp) (minor310Cell5Weight29Corner1Sound p hp) (minor310Cell5Weight29Corner2Sound p hp) (minor310Cell5Weight29Corner3Sound p hp)


private def minor310Cell5Weight30Corner0 : MinorBoxPowers := ⟨⟨(3559036652797,3563747608672),(3559036652797,3563747608672)⟩,⟨(7071233238817,7074371626818),(7071233238817,7074371626818)⟩,⟨(13654956074309,13660410698130),(13654956074309,13660410698130)⟩,⟨(6087243772343,6098006461116),(6087243772343,6098006461116)⟩,⟨(44378967979235,44395130639585),(44419806851666,44435994372715)⟩⟩
private theorem minor310Cell5Weight30Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (580183237/5000000000 : ℝ)≤minorWeight p (215527/300000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (215527/300000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((580183237/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight30Corner0.range
    (RatInterval.point (215527/300000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight30Corner1 : MinorBoxPowers := ⟨⟨(3559036652797,3563747608672),(3559036652797,3563747608672)⟩,⟨(13654956074309,13660410698130),(13654956074309,13660410698130)⟩,⟨(13654956074309,13660410698130),(13654956074309,13660410698130)⟩,⟨(7714553635844,7721680573941),(7714553635844,7721680573941)⟩,⟨(66396571606614,66427292103771),(66453008337263,66483768749407)⟩⟩
private theorem minor310Cell5Weight30Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (580183237/5000000000 : ℝ)≤minorWeight p (215527/300000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (215527/300000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((580183237/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight30Corner1.range
    (RatInterval.point (215527/300000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight30Corner2 : MinorBoxPowers := ⟨⟨(9026793771867,9027977247691),(9026793771867,9027977247691)⟩,⟨(7071233238817,7074371626818),(7071233238817,7074371626818)⟩,⟨(13654956074309,13660410698130),(13654956074309,13660410698130)⟩,⟨(8508446428305,8513338698975),(8508446428305,8513338698975)⟩,⟨(62414921644265,62442856319765),(62449369797272,62477328314129)⟩⟩
private theorem minor310Cell5Weight30Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (580183237/5000000000 : ℝ)≤minorWeight p (290327/300000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (290327/300000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((580183237/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight30Corner2.range
    (RatInterval.point (290327/300000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight30Corner3 : MinorBoxPowers := ⟨⟨(9026793771867,9027977247691),(9026793771867,9027977247691)⟩,⟨(13654956074309,13660410698130),(13654956074309,13660410698130)⟩,⟨(13654956074309,13660410698130),(13654956074309,13660410698130)⟩,⟨(10780126664413,10783019176447),(10780126664413,10783019176447)⟩,⟨(87315867702014,87362113699371),(87364676434976,87410960219615)⟩⟩
private theorem minor310Cell5Weight30Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (580183237/5000000000 : ℝ)≤minorWeight p (290327/300000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (290327/300000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((580183237/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight30Corner3.range
    (RatInterval.point (290327/300000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight30 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(215527/300000:ℚ), (290327/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (580183237/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight30Corner0Sound p hp) (minor310Cell5Weight30Corner1Sound p hp) (minor310Cell5Weight30Corner2Sound p hp) (minor310Cell5Weight30Corner3Sound p hp)


private def minor310Cell5Weight31Corner0 : MinorBoxPowers := ⟨⟨(7071233238817,7074371626818),(7071233238817,7074371626818)⟩,⟨(7071233238817,7074371626818),(7071233238817,7074371626818)⟩,⟨(9026793771867,9027977247691),(9026793771867,9027977247691)⟩,⟨(7792883492890,7799802376356),(7792883492890,7799802376356)⟩,⟨(41007690160736,41021833064728),(41029868592050,41044024567734)⟩⟩
private theorem minor310Cell5Weight31Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (715378059/5000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (290327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (290327/300000:ℚ))
  have h0 : (((715378059/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (290327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight31Corner1 : MinorBoxPowers := ⟨⟨(7071233238817,7074371626818),(7071233238817,7074371626818)⟩,⟨(13654956074309,13660410698130),(13654956074309,13660410698130)⟩,⟨(9026793771867,9027977247691),(9026793771867,9027977247691)⟩,⟨(9876163980312,9876601947559),(9876163980312,9876601947559)⟩,⟨(62414921644265,62442856319765),(62449369797272,62477328314129)⟩⟩
private theorem minor310Cell5Weight31Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (715378059/5000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (290327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (290327/300000:ℚ))
  have h0 : (((715378059/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (290327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight31Corner2 : MinorBoxPowers := ⟨⟨(13654956074309,13660410698130),(13654956074309,13660410698130)⟩,⟨(7071233238817,7074371626818),(7071233238817,7074371626818)⟩,⟨(9026793771867,9027977247691),(9026793771867,9027977247691)⟩,⟨(9876163980312,9876601947559),(9876163980312,9876601947559)⟩,⟨(62414921644265,62442856319765),(62449369797272,62477328314129)⟩⟩
private theorem minor310Cell5Weight31Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (715378059/5000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (290327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (290327/300000:ℚ))
  have h0 : (((715378059/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (290327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight31Corner3 : MinorBoxPowers := ⟨⟨(13654956074309,13660410698130),(13654956074309,13660410698130)⟩,⟨(13654956074309,13660410698130),(13654956074309,13660410698130)⟩,⟨(9026793771867,9027977247691),(9026793771867,9027977247691)⟩,⟨(12506376613618,12516370231252),(12506376613618,12516370231252)⟩,⟨(87315867702014,87362113699371),(87364676434976,87410960219615)⟩⟩
private theorem minor310Cell5Weight31Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (715378059/5000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (290327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (290327/300000:ℚ))
  have h0 : (((715378059/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (290327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight31 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(215527/300000:ℚ), (290327/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (715378059/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(215527/300000:ℚ), (290327/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight31Corner0Sound p hp) (minor310Cell5Weight31Corner1Sound p hp) (minor310Cell5Weight31Corner2Sound p hp) (minor310Cell5Weight31Corner3Sound p hp)


private theorem minor310Cell5Weight32First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (115973/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (115973/300000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (115973/300000 : ℝ)
  have h2 : (⟨(115973/300000:ℚ), (115973/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (115973/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (128859130333/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (115973/300000:ℚ) (513480706230,515436521332)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(7687966277327/1250000000000:ℚ), (1926472839489/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61503730218616,61647130863648)) (right:=powerIntervalFromScaled (179/100:ℚ) (61503730218616,61647130863648)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(7687966277327/1250000000000:ℚ), (3108128369249/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(68884177844849/10000000000000:ℚ), (34935362870359/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(51348070623/1000000000000:ℚ), (128859130333/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (115973/300000:ℚ) (513480706230,515436521332)) (right:=powerIntervalFromScaled (115973/300000:ℚ) (513480706230,515436521332)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2115540509667/10000000000000:ℚ), (1062830106987/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(534068141047/80000000000:ℚ), (67755185231051/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (534068141047/80000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight32Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((115973/300000 : ℝ)^p+(179/100 : ℝ)^p) (115973/300000 : ℝ) := by
  let v0 : ℝ := (115973/300000 : ℝ)
  have h0 : (⟨(115973/300000:ℚ), (115973/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (115973/300000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(51348070623/1000000000000:ℚ), (128859130333/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (115973/300000:ℚ) (513480706230,515436521332)) (right:=powerIntervalFromScaled (115973/300000:ℚ) (513480706230,515436521332)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(7687966277327/1250000000000:ℚ), (1926472839489/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61503730218616,61647130863648)) (right:=powerIntervalFromScaled (179/100:ℚ) (61503730218616,61647130863648)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(31008605462423/5000000000000:ℚ), (3108128369249/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(69459276235827/10000000000000:ℚ), (34935362870359/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2115540509667/10000000000000:ℚ), (1062830106987/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(67333616021853/10000000000000:ℚ), (67755185231051/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (67333616021853/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell5Weight32Data : MinorBoxPowers := ⟨⟨(513480706230,515436521332),(513480706230,515436521332)⟩,⟨(513480706230,515436521332),(513480706230,515436521332)⟩,⟨(61503730218616,61647130863648),(61503730218616,61647130863648)⟩,⟨(1180607973168,1189618821622),(1180607973168,1189618821622)⟩,⟨(217284315035685,217447833098618),(218144710574834,218309086945973)⟩⟩

private theorem minor310Cell5Weight32 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (115973/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (115973/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(54749411/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (115973/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (115973/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight32First p hp y hy)
  have boundY : minorWeight p (115973/300000 : ℝ) y (179/100 : ℝ)≤minorWeight p (115973/300000 : ℝ) (115973/300000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (115973/300000 : ℝ) y,minorWeight_swap p (115973/300000 : ℝ) (115973/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(115973/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell5Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (115973/300000:ℚ)) (RatInterval.point_contains (115973/300000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell5Weight32Data.range (RatInterval.point (115973/300000:ℚ)) (RatInterval.point (115973/300000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((54749411/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell5Weight33First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (115973/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (115973/300000 : ℝ)
  have h2 : (⟨(115973/300000:ℚ), (115973/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (115973/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(7687966277327/1250000000000:ℚ), (59545845647947/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61503730218616,61647130863648)) (right:=powerIntervalFromScaled (221/100:ℚ) (118714534497717,119091691295894)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(7687966277327/1250000000000:ℚ), (14886461411987/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(68884177844849/10000000000000:ℚ), (33464765254147/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(51348070623/1000000000000:ℚ), (128859130333/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (115973/300000:ℚ) (513480706230,515436521332)) (right:=powerIntervalFromScaled (115973/300000:ℚ) (513480706230,515436521332)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2115540509667/10000000000000:ℚ), (1062830106987/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(534068141047/80000000000:ℚ), (131743520506921/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (534068141047/80000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight33Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((115973/300000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (115973/300000 : ℝ)
  have h0 : (⟨(115973/300000:ℚ), (115973/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (115973/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(51348070623/1000000000000:ℚ), (128859130333/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (115973/300000:ℚ) (513480706230,515436521332)) (right:=powerIntervalFromScaled (115973/300000:ℚ) (513480706230,515436521332)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(51348070623/1000000000000:ℚ), (257718260667/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(575098390977/10000000000000:ℚ), (28967532499/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(7687966277327/1250000000000:ℚ), (1926472839489/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61503730218616,61647130863648)) (right:=powerIntervalFromScaled (179/100:ℚ) (61503730218616,61647130863648)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(253395368500697/10000000000000:ℚ), (50846553536337/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-63414417322677/2500000000000:ℚ), (-252816017850717/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-252816017850717/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell5Weight33Data : MinorBoxPowers := ⟨⟨(513480706230,515436521332),(513480706230,515436521332)⟩,⟨(61503730218616,61647130863648),(61503730218616,61647130863648)⟩,⟨(0,2),(0,2)⟩,⟨(6610885918297,6620629854814),(6610885918297,6620629854814)⟩,⟨(214296032989285,214456576514369),(215140258620619,215301641461546)⟩⟩

private theorem minor310Cell5Weight33 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (115973/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (115973/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(6178957/200000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (115973/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight33First p hp y hy)
  have boundY : minorWeight p (115973/300000 : ℝ) y (0 : ℝ)≤minorWeight p (115973/300000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (115973/300000 : ℝ) y,minorWeight_swap p (115973/300000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(115973/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell5Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (115973/300000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell5Weight33Data.range (RatInterval.point (115973/300000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((6178957/200000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell5Weight34Corner0 : MinorBoxPowers := ⟨⟨(5425766847598,5430016211261),(5425766847598,5430016211261)⟩,⟨(5425766847598,5430016211261),(5425766847598,5430016211261)⟩,⟨(34815626322382,34871352719480),(34815626322382,34871352719480)⟩,⟨(6440518194041,6450610342061),(6440518194041,6450610342061)⟩,⟨(128172976143076,128252890565802),(128475863775006,128556041189900)⟩⟩
private theorem minor310Cell5Weight34Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (424220773/10000000000 : ℝ)≤minorWeight p (246673/300000 : ℝ) (246673/300000 : ℝ) (447473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (246673/300000:ℚ))
    (RatInterval.point_contains (246673/300000:ℚ)) (RatInterval.point_contains (447473/300000:ℚ))
  have h0 : (((424220773/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight34Corner0.range
    (RatInterval.point (246673/300000:ℚ)) (RatInterval.point (246673/300000:ℚ))
    (RatInterval.point (447473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight34Corner1 : MinorBoxPowers := ⟨⟨(5425766847598,5430016211261),(5425766847598,5430016211261)⟩,⟨(34815626322382,34871352719480),(34815626322382,34871352719480)⟩,⟨(34815626322382,34871352719480),(34815626322382,34871352719480)⟩,⟨(12568500156215,12578766015278),(12568500156215,12578766015278)⟩,⟨(295262634152887,295506977445257),(296027460217471,296272623722585)⟩⟩
private theorem minor310Cell5Weight34Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (424220773/10000000000 : ℝ)≤minorWeight p (246673/300000 : ℝ) (447473/300000 : ℝ) (447473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (246673/300000:ℚ))
    (RatInterval.point_contains (447473/300000:ℚ)) (RatInterval.point_contains (447473/300000:ℚ))
  have h0 : (((424220773/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight34Corner1.range
    (RatInterval.point (246673/300000:ℚ)) (RatInterval.point (447473/300000:ℚ))
    (RatInterval.point (447473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight34Corner2 : MinorBoxPowers := ⟨⟨(34815626322382,34871352719480),(34815626322382,34871352719480)⟩,⟨(5425766847598,5430016211261),(5425766847598,5430016211261)⟩,⟨(34815626322382,34871352719480),(34815626322382,34871352719480)⟩,⟨(12568500156215,12578766015278),(12568500156215,12578766015278)⟩,⟨(295262634152887,295506977445257),(296027460217471,296272623722585)⟩⟩
private theorem minor310Cell5Weight34Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (424220773/10000000000 : ℝ)≤minorWeight p (447473/300000 : ℝ) (246673/300000 : ℝ) (447473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (447473/300000:ℚ))
    (RatInterval.point_contains (246673/300000:ℚ)) (RatInterval.point_contains (447473/300000:ℚ))
  have h0 : (((424220773/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight34Corner2.range
    (RatInterval.point (447473/300000:ℚ)) (RatInterval.point (246673/300000:ℚ))
    (RatInterval.point (447473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight34Corner3 : MinorBoxPowers := ⟨⟨(34815626322382,34871352719480),(34815626322382,34871352719480)⟩,⟨(34815626322382,34871352719480),(34815626322382,34871352719480)⟩,⟨(34815626322382,34871352719480),(34815626322382,34871352719480)⟩,⟨(24488720880691,24567177624535),(24488720880691,24567177624535)⟩,⟨(514306335558395,514801752270919),(515689651507890,516186739527179)⟩⟩
private theorem minor310Cell5Weight34Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (424220773/10000000000 : ℝ)≤minorWeight p (447473/300000 : ℝ) (447473/300000 : ℝ) (447473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (447473/300000:ℚ))
    (RatInterval.point_contains (447473/300000:ℚ)) (RatInterval.point_contains (447473/300000:ℚ))
  have h0 : (((424220773/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight34Corner3.range
    (RatInterval.point (447473/300000:ℚ)) (RatInterval.point (447473/300000:ℚ))
    (RatInterval.point (447473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight34 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(246673/300000:ℚ), (447473/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(246673/300000:ℚ), (447473/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(246673/300000:ℚ), (447473/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (424220773/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(246673/300000:ℚ), (447473/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight34Corner0Sound p hp) (minor310Cell5Weight34Corner1Sound p hp) (minor310Cell5Weight34Corner2Sound p hp) (minor310Cell5Weight34Corner3Sound p hp)


private def minor310Cell5Weight35Corner0 : MinorBoxPowers := ⟨⟨(3307400389215,3312089218688),(3307400389215,3312089218688)⟩,⟨(6707549213640,6710979885199),(6707549213640,6710979885199)⟩,⟨(14241647452083,14248104864325),(14241647452083,14248104864325)⟩,⟨(5817175983549,5828402362675),(5817175983549,5828402362675)⟩,⟨(44291138041531,44307247266474),(44335849401787,44351985823638)⟩⟩
private theorem minor310Cell5Weight35Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (1091989007/10000000000 : ℝ)≤minorWeight p (210527/300000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (210527/300000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1091989007/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight35Corner0.range
    (RatInterval.point (210527/300000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight35Corner1 : MinorBoxPowers := ⟨⟨(3307400389215,3312089218688),(3307400389215,3312089218688)⟩,⟨(14241647452083,14248104864325),(14241647452083,14248104864325)⟩,⟨(14241647452083,14248104864325),(14241647452083,14248104864325)⟩,⟨(7628422464930,7635774919248),(7628422464930,7635774919248)⟩,⟨(69759997232756,69793116657857),(69824885717775,69858051820091)⟩⟩
private theorem minor310Cell5Weight35Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (1091989007/10000000000 : ℝ)≤minorWeight p (210527/300000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (210527/300000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1091989007/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight35Corner1.range
    (RatInterval.point (210527/300000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight35Corner2 : MinorBoxPowers := ⟨⟨(9521387767846,9521985701502),(9521387767846,9521985701502)⟩,⟨(6707549213640,6710979885199),(6707549213640,6710979885199)⟩,⟨(14241647452083,14248104864325),(14241647452083,14248104864325)⟩,⟨(8510106164947,8514993479443),(8510106164947,8514993479443)⟩,⟨(64963822854320,64993533993462),(65001374487557,65031111983606)⟩⟩
private theorem minor310Cell5Weight35Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (1091989007/10000000000 : ℝ)≤minorWeight p (295327/300000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (295327/300000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1091989007/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight35Corner2.range
    (RatInterval.point (295327/300000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight35Corner3 : MinorBoxPowers := ⟨⟨(9521387767846,9521985701502),(9521387767846,9521985701502)⟩,⟨(14241647452083,14248104864325),(14241647452083,14248104864325)⟩,⟨(14241647452083,14248104864325),(14241647452083,14248104864325)⟩,⟨(11155471019685,11159828279430),(11155471019685,11159828279430)⟩,⟨(94151879395789,94203481100165),(94208109001209,94259755274785)⟩⟩
private theorem minor310Cell5Weight35Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (1091989007/10000000000 : ℝ)≤minorWeight p (295327/300000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (295327/300000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1091989007/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight35Corner3.range
    (RatInterval.point (295327/300000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight35 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(210527/300000:ℚ), (295327/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1091989007/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight35Corner0Sound p hp) (minor310Cell5Weight35Corner1Sound p hp) (minor310Cell5Weight35Corner2Sound p hp) (minor310Cell5Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell5Weight36Corner0 : MinorBoxPowers := ⟨⟨(6707549213640,6710979885199),(6707549213640,6710979885199)⟩,⟨(6707549213640,6710979885199),(6707549213640,6710979885199)⟩,⟨(9521387767846,9521985701502),(9521387767846,9521985701502)⟩,⟨(7502345266339,7510021591552),(7502345266339,7510021591552)⟩,⟨(40318120903257,40331858854831),(40340144831953,40353895672853)⟩⟩
private theorem minor310Cell5Weight36Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (1367483399/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (295327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (295327/300000:ℚ))
  have h0 : (((1367483399/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (295327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight36Corner1 : MinorBoxPowers := ⟨⟨(6707549213640,6710979885199),(6707549213640,6710979885199)⟩,⟨(14241647452083,14248104864325),(14241647452083,14248104864325)⟩,⟨(9521387767846,9521985701502),(9521387767846,9521985701502)⟩,⟨(9838289116788,9838859938536),(9838289116788,9838859938536)⟩,⟨(64963822854320,64993533993462),(65001374487557,65031111983606)⟩⟩
private theorem minor310Cell5Weight36Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (1367483399/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (295327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (295327/300000:ℚ))
  have h0 : (((1367483399/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (295327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight36Corner2 : MinorBoxPowers := ⟨⟨(14241647452083,14248104864325),(14241647452083,14248104864325)⟩,⟨(6707549213640,6710979885199),(6707549213640,6710979885199)⟩,⟨(9521387767846,9521985701502),(9521387767846,9521985701502)⟩,⟨(9838289116788,9838859938536),(9838289116788,9838859938536)⟩,⟨(64963822854320,64993533993462),(65001374487557,65031111983606)⟩⟩
private theorem minor310Cell5Weight36Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (1367483399/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (295327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (295327/300000:ℚ))
  have h0 : (((1367483399/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (295327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight36Corner3 : MinorBoxPowers := ⟨⟨(14241647452083,14248104864325),(14241647452083,14248104864325)⟩,⟨(14241647452083,14248104864325),(14241647452083,14248104864325)⟩,⟨(9521387767846,9521985701502),(9521387767846,9521985701502)⟩,⟨(12889865056979,12901556687855),(12889865056979,12901556687855)⟩,⟨(94151879395789,94203481100165),(94208109001209,94259755274785)⟩⟩
private theorem minor310Cell5Weight36Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (1367483399/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (295327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (295327/300000:ℚ))
  have h0 : (((1367483399/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (295327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight36 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(210527/300000:ℚ), (295327/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1367483399/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(210527/300000:ℚ), (295327/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight36Corner0Sound p hp) (minor310Cell5Weight36Corner1Sound p hp) (minor310Cell5Weight36Corner2Sound p hp) (minor310Cell5Weight36Corner3Sound p hp)


private theorem minor310Cell5Weight37First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (125473/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (125473/300000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (125473/300000 : ℝ)
  have h2 : (⟨(125473/300000:ℚ), (125473/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (125473/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (131791851851/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (125473/300000:ℚ) (656665622526,658959259255)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(58344446423641/10000000000000:ℚ), (29238263693363/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58344446423641,58476527386726)) (right:=powerIntervalFromScaled (44/25:ℚ) (58344446423641,58476527386726)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(58344446423641/10000000000000:ℚ), (59135486645981/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(65345779994477/10000000000000:ℚ), (66468286990083/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(328332811263/5000000000000:ℚ), (131791851851/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (125473/300000:ℚ) (656665622526,658959259255)) (right:=powerIntervalFromScaled (125473/300000:ℚ) (656665622526,658959259255)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2705462364807/10000000000000:ℚ), (169846749073/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(62628232009309/10000000000000:ℚ), (15940706156319/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (62628232009309/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight37Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((125473/300000 : ℝ)^p+(44/25 : ℝ)^p) (125473/300000 : ℝ) := by
  let v0 : ℝ := (125473/300000 : ℝ)
  have h0 : (⟨(125473/300000:ℚ), (125473/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (125473/300000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(328332811263/5000000000000:ℚ), (131791851851/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (125473/300000:ℚ) (656665622526,658959259255)) (right:=powerIntervalFromScaled (125473/300000:ℚ) (656665622526,658959259255)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(58344446423641/10000000000000:ℚ), (29238263693363/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58344446423641,58476527386726)) (right:=powerIntervalFromScaled (44/25:ℚ) (58344446423641,58476527386726)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(59001112046167/10000000000000:ℚ), (59135486645981/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(66081245491707/10000000000000:ℚ), (66468286990083/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2705462364807/10000000000000:ℚ), (169846749073/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(63363697506539/10000000000000:ℚ), (15940706156319/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (63363697506539/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell5Weight37Data : MinorBoxPowers := ⟨⟨(656665622526,658959259255),(656665622526,658959259255)⟩,⟨(656665622526,658959259255),(656665622526,658959259255)⟩,⟨(58344446423641,58476527386726),(58344446423641,58476527386726)⟩,⟨(1409199411310,1419060857378),(1409199411310,1419060857378)⟩,⟨(200781133535875,200928353765079),(201554237526712,201702214037033)⟩⟩

private theorem minor310Cell5Weight37 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (125473/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (125473/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(35338501/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (125473/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (125473/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight37First p hp y hy)
  have boundY : minorWeight p (125473/300000 : ℝ) y (44/25 : ℝ)≤minorWeight p (125473/300000 : ℝ) (125473/300000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (125473/300000 : ℝ) y,minorWeight_swap p (125473/300000 : ℝ) (125473/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(125473/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell5Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (125473/300000:ℚ)) (RatInterval.point_contains (125473/300000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell5Weight37Data.range (RatInterval.point (125473/300000:ℚ)) (RatInterval.point (125473/300000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((35338501/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell5Weight38First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (125473/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (125473/300000 : ℝ)
  have h2 : (⟨(125473/300000:ℚ), (125473/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (125473/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(58344446423641/10000000000000:ℚ), (124215218967467/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58344446423641,58476527386726)) (right:=powerIntervalFromScaled (56/25:ℚ) (123815158287882,124215218967467)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(58344446423641/10000000000000:ℚ), (124215218967469/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(65345779994477/10000000000000:ℚ), (34904476529859/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(328332811263/5000000000000:ℚ), (131791851851/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (125473/300000:ℚ) (656665622526,658959259255)) (right:=powerIntervalFromScaled (125473/300000:ℚ) (656665622526,658959259255)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2705462364807/10000000000000:ℚ), (169846749073/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(62628232009309/10000000000000:ℚ), (136912443754629/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (62628232009309/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight38Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((125473/300000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (125473/300000 : ℝ)
  have h0 : (⟨(125473/300000:ℚ), (125473/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (125473/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(328332811263/5000000000000:ℚ), (131791851851/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (125473/300000:ℚ) (656665622526,658959259255)) (right:=powerIntervalFromScaled (125473/300000:ℚ) (656665622526,658959259255)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(328332811263/5000000000000:ℚ), (658959259257/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(735465497229/10000000000000:ℚ), (148134041481/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(58344446423641/10000000000000:ℚ), (29238263693363/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58344446423641,58476527386726)) (right:=powerIntervalFromScaled (44/25:ℚ) (58344446423641,58476527386726)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(1201895596327/50000000000:ℚ), (241157198942859/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-24042173344563/1000000000000:ℚ), (-47927689811599/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-47927689811599/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell5Weight38Data : MinorBoxPowers := ⟨⟨(656665622526,658959259255),(656665622526,658959259255)⟩,⟨(58344446423641,58476527386726),(58344446423641,58476527386726)⟩,⟨(0,2),(0,2)⟩,⟨(7086674167855,7095364297907),(7086674167855,7095364297907)⟩,⟨(197083296772822,197226909750331),(197837727429217,197982074988600)⟩⟩

private theorem minor310Cell5Weight38 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (125473/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (125473/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(45002319/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (125473/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight38First p hp y hy)
  have boundY : minorWeight p (125473/300000 : ℝ) y (0 : ℝ)≤minorWeight p (125473/300000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (125473/300000 : ℝ) y,minorWeight_swap p (125473/300000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(125473/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell5Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (125473/300000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell5Weight38Data.range (RatInterval.point (125473/300000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((45002319/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell5Weight39Corner0 : MinorBoxPowers := ⟨⟨(4520512468889,4525110330348),(4520512468889,4525110330348)⟩,⟨(4520512468889,4525110330348),(4520512468889,4525110330348)⟩,⟨(38328174018585,38394253659359),(38328174018585,38394253659359)⟩,⟨(5647762218579,5659256859675),(5647762218579,5659256859675)⟩,⟨(136297201851797,136384229735669),(136661162830796,136748512219903)⟩⟩
private theorem minor310Cell5Weight39Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (90116989/2500000000 : ℝ)≤minorWeight p (232673/300000 : ℝ) (232673/300000 : ℝ) (461473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (232673/300000:ℚ))
    (RatInterval.point_contains (232673/300000:ℚ)) (RatInterval.point_contains (461473/300000:ℚ))
  have h0 : (((90116989/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight39Corner0.range
    (RatInterval.point (232673/300000:ℚ)) (RatInterval.point (232673/300000:ℚ))
    (RatInterval.point (461473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight39Corner1 : MinorBoxPowers := ⟨⟨(4520512468889,4525110330348),(4520512468889,4525110330348)⟩,⟨(38328174018585,38394253659359),(38328174018585,38394253659359)⟩,⟨(38328174018585,38394253659359),(38328174018585,38394253659359)⟩,⟨(12185623329897,12194229058194),(12185623329897,12194229058194)⟩,⟨(336805989689295,337095555205865),(337759494139691,338050112943836)⟩⟩
private theorem minor310Cell5Weight39Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (90116989/2500000000 : ℝ)≤minorWeight p (232673/300000 : ℝ) (461473/300000 : ℝ) (461473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (232673/300000:ℚ))
    (RatInterval.point_contains (461473/300000:ℚ)) (RatInterval.point_contains (461473/300000:ℚ))
  have h0 : (((90116989/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight39Corner1.range
    (RatInterval.point (232673/300000:ℚ)) (RatInterval.point (461473/300000:ℚ))
    (RatInterval.point (461473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight39Corner2 : MinorBoxPowers := ⟨⟨(38328174018585,38394253659359),(38328174018585,38394253659359)⟩,⟨(4520512468889,4525110330348),(4520512468889,4525110330348)⟩,⟨(38328174018585,38394253659359),(38328174018585,38394253659359)⟩,⟨(12185623329897,12194229058194),(12185623329897,12194229058194)⟩,⟨(336805989689295,337095555205865),(337759494139691,338050112943836)⟩⟩
private theorem minor310Cell5Weight39Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (90116989/2500000000 : ℝ)≤minorWeight p (461473/300000 : ℝ) (232673/300000 : ℝ) (461473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (461473/300000:ℚ))
    (RatInterval.point_contains (232673/300000:ℚ)) (RatInterval.point_contains (461473/300000:ℚ))
  have h0 : (((90116989/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight39Corner2.range
    (RatInterval.point (461473/300000:ℚ)) (RatInterval.point (232673/300000:ℚ))
    (RatInterval.point (461473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight39Corner3 : MinorBoxPowers := ⟨⟨(38328174018585,38394253659359),(38328174018585,38394253659359)⟩,⟨(38328174018585,38394253659359),(38328174018585,38394253659359)⟩,⟨(38328174018585,38394253659359),(38328174018585,38394253659359)⟩,⟨(26238324151049,26328874440653),(26238324151049,26328874440653)⟩,⟨(604408061291726,605014135375171),(606159160472292,606767419417161)⟩⟩
private theorem minor310Cell5Weight39Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (90116989/2500000000 : ℝ)≤minorWeight p (461473/300000 : ℝ) (461473/300000 : ℝ) (461473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (461473/300000:ℚ))
    (RatInterval.point_contains (461473/300000:ℚ)) (RatInterval.point_contains (461473/300000:ℚ))
  have h0 : (((90116989/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight39Corner3.range
    (RatInterval.point (461473/300000:ℚ)) (RatInterval.point (461473/300000:ℚ))
    (RatInterval.point (461473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight39 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(232673/300000:ℚ), (461473/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(232673/300000:ℚ), (461473/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(232673/300000:ℚ), (461473/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (90116989/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(232673/300000:ℚ), (461473/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight39Corner0Sound p hp) (minor310Cell5Weight39Corner1Sound p hp) (minor310Cell5Weight39Corner2Sound p hp) (minor310Cell5Weight39Corner3Sound p hp)


private def minor310Cell5Weight40Corner0 : MinorBoxPowers := ⟨⟨(3068142954559,3072788016039),(3068142954559,3072788016039)⟩,⟨(6356796662875,6360485330054),(6356796662875,6360485330054)⟩,⟨(14845235379589,14852756850398),(14845235379589,14852756850398)⟩,⟨(5553751442329,5565387190457),(5553751442329,5565387190457)⟩,⟨(44332784702741,44348919260053),(44381436275040,44397600437707)⟩⟩
private theorem minor310Cell5Weight40Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (51290067/500000000 : ℝ)≤minorWeight p (68509/100000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (68509/100000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((51290067/500000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight40Corner0.range
    (RatInterval.point (68509/100000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight40Corner1 : MinorBoxPowers := ⟨⟨(3068142954559,3072788016039),(3068142954559,3072788016039)⟩,⟨(14845235379589,14852756850398),(14845235379589,14852756850398)⟩,⟨(14845235379589,14852756850398),(14845235379589,14852756850398)⟩,⟨(7536950840408,7544539013316),(7536950840408,7544539013316)⟩,⟨(73363931306609,73399665176204),(73437998195865,73473786258146)⟩⟩
private theorem minor310Cell5Weight40Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (51290067/500000000 : ℝ)≤minorWeight p (68509/100000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (68509/100000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((51290067/500000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight40Corner1.range
    (RatInterval.point (68509/100000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight40Corner2 : MinorBoxPowers := ⟨⟨(10034047308832,10034091033551),(10034047308832,10034091033551)⟩,⟨(6356796662875,6360485330054),(6356796662875,6360485330054)⟩,⟨(14845235379589,14852756850398),(14845235379589,14852756850398)⟩,⟨(8506245156239,8511143998403),(8506245156239,8511143998403)⟩,⟨(67728160338191,67759825709148),(67769147157918,67800841714667)⟩⟩
private theorem minor310Cell5Weight40Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (51290067/500000000 : ℝ)≤minorWeight p (100109/100000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (100109/100000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((51290067/500000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight40Corner2.range
    (RatInterval.point (100109/100000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight40Corner3 : MinorBoxPowers := ⟨⟨(10034047308832,10034091033551),(10034047308832,10034091033551)⟩,⟨(14845235379589,14852756850398),(14845235379589,14852756850398)⟩,⟨(14845235379589,14852756850398),(14845235379589,14852756850398)⟩,⟨(11537859945126,11543756007952),(11537859945126,11543756007952)⟩,⟨(101417126379201,101474553048027),(101481822564289,101539301689537)⟩⟩
private theorem minor310Cell5Weight40Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (51290067/500000000 : ℝ)≤minorWeight p (100109/100000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (100109/100000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((51290067/500000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight40Corner3.range
    (RatInterval.point (100109/100000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight40 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(68509/100000:ℚ), (100109/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (51290067/500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight40Corner0Sound p hp) (minor310Cell5Weight40Corner1Sound p hp) (minor310Cell5Weight40Corner2Sound p hp) (minor310Cell5Weight40Corner3Sound p hp)


private def minor310Cell5Weight41Corner0 : MinorBoxPowers := ⟨⟨(6356796662875,6360485330054),(6356796662875,6360485330054)⟩,⟨(6356796662875,6360485330054),(6356796662875,6360485330054)⟩,⟨(10034047308832,10034091033551),(10034047308832,10034091033551)⟩,⟨(7217922415609,7226301553604),(7217922415609,7226301553604)⟩,⟨(39762166386603,39775579948920),(39783954739091,39797380978902)⟩⟩
private theorem minor310Cell5Weight41Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (653922923/5000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (100109/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (100109/100000:ℚ))
  have h0 : (((653922923/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (100109/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight41Corner1 : MinorBoxPowers := ⟨⟨(6356796662875,6360485330054),(6356796662875,6360485330054)⟩,⟨(14845235379589,14852756850398),(14845235379589,14852756850398)⟩,⟨(10034047308832,10034091033551),(10034047308832,10034091033551)⟩,⟨(9795383711576,9796104408806),(9795383711576,9796104408806)⟩,⟨(67728160338191,67759825709148),(67769147157918,67800841714667)⟩⟩
private theorem minor310Cell5Weight41Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (653922923/5000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (100109/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (100109/100000:ℚ))
  have h0 : (((653922923/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (100109/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight41Corner2 : MinorBoxPowers := ⟨⟨(14845235379589,14852756850398),(14845235379589,14852756850398)⟩,⟨(6356796662875,6360485330054),(6356796662875,6360485330054)⟩,⟨(10034047308832,10034091033551),(10034047308832,10034091033551)⟩,⟨(9795383711576,9796104408806),(9795383711576,9796104408806)⟩,⟨(67728160338191,67759825709148),(67769147157918,67800841714667)⟩⟩
private theorem minor310Cell5Weight41Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (653922923/5000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (100109/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (100109/100000:ℚ))
  have h0 : (((653922923/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (100109/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight41Corner3 : MinorBoxPowers := ⟨⟨(14845235379589,14852756850398),(14845235379589,14852756850398)⟩,⟨(14845235379589,14852756850398),(14845235379589,14852756850398)⟩,⟨(10034047308832,10034091033551),(10034047308832,10034091033551)⟩,⟨(13279775397743,13293235439817),(13279775397743,13293235439817)⟩,⟨(101417126379201,101474553048027),(101481822564289,101539301689537)⟩⟩
private theorem minor310Cell5Weight41Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (653922923/5000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (100109/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (100109/100000:ℚ))
  have h0 : (((653922923/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (100109/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight41 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(68509/100000:ℚ), (100109/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (653922923/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(68509/100000:ℚ), (100109/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight41Corner0Sound p hp) (minor310Cell5Weight41Corner1Sound p hp) (minor310Cell5Weight41Corner2Sound p hp) (minor310Cell5Weight41Corner3Sound p hp)


private theorem minor310Cell5Weight42First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (44991/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (44991/100000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (44991/100000 : ℝ)
  have h2 : (⟨(44991/100000:ℚ), (44991/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44991/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (25858423137/312500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (44991/100000:ℚ) (824830133628,827469540384)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(27648644603013/5000000000000:ℚ), (6927332590281/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55297289206026,55418660722248)) (right:=powerIntervalFromScaled (173/100:ℚ) (55297289206026,55418660722248)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(27648644603013/5000000000000:ℚ), (7030766282829/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(61932963910749/10000000000000:ℚ), (63220650415199/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(206207533407/2500000000000:ℚ), (25858423137/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44991/100000:ℚ) (824830133628,827469540384)) (right:=powerIntervalFromScaled (44991/100000:ℚ) (824830133628,827469540384)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3398300150547/10000000000000:ℚ), (106640137017/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(11704095905241/2000000000000:ℚ), (14955587566163/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (11704095905241/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight42Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((44991/100000 : ℝ)^p+(173/100 : ℝ)^p) (44991/100000 : ℝ) := by
  let v0 : ℝ := (44991/100000 : ℝ)
  have h0 : (⟨(44991/100000:ℚ), (44991/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44991/100000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(206207533407/2500000000000:ℚ), (25858423137/312500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44991/100000:ℚ) (824830133628,827469540384)) (right:=powerIntervalFromScaled (44991/100000:ℚ) (824830133628,827469540384)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(27648644603013/5000000000000:ℚ), (6927332590281/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55297289206026,55418660722248)) (right:=powerIntervalFromScaled (173/100:ℚ) (55297289206026,55418660722248)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(28061059669827/5000000000000:ℚ), (7030766282829/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15714193415103/2500000000000:ℚ), (63220650415199/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(3398300150547/10000000000000:ℚ), (106640137017/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(14861072318967/2500000000000:ℚ), (14955587566163/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (14861072318967/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell5Weight42Data : MinorBoxPowers := ⟨⟨(824830133628,827469540384),(824830133628,827469540384)⟩,⟨(824830133628,827469540384),(824830133628,827469540384)⟩,⟨(55297289206026,55418660722248),(55297289206026,55418660722248)⟩,⟨(1660452485630,1671096183937),(1660452485630,1671096183937)⟩,⟨(185696175839476,185828788667996),(186390310068210,186523588656685)⟩⟩

private theorem minor310Cell5Weight42 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (44991/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (44991/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(44995439/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (44991/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (44991/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight42First p hp y hy)
  have boundY : minorWeight p (44991/100000 : ℝ) y (173/100 : ℝ)≤minorWeight p (44991/100000 : ℝ) (44991/100000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (44991/100000 : ℝ) y,minorWeight_swap p (44991/100000 : ℝ) (44991/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(44991/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell5Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (44991/100000:ℚ)) (RatInterval.point_contains (44991/100000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell5Weight42Data.range (RatInterval.point (44991/100000:ℚ)) (RatInterval.point (44991/100000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((44995439/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell5Weight43First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (44991/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (44991/100000 : ℝ)
  have h2 : (⟨(44991/100000:ℚ), (44991/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44991/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(27648644603013/5000000000000:ℚ), (64743292599643/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55297289206026,55418660722248)) (right:=powerIntervalFromScaled (227/100:ℚ) (129062678635248,129486585199286)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(27648644603013/5000000000000:ℚ), (16185823149911/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(61932963910749/10000000000000:ℚ), (36385730441/2500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(206207533407/2500000000000:ℚ), (25858423137/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44991/100000:ℚ) (824830133628,827469540384)) (right:=powerIntervalFromScaled (44991/100000:ℚ) (824830133628,827469540384)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3398300150547/10000000000000:ℚ), (106640137017/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(11704095905241/2000000000000:ℚ), (142144621613453/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (11704095905241/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight43Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((44991/100000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (44991/100000 : ℝ)
  have h0 : (⟨(44991/100000:ℚ), (44991/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44991/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(206207533407/2500000000000:ℚ), (25858423137/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44991/100000:ℚ) (824830133628,827469540384)) (right:=powerIntervalFromScaled (44991/100000:ℚ) (824830133628,827469540384)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(206207533407/2500000000000:ℚ), (413734770193/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(923809749663/10000000000000:ℚ), (465037881697/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(27648644603013/5000000000000:ℚ), (6927332590281/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55297289206026,55418660722248)) (right:=powerIntervalFromScaled (173/100:ℚ) (55297289206026,55418660722248)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(227824831528827/10000000000000:ℚ), (228546556818551/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-28452843383611/1250000000000:ℚ), (-226894755765433/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-226894755765433/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell5Weight43Data : MinorBoxPowers := ⟨⟨(824830133628,827469540384),(824830133628,827469540384)⟩,⟨(55297289206026,55418660722248),(55297289206026,55418660722248)⟩,⟨(0,2),(0,2)⟩,⟨(7545309282733,7552876079149),(7545309282733,7552876079149)⟩,⟨(181201193721799,181329510777745),(181874154042611,182003112514885)⟩⟩

private theorem minor310Cell5Weight43 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (44991/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (44991/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(83364529/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (44991/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight43First p hp y hy)
  have boundY : minorWeight p (44991/100000 : ℝ) y (0 : ℝ)≤minorWeight p (44991/100000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (44991/100000 : ℝ) y,minorWeight_swap p (44991/100000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(44991/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell5Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (44991/100000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell5Weight43Data.range (RatInterval.point (44991/100000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((83364529/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell5Weight44Corner0 : MinorBoxPowers := ⟨⟨(3723859525966,3728572518060),(3723859525966,3728572518060)⟩,⟨(3723859525966,3728572518060),(3723859525966,3728572518060)⟩,⟨(42074054916541,42151631404906),(42074054916541,42151631404906)⟩,⟨(4912368593389,4924810848507),(4912368593389,4924810848507)⟩,⟨(146859247806617,146955699835279),(147292831049818,147389674014157)⟩⟩
private theorem minor310Cell5Weight44Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (4754687/156250000 : ℝ)≤minorWeight p (72891/100000 : ℝ) (72891/100000 : ℝ) (158491/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (72891/100000:ℚ))
    (RatInterval.point_contains (72891/100000:ℚ)) (RatInterval.point_contains (158491/100000:ℚ))
  have h0 : (((4754687/156250000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight44Corner0.range
    (RatInterval.point (72891/100000:ℚ)) (RatInterval.point (72891/100000:ℚ))
    (RatInterval.point (158491/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight44Corner1 : MinorBoxPowers := ⟨⟨(3723859525966,3728572518060),(3723859525966,3728572518060)⟩,⟨(42074054916541,42151631404906),(42074054916541,42151631404906)⟩,⟨(42074054916541,42151631404906),(42074054916541,42151631404906)⟩,⟨(11754385657898,11761173311498),(11754385657898,11761173311498)⟩,⟨(384755271350883,385098585317635),(385931617775952,386276269526682)⟩⟩
private theorem minor310Cell5Weight44Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (4754687/156250000 : ℝ)≤minorWeight p (72891/100000 : ℝ) (158491/100000 : ℝ) (158491/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (72891/100000:ℚ))
    (RatInterval.point_contains (158491/100000:ℚ)) (RatInterval.point_contains (158491/100000:ℚ))
  have h0 : (((4754687/156250000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight44Corner1.range
    (RatInterval.point (72891/100000:ℚ)) (RatInterval.point (158491/100000:ℚ))
    (RatInterval.point (158491/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight44Corner2 : MinorBoxPowers := ⟨⟨(42074054916541,42151631404906),(42074054916541,42151631404906)⟩,⟨(3723859525966,3728572518060),(3723859525966,3728572518060)⟩,⟨(42074054916541,42151631404906),(42074054916541,42151631404906)⟩,⟨(11754385657898,11761173311498),(11754385657898,11761173311498)⟩,⟨(384755271350883,385098585317635),(385931617775952,386276269526682)⟩⟩
private theorem minor310Cell5Weight44Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (4754687/156250000 : ℝ)≤minorWeight p (158491/100000 : ℝ) (72891/100000 : ℝ) (158491/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (158491/100000:ℚ))
    (RatInterval.point_contains (72891/100000:ℚ)) (RatInterval.point_contains (158491/100000:ℚ))
  have h0 : (((4754687/156250000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight44Corner2.range
    (RatInterval.point (158491/100000:ℚ)) (RatInterval.point (72891/100000:ℚ))
    (RatInterval.point (158491/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight44Corner3 : MinorBoxPowers := ⟨⟨(42074054916541,42151631404906),(42074054916541,42151631404906)⟩,⟨(42074054916541,42151631404906),(42074054916541,42151631404906)⟩,⟨(42074054916541,42151631404906),(42074054916541,42151631404906)⟩,⟨(28055002810221,28158554276482),(28055002810221,28158554276482)⟩,⟨(706875881257372,707611783291942),(709066200995019,709804919887326)⟩⟩
private theorem minor310Cell5Weight44Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (4754687/156250000 : ℝ)≤minorWeight p (158491/100000 : ℝ) (158491/100000 : ℝ) (158491/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (158491/100000:ℚ))
    (RatInterval.point_contains (158491/100000:ℚ)) (RatInterval.point_contains (158491/100000:ℚ))
  have h0 : (((4754687/156250000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight44Corner3.range
    (RatInterval.point (158491/100000:ℚ)) (RatInterval.point (158491/100000:ℚ))
    (RatInterval.point (158491/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight44 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(72891/100000:ℚ), (158491/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(72891/100000:ℚ), (158491/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(72891/100000:ℚ), (158491/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (4754687/156250000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(72891/100000:ℚ), (158491/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight44Corner0Sound p hp) (minor310Cell5Weight44Corner1Sound p hp) (minor310Cell5Weight44Corner2Sound p hp) (minor310Cell5Weight44Corner3Sound p hp)


private def minor310Cell5Weight45Corner0 : MinorBoxPowers := ⟨⟨(2840934390954,2845515776050),(2840934390954,2845515776050)⟩,⟨(6018728095873,6022641996893),(6018728095873,6022641996893)⟩,⟨(15465973507037,15474622142307),(15465973507037,15474622142307)⟩,⟨(5296937797223,5308929899816),(5296937797223,5308929899816)⟩,⟨(44503060697552,44519298927875),(44555749278717,44572019620928)⟩⟩
private theorem minor310Cell5Weight45Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (192397579/2000000000 : ℝ)≤minorWeight p (200527/300000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (200527/300000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((192397579/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight45Corner0.range
    (RatInterval.point (200527/300000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight45Corner1 : MinorBoxPowers := ⟨⟨(2840934390954,2845515776050),(2840934390954,2845515776050)⟩,⟨(15465973507037,15474622142307),(15465973507037,15474622142307)⟩,⟨(15465973507037,15474622142307),(15465973507037,15474622142307)⟩,⟨(7440161677522,7447994980119),(7440161677522,7447994980119)⟩,⟨(77218857659225,77257435939000),(77302890326900,77341531144182)⟩⟩
private theorem minor310Cell5Weight45Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (192397579/2000000000 : ℝ)≤minorWeight p (200527/300000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (200527/300000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((192397579/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight45Corner1.range
    (RatInterval.point (200527/300000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight45Corner2 : MinorBoxPowers := ⟨⟨(10564504738237,10565248541847),(10564504738237,10565248541847)⟩,⟨(6018728095873,6022641996893),(6018728095873,6022641996893)⟩,⟨(15465973507037,15474622142307),(15465973507037,15474622142307)⟩,⟨(8496864231616,8501791056140),(8496864231616,8501791056140)⟩,⟨(70715340295095,70749148425307),(70764656870974,70798500639450)⟩⟩
private theorem minor310Cell5Weight45Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (192397579/2000000000 : ℝ)≤minorWeight p (305327/300000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (305327/300000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((192397579/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight45Corner2.range
    (RatInterval.point (305327/300000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight45Corner3 : MinorBoxPowers := ⟨⟨(10564504738237,10565248541847),(10564504738237,10565248541847)⟩,⟨(15465973507037,15474622142307),(15465973507037,15474622142307)⟩,⟨(15465973507037,15474622142307),(15465973507037,15474622142307)⟩,⟨(11927318367931,11934828396199),(11927318367931,11934828396199)⟩,⟨(109129330058601,109193079230448),(109209025549748,109272840768969)⟩⟩
private theorem minor310Cell5Weight45Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (192397579/2000000000 : ℝ)≤minorWeight p (305327/300000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (305327/300000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((192397579/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight45Corner3.range
    (RatInterval.point (305327/300000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight45 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(200527/300000:ℚ), (305327/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (192397579/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight45Corner0Sound p hp) (minor310Cell5Weight45Corner1Sound p hp) (minor310Cell5Weight45Corner2Sound p hp) (minor310Cell5Weight45Corner3Sound p hp)


private def minor310Cell5Weight46Corner0 : MinorBoxPowers := ⟨⟨(6018728095873,6022641996893),(6018728095873,6022641996893)⟩,⟨(6018728095873,6022641996893),(6018728095873,6022641996893)⟩,⟨(10564504738237,10565248541847),(10564504738237,10565248541847)⟩,⟨(6939588921026,6948617305392),(6939588921026,6948617305392)⟩,⟨(39335426911273,39348592766869),(39360484113285,39373664482512)⟩⟩
private theorem minor310Cell5Weight46Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (25031157/200000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (305327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (305327/300000:ℚ))
  have h0 : (((25031157/200000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (305327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight46Corner1 : MinorBoxPowers := ⟨⟨(6018728095873,6022641996893),(6018728095873,6022641996893)⟩,⟨(15465973507037,15474622142307),(15465973507037,15474622142307)⟩,⟨(10564504738237,10565248541847),(10564504738237,10565248541847)⟩,⟨(9747455138145,9748342469378),(9747455138145,9748342469378)⟩,⟨(70715340295095,70749148425307),(70764656870974,70798500639450)⟩⟩
private theorem minor310Cell5Weight46Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (25031157/200000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (305327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (305327/300000:ℚ))
  have h0 : (((25031157/200000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (305327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight46Corner2 : MinorBoxPowers := ⟨⟨(15465973507037,15474622142307),(15465973507037,15474622142307)⟩,⟨(6018728095873,6022641996893),(6018728095873,6022641996893)⟩,⟨(10564504738237,10565248541847),(10564504738237,10565248541847)⟩,⟨(9747455138145,9748342469378),(9747455138145,9748342469378)⟩,⟨(70715340295095,70749148425307),(70764656870974,70798500639450)⟩⟩
private theorem minor310Cell5Weight46Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (25031157/200000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (305327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (305327/300000:ℚ))
  have h0 : (((25031157/200000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (305327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight46Corner3 : MinorBoxPowers := ⟨⟨(15465973507037,15474622142307),(15465973507037,15474622142307)⟩,⟨(15465973507037,15474622142307),(15465973507037,15474622142307)⟩,⟨(10564504738237,10565248541847),(10564504738237,10565248541847)⟩,⟨(13676128173949,13691427943563),(13676128173949,13691427943563)⟩,⟨(109129330058601,109193079230448),(109209025549748,109272840768969)⟩⟩
private theorem minor310Cell5Weight46Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (25031157/200000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (305327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (305327/300000:ℚ))
  have h0 : (((25031157/200000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (305327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight46 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(200527/300000:ℚ), (305327/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (25031157/200000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(200527/300000:ℚ), (305327/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight46Corner0Sound p hp) (minor310Cell5Weight46Corner1Sound p hp) (minor310Cell5Weight46Corner2Sound p hp) (minor310Cell5Weight46Corner3Sound p hp)


private theorem minor310Cell5Weight47First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (144473/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (144473/300000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (144473/300000 : ℝ)
  have h2 : (⟨(144473/300000:ℚ), (144473/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (144473/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (102309546919/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (144473/300000:ℚ) (1020109572999,1023095469190)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(52360120180281/10000000000000:ℚ), (52471373242539/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52360120180281,52471373242539)) (right:=powerIntervalFromScaled (17/10:ℚ) (52360120180281,52471373242539)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(52360120180281/10000000000000:ℚ), (53494468711729/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(29321667300957/5000000000000:ℚ), (3757986426999/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1020109572999/10000000000000:ℚ), (102309546919/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (144473/300000:ℚ) (1020109572999,1023095469190)) (right:=powerIntervalFromScaled (144473/300000:ℚ) (1020109572999,1023095469190)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(840570288151/2000000000000:ℚ), (210962285747/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(27212044443487/5000000000000:ℚ), (55924931391229/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (27212044443487/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight47Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((144473/300000 : ℝ)^p+(17/10 : ℝ)^p) (144473/300000 : ℝ) := by
  let v0 : ℝ := (144473/300000 : ℝ)
  have h0 : (⟨(144473/300000:ℚ), (144473/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (144473/300000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1020109572999/10000000000000:ℚ), (102309546919/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (144473/300000:ℚ) (1020109572999,1023095469190)) (right:=powerIntervalFromScaled (144473/300000:ℚ) (1020109572999,1023095469190)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(52360120180281/10000000000000:ℚ), (52471373242539/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52360120180281,52471373242539)) (right:=powerIntervalFromScaled (17/10:ℚ) (52360120180281,52471373242539)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(166813217979/31250000000:ℚ), (53494468711729/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(59785857323673/10000000000000:ℚ), (3757986426999/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(840570288151/2000000000000:ℚ), (210962285747/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(55566611608733/10000000000000:ℚ), (55924931391229/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (55566611608733/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell5Weight47Data : MinorBoxPowers := ⟨⟨(1020109572999,1023095469190),(1020109572999,1023095469190)⟩,⟨(1020109572999,1023095469190),(1020109572999,1023095469190)⟩,⟨(52360120180281,52471373242539),(52360120180281,52471373242539)⟩,⟨(1934781387715,1946124308803),(1934781387715,1946124308803)⟩,⟨(171962389390450,172081963498984),(172585185677775,172705345411397)⟩⟩

private theorem minor310Cell5Weight47 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (144473/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (144473/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(113171509/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (144473/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (144473/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight47First p hp y hy)
  have boundY : minorWeight p (144473/300000 : ℝ) y (17/10 : ℝ)≤minorWeight p (144473/300000 : ℝ) (144473/300000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (144473/300000 : ℝ) y,minorWeight_swap p (144473/300000 : ℝ) (144473/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(144473/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell5Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (144473/300000:ℚ)) (RatInterval.point_contains (144473/300000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell5Weight47Data.range (RatInterval.point (144473/300000:ℚ)) (RatInterval.point (144473/300000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((113171509/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell5Weight48First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (144473/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (144473/300000 : ℝ)
  have h2 : (⟨(144473/300000:ℚ), (144473/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (144473/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(52360120180281/10000000000000:ℚ), (67454008661123/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52360120180281,52471373242539)) (right:=powerIntervalFromScaled (23/10:ℚ) (134459300744023,134908017322246)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(52360120180281/10000000000000:ℚ), (16863502165281/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(29321667300957/5000000000000:ℚ), (151636611470207/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1020109572999/10000000000000:ℚ), (102309546919/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (144473/300000:ℚ) (1020109572999,1023095469190)) (right:=powerIntervalFromScaled (144473/300000:ℚ) (1020109572999,1023095469190)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(840570288151/2000000000000:ℚ), (210962285747/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(27212044443487/5000000000000:ℚ), (36858440007363/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (27212044443487/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight48Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((144473/300000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (144473/300000 : ℝ)
  have h0 : (⟨(144473/300000:ℚ), (144473/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (144473/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1020109572999/10000000000000:ℚ), (102309546919/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (144473/300000:ℚ) (1020109572999,1023095469190)) (right:=powerIntervalFromScaled (144473/300000:ℚ) (1020109572999,1023095469190)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1020109572999/10000000000000:ℚ), (127886933649/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(571261360879/5000000000000:ℚ), (287489826843/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(52360120180281/10000000000000:ℚ), (52471373242539/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52360120180281,52471373242539)) (right:=powerIntervalFromScaled (17/10:ℚ) (52360120180281,52471373242539)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(215723695142757/10000000000000:ℚ), (216391943252231/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-215249420530473/10000000000000:ℚ), (-42914747167077/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-42914747167077/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell5Weight48Data : MinorBoxPowers := ⟨⟨(1020109572999,1023095469190),(1020109572999,1023095469190)⟩,⟨(52360120180281,52471373242539),(52360120180281,52471373242539)⟩,⟨(0,2),(0,2)⟩,⟨(7986206545684,7992600036079),(7986206545684,7992600036079)⟩,⟨(166581251826882,166695789158799),(167180424768538,167295520851224)⟩⟩

private theorem minor310Cell5Weight48 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (144473/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (144473/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(59975237/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (144473/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight48First p hp y hy)
  have boundY : minorWeight p (144473/300000 : ℝ) y (0 : ℝ)≤minorWeight p (144473/300000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (144473/300000 : ℝ) y,minorWeight_swap p (144473/300000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(144473/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell5Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (144473/300000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell5Weight48Data.range (RatInterval.point (144473/300000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((59975237/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell5Weight49Corner0 : MinorBoxPowers := ⟨⟨(3028491610992,3033127158985),(3028491610992,3033127158985)⟩,⟨(3028491610992,3033127158985),(3028491610992,3033127158985)⟩,⟨(46061211407862,46151496255993),(46061211407862,46151496255993)⟩,⟨(4233460848167,4246430624851),(4233460848167,4246430624851)⟩,⟨(160020065417297,160128519110927),(160533766719452,160642694385424)⟩⟩
private theorem minor310Cell5Weight49Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (255317249/10000000000 : ℝ)≤minorWeight p (204673/300000 : ℝ) (204673/300000 : ℝ) (489473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (204673/300000:ℚ))
    (RatInterval.point_contains (204673/300000:ℚ)) (RatInterval.point_contains (489473/300000:ℚ))
  have h0 : (((255317249/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight49Corner0.range
    (RatInterval.point (204673/300000:ℚ)) (RatInterval.point (204673/300000:ℚ))
    (RatInterval.point (489473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight49Corner1 : MinorBoxPowers := ⟨⟨(3028491610992,3033127158985),(3028491610992,3033127158985)⟩,⟨(46061211407862,46151496255993),(46061211407862,46151496255993)⟩,⟨(46061211407862,46151496255993),(46061211407862,46151496255993)⟩,⟨(11275411504593,11280246442270),(11275411504593,11280246442270)⟩,⟨(439776514802778,440183299936895),(441215101631091,441623569854545)⟩⟩
private theorem minor310Cell5Weight49Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (255317249/10000000000 : ℝ)≤minorWeight p (204673/300000 : ℝ) (489473/300000 : ℝ) (489473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (204673/300000:ℚ))
    (RatInterval.point_contains (489473/300000:ℚ)) (RatInterval.point_contains (489473/300000:ℚ))
  have h0 : (((255317249/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight49Corner1.range
    (RatInterval.point (204673/300000:ℚ)) (RatInterval.point (489473/300000:ℚ))
    (RatInterval.point (489473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight49Corner2 : MinorBoxPowers := ⟨⟨(46061211407862,46151496255993),(46061211407862,46151496255993)⟩,⟨(3028491610992,3033127158985),(3028491610992,3033127158985)⟩,⟨(46061211407862,46151496255993),(46061211407862,46151496255993)⟩,⟨(11275411504593,11280246442270),(11275411504593,11280246442270)⟩,⟨(439776514802778,440183299936895),(441215101631091,441623569854545)⟩⟩
private theorem minor310Cell5Weight49Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (255317249/10000000000 : ℝ)≤minorWeight p (489473/300000 : ℝ) (204673/300000 : ℝ) (489473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (489473/300000:ℚ))
    (RatInterval.point_contains (204673/300000:ℚ)) (RatInterval.point_contains (489473/300000:ℚ))
  have h0 : (((255317249/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight49Corner2.range
    (RatInterval.point (489473/300000:ℚ)) (RatInterval.point (204673/300000:ℚ))
    (RatInterval.point (489473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight49Corner3 : MinorBoxPowers := ⟨⟨(46061211407862,46151496255993),(46061211407862,46151496255993)⟩,⟨(46061211407862,46151496255993),(46061211407862,46151496255993)⟩,⟨(46061211407862,46151496255993),(46061211407862,46151496255993)⟩,⟨(29939239759143,30056722941788),(29939239759143,30056722941788)⟩,⟨(822966687523659,823854058294453),(825677675051265,826568633210778)⟩⟩
private theorem minor310Cell5Weight49Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (255317249/10000000000 : ℝ)≤minorWeight p (489473/300000 : ℝ) (489473/300000 : ℝ) (489473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (489473/300000:ℚ))
    (RatInterval.point_contains (489473/300000:ℚ)) (RatInterval.point_contains (489473/300000:ℚ))
  have h0 : (((255317249/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight49Corner3.range
    (RatInterval.point (489473/300000:ℚ)) (RatInterval.point (489473/300000:ℚ))
    (RatInterval.point (489473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight49 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(204673/300000:ℚ), (489473/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(204673/300000:ℚ), (489473/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(204673/300000:ℚ), (489473/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (255317249/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(204673/300000:ℚ), (489473/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight49Corner0Sound p hp) (minor310Cell5Weight49Corner1Sound p hp) (minor310Cell5Weight49Corner2Sound p hp) (minor310Cell5Weight49Corner3Sound p hp)


private def minor310Cell5Weight50Corner0 : MinorBoxPowers := ⟨⟨(2625445734565,2629945231013),(2625445734565,2629945231013)⟩,⟨(5693096553636,5697204432574),(5693096553636,5697204432574)⟩,⟨(16104115887242,16113956645056),(16104115887242,16113956645056)⟩,⟨(5046702224534,5058998988330),(5046702224534,5058998988330)⟩,⟨(44801572324581,44817992688582),(44858423686646,44874878793126)⟩⟩
private theorem minor310Cell5Weight50Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (90068471/1000000000 : ℝ)≤minorWeight p (195527/300000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (195527/300000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((90068471/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight50Corner0.range
    (RatInterval.point (195527/300000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight50Corner1 : MinorBoxPowers := ⟨⟨(2625445734565,2629945231013),(2625445734565,2629945231013)⟩,⟨(16104115887242,16113956645056),(16104115887242,16113956645056)⟩,⟨(16104115887242,16113956645056),(16104115887242,16113956645056)⟩,⟨(7338079660640,7346166653428),(7338079660640,7346166653428)⟩,⟨(81335646059581,81377313895789),(81430495586089,81472235215383)⟩⟩
private theorem minor310Cell5Weight50Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (90068471/1000000000 : ℝ)≤minorWeight p (195527/300000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (195527/300000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((90068471/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight50Corner1.range
    (RatInterval.point (195527/300000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight50Corner2 : MinorBoxPowers := ⟨⟨(11113701343600,11115205978573),(11113701343600,11115205978573)⟩,⟨(5693096553636,5697204432574),(5693096553636,5697204432574)⟩,⟨(16104115887242,16113956645056),(16104115887242,16113956645056)⟩,⟨(8481965408534,8486936599212),(8481965408534,8486936599212)⟩,⟨(73937676388458,73973830527779),(73995992997593,74032189915073)⟩⟩
private theorem minor310Cell5Weight50Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (90068471/1000000000 : ℝ)≤minorWeight p (310327/300000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (310327/300000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((90068471/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight50Corner2.range
    (RatInterval.point (310327/300000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight50Corner3 : MinorBoxPowers := ⟨⟨(11113701343600,11115205978573),(11113701343600,11115205978573)⟩,⟨(16104115887242,16113956645056),(16104115887242,16113956645056)⟩,⟨(16104115887242,16113956645056),(16104115887242,16113956645056)⟩,⟨(12323870943381,12333071197276),(12323870943381,12333071197276)⟩,⟨(117312052535790,117382655598098),(117408421169441,117479105802042)⟩⟩
private theorem minor310Cell5Weight50Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (90068471/1000000000 : ℝ)≤minorWeight p (310327/300000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (310327/300000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((90068471/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight50Corner3.range
    (RatInterval.point (310327/300000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight50 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(195527/300000:ℚ), (310327/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (90068471/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight50Corner0Sound p hp) (minor310Cell5Weight50Corner1Sound p hp) (minor310Cell5Weight50Corner2Sound p hp) (minor310Cell5Weight50Corner3Sound p hp)


private def minor310Cell5Weight51Corner0 : MinorBoxPowers := ⟨⟨(5693096553636,5697204432574),(5693096553636,5697204432574)⟩,⟨(5693096553636,5697204432574),(5693096553636,5697204432574)⟩,⟨(11113701343600,11115205978573),(11113701343600,11115205978573)⟩,⟨(6667318421329,6676943558653),(6667318421329,6676943558653)⟩,⟨(39037554393506,39050548015031),(39065883075428,39078893053149)⟩⟩
private theorem minor310Cell5Weight51Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (599210541/5000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (310327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (310327/300000:ℚ))
  have h0 : (((599210541/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (310327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight51Corner1 : MinorBoxPowers := ⟨⟨(5693096553636,5697204432574),(5693096553636,5697204432574)⟩,⟨(16104115887242,16113956645056),(16104115887242,16113956645056)⟩,⟨(11113701343600,11115205978573),(11113701343600,11115205978573)⟩,⟨(9694511687398,9695582116253),(9694511687398,9695582116253)⟩,⟨(73937676388458,73973830527779),(73995992997593,74032189915073)⟩⟩
private theorem minor310Cell5Weight51Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (599210541/5000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (310327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (310327/300000:ℚ))
  have h0 : (((599210541/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (310327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight51Corner2 : MinorBoxPowers := ⟨⟨(16104115887242,16113956645056),(16104115887242,16113956645056)⟩,⟨(5693096553636,5697204432574),(5693096553636,5697204432574)⟩,⟨(11113701343600,11115205978573),(11113701343600,11115205978573)⟩,⟨(9694511687398,9695582116253),(9694511687398,9695582116253)⟩,⟨(73937676388458,73973830527779),(73995992997593,74032189915073)⟩⟩
private theorem minor310Cell5Weight51Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (599210541/5000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (310327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (310327/300000:ℚ))
  have h0 : (((599210541/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (310327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight51Corner3 : MinorBoxPowers := ⟨⟨(16104115887242,16113956645056),(16104115887242,16113956645056)⟩,⟨(16104115887242,16113956645056),(16104115887242,16113956645056)⟩,⟨(11113701343600,11115205978573),(11113701343600,11115205978573)⟩,⟨(14078943718368,14096155443314),(14078943718368,14096155443314)⟩,⟨(117312052535790,117382655598098),(117408421169441,117479105802042)⟩⟩
private theorem minor310Cell5Weight51Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (599210541/5000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (310327/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (310327/300000:ℚ))
  have h0 : (((599210541/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (310327/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight51 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(195527/300000:ℚ), (310327/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (599210541/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(195527/300000:ℚ), (310327/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight51Corner0Sound p hp) (minor310Cell5Weight51Corner1Sound p hp) (minor310Cell5Weight51Corner2Sound p hp) (minor310Cell5Weight51Corner3Sound p hp)


private theorem minor310Cell5Weight52First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (153973/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (153973/300000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (153973/300000 : ℝ)
  have h2 : (⟨(153973/300000:ℚ), (153973/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (153973/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (623991613937/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (153973/300000:ℚ) (1244658020433,1247983227874)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(49530805406513/10000000000000:ℚ), (49632511954889/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49530805406513,49632511954889)) (right:=powerIntervalFromScaled (167/100:ℚ) (49530805406513,49632511954889)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(49530805406513/10000000000000:ℚ), (50880495182763/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(27737251027647/5000000000000:ℚ), (28594838292713/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1244658020433/10000000000000:ℚ), (623991613937/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (153973/300000:ℚ) (1244658020433,1247983227874)) (right:=powerIntervalFromScaled (153973/300000:ℚ) (1244658020433,1247983227874)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5127991044183/10000000000000:ℚ), (5146682831753/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(50327819223541/10000000000000:ℚ), (52061685541243/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (50327819223541/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight52Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((153973/300000 : ℝ)^p+(167/100 : ℝ)^p) (153973/300000 : ℝ) := by
  let v0 : ℝ := (153973/300000 : ℝ)
  have h0 : (⟨(153973/300000:ℚ), (153973/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (153973/300000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1244658020433/10000000000000:ℚ), (623991613937/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (153973/300000:ℚ) (1244658020433,1247983227874)) (right:=powerIntervalFromScaled (153973/300000:ℚ) (1244658020433,1247983227874)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(49530805406513/10000000000000:ℚ), (49632511954889/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49530805406513,49632511954889)) (right:=powerIntervalFromScaled (167/100:ℚ) (49530805406513,49632511954889)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(25387731713473/5000000000000:ℚ), (50880495182763/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(56868519038179/10000000000000:ℚ), (28594838292713/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(5127991044183/10000000000000:ℚ), (5146682831753/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(25860918103213/5000000000000:ℚ), (52061685541243/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (25860918103213/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell5Weight52Data : MinorBoxPowers := ⟨⟨(1244658020433,1247983227874),(1244658020433,1247983227874)⟩,⟨(1244658020433,1247983227874),(1244658020433,1247983227874)⟩,⟨(49530805406513,49632511954889),(49530805406513,49632511954889)⟩,⟨(2232578902407,2244523877628),(2232578902407,2244523877628)⟩,⟨(159514666569321,159622654344566),(160073098112119,160181600718320)⟩⟩

private theorem minor310Cell5Weight52 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (153973/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (153973/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(70354781/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (153973/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (153973/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight52First p hp y hy)
  have boundY : minorWeight p (153973/300000 : ℝ) y (167/100 : ℝ)≤minorWeight p (153973/300000 : ℝ) (153973/300000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (153973/300000 : ℝ) y,minorWeight_swap p (153973/300000 : ℝ) (153973/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(153973/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell5Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (153973/300000:ℚ)) (RatInterval.point_contains (153973/300000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell5Weight52Data.range (RatInterval.point (153973/300000:ℚ)) (RatInterval.point (153973/300000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((70354781/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell5Weight53First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (153973/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (153973/300000 : ℝ)
  have h2 : (⟨(153973/300000:ℚ), (153973/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (153973/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(49530805406513/10000000000000:ℚ), (70240873160251/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49530805406513,49632511954889)) (right:=powerIntervalFromScaled (233/100:ℚ) (140007233318616,140481746320502)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(49530805406513/10000000000000:ℚ), (17560218290063/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(27737251027647/5000000000000:ℚ), (157901482864247/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1244658020433/10000000000000:ℚ), (623991613937/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (153973/300000:ℚ) (1244658020433,1247983227874)) (right:=powerIntervalFromScaled (153973/300000:ℚ) (1244658020433,1247983227874)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5127991044183/10000000000000:ℚ), (5146682831753/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(50327819223541/10000000000000:ℚ), (4774171619377/312500000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (50327819223541/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight53Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((153973/300000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (153973/300000 : ℝ)
  have h0 : (⟨(153973/300000:ℚ), (153973/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (153973/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1244658020433/10000000000000:ℚ), (623991613937/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (153973/300000:ℚ) (1244658020433,1247983227874)) (right:=powerIntervalFromScaled (153973/300000:ℚ) (1244658020433,1247983227874)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1244658020433/10000000000000:ℚ), (311995806969/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(348504245721/2500000000000:ℚ), (1402733148133/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(49530805406513/10000000000000:ℚ), (49632511954889/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49530805406513,49632511954889)) (right:=powerIntervalFromScaled (167/100:ℚ) (49530805406513,49632511954889)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(204066918274833/10000000000000:ℚ), (204684479301963/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-203290462319079/10000000000000:ℚ), (-2026641851267/100000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-2026641851267/100000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell5Weight53Data : MinorBoxPowers := ⟨⟨(1244658020433,1247983227874),(1244658020433,1247983227874)⟩,⟨(49530805406513,49632511954889),(49530805406513,49632511954889)⟩,⟨(0,2),(0,2)⟩,⟨(8408852252107,8414039812300),(8408852252107,8414039812300)⟩,⟨(153156936662823,153259097226293),(153689394387498,153792040537796)⟩⟩

private theorem minor310Cell5Weight53 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (153973/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (153973/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(274686867/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (153973/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight53First p hp y hy)
  have boundY : minorWeight p (153973/300000 : ℝ) y (0 : ℝ)≤minorWeight p (153973/300000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (153973/300000 : ℝ) y,minorWeight_swap p (153973/300000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(153973/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell5Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (153973/300000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell5Weight53Data.range (RatInterval.point (153973/300000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((274686867/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell5Weight54Corner0 : MinorBoxPowers := ⟨⟨(2427150241294,2431554389150),(2427150241294,2431554389150)⟩,⟨(2427150241294,2431554389150),(2427150241294,2431554389150)⟩,⟨(50297614004245,50401887820064),(50297614004245,50401887820064)⟩,⟨(3610119187584,3623232445675),(3610119187584,3623232445675)⟩,⟨(175971164589046,176094517778868),(176577557166392,176701483961428)⟩⟩
private theorem minor310Cell5Weight54Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (25538263/1250000000 : ℝ)≤minorWeight p (190673/300000 : ℝ) (190673/300000 : ℝ) (503473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (190673/300000:ℚ))
    (RatInterval.point_contains (190673/300000:ℚ)) (RatInterval.point_contains (503473/300000:ℚ))
  have h0 : (((25538263/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight54Corner0.range
    (RatInterval.point (190673/300000:ℚ)) (RatInterval.point (190673/300000:ℚ))
    (RatInterval.point (503473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight54Corner1 : MinorBoxPowers := ⟨⟨(2427150241294,2431554389150),(2427150241294,2431554389150)⟩,⟨(50297614004245,50401887820064),(50297614004245,50401887820064)⟩,⟨(50297614004245,50401887820064),(50297614004245,50401887820064)⟩,⟨(10749434573805,10752209363339),(10749434573805,10752209363339)⟩,⟨(502580446256629,503061732690038),(504326416341608,504809802552150)⟩⟩
private theorem minor310Cell5Weight54Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (25538263/1250000000 : ℝ)≤minorWeight p (190673/300000 : ℝ) (503473/300000 : ℝ) (503473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (190673/300000:ℚ))
    (RatInterval.point_contains (503473/300000:ℚ)) (RatInterval.point_contains (503473/300000:ℚ))
  have h0 : (((25538263/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight54Corner1.range
    (RatInterval.point (190673/300000:ℚ)) (RatInterval.point (503473/300000:ℚ))
    (RatInterval.point (503473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight54Corner2 : MinorBoxPowers := ⟨⟨(50297614004245,50401887820064),(50297614004245,50401887820064)⟩,⟨(2427150241294,2431554389150),(2427150241294,2431554389150)⟩,⟨(50297614004245,50401887820064),(50297614004245,50401887820064)⟩,⟨(10749434573805,10752209363339),(10749434573805,10752209363339)⟩,⟨(502580446256629,503061732690038),(504326416341608,504809802552150)⟩⟩
private theorem minor310Cell5Weight54Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (25538263/1250000000 : ℝ)≤minorWeight p (503473/300000 : ℝ) (190673/300000 : ℝ) (503473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (503473/300000:ℚ))
    (RatInterval.point_contains (190673/300000:ℚ)) (RatInterval.point_contains (503473/300000:ℚ))
  have h0 : (((25538263/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight54Corner2.range
    (RatInterval.point (503473/300000:ℚ)) (RatInterval.point (190673/300000:ℚ))
    (RatInterval.point (503473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight54Corner3 : MinorBoxPowers := ⟨⟨(50297614004245,50401887820064),(50297614004245,50401887820064)⟩,⟨(50297614004245,50401887820064),(50297614004245,50401887820064)⟩,⟨(50297614004245,50401887820064),(50297614004245,50401887820064)⟩,⟨(31891507207747,32023875164738),(31891507207747,32023875164738)⟩,⟨(954023048460999,955086218021835),(957347110772016,958414799254849)⟩⟩
private theorem minor310Cell5Weight54Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (25538263/1250000000 : ℝ)≤minorWeight p (503473/300000 : ℝ) (503473/300000 : ℝ) (503473/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (503473/300000:ℚ))
    (RatInterval.point_contains (503473/300000:ℚ)) (RatInterval.point_contains (503473/300000:ℚ))
  have h0 : (((25538263/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight54Corner3.range
    (RatInterval.point (503473/300000:ℚ)) (RatInterval.point (503473/300000:ℚ))
    (RatInterval.point (503473/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight54 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(190673/300000:ℚ), (503473/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(190673/300000:ℚ), (503473/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(190673/300000:ℚ), (503473/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (25538263/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(190673/300000:ℚ), (503473/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight54Corner0Sound p hp) (minor310Cell5Weight54Corner1Sound p hp) (minor310Cell5Weight54Corner2Sound p hp) (minor310Cell5Weight54Corner3Sound p hp)


private def minor310Cell5Weight55Corner0 : MinorBoxPowers := ⟨⟨(2421349037286,2425750091165),(2421349037286,2425750091165)⟩,⟨(5379655617031,5383927703237),(5379655617031,5383927703237)⟩,⟨(16759916970999,16771016677905),(16759916970999,16771016677905)⟩,⟨(4803011412725,4815562480622),(4803011412725,4815562480622)⟩,⟨(45228366433108,45245048044869),(45289535365354,45306254500532)⟩⟩
private theorem minor310Cell5Weight55Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (84198469/1000000000 : ℝ)≤minorWeight p (63509/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (63509/100000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((84198469/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight55Corner0.range
    (RatInterval.point (63509/100000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight55Corner1 : MinorBoxPowers := ⟨⟨(2421349037286,2425750091165),(2421349037286,2425750091165)⟩,⟨(16759916970999,16771016677905),(16759916970999,16771016677905)⟩,⟨(16759916970999,16771016677905),(16759916970999,16771016677905)⟩,⟨(7230731327262,7239079658302),(7230731327262,7239079658302)⟩,⟨(85725545678059,85770564134398),(85832129928738,85877230431462)⟩⟩
private theorem minor310Cell5Weight55Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (84198469/1000000000 : ℝ)≤minorWeight p (63509/100000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (63509/100000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((84198469/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight55Corner1.range
    (RatInterval.point (63509/100000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight55Corner2 : MinorBoxPowers := ⟨⟨(11681981154248,11684309732287),(11681981154248,11684309732287)⟩,⟨(5379655617031,5383927703237),(5379655617031,5383927703237)⟩,⟨(16759916970999,16771016677905),(16759916970999,16771016677905)⟩,⟨(8461551897589,8466583725418),(8461551897589,8466583725418)⟩,⟨(77405851245018,77444568716748),(77473899424345,77512667576358)⟩⟩
private theorem minor310Cell5Weight55Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (84198469/1000000000 : ℝ)≤minorWeight p (105109/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (105109/100000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((84198469/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight55Corner2.range
    (RatInterval.point (105109/100000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight55Corner3 : MinorBoxPowers := ⟨⟨(11681981154248,11684309732287),(11681981154248,11684309732287)⟩,⟨(16759916970999,16771016677905),(16759916970999,16771016677905)⟩,⟨(16759916970999,16771016677905),(16759916970999,16771016677905)⟩,⟨(12727542061515,12738509890079),(12727542061515,12738509890079)⟩,⟨(125987045549259,126065067181710),(126101884378479,126180005220048)⟩⟩
private theorem minor310Cell5Weight55Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (84198469/1000000000 : ℝ)≤minorWeight p (105109/100000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (105109/100000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((84198469/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight55Corner3.range
    (RatInterval.point (105109/100000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight55 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(63509/100000:ℚ), (105109/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (84198469/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight55Corner0Sound p hp) (minor310Cell5Weight55Corner1Sound p hp) (minor310Cell5Weight55Corner2Sound p hp) (minor310Cell5Weight55Corner3Sound p hp)


private def minor310Cell5Weight56Corner0 : MinorBoxPowers := ⟨⟨(5379655617031,5383927703237),(5379655617031,5383927703237)⟩,⟨(5379655617031,5383927703237),(5379655617031,5383927703237)⟩,⟨(11681981154248,11684309732287),(11681981154248,11684309732287)⟩,⟨(6401084203038,6411254683622),(6401084203038,6411254683622)⟩,⟨(38866943349260,38879838571112),(38898574873056,38911488324540)⟩⟩
private theorem minor310Cell5Weight56Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (1148220127/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (105109/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (105109/100000:ℚ))
  have h0 : (((1148220127/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (105109/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight56Corner1 : MinorBoxPowers := ⟨⟨(5379655617031,5383927703237),(5379655617031,5383927703237)⟩,⟨(16759916970999,16771016677905),(16759916970999,16771016677905)⟩,⟨(11681981154248,11684309732287),(11681981154248,11684309732287)⟩,⟨(9636562585032,9637832247253),(9636562585032,9637832247253)⟩,⟨(77405851245018,77444568716748),(77473899424345,77512667576358)⟩⟩
private theorem minor310Cell5Weight56Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (1148220127/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (105109/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (105109/100000:ℚ))
  have h0 : (((1148220127/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (105109/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight56Corner2 : MinorBoxPowers := ⟨⟨(16759916970999,16771016677905),(16759916970999,16771016677905)⟩,⟨(5379655617031,5383927703237),(5379655617031,5383927703237)⟩,⟨(11681981154248,11684309732287),(11681981154248,11684309732287)⟩,⟨(9636562585032,9637832247253),(9636562585032,9637832247253)⟩,⟨(77405851245018,77444568716748),(77473899424345,77512667576358)⟩⟩
private theorem minor310Cell5Weight56Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (1148220127/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (105109/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (105109/100000:ℚ))
  have h0 : (((1148220127/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (105109/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight56Corner3 : MinorBoxPowers := ⟨⟨(16759916970999,16771016677905),(16759916970999,16771016677905)⟩,⟨(16759916970999,16771016677905),(16759916970999,16771016677905)⟩,⟨(11681981154248,11684309732287),(11681981154248,11684309732287)⟩,⟨(14488242163186,14507438975912),(14488242163186,14507438975912)⟩,⟨(125987045549259,126065067181710),(126101884378479,126180005220048)⟩⟩
private theorem minor310Cell5Weight56Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (1148220127/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (105109/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (105109/100000:ℚ))
  have h0 : (((1148220127/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (105109/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight56 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(63509/100000:ℚ), (105109/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1148220127/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(63509/100000:ℚ), (105109/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight56Corner0Sound p hp) (minor310Cell5Weight56Corner1Sound p hp) (minor310Cell5Weight56Corner2Sound p hp) (minor310Cell5Weight56Corner3Sound p hp)


private theorem minor310Cell5Weight57First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (54491/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (54491/100000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (54491/100000 : ℝ)
  have h2 : (⟨(54491/100000:ℚ), (54491/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (54491/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (752148011539/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (54491/100000:ℚ) (1500647214634,1504296023078)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(23403607729703/5000000000000:ℚ), (46899928573129/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46807215459406,46899928573129)) (right:=powerIntervalFromScaled (41/25:ℚ) (46807215459406,46899928573129)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(23403607729703/5000000000000:ℚ), (48404224596207/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(26212040657267/5000000000000:ℚ), (54406348446137/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(750323607317/5000000000000:ℚ), (752148011539/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (54491/100000:ℚ) (1500647214634,1504296023078)) (right:=powerIntervalFromScaled (54491/100000:ℚ) (1500647214634,1504296023078)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1545666631073/2500000000000:ℚ), (3101858399587/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(288877278221/62500000000:ℚ), (9644736384369/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (288877278221/62500000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight57Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((54491/100000 : ℝ)^p+(41/25 : ℝ)^p) (54491/100000 : ℝ) := by
  let v0 : ℝ := (54491/100000 : ℝ)
  have h0 : (⟨(54491/100000:ℚ), (54491/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (54491/100000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(750323607317/5000000000000:ℚ), (752148011539/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (54491/100000:ℚ) (1500647214634,1504296023078)) (right:=powerIntervalFromScaled (54491/100000:ℚ) (1500647214634,1504296023078)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(23403607729703/5000000000000:ℚ), (46899928573129/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46807215459406,46899928573129)) (right:=powerIntervalFromScaled (41/25:ℚ) (46807215459406,46899928573129)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1207696566851/250000000000:ℚ), (48404224596207/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(13526201548731/2500000000000:ℚ), (54406348446137/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1545666631073/2500000000000:ℚ), (3101858399587/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(191604357583/40000000000:ℚ), (9644736384369/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (191604357583/40000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell5Weight57Data : MinorBoxPowers := ⟨⟨(1500647214634,1504296023078),(1500647214634,1504296023078)⟩,⟨(1500647214634,1504296023078),(1500647214634,1504296023078)⟩,⟨(46807215459406,46899928573129),(46807215459406,46899928573129)⟩,⟨(2554218822356,2566655037449),(2554218822356,2566655037449)⟩,⟨(148290172758059,148387916148176),(148790585332508,148888781126746)⟩⟩

private theorem minor310Cell5Weight57 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (54491/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (54491/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(86541643/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (54491/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (54491/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight57First p hp y hy)
  have boundY : minorWeight p (54491/100000 : ℝ) y (41/25 : ℝ)≤minorWeight p (54491/100000 : ℝ) (54491/100000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (54491/100000 : ℝ) y,minorWeight_swap p (54491/100000 : ℝ) (54491/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(54491/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell5Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (54491/100000:ℚ)) (RatInterval.point_contains (54491/100000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell5Weight57Data.range (RatInterval.point (54491/100000:ℚ)) (RatInterval.point (54491/100000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((86541643/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell5Weight58First (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (54491/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (54491/100000 : ℝ)
  have h2 : (⟨(54491/100000:ℚ), (54491/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (54491/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(23403607729703/5000000000000:ℚ), (18276250848711/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46807215459406,46899928573129)) (right:=powerIntervalFromScaled (59/25:ℚ) (145708688523424,146210006789688)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(23403607729703/5000000000000:ℚ), (14621000678969/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(26212040657267/5000000000000:ℚ), (41085011907903/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(750323607317/5000000000000:ℚ), (752148011539/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (54491/100000:ℚ) (1500647214634,1504296023078)) (right:=powerIntervalFromScaled (54491/100000:ℚ) (1500647214634,1504296023078)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1545666631073/2500000000000:ℚ), (3101858399587/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(288877278221/62500000000:ℚ), (3953934527683/250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (288877278221/62500000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell5Weight58Second (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((54491/100000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (54491/100000 : ℝ)
  have h0 : (⟨(54491/100000:ℚ), (54491/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (54491/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(28/25:ℚ), (281/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(103/25:ℚ), (1031/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(750323607317/5000000000000:ℚ), (752148011539/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (54491/100000:ℚ) (1500647214634,1504296023078)) (right:=powerIntervalFromScaled (54491/100000:ℚ) (1500647214634,1504296023078)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(750323607317/5000000000000:ℚ), (37607400577/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(168072488039/1000000000000:ℚ), (845414364971/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(23403607729703/5000000000000:ℚ), (46899928573129/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46807215459406,46899928573129)) (right:=powerIntervalFromScaled (41/25:ℚ) (46807215459406,46899928573129)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(12052857980797/625000000000:ℚ), (3022114147431/156250000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-95867290277597/5000000000000:ℚ), (-19115489896281/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-19115489896281/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell5Weight58Data : MinorBoxPowers := ⟨⟨(1500647214634,1504296023078),(1500647214634,1504296023078)⟩,⟨(46807215459406,46899928573129),(46807215459406,46899928573129)⟩,⟨(0,2),(0,2)⟩,⟨(8812792318102,8816756794407),(8812792318102,8816756794407)⟩,⟨(140863723593502,140954802332064),(141335958024570,141427457757248)⟩⟩

private theorem minor310Cell5Weight58 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (54491/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (54491/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(625906839/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (54491/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell5Weight58First p hp y hy)
  have boundY : minorWeight p (54491/100000 : ℝ) y (0 : ℝ)≤minorWeight p (54491/100000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (54491/100000 : ℝ) y,minorWeight_swap p (54491/100000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(54491/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell5Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell5Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (54491/100000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell5Weight58Data.range (RatInterval.point (54491/100000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((625906839/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell5Weight59Corner0 : MinorBoxPowers := ⟨⟨(1912638325695,1916693447973),(1912638325695,1916693447973)⟩,⟨(1912638325695,1916693447973),(1912638325695,1916693447973)⟩,⟨(54791260628099,54910874276114),(54791260628099,54910874276114)⟩,⟨(3041375143551,3054285291931),(3041375143551,3054285291931)⟩,⟨(194930596213642,195072117019925),(195644484082152,195786698062033)⟩⟩
private theorem minor310Cell5Weight59Corner0Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (31068251/2000000000 : ℝ)≤minorWeight p (58891/100000 : ℝ) (58891/100000 : ℝ) (172491/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (58891/100000:ℚ))
    (RatInterval.point_contains (58891/100000:ℚ)) (RatInterval.point_contains (172491/100000:ℚ))
  have h0 : (((31068251/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight59Corner0.range
    (RatInterval.point (58891/100000:ℚ)) (RatInterval.point (58891/100000:ℚ))
    (RatInterval.point (172491/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight59Corner1 : MinorBoxPowers := ⟨⟨(1912638325695,1916693447973),(1912638325695,1916693447973)⟩,⟨(54791260628099,54910874276114),(54791260628099,54910874276114)⟩,⟨(54791260628099,54910874276114),(54791260628099,54910874276114)⟩,⟨(10177314918404,10177953787521),(10177314918404,10177953787521)⟩,⟨(573922231905760,574490470699960),(576027009486185,576597847975797)⟩⟩
private theorem minor310Cell5Weight59Corner1Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (31068251/2000000000 : ℝ)≤minorWeight p (58891/100000 : ℝ) (172491/100000 : ℝ) (172491/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (58891/100000:ℚ))
    (RatInterval.point_contains (172491/100000:ℚ)) (RatInterval.point_contains (172491/100000:ℚ))
  have h0 : (((31068251/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight59Corner1.range
    (RatInterval.point (58891/100000:ℚ)) (RatInterval.point (172491/100000:ℚ))
    (RatInterval.point (172491/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight59Corner2 : MinorBoxPowers := ⟨⟨(54791260628099,54910874276114),(54791260628099,54910874276114)⟩,⟨(1912638325695,1916693447973),(1912638325695,1916693447973)⟩,⟨(54791260628099,54910874276114),(54791260628099,54910874276114)⟩,⟨(10177314918404,10177953787521),(10177314918404,10177953787521)⟩,⟨(573922231905760,574490470699960),(576027009486185,576597847975797)⟩⟩
private theorem minor310Cell5Weight59Corner2Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (31068251/2000000000 : ℝ)≤minorWeight p (172491/100000 : ℝ) (58891/100000 : ℝ) (172491/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (172491/100000:ℚ))
    (RatInterval.point_contains (58891/100000:ℚ)) (RatInterval.point_contains (172491/100000:ℚ))
  have h0 : (((31068251/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight59Corner2.range
    (RatInterval.point (172491/100000:ℚ)) (RatInterval.point (58891/100000:ℚ))
    (RatInterval.point (172491/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell5Weight59Corner3 : MinorBoxPowers := ⟨⟨(54791260628099,54910874276114),(54791260628099,54910874276114)⟩,⟨(54791260628099,54910874276114),(54791260628099,54910874276114)⟩,⟨(54791260628099,54910874276114),(54791260628099,54910874276114)⟩,⟨(33912267207680,34060495141645),(33912267207680,34060495141645)⟩,⟨(1101476347626383,1102742565696547),(1105517853628429,1106789708171731)⟩⟩
private theorem minor310Cell5Weight59Corner3Sound (p : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p) :
    (31068251/2000000000 : ℝ)≤minorWeight p (172491/100000 : ℝ) (172491/100000 : ℝ) (172491/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell5Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (172491/100000:ℚ))
    (RatInterval.point_contains (172491/100000:ℚ)) (RatInterval.point_contains (172491/100000:ℚ))
  have h0 : (((31068251/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell5Weight59Corner3.range
    (RatInterval.point (172491/100000:ℚ)) (RatInterval.point (172491/100000:ℚ))
    (RatInterval.point (172491/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell5Weight59 (p x y z : ℝ) (hp : (⟨(78/25:ℚ), (781/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(58891/100000:ℚ), (172491/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(58891/100000:ℚ), (172491/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(58891/100000:ℚ), (172491/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (31068251/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(78/25 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(58891/100000:ℚ), (172491/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell5Weight59Corner0Sound p hp) (minor310Cell5Weight59Corner1Sound p hp) (minor310Cell5Weight59Corner2Sound p hp) (minor310Cell5Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((245527/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((260327/300000 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1596931171/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((245527/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((260327/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (238041681/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((35173/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((58973/300000 : ℚ) : ℝ))) (hy : (((35173/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((58973/300000 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(466979/625000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((35173/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((58973/300000 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((35173/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((58973/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(35173/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(24708169/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((330673/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((363473/300000 : ℚ) : ℝ))) (hy : (((330673/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((363473/300000 : ℚ) : ℝ))) (hz : (((330673/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((363473/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (110834679/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((240527/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((265327/300000 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1524674129/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((240527/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((265327/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (906193051/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((25673/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((68473/300000 : ℚ) : ℝ))) (hy : (((25673/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((68473/300000 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(11295519/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((25673/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((68473/300000 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((25673/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((68473/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(25673/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(12436763/1000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((316673/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((377473/300000 : ℚ) : ℝ))) (hy : (((316673/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((377473/300000 : ℚ) : ℝ))) (hz : (((316673/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((377473/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (791394693/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((78509/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((90109/100000 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (362531423/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((78509/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((90109/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (431548147/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((5391/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((25991/100000 : ℚ) : ℝ))) (hy : (((5391/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((25991/100000 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(8178741/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((5391/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((25991/100000 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((5391/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((25991/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(5391/100000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(19151651/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((100891/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((130491/100000 : ℚ) : ℝ))) (hy : (((100891/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((130491/100000 : ℚ) : ℝ))) (hz : (((100891/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((130491/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (709281843/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((230527/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((275327/300000 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (687982721/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((230527/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((275327/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (102832173/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((6673/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((87473/300000 : ℚ) : ℝ))) (hy : (((6673/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((87473/300000 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(2864519/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((6673/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((87473/300000 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((6673/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((87473/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(6673/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(37141563/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((288673/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((405473/300000 : ℚ) : ℝ))) (hy : (((288673/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((405473/300000 : ℚ) : ℝ))) (hz : (((288673/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((405473/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (638140609/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((225527/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((280327/300000 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (8141759/62500000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((225527/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((280327/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (784676763/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((96973/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((96973/300000 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(7817179/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((96973/300000 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((96973/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(55555969/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((274673/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((419473/300000 : ℚ) : ℝ))) (hy : (((274673/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((419473/300000 : ℚ) : ℝ))) (hz : (((274673/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((419473/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (574345557/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((73509/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((95109/100000 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (615347949/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((73509/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((95109/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (187243101/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((35491/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((35491/100000 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(8350647/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((35491/100000 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((35491/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(131581463/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((86891/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((144491/100000 : ℚ) : ℝ))) (hy : (((86891/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((144491/100000 : ℚ) : ℝ))) (hz : (((86891/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((144491/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (495645137/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((215527/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((290327/300000 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (580183237/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((215527/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((290327/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (715378059/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((115973/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((115973/300000 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(54749411/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((115973/300000 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((115973/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(6178957/200000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((246673/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((447473/300000 : ℚ) : ℝ))) (hy : (((246673/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((447473/300000 : ℚ) : ℝ))) (hz : (((246673/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((447473/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (424220773/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((210527/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((295327/300000 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1091989007/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((210527/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((295327/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1367483399/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((125473/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((125473/300000 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(35338501/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((125473/300000 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((125473/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(45002319/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((232673/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((461473/300000 : ℚ) : ℝ))) (hy : (((232673/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((461473/300000 : ℚ) : ℝ))) (hz : (((232673/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((461473/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (90116989/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((68509/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((100109/100000 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (51290067/500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((68509/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((100109/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (653922923/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((44991/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((44991/100000 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(44995439/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((44991/100000 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((44991/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(83364529/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((72891/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((158491/100000 : ℚ) : ℝ))) (hy : (((72891/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((158491/100000 : ℚ) : ℝ))) (hz : (((72891/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((158491/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (4754687/156250000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((200527/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((305327/300000 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (192397579/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((200527/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((305327/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (25031157/200000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((144473/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((144473/300000 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(113171509/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((144473/300000 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((144473/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(59975237/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((204673/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((489473/300000 : ℚ) : ℝ))) (hy : (((204673/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((489473/300000 : ℚ) : ℝ))) (hz : (((204673/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((489473/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (255317249/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((195527/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((310327/300000 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (90068471/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((195527/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((310327/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (599210541/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((153973/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((153973/300000 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(70354781/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((153973/300000 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((153973/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(274686867/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((190673/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((503473/300000 : ℚ) : ℝ))) (hy : (((190673/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((503473/300000 : ℚ) : ℝ))) (hz : (((190673/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((503473/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (25538263/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((63509/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((105109/100000 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (84198469/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((63509/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((105109/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1148220127/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((54491/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((54491/100000 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(86541643/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((54491/100000 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((54491/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(625906839/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((78/25 : ℚ) : ℝ) ≤ p ∧ p ≤ ((781/250 : ℚ) : ℝ)))
    (hx : (((58891/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((172491/100000 : ℚ) : ℝ))) (hy : (((58891/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((172491/100000 : ℚ) : ℝ))) (hz : (((58891/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((172491/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (31068251/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell5Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell5Weight59⟩

#print axioms solution
