-- Prove2me | solution 1 for Hlawka310.movingContactCell2Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:34:05.759032+00:00
-- url     : https://prove2.me/submissions/d21269cf-9f51-4129-930e-d57bb69feaea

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

private def minor310Cell2Weight0Corner0 : MinorBoxPowers := ⟨⟨(5417146608708,5421416667179),(5417146608708,5421416667179)⟩,⟨(9540553018049,9541129805338),(9540553018049,9541129805338)⟩,⟨(10473611471738,10474235240485),(10473611471738,10474235240485)⟩,⟨(7898966476164,7905670745110),(7898966476164,7905670745110)⟩,⟨(47897183380429,47915676030353),(47914476191236,47932979781527)⟩⟩
private theorem minor310Cell2Weight0Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (800020449/5000000000 : ℝ)≤minorWeight p (246361/300000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (246361/300000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((800020449/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight0Corner0.range
    (RatInterval.point (246361/300000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight0Corner1 : MinorBoxPowers := ⟨⟨(5417146608708,5421416667179),(5417146608708,5421416667179)⟩,⟨(10473611471738,10474235240485),(10473611471738,10474235240485)⟩,⟨(10473611471738,10474235240485),(10473611471738,10474235240485)⟩,⟨(8166941059580,8172891893222),(8166941059580,8172891893222)⟩,⟨(50882952124912,50903356085602),(50900824908592,50921240443053)⟩⟩
private theorem minor310Cell2Weight0Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (800020449/5000000000 : ℝ)≤minorWeight p (246361/300000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (246361/300000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((800020449/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight0Corner1.range
    (RatInterval.point (246361/300000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight0Corner2 : MinorBoxPowers := ⟨⟨(6495571327458,6499174650858),(6495571327458,6499174650858)⟩,⟨(9540553018049,9541129805338),(9540553018049,9541129805338)⟩,⟨(10473611471738,10474235240485),(10473611471738,10474235240485)⟩,⟨(8428383885715,8433569240907),(8428383885715,8433569240907)⟩,⟨(51354673918869,51375383866700),(51370292800573,51391012898079)⟩⟩
private theorem minor310Cell2Weight0Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (800020449/5000000000 : ℝ)≤minorWeight p (261161/300000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (261161/300000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((800020449/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight0Corner2.range
    (RatInterval.point (261161/300000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight0Corner3 : MinorBoxPowers := ⟨⟨(6495571327458,6499174650858),(6495571327458,6499174650858)⟩,⟨(10473611471738,10474235240485),(10473611471738,10474235240485)⟩,⟨(10473611471738,10474235240485),(10473611471738,10474235240485)⟩,⟨(8714319098563,8718633990995),(8714319098563,8718633990995)⟩,⟨(54424218750757,54446945460005),(54440364763814,54463102196401)⟩⟩
private theorem minor310Cell2Weight0Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (800020449/5000000000 : ℝ)≤minorWeight p (261161/300000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (261161/300000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((800020449/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight0Corner3.range
    (RatInterval.point (261161/300000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight0 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(246361/300000:ℚ), (261161/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (800020449/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight0Corner0Sound p hp) (minor310Cell2Weight0Corner1Sound p hp) (minor310Cell2Weight0Corner2Sound p hp) (minor310Cell2Weight0Corner3Sound p hp)


private def minor310Cell2Weight1Corner0 : MinorBoxPowers := ⟨⟨(9540553018049,9541129805338),(9540553018049,9541129805338)⟩,⟨(9540553018049,9541129805338),(9540553018049,9541129805338)⟩,⟨(6495571327458,6499174650858),(6495571327458,6499174650858)⟩,⟨(9669459008022,9670628204317),(9669459008022,9670628204317)⟩,⟨(48357548020007,48376332444811),(48372642840298,48391436850414)⟩⟩
private theorem minor310Cell2Weight1Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1897694831/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (261161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (261161/300000:ℚ))
  have h0 : (((1897694831/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (261161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight1Corner1 : MinorBoxPowers := ⟨⟨(9540553018049,9541129805338),(9540553018049,9541129805338)⟩,⟨(10473611471738,10474235240485),(10473611471738,10474235240485)⟩,⟨(6495571327458,6499174650858),(6495571327458,6499174650858)⟩,⟨(9997498031526,9997507030293),(9997498031526,9997507030293)⟩,⟨(51354673918869,51375383866700),(51370292800573,51391012898079)⟩⟩
private theorem minor310Cell2Weight1Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1897694831/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (261161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (261161/300000:ℚ))
  have h0 : (((1897694831/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (261161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight1Corner2 : MinorBoxPowers := ⟨⟨(10473611471738,10474235240485),(10473611471738,10474235240485)⟩,⟨(9540553018049,9541129805338),(9540553018049,9541129805338)⟩,⟨(6495571327458,6499174650858),(6495571327458,6499174650858)⟩,⟨(9997498031526,9997507030293),(9997498031526,9997507030293)⟩,⟨(51354673918869,51375383866700),(51370292800573,51391012898079)⟩⟩
private theorem minor310Cell2Weight1Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1897694831/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (261161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (261161/300000:ℚ))
  have h0 : (((1897694831/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (261161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight1Corner3 : MinorBoxPowers := ⟨⟨(10473611471738,10474235240485),(10473611471738,10474235240485)⟩,⟨(10473611471738,10474235240485),(10473611471738,10474235240485)⟩,⟨(6495571327458,6499174650858),(6495571327458,6499174650858)⟩,⟨(10335434752431,10336665868015),(10335434752431,10336665868015)⟩,⟨(54424218750757,54446945460005),(54440364763814,54463102196401)⟩⟩
private theorem minor310Cell2Weight1Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1897694831/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (261161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (261161/300000:ℚ))
  have h0 : (((1897694831/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (261161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight1 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(246361/300000:ℚ), (261161/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1897694831/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(246361/300000:ℚ), (261161/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight1Corner0Sound p hp) (minor310Cell2Weight1Corner1Sound p hp) (minor310Cell2Weight1Corner2Sound p hp) (minor310Cell2Weight1Corner3Sound p hp)


private theorem minor310Cell2Weight2First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(34339/300000:ℚ), (58139/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (58139/300000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (58139/300000 : ℝ)
  have h2 : (⟨(58139/300000:ℚ), (58139/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (58139/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(2352880109/2000000000000:ℚ), (60963839249/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (34339/300000:ℚ) (11764400545,11866841375)) (right:=powerIntervalFromScaled (58139/300000:ℚ) (60564996219,60963839249)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(20565583664749/2500000000000:ℚ), (41242871984441/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (82262334658996,82485743968882)) (right:=powerIntervalFromScaled (197/100:ℚ) (82262334658996,82485743968882)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(82274099059541/10000000000000:ℚ), (82546707808131/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(91159701757971/10000000000000:ℚ), (45895969541321/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(60564996219/10000000000000:ℚ), (60963839249/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (58139/300000:ℚ) (60564996219,60963839249)) (right:=powerIntervalFromScaled (58139/300000:ℚ) (60564996219,60963839249)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(248801004467/10000000000000:ℚ), (15667706687/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(90909018450979/10000000000000:ℚ), (3661725523127/400000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (90909018450979/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight2Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((58139/300000 : ℝ)^p+(197/100 : ℝ)^p) (58139/300000 : ℝ) := by
  let v0 : ℝ := (58139/300000 : ℝ)
  have h0 : (⟨(58139/300000:ℚ), (58139/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (58139/300000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(60564996219/10000000000000:ℚ), (60963839249/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (58139/300000:ℚ) (60564996219,60963839249)) (right:=powerIntervalFromScaled (58139/300000:ℚ) (60564996219,60963839249)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(20565583664749/2500000000000:ℚ), (41242871984441/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (82262334658996,82485743968882)) (right:=powerIntervalFromScaled (197/100:ℚ) (82262334658996,82485743968882)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(16464579931043/2000000000000:ℚ), (82546707808131/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(45606886408989/5000000000000:ℚ), (45895969541321/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(248801004467/10000000000000:ℚ), (15667706687/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(45481544755493/5000000000000:ℚ), (3661725523127/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (45481544755493/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell2Weight2Data : MinorBoxPowers := ⟨⟨(60564996219,60963839249),(60564996219,60963839249)⟩,⟨(60564996219,60963839249),(60564996219,60963839249)⟩,⟨(82262334658996,82485743968882),(82262334658996,82485743968882)⟩,⟨(260050790050,263487130065),(260050790050,263487130065)⟩,⟨(344356490575423,344656940693382),(345930743377286,346232956184967)⟩⟩

private theorem minor310Cell2Weight2 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(34339/300000:ℚ), (58139/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(34339/300000:ℚ), (58139/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(7651581/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(34339/300000:ℚ), (58139/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(34339/300000:ℚ), (58139/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight2First p hp y hy)
  have boundY : minorWeight p (58139/300000 : ℝ) y (197/100 : ℝ)≤minorWeight p (58139/300000 : ℝ) (58139/300000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (58139/300000 : ℝ) y,minorWeight_swap p (58139/300000 : ℝ) (58139/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(58139/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell2Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (58139/300000:ℚ)) (RatInterval.point_contains (58139/300000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell2Weight2Data.range (RatInterval.point (58139/300000:ℚ)) (RatInterval.point (58139/300000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((7651581/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell2Weight3First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(34339/300000 : ℝ)^p) (58139/300000 : ℝ) := by
  let v0 : ℝ := (34339/300000 : ℝ)
  have h0 : (⟨(34339/300000:ℚ), (34339/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (34339/300000:ℚ)
  let v2 : ℝ := (58139/300000 : ℝ)
  have h2 : (⟨(58139/300000:ℚ), (58139/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (58139/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(20565583664749/2500000000000:ℚ), (90558176730613/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (82262334658996,82485743968882)) (right:=powerIntervalFromScaled (203/100:ℚ) (90302065851223,90558176730613)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(2352880109/2000000000000:ℚ), (94934731/80000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (34339/300000:ℚ) (11764400545,11866841375)) (right:=powerIntervalFromScaled (34339/300000:ℚ) (11764400545,11866841375)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(82274099059541/10000000000000:ℚ), (22642510892997/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(91159701757971/10000000000000:ℚ), (100713888452051/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(60564996219/10000000000000:ℚ), (60963839249/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (58139/300000:ℚ) (60564996219,60963839249)) (right:=powerIntervalFromScaled (58139/300000:ℚ) (60564996219,60963839249)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(248801004467/10000000000000:ℚ), (15667706687/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(90909018450979/10000000000000:ℚ), (3139533982737/312500000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (90909018450979/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight3Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((58139/300000 : ℝ)^p+(34339/300000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (58139/300000 : ℝ)
  have h0 : (⟨(58139/300000:ℚ), (58139/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (58139/300000:ℚ)
  let v2 : ℝ := (34339/300000 : ℝ)
  have h2 : (⟨(34339/300000:ℚ), (34339/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (34339/300000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(60564996219/10000000000000:ℚ), (60963839249/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (58139/300000:ℚ) (60564996219,60963839249)) (right:=powerIntervalFromScaled (58139/300000:ℚ) (60564996219,60963839249)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(2352880109/2000000000000:ℚ), (94934731/80000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (34339/300000:ℚ) (11764400545,11866841375)) (right:=powerIntervalFromScaled (34339/300000:ℚ) (11764400545,11866841375)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(18082349191/2500000000000:ℚ), (4551917539/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(40070485807/5000000000000:ℚ), (40493858427/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(20565583664749/2500000000000:ℚ), (41242871984441/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (82262334658996,82485743968882)) (right:=powerIntervalFromScaled (197/100:ℚ) (82262334658996,82485743968882)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(67586734155831/2000000000000:ℚ), (339181379200043/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-339101238228429/10000000000000:ℚ), (-337852683062301/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-337852683062301/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell2Weight3Data : MinorBoxPowers := ⟨⟨(60564996219,60963839249),(60564996219,60963839249)⟩,⟨(82262334658996,82485743968882),(82262334658996,82485743968882)⟩,⟨(11764400545,11866841375),(11764400545,11866841375)⟩,⟨(3427484758741,3440711683189),(3427484758741,3440711683189)⟩,⟨(344014225442145,344314292560770),(345585764313128,345887590696507)⟩⟩

private theorem minor310Cell2Weight3 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(34339/300000:ℚ), (58139/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(34339/300000:ℚ), (58139/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(34339/300000 : ℝ)^p) : minorWeight p x y z≤(100016553/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(34339/300000:ℚ), (58139/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(34339/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight3First p hp y hy)
  have boundY : minorWeight p (58139/300000 : ℝ) y (34339/300000 : ℝ)≤minorWeight p (58139/300000 : ℝ) (197/100 : ℝ) (34339/300000 : ℝ) := by
    rw [minorWeight_swap p (58139/300000 : ℝ) y,minorWeight_swap p (58139/300000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(58139/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell2Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (58139/300000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (34339/300000:ℚ))
  have exactUpper : ((minor310Cell2Weight3Data.range (RatInterval.point (58139/300000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (34339/300000:ℚ))).hi:ℝ)≤
      (((100016553/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell2Weight4Corner0 : MinorBoxPowers := ⟨⟨(13427333389166,13432427191319),(13427333389166,13432427191319)⟩,⟨(13427333389166,13432427191319),(13427333389166,13432427191319)⟩,⟨(18028264145545,18041943798266),(18028264145545,18041943798266)⟩,⟨(12338334579519,12347697712857),(12338334579519,12347697712857)⟩,⟨(124266789899699,124343977349298),(124377710257074,124454993966689)⟩⟩
private theorem minor310Cell2Weight4Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (894037019/10000000000 : ℝ)≤minorWeight p (329839/300000 : ℝ) (329839/300000 : ℝ) (362639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (329839/300000:ℚ))
    (RatInterval.point_contains (329839/300000:ℚ)) (RatInterval.point_contains (362639/300000:ℚ))
  have h0 : (((894037019/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight4Corner0.range
    (RatInterval.point (329839/300000:ℚ)) (RatInterval.point (329839/300000:ℚ))
    (RatInterval.point (362639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight4Corner1 : MinorBoxPowers := ⟨⟨(13427333389166,13432427191319),(13427333389166,13432427191319)⟩,⟨(18028264145545,18041943798266),(18028264145545,18041943798266)⟩,⟨(18028264145545,18041943798266),(18028264145545,18041943798266)⟩,⟨(13704893864919,13720496033518),(13704893864919,13720496033518)⟩,⟨(146380520420076,146477355219049),(146541669985350,146638651148502)⟩⟩
private theorem minor310Cell2Weight4Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (894037019/10000000000 : ℝ)≤minorWeight p (329839/300000 : ℝ) (362639/300000 : ℝ) (362639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (329839/300000:ℚ))
    (RatInterval.point_contains (362639/300000:ℚ)) (RatInterval.point_contains (362639/300000:ℚ))
  have h0 : (((894037019/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight4Corner1.range
    (RatInterval.point (329839/300000:ℚ)) (RatInterval.point (362639/300000:ℚ))
    (RatInterval.point (362639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight4Corner2 : MinorBoxPowers := ⟨⟨(18028264145545,18041943798266),(18028264145545,18041943798266)⟩,⟨(13427333389166,13432427191319),(13427333389166,13432427191319)⟩,⟨(18028264145545,18041943798266),(18028264145545,18041943798266)⟩,⟨(13704893864919,13720496033518),(13704893864919,13720496033518)⟩,⟨(146380520420076,146477355219049),(146541669985350,146638651148502)⟩⟩
private theorem minor310Cell2Weight4Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (894037019/10000000000 : ℝ)≤minorWeight p (362639/300000 : ℝ) (329839/300000 : ℝ) (362639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (362639/300000:ℚ))
    (RatInterval.point_contains (329839/300000:ℚ)) (RatInterval.point_contains (362639/300000:ℚ))
  have h0 : (((894037019/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight4Corner2.range
    (RatInterval.point (362639/300000:ℚ)) (RatInterval.point (329839/300000:ℚ))
    (RatInterval.point (362639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight4Corner3 : MinorBoxPowers := ⟨⟨(18028264145545,18041943798266),(18028264145545,18041943798266)⟩,⟨(18028264145545,18041943798266),(18028264145545,18041943798266)⟩,⟨(18028264145545,18041943798266),(18028264145545,18041943798266)⟩,⟨(15222809418742,15245919991203),(15222809418742,15245919991203)⟩,⟨(169935128290298,170053797581367),(170151585784728,170270459644177)⟩⟩
private theorem minor310Cell2Weight4Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (894037019/10000000000 : ℝ)≤minorWeight p (362639/300000 : ℝ) (362639/300000 : ℝ) (362639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (362639/300000:ℚ))
    (RatInterval.point_contains (362639/300000:ℚ)) (RatInterval.point_contains (362639/300000:ℚ))
  have h0 : (((894037019/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight4Corner3.range
    (RatInterval.point (362639/300000:ℚ)) (RatInterval.point (362639/300000:ℚ))
    (RatInterval.point (362639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight4 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(329839/300000:ℚ), (362639/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(329839/300000:ℚ), (362639/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(329839/300000:ℚ), (362639/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (894037019/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(329839/300000:ℚ), (362639/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight4Corner0Sound p hp) (minor310Cell2Weight4Corner1Sound p hp) (minor310Cell2Weight4Corner2Sound p hp) (minor310Cell2Weight4Corner3Sound p hp)


private def minor310Cell2Weight5Corner0 : MinorBoxPowers := ⟨⟨(5082280837644,5086704116749),(5082280837644,5086704116749)⟩,⟨(9095647835650,9096756088064),(9095647835650,9096756088064)⟩,⟨(10962209417162,10963505612913),(10962209417162,10963505612913)⟩,⟨(7590268597668,7597800297969),(7590268597668,7597800297969)⟩,⟨(46980419963211,46998334837114),(47001835155080,47019763475592)⟩⟩
private theorem minor310Cell2Weight5Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (95639491/625000000 : ℝ)≤minorWeight p (241361/300000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (241361/300000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((95639491/625000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight5Corner0.range
    (RatInterval.point (241361/300000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight5Corner1 : MinorBoxPowers := ⟨⟨(5082280837644,5086704116749),(5082280837644,5086704116749)⟩,⟨(10962209417162,10963505612913),(10962209417162,10963505612913)⟩,⟨(10962209417162,10963505612913),(10962209417162,10963505612913)⟩,⟨(8114130159136,8120232004084),(8114130159136,8120232004084)⟩,⟨(52980607161065,53002379915035),(53003707025754,53025494968715)⟩⟩
private theorem minor310Cell2Weight5Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (95639491/625000000 : ℝ)≤minorWeight p (241361/300000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (241361/300000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((95639491/625000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight5Corner1.range
    (RatInterval.point (241361/300000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight5Corner2 : MinorBoxPowers := ⟨⟨(6890457986036,6893757405706),(6890457986036,6893757405706)⟩,⟨(9095647835650,9096756088064),(9095647835650,9096756088064)⟩,⟨(10962209417162,10963505612913),(10962209417162,10963505612913)⟩,⟨(8462368397358,8467452093636),(8462368397358,8467452093636)⟩,⟨(52788527903461,52810174454697),(52807280660630,52828939525497)⟩⟩
private theorem minor310Cell2Weight5Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (95639491/625000000 : ℝ)≤minorWeight p (266161/300000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (266161/300000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((95639491/625000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight5Corner2.range
    (RatInterval.point (266161/300000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight5Corner3 : MinorBoxPowers := ⟨⟨(6890457986036,6893757405706),(6890457986036,6893757405706)⟩,⟨(10962209417162,10963505612913),(10962209417162,10963505612913)⟩,⟨(10962209417162,10963505612913),(10962209417162,10963505612913)⟩,⟨(9046420129562,9049681853599),(9046420129562,9049681853599)⟩,⟨(59067921897163,59093780060874),(59088192675732,59114064711630)⟩⟩
private theorem minor310Cell2Weight5Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (95639491/625000000 : ℝ)≤minorWeight p (266161/300000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (266161/300000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((95639491/625000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight5Corner3.range
    (RatInterval.point (266161/300000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight5 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(241361/300000:ℚ), (266161/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (95639491/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight5Corner0Sound p hp) (minor310Cell2Weight5Corner1Sound p hp) (minor310Cell2Weight5Corner2Sound p hp) (minor310Cell2Weight5Corner3Sound p hp)


private def minor310Cell2Weight6Corner0 : MinorBoxPowers := ⟨⟨(9095647835650,9096756088064),(9095647835650,9096756088064)⟩,⟨(9095647835650,9096756088064),(9095647835650,9096756088064)⟩,⟨(6890457986036,6893757405706),(6890457986036,6893757405706)⟩,⟨(9345022191041,9347299604264),(9345022191041,9347299604264)⟩,⟨(46797458081195,46815258171494),(46814731234952,46832542154268)⟩⟩
private theorem minor310Cell2Weight6Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (451540257/2500000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (266161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (266161/300000:ℚ))
  have h0 : (((451540257/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (266161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight6Corner1 : MinorBoxPowers := ⟨⟨(9095647835650,9096756088064),(9095647835650,9096756088064)⟩,⟨(10962209417162,10963505612913),(10962209417162,10963505612913)⟩,⟨(6890457986036,6893757405706),(6890457986036,6893757405706)⟩,⟨(9989992504536,9990028484770),(9989992504536,9990028484770)⟩,⟨(52788527903461,52810174454697),(52807280660630,52828939525497)⟩⟩
private theorem minor310Cell2Weight6Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (451540257/2500000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (266161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (266161/300000:ℚ))
  have h0 : (((451540257/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (266161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight6Corner2 : MinorBoxPowers := ⟨⟨(10962209417162,10963505612913),(10962209417162,10963505612913)⟩,⟨(9095647835650,9096756088064),(9095647835650,9096756088064)⟩,⟨(6890457986036,6893757405706),(6890457986036,6893757405706)⟩,⟨(9989992504536,9990028484770),(9989992504536,9990028484770)⟩,⟨(52788527903461,52810174454697),(52807280660630,52828939525497)⟩⟩
private theorem minor310Cell2Weight6Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (451540257/2500000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (266161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (266161/300000:ℚ))
  have h0 : (((451540257/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (266161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight6Corner3 : MinorBoxPowers := ⟨⟨(10962209417162,10963505612913),(10962209417162,10963505612913)⟩,⟨(10962209417162,10963505612913),(10962209417162,10963505612913)⟩,⟨(6890457986036,6893757405706),(6890457986036,6893757405706)⟩,⟨(10676951991671,10679477073516),(10676951991671,10679477073516)⟩,⟨(59067921897163,59093780060874),(59088192675732,59114064711630)⟩⟩
private theorem minor310Cell2Weight6Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (451540257/2500000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (266161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (266161/300000:ℚ))
  have h0 : (((451540257/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (266161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight6 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(241361/300000:ℚ), (266161/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (451540257/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(241361/300000:ℚ), (266161/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight6Corner0Sound p hp) (minor310Cell2Weight6Corner1Sound p hp) (minor310Cell2Weight6Corner2Sound p hp) (minor310Cell2Weight6Corner3Sound p hp)


private theorem minor310Cell2Weight7First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(24839/300000:ℚ), (67639/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (67639/300000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (67639/300000 : ℝ)
  have h2 : (⟨(67639/300000:ℚ), (67639/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (67639/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(4293940257/10000000000000:ℚ), (97579810459/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24839/300000:ℚ) (4293940257,4336945319)) (right:=powerIntervalFromScaled (67639/300000:ℚ) (97000120522,97579810459)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(78431004387857/10000000000000:ℚ), (19659795327987/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (78431004387857,78639181311948)) (right:=powerIntervalFromScaled (97/50:ℚ) (78431004387857,78639181311948)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(39217649164057/5000000000000:ℚ), (78736761122407/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1738126210951/200000000000:ℚ), (87555278368117/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(48500060261/5000000000000:ℚ), (97579810459/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67639/300000:ℚ) (97000120522,97579810459)) (right:=powerIntervalFromScaled (67639/300000:ℚ) (97000120522,97579810459)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1556548809/39062500000:ℚ), (3134751411/78125000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(43252531183471/5000000000000:ℚ), (87156801873013/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (43252531183471/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight7Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((67639/300000 : ℝ)^p+(97/50 : ℝ)^p) (67639/300000 : ℝ) := by
  let v0 : ℝ := (67639/300000 : ℝ)
  have h0 : (⟨(67639/300000:ℚ), (67639/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (67639/300000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(48500060261/5000000000000:ℚ), (97579810459/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67639/300000:ℚ) (97000120522,97579810459)) (right:=powerIntervalFromScaled (67639/300000:ℚ) (97000120522,97579810459)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(78431004387857/10000000000000:ℚ), (19659795327987/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (78431004387857,78639181311948)) (right:=powerIntervalFromScaled (97/50:ℚ) (78431004387857,78639181311948)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(78528004508379/10000000000000:ℚ), (78736761122407/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(87009028995283/10000000000000:ℚ), (87555278368117/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1556548809/39062500000:ℚ), (3134751411/78125000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(3464311232587/400000000000:ℚ), (87156801873013/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (3464311232587/400000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell2Weight7Data : MinorBoxPowers := ⟨⟨(97000120522,97579810459),(97000120522,97579810459)⟩,⟨(97000120522,97579810459),(97000120522,97579810459)⟩,⟨(78431004387857,78639181311948),(78431004387857,78639181311948)⟩,⟨(364116914441,368481973363),(364116914441,368481973363)⟩,⟨(318401004955054,318672654966923),(319824994201460,320098211106191)⟩⟩

private theorem minor310Cell2Weight7 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(24839/300000:ℚ), (67639/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(24839/300000:ℚ), (67639/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(1157289/1000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(24839/300000:ℚ), (67639/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(24839/300000:ℚ), (67639/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight7First p hp y hy)
  have boundY : minorWeight p (67639/300000 : ℝ) y (97/50 : ℝ)≤minorWeight p (67639/300000 : ℝ) (67639/300000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (67639/300000 : ℝ) y,minorWeight_swap p (67639/300000 : ℝ) (67639/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(67639/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell2Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (67639/300000:ℚ)) (RatInterval.point_contains (67639/300000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell2Weight7Data.range (RatInterval.point (67639/300000:ℚ)) (RatInterval.point (67639/300000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((1157289/1000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell2Weight8First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(24839/300000 : ℝ)^p) (67639/300000 : ℝ) := by
  let v0 : ℝ := (24839/300000 : ℝ)
  have h0 : (⟨(24839/300000:ℚ), (24839/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (24839/300000:ℚ)
  let v2 : ℝ := (67639/300000 : ℝ)
  have h2 : (⟨(67639/300000:ℚ), (67639/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (67639/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(78431004387857/10000000000000:ℚ), (18957662418039/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (78431004387857,78639181311948)) (right:=powerIntervalFromScaled (103/50:ℚ) (94514691454295,94788312090195)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(4293940257/10000000000000:ℚ), (4336945319/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24839/300000:ℚ) (4293940257,4336945319)) (right:=powerIntervalFromScaled (24839/300000:ℚ) (4293940257,4336945319)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(39217649164057/5000000000000:ℚ), (47396324517757/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1738126210951/200000000000:ℚ), (26352356431873/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(48500060261/5000000000000:ℚ), (97579810459/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67639/300000:ℚ) (97000120522,97579810459)) (right:=powerIntervalFromScaled (67639/300000:ℚ) (97000120522,97579810459)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1556548809/39062500000:ℚ), (3134751411/78125000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(43252531183471/5000000000000:ℚ), (26252737308097/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (43252531183471/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight8Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((67639/300000 : ℝ)^p+(24839/300000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (67639/300000 : ℝ)
  have h0 : (⟨(67639/300000:ℚ), (67639/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (67639/300000:ℚ)
  let v2 : ℝ := (24839/300000 : ℝ)
  have h2 : (⟨(24839/300000:ℚ), (24839/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (24839/300000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(48500060261/5000000000000:ℚ), (97579810459/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67639/300000:ℚ) (97000120522,97579810459)) (right:=powerIntervalFromScaled (67639/300000:ℚ) (97000120522,97579810459)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(4293940257/10000000000000:ℚ), (4336945319/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24839/300000:ℚ) (4293940257,4336945319)) (right:=powerIntervalFromScaled (24839/300000:ℚ) (4293940257,4336945319)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(101294060779/10000000000000:ℚ), (50958377889/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(112233819343/10000000000000:ℚ), (56665716213/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(78431004387857/10000000000000:ℚ), (19659795327987/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (78431004387857,78639181311948)) (right:=powerIntervalFromScaled (97/50:ℚ) (78431004387857,78639181311948)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(80548641506329/2500000000000:ℚ), (323364313554731/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-80813019933847/2500000000000:ℚ), (-32208123459289/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-32208123459289/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell2Weight8Data : MinorBoxPowers := ⟨⟨(97000120522,97579810459),(97000120522,97579810459)⟩,⟨(78431004387857,78639181311948),(78431004387857,78639181311948)⟩,⟨(4293940257,4336945319),(4293940257,4336945319)⟩,⟨(3987089188036,4000298874316),(3987089188036,4000298874316)⟩,⟨(317771201132520,318042158637646),(319190401772273,319462920206804)⟩⟩

private theorem minor310Cell2Weight8 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(24839/300000:ℚ), (67639/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(24839/300000:ℚ), (67639/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(24839/300000 : ℝ)^p) : minorWeight p x y z≤(125886137/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(24839/300000:ℚ), (67639/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(24839/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight8First p hp y hy)
  have boundY : minorWeight p (67639/300000 : ℝ) y (24839/300000 : ℝ)≤minorWeight p (67639/300000 : ℝ) (97/50 : ℝ) (24839/300000 : ℝ) := by
    rw [minorWeight_swap p (67639/300000 : ℝ) y,minorWeight_swap p (67639/300000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(67639/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell2Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (67639/300000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (24839/300000:ℚ))
  have exactUpper : ((minor310Cell2Weight8Data.range (RatInterval.point (67639/300000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (24839/300000:ℚ))).hi:ℝ)≤
      (((125886137/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell2Weight9Corner0 : MinorBoxPowers := ⟨⟨(11734016911376,11736432025984),(11734016911376,11736432025984)⟩,⟨(11734016911376,11736432025984),(11734016911376,11736432025984)⟩,⟨(20280699759934,20299163977656),(20280699759934,20299163977656)⟩,⟨(11207672055786,11212286093462),(11207672055786,11212286093462)⟩,⟨(119041974109578,119114655360329),(119148369305848,119221141762390)⟩⟩
private theorem minor310Cell2Weight9Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (398879357/5000000000 : ℝ)≤minorWeight p (315839/300000 : ℝ) (315839/300000 : ℝ) (376639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (315839/300000:ℚ))
    (RatInterval.point_contains (315839/300000:ℚ)) (RatInterval.point_contains (376639/300000:ℚ))
  have h0 : (((398879357/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight9Corner0.range
    (RatInterval.point (315839/300000:ℚ)) (RatInterval.point (315839/300000:ℚ))
    (RatInterval.point (376639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight9Corner1 : MinorBoxPowers := ⟨⟨(11734016911376,11736432025984),(11734016911376,11736432025984)⟩,⟨(20280699759934,20299163977656),(20280699759934,20299163977656)⟩,⟨(20280699759934,20299163977656),(20280699759934,20299163977656)⟩,⟨(13621739678057,13636947560309),(13621739678057,13636947560309)⟩,⟨(160605845699586,160715763945295),(160808678702661,160918785815464)⟩⟩
private theorem minor310Cell2Weight9Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (398879357/5000000000 : ℝ)≤minorWeight p (315839/300000 : ℝ) (376639/300000 : ℝ) (376639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (315839/300000:ℚ))
    (RatInterval.point_contains (376639/300000:ℚ)) (RatInterval.point_contains (376639/300000:ℚ))
  have h0 : (((398879357/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight9Corner1.range
    (RatInterval.point (315839/300000:ℚ)) (RatInterval.point (376639/300000:ℚ))
    (RatInterval.point (376639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight9Corner2 : MinorBoxPowers := ⟨⟨(20280699759934,20299163977656),(20280699759934,20299163977656)⟩,⟨(11734016911376,11736432025984),(11734016911376,11736432025984)⟩,⟨(20280699759934,20299163977656),(20280699759934,20299163977656)⟩,⟨(13621739678057,13636947560309),(13621739678057,13636947560309)⟩,⟨(160605845699586,160715763945295),(160808678702661,160918785815464)⟩⟩
private theorem minor310Cell2Weight9Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (398879357/5000000000 : ℝ)≤minorWeight p (376639/300000 : ℝ) (315839/300000 : ℝ) (376639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (376639/300000:ℚ))
    (RatInterval.point_contains (315839/300000:ℚ)) (RatInterval.point_contains (376639/300000:ℚ))
  have h0 : (((398879357/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight9Corner2.range
    (RatInterval.point (376639/300000:ℚ)) (RatInterval.point (315839/300000:ℚ))
    (RatInterval.point (376639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight9Corner3 : MinorBoxPowers := ⟨⟨(20280699759934,20299163977656),(20280699759934,20299163977656)⟩,⟨(20280699759934,20299163977656),(20280699759934,20299163977656)⟩,⟨(20280699759934,20299163977656),(20280699759934,20299163977656)⟩,⟨(16555783478778,16585943063926),(16555783478778,16585943063926)⟩,⟨(207057244546733,207211925499560),(207373711987150,207528707458227)⟩⟩
private theorem minor310Cell2Weight9Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (398879357/5000000000 : ℝ)≤minorWeight p (376639/300000 : ℝ) (376639/300000 : ℝ) (376639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (376639/300000:ℚ))
    (RatInterval.point_contains (376639/300000:ℚ)) (RatInterval.point_contains (376639/300000:ℚ))
  have h0 : (((398879357/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight9Corner3.range
    (RatInterval.point (376639/300000:ℚ)) (RatInterval.point (376639/300000:ℚ))
    (RatInterval.point (376639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight9 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(315839/300000:ℚ), (376639/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(315839/300000:ℚ), (376639/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(315839/300000:ℚ), (376639/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (398879357/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(315839/300000:ℚ), (376639/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight9Corner0Sound p hp) (minor310Cell2Weight9Corner1Sound p hp) (minor310Cell2Weight9Corner2Sound p hp) (minor310Cell2Weight9Corner3Sound p hp)


private def minor310Cell2Weight10Corner0 : MinorBoxPowers := ⟨⟨(4761750139679,4766293533174),(4761750139679,4766293533174)⟩,⟨(8665038413849,8666634450807),(8665038413849,8666634450807)⟩,⟨(11466039424568,11468058399678),(11466039424568,11468058399678)⟩,⟨(7288215816950,7296513538679),(7288215816950,7296513538679)⟩,⟨(46207392559205,46224823669154),(46232810909070,46250257875521)⟩⟩
private theorem minor310Cell2Weight10Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (364096783/2500000000 : ℝ)≤minorWeight p (78787/100000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (78787/100000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((364096783/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight10Corner0.range
    (RatInterval.point (78787/100000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight10Corner1 : MinorBoxPowers := ⟨⟨(4761750139679,4766293533174),(4761750139679,4766293533174)⟩,⟨(11466039424568,11468058399678),(11466039424568,11468058399678)⟩,⟨(11466039424568,11468058399678),(11466039424568,11468058399678)⟩,⟨(8055913422183,8062180307304),(8055913422183,8062180307304)⟩,⟨(55262323089621,55285607976585),(55291064206087,55314368290502)⟩⟩
private theorem minor310Cell2Weight10Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (364096783/2500000000 : ℝ)≤minorWeight p (78787/100000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (78787/100000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((364096783/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight10Corner1.range
    (RatInterval.point (78787/100000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight10Corner2 : MinorBoxPowers := ⟨⟨(7301326763296,7304279132672),(7301326763296,7304279132672)⟩,⟨(8665038413849,8666634450807),(8665038413849,8666634450807)⟩,⟨(11466039424568,11468058399678),(11466039424568,11468058399678)⟩,⟨(8490897343475,8495895322248),(8490897343475,8495895322248)⟩,⟨(54389643415322,54412347165408),(54411497690387,54434215951801)⟩⟩
private theorem minor310Cell2Weight10Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (364096783/2500000000 : ℝ)≤minorWeight p (90387/100000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (90387/100000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((364096783/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight10Corner2.range
    (RatInterval.point (90387/100000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight10Corner3 : MinorBoxPowers := ⟨⟨(7301326763296,7304279132672),(7301326763296,7304279132672)⟩,⟨(11466039424568,11468058399678),(11466039424568,11468058399678)⟩,⟨(11466039424568,11468058399678),(11466039424568,11468058399678)⟩,⟨(9385278316895,9387420388772),(9385278316895,9387420388772)⟩,⟨(64029081464685,64058384554631),(64053928687609,64083249275897)⟩⟩
private theorem minor310Cell2Weight10Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (364096783/2500000000 : ℝ)≤minorWeight p (90387/100000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (90387/100000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((364096783/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight10Corner3.range
    (RatInterval.point (90387/100000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight10 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(78787/100000:ℚ), (90387/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (364096783/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight10Corner0Sound p hp) (minor310Cell2Weight10Corner1Sound p hp) (minor310Cell2Weight10Corner2Sound p hp) (minor310Cell2Weight10Corner3Sound p hp)


private def minor310Cell2Weight11Corner0 : MinorBoxPowers := ⟨⟨(8665038413849,8666634450807),(8665038413849,8666634450807)⟩,⟨(8665038413849,8666634450807),(8665038413849,8666634450807)⟩,⟨(7301326763296,7304279132672),(7301326763296,7304279132672)⟩,⟨(9026668601901,9029994201353),(9026668601901,9029994201353)⟩,⟨(45395892332161,45412819033655),(45414898880185,45431837355019)⟩⟩
private theorem minor310Cell2Weight11Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (21504393/125000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (90387/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (90387/100000:ℚ))
  have h0 : (((21504393/125000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (90387/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight11Corner1 : MinorBoxPowers := ⟨⟨(8665038413849,8666634450807),(8665038413849,8666634450807)⟩,⟨(11466039424568,11468058399678),(11466039424568,11468058399678)⟩,⟨(7301326763296,7304279132672),(7301326763296,7304279132672)⟩,⟨(9977484555072,9977565454966),(9977484555072,9977565454966)⟩,⟨(54389643415322,54412347165408),(54411497690387,54434215951801)⟩⟩
private theorem minor310Cell2Weight11Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (21504393/125000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (90387/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (90387/100000:ℚ))
  have h0 : (((21504393/125000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (90387/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight11Corner2 : MinorBoxPowers := ⟨⟨(11466039424568,11468058399678),(11466039424568,11468058399678)⟩,⟨(8665038413849,8666634450807),(8665038413849,8666634450807)⟩,⟨(7301326763296,7304279132672),(7301326763296,7304279132672)⟩,⟨(9977484555072,9977565454966),(9977484555072,9977565454966)⟩,⟨(54389643415322,54412347165408),(54411497690387,54434215951801)⟩⟩
private theorem minor310Cell2Weight11Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (21504393/125000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (90387/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (90387/100000:ℚ))
  have h0 : (((21504393/125000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (90387/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight11Corner3 : MinorBoxPowers := ⟨⟨(11466039424568,11468058399678),(11466039424568,11468058399678)⟩,⟨(11466039424568,11468058399678),(11466039424568,11468058399678)⟩,⟨(7301326763296,7304279132672),(7301326763296,7304279132672)⟩,⟨(11024571022780,11028453844617),(11024571022780,11028453844617)⟩,⟨(64029081464685,64058384554631),(64053928687609,64083249275897)⟩⟩
private theorem minor310Cell2Weight11Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (21504393/125000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (90387/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (90387/100000:ℚ))
  have h0 : (((21504393/125000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (90387/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight11 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(78787/100000:ℚ), (90387/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (21504393/125000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(78787/100000:ℚ), (90387/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight11Corner0Sound p hp) (minor310Cell2Weight11Corner1Sound p hp) (minor310Cell2Weight11Corner2Sound p hp) (minor310Cell2Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell2Weight12First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(5113/100000:ℚ), (25713/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (25713/100000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (25713/100000 : ℝ)
  have h2 : (⟨(25713/100000:ℚ), (25713/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25713/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(479037013/5000000000000:ℚ), (73404849197/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5113/100000:ℚ) (958074026,969536949)) (right:=powerIntervalFromScaled (25713/100000:ℚ) (146014288797,146809698394)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(74722553628879/10000000000000:ℚ), (74916216987963/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (74722553628879,74916216987963)) (right:=powerIntervalFromScaled (191/100:ℚ) (74722553628879,74916216987963)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(14944702340581/2000000000000:ℚ), (75063026686357/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(41396825483409/5000000000000:ℚ), (83470085675229/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(146014288797/10000000000000:ℚ), (73404849197/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25713/100000:ℚ) (146014288797,146809698394)) (right:=powerIntervalFromScaled (25713/100000:ℚ) (146014288797,146809698394)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(299913349189/5000000000000:ℚ), (603681479797/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(82189969487021/10000000000000:ℚ), (82870258976851/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (82189969487021/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight12Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((25713/100000 : ℝ)^p+(191/100 : ℝ)^p) (25713/100000 : ℝ) := by
  let v0 : ℝ := (25713/100000 : ℝ)
  have h0 : (⟨(25713/100000:ℚ), (25713/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25713/100000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(146014288797/10000000000000:ℚ), (73404849197/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25713/100000:ℚ) (146014288797,146809698394)) (right:=powerIntervalFromScaled (25713/100000:ℚ) (146014288797,146809698394)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(74722553628879/10000000000000:ℚ), (74916216987963/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (74722553628879,74916216987963)) (right:=powerIntervalFromScaled (191/100:ℚ) (74722553628879,74916216987963)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(18717141979419/2500000000000:ℚ), (75063026686357/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(16590874650557/2000000000000:ℚ), (83470085675229/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(299913349189/5000000000000:ℚ), (603681479797/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(20587672943247/2500000000000:ℚ), (82870258976851/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (20587672943247/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell2Weight12Data : MinorBoxPowers := ⟨⟨(146014288797,146809698394),(146014288797,146809698394)⟩,⟨(146014288797,146809698394),(146014288797,146809698394)⟩,⟨(74722553628879,74916216987963),(74722553628879,74916216987963)⟩,⟨(487730276244,493058549338),(487730276244,493058549338)⟩,⟨(294247634880032,294492952870526),(295534127417978,295780835953225)⟩⟩

private theorem minor310Cell2Weight12 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5113/100000:ℚ), (25713/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(5113/100000:ℚ), (25713/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(3351317/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(5113/100000:ℚ), (25713/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(5113/100000:ℚ), (25713/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight12First p hp y hy)
  have boundY : minorWeight p (25713/100000 : ℝ) y (191/100 : ℝ)≤minorWeight p (25713/100000 : ℝ) (25713/100000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (25713/100000 : ℝ) y,minorWeight_swap p (25713/100000 : ℝ) (25713/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(25713/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell2Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (25713/100000:ℚ)) (RatInterval.point_contains (25713/100000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell2Weight12Data.range (RatInterval.point (25713/100000:ℚ)) (RatInterval.point (25713/100000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((3351317/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell2Weight13First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(5113/100000 : ℝ)^p) (25713/100000 : ℝ) := by
  let v0 : ℝ := (5113/100000 : ℝ)
  have h0 : (⟨(5113/100000:ℚ), (5113/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5113/100000:ℚ)
  let v2 : ℝ := (25713/100000 : ℝ)
  have h2 : (⟨(25713/100000:ℚ), (25713/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25713/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(74722553628879/10000000000000:ℚ), (99150576196809/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (74722553628879,74916216987963)) (right:=powerIntervalFromScaled (209/100:ℚ) (98858645841886,99150576196809)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(479037013/5000000000000:ℚ), (969536949/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5113/100000:ℚ) (958074026,969536949)) (right:=powerIntervalFromScaled (5113/100000:ℚ) (958074026,969536949)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(14944702340581/2000000000000:ℚ), (49575772866879/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(41396825483409/5000000000000:ℚ), (110256518855939/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(146014288797/10000000000000:ℚ), (73404849197/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25713/100000:ℚ) (146014288797,146809698394)) (right:=powerIntervalFromScaled (25713/100000:ℚ) (146014288797,146809698394)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(299913349189/5000000000000:ℚ), (603681479797/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(82189969487021/10000000000000:ℚ), (109656692157561/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (82189969487021/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight13Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((25713/100000 : ℝ)^p+(5113/100000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (25713/100000 : ℝ)
  have h0 : (⟨(25713/100000:ℚ), (25713/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25713/100000:ℚ)
  let v2 : ℝ := (5113/100000 : ℝ)
  have h2 : (⟨(5113/100000:ℚ), (5113/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5113/100000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(146014288797/10000000000000:ℚ), (73404849197/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25713/100000:ℚ) (146014288797,146809698394)) (right:=powerIntervalFromScaled (25713/100000:ℚ) (146014288797,146809698394)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(479037013/5000000000000:ℚ), (969536949/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5113/100000:ℚ) (958074026,969536949)) (right:=powerIntervalFromScaled (5113/100000:ℚ) (958074026,969536949)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(146972362823/10000000000000:ℚ), (147779235343/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(162845378007/10000000000000:ℚ), (82165254851/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(74722553628879/10000000000000:ℚ), (74916216987963/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (74722553628879,74916216987963)) (right:=powerIntervalFromScaled (191/100:ℚ) (74722553628879,74916216987963)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(153480125153717/5000000000000:ℚ), (38506935531813/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-307892638876497/10000000000000:ℚ), (-76698979949433/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-76698979949433/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell2Weight13Data : MinorBoxPowers := ⟨⟨(146014288797,146809698394),(146014288797,146809698394)⟩,⟨(74722553628879,74916216987963),(74722553628879,74916216987963)⟩,⟨(958074026,969536949),(958074026,969536949)⟩,⟨(4535226296828,4548144116943),(4535226296828,4548144116943)⟩,⟨(293293356136832,293537643562024),(294573000017421,294818669557913)⟩⟩

private theorem minor310Cell2Weight13 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5113/100000:ℚ), (25713/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(5113/100000:ℚ), (25713/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(5113/100000 : ℝ)^p) : minorWeight p x y z≤(77535751/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(5113/100000:ℚ), (25713/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(5113/100000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight13First p hp y hy)
  have boundY : minorWeight p (25713/100000 : ℝ) y (5113/100000 : ℝ)≤minorWeight p (25713/100000 : ℝ) (191/100 : ℝ) (5113/100000 : ℝ) := by
    rw [minorWeight_swap p (25713/100000 : ℝ) y,minorWeight_swap p (25713/100000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(25713/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell2Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (25713/100000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (5113/100000:ℚ))
  have exactUpper : ((minor310Cell2Weight13Data.range (RatInterval.point (25713/100000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (5113/100000:ℚ))).hi:ℝ)≤
      (((77535751/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell2Weight14Corner0 : MinorBoxPowers := ⟨⟨(10191754143475,10192003285502),(10191754143475,10192003285502)⟩,⟨(10191754143475,10192003285502),(10191754143475,10192003285502)⟩,⟨(22716724110306,22740725767549),(22716724110306,22740725767549)⟩,⟨(10136347307279,10136842888497),(10136347307279,10136842888497)⟩,⟨(116095451406389,116165616185429),(116206226191403,116276485246645)⟩⟩
private theorem minor310Cell2Weight14Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (714815267/10000000000 : ℝ)≤minorWeight p (100613/100000 : ℝ) (100613/100000 : ℝ) (130213/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (100613/100000:ℚ))
    (RatInterval.point_contains (100613/100000:ℚ)) (RatInterval.point_contains (130213/100000:ℚ))
  have h0 : (((714815267/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight14Corner0.range
    (RatInterval.point (100613/100000:ℚ)) (RatInterval.point (100613/100000:ℚ))
    (RatInterval.point (130213/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight14Corner1 : MinorBoxPowers := ⟨⟨(10191754143475,10192003285502),(10191754143475,10192003285502)⟩,⟨(22716724110306,22740725767549),(22716724110306,22740725767549)⟩,⟨(22716724110306,22740725767549),(22716724110306,22740725767549)⟩,⟨(13488937901942,13503519910397),(13488937901942,13503519910397)⟩,⟨(178136054728454,178262521258318),(178395463080404,178522177791901)⟩⟩
private theorem minor310Cell2Weight14Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (714815267/10000000000 : ℝ)≤minorWeight p (100613/100000 : ℝ) (130213/100000 : ℝ) (130213/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (100613/100000:ℚ))
    (RatInterval.point_contains (130213/100000:ℚ)) (RatInterval.point_contains (130213/100000:ℚ))
  have h0 : (((714815267/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight14Corner1.range
    (RatInterval.point (100613/100000:ℚ)) (RatInterval.point (130213/100000:ℚ))
    (RatInterval.point (130213/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight14Corner2 : MinorBoxPowers := ⟨⟨(22716724110306,22740725767549),(22716724110306,22740725767549)⟩,⟨(10191754143475,10192003285502),(10191754143475,10192003285502)⟩,⟨(22716724110306,22740725767549),(22716724110306,22740725767549)⟩,⟨(13488937901942,13503519910397),(13488937901942,13503519910397)⟩,⟨(178136054728454,178262521258318),(178395463080404,178522177791901)⟩⟩
private theorem minor310Cell2Weight14Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (714815267/10000000000 : ℝ)≤minorWeight p (130213/100000 : ℝ) (100613/100000 : ℝ) (130213/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (130213/100000:ℚ))
    (RatInterval.point_contains (100613/100000:ℚ)) (RatInterval.point_contains (130213/100000:ℚ))
  have h0 : (((714815267/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight14Corner2.range
    (RatInterval.point (130213/100000:ℚ)) (RatInterval.point (100613/100000:ℚ))
    (RatInterval.point (130213/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight14Corner3 : MinorBoxPowers := ⟨⟨(22716724110306,22740725767549),(22716724110306,22740725767549)⟩,⟨(22716724110306,22740725767549),(22716724110306,22740725767549)⟩,⟨(22716724110306,22740725767549),(22716724110306,22740725767549)⟩,⟨(17950395759602,17988347257252),(17950395759602,17988347257252)⟩,⟨(250475732136906,250674607726349),(250920029073028,251119367099898)⟩⟩
private theorem minor310Cell2Weight14Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (714815267/10000000000 : ℝ)≤minorWeight p (130213/100000 : ℝ) (130213/100000 : ℝ) (130213/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (130213/100000:ℚ))
    (RatInterval.point_contains (130213/100000:ℚ)) (RatInterval.point_contains (130213/100000:ℚ))
  have h0 : (((714815267/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight14Corner3.range
    (RatInterval.point (130213/100000:ℚ)) (RatInterval.point (130213/100000:ℚ))
    (RatInterval.point (130213/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight14 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(100613/100000:ℚ), (130213/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(100613/100000:ℚ), (130213/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(100613/100000:ℚ), (130213/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (714815267/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(100613/100000:ℚ), (130213/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight14Corner0Sound p hp) (minor310Cell2Weight14Corner1Sound p hp) (minor310Cell2Weight14Corner2Sound p hp) (minor310Cell2Weight14Corner3Sound p hp)


private def minor310Cell2Weight15Corner0 : MinorBoxPowers := ⟨⟨(4455224679721,4459857013050),(4455224679721,4459857013050)⟩,⟨(8248479139482,8250520904052),(8248479139482,8250520904052)⟩,⟨(11985347468846,11988141286864),(11985347468846,11988141286864)⟩,⟨(6992781975694,7001785480668),(6992781975694,7001785480668)⟩,⟨(45574339806439,45591377121876),(45603674626132,45620730141802)⟩⟩
private theorem minor310Cell2Weight15Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (345713223/2500000000 : ℝ)≤minorWeight p (231361/300000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (231361/300000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((345713223/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight15Corner0.range
    (RatInterval.point (231361/300000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight15Corner1 : MinorBoxPowers := ⟨⟨(4455224679721,4459857013050),(4455224679721,4459857013050)⟩,⟨(11985347468846,11988141286864),(11985347468846,11988141286864)⟩,⟨(11985347468846,11988141286864),(11985347468846,11988141286864)⟩,⟨(7992302935715,7998748426223),(7992302935715,7998748426223)⟩,⟨(57735941634839,57760892053595),(57770782653370,57795756720532)⟩⟩
private theorem minor310Cell2Weight15Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (345713223/2500000000 : ℝ)≤minorWeight p (231361/300000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (231361/300000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((345713223/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight15Corner1.range
    (RatInterval.point (231361/300000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight15Corner2 : MinorBoxPowers := ⟨⟨(7728511866597,7731071925594),(7728511866597,7731071925594)⟩,⟨(8248479139482,8250520904052),(8248479139482,8250520904052)⟩,⟨(11985347468846,11988141286864),(11985347468846,11988141286864)⟩,⟨(8513965135743,8518893554074),(8513965135743,8518893554074)⟩,⟨(56164489170108,56188378401532),(56189421318543,56213327302564)⟩⟩
private theorem minor310Cell2Weight15Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (345713223/2500000000 : ℝ)≤minorWeight p (276161/300000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (276161/300000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((345713223/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight15Corner2.range
    (RatInterval.point (276161/300000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight15Corner3 : MinorBoxPowers := ⟨⟨(7728511866597,7731071925594),(7728511866597,7731071925594)⟩,⟨(11985347468846,11988141286864),(11985347468846,11988141286864)⟩,⟨(11985347468846,11988141286864),(11985347468846,11988141286864)⟩,⟨(9730918078884,9731872905411),(9730918078884,9731872905411)⟩,⟨(69324110847016,69357195202320),(69354017313513,69387123316205)⟩⟩
private theorem minor310Cell2Weight15Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (345713223/2500000000 : ℝ)≤minorWeight p (276161/300000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (276161/300000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((345713223/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight15Corner3.range
    (RatInterval.point (276161/300000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight15 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(231361/300000:ℚ), (276161/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (345713223/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight15Corner0Sound p hp) (minor310Cell2Weight15Corner1Sound p hp) (minor310Cell2Weight15Corner2Sound p hp) (minor310Cell2Weight15Corner3Sound p hp)


private def minor310Cell2Weight16Corner0 : MinorBoxPowers := ⟨⟨(8248479139482,8250520904052),(8248479139482,8250520904052)⟩,⟨(8248479139482,8250520904052),(8248479139482,8250520904052)⟩,⟨(7728511866597,7731071925594),(7728511866597,7731071925594)⟩,⟨(8714377040538,8718691753132),(8714377040538,8718691753132)⟩,⟨(44147358152651,44163515804521),(44167678548604,44183848648027)⟩⟩
private theorem minor310Cell2Weight16Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1639830329/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (276161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (276161/300000:ℚ))
  have h0 : (((1639830329/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (276161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight16Corner1 : MinorBoxPowers := ⟨⟨(8248479139482,8250520904052),(8248479139482,8250520904052)⟩,⟨(11985347468846,11988141286864),(11985347468846,11988141286864)⟩,⟨(7728511866597,7731071925594),(7728511866597,7731071925594)⟩,⟨(9959976079064,9960119762543),(9959976079064,9960119762543)⟩,⟨(56164489170108,56188378401532),(56189421318543,56213327302564)⟩⟩
private theorem minor310Cell2Weight16Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1639830329/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (276161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (276161/300000:ℚ))
  have h0 : (((1639830329/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (276161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight16Corner2 : MinorBoxPowers := ⟨⟨(11985347468846,11988141286864),(11985347468846,11988141286864)⟩,⟨(8248479139482,8250520904052),(8248479139482,8250520904052)⟩,⟨(7728511866597,7731071925594),(7728511866597,7731071925594)⟩,⟨(9959976079064,9960119762543),(9959976079064,9960119762543)⟩,⟨(56164489170108,56188378401532),(56189421318543,56213327302564)⟩⟩
private theorem minor310Cell2Weight16Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1639830329/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (276161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (276161/300000:ℚ))
  have h0 : (((1639830329/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (276161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight16Corner3 : MinorBoxPowers := ⟨⟨(11985347468846,11988141286864),(11985347468846,11988141286864)⟩,⟨(11985347468846,11988141286864),(11985347468846,11988141286864)⟩,⟨(7728511866597,7731071925594),(7728511866597,7731071925594)⟩,⟨(11378310931630,11383616182096),(11378310931630,11383616182096)⟩,⟨(69324110847016,69357195202320),(69354017313513,69387123316205)⟩⟩
private theorem minor310Cell2Weight16Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1639830329/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (276161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (276161/300000:ℚ))
  have h0 : (((1639830329/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (276161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight16 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(231361/300000:ℚ), (276161/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1639830329/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(231361/300000:ℚ), (276161/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight16Corner0Sound p hp) (minor310Cell2Weight16Corner1Sound p hp) (minor310Cell2Weight16Corner2Sound p hp) (minor310Cell2Weight16Corner3Sound p hp)


private theorem minor310Cell2Weight17First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(5839/300000:ℚ), (86639/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (86639/300000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (86639/300000 : ℝ)
  have h2 : (⟨(86639/300000:ℚ), (86639/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86639/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(47429001/10000000000000:ℚ), (105315062077/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5839/300000:ℚ) (47429001,48182256)) (right:=powerIntervalFromScaled (86639/300000:ℚ) (209586281504,210630124154)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(17783719684341/2500000000000:ℚ), (71314727473853/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (71134878737364,71314727473853)) (right:=powerIntervalFromScaled (47/25:ℚ) (71134878737364,71314727473853)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(14226985233273/2000000000000:ℚ), (71525357598007/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(19704374548083/2500000000000:ℚ), (9942024706123/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(6549571297/312500000000:ℚ), (105315062077/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86639/300000:ℚ) (209586281504,210630124154)) (right:=powerIntervalFromScaled (86639/300000:ℚ) (209586281504,210630124154)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(430490222209/5000000000000:ℚ), (433055535261/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7795138712181/1000000000000:ℚ), (39337608602283/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7795138712181/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight17Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((86639/300000 : ℝ)^p+(47/25 : ℝ)^p) (86639/300000 : ℝ) := by
  let v0 : ℝ := (86639/300000 : ℝ)
  have h0 : (⟨(86639/300000:ℚ), (86639/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86639/300000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(6549571297/312500000000:ℚ), (105315062077/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86639/300000:ℚ) (209586281504,210630124154)) (right:=powerIntervalFromScaled (86639/300000:ℚ) (209586281504,210630124154)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(17783719684341/2500000000000:ℚ), (71314727473853/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (71134878737364,71314727473853)) (right:=powerIntervalFromScaled (47/25:ℚ) (71134878737364,71314727473853)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(17836116254717/2500000000000:ℚ), (71525357598007/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15809933448181/2000000000000:ℚ), (9942024706123/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(430490222209/5000000000000:ℚ), (433055535261/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(78183556170383/10000000000000:ℚ), (39337608602283/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (78183556170383/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell2Weight17Data : MinorBoxPowers := ⟨⟨(209586281504,210630124154),(209586281504,210630124154)⟩,⟨(209586281504,210630124154),(209586281504,210630124154)⟩,⟨(71134878737364,71314727473853),(71134878737364,71314727473853)⟩,⟨(631476219011,637782006566),(631476219011,637782006566)⟩,⟨(271825138609940,272046448955156),(272986068061918,273208610518903)⟩⟩

private theorem minor310Cell2Weight17 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5839/300000:ℚ), (86639/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(5839/300000:ℚ), (86639/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(2932869/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(5839/300000:ℚ), (86639/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(5839/300000:ℚ), (86639/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight17First p hp y hy)
  have boundY : minorWeight p (86639/300000 : ℝ) y (47/25 : ℝ)≤minorWeight p (86639/300000 : ℝ) (86639/300000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (86639/300000 : ℝ) y,minorWeight_swap p (86639/300000 : ℝ) (86639/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(86639/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell2Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (86639/300000:ℚ)) (RatInterval.point_contains (86639/300000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell2Weight17Data.range (RatInterval.point (86639/300000:ℚ)) (RatInterval.point (86639/300000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((2932869/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell2Weight18First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(5839/300000 : ℝ)^p) (86639/300000 : ℝ) := by
  let v0 : ℝ := (5839/300000 : ℝ)
  have h0 : (⟨(5839/300000:ℚ), (5839/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5839/300000:ℚ)
  let v2 : ℝ := (86639/300000 : ℝ)
  have h2 : (⟨(86639/300000:ℚ), (86639/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86639/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(17783719684341/2500000000000:ℚ), (103647110495593/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (71134878737364,71314727473853)) (right:=powerIntervalFromScaled (53/25:ℚ) (103336049776337,103647110495593)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(47429001/10000000000000:ℚ), (3011391/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5839/300000:ℚ) (47429001,48182256)) (right:=powerIntervalFromScaled (5839/300000:ℚ) (47429001,48182256)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(14226985233273/2000000000000:ℚ), (103647158677849/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(19704374548083/2500000000000:ℚ), (115255640449769/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(6549571297/312500000000:ℚ), (105315062077/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86639/300000:ℚ) (209586281504,210630124154)) (right:=powerIntervalFromScaled (86639/300000:ℚ) (209586281504,210630124154)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(430490222209/5000000000000:ℚ), (433055535261/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7795138712181/1000000000000:ℚ), (114394660005351/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7795138712181/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight18Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((86639/300000 : ℝ)^p+(5839/300000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (86639/300000 : ℝ)
  have h0 : (⟨(86639/300000:ℚ), (86639/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86639/300000:ℚ)
  let v2 : ℝ := (5839/300000 : ℝ)
  have h2 : (⟨(5839/300000:ℚ), (5839/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5839/300000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(6549571297/312500000000:ℚ), (105315062077/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86639/300000:ℚ) (209586281504,210630124154)) (right:=powerIntervalFromScaled (86639/300000:ℚ) (209586281504,210630124154)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(47429001/10000000000000:ℚ), (3011391/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5839/300000:ℚ) (47429001,48182256)) (right:=powerIntervalFromScaled (5839/300000:ℚ) (47429001,48182256)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(41926742101/2000000000000:ℚ), (21067830641/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(232274151239/10000000000000:ℚ), (29284284591/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(17783719684341/2500000000000:ℚ), (71314727473853/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (71134878737364,71314727473853)) (right:=powerIntervalFromScaled (47/25:ℚ) (71134878737364,71314727473853)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(292222081853091/10000000000000:ℚ), (73311539843121/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-58602777044249/2000000000000:ℚ), (-291987807576363/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-291987807576363/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell2Weight18Data : MinorBoxPowers := ⟨⟨(209586281504,210630124154),(209586281504,210630124154)⟩,⟨(71134878737364,71314727473853),(71134878737364,71314727473853)⟩,⟨(47429001,48182256),(47429001,48182256)⟩,⟨(5070397740993,5082800081971),(5070397740993,5082800081971)⟩,⟨(270490557789654,270710453235858),(271642534853651,271863651509962)⟩⟩

private theorem minor310Cell2Weight18 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5839/300000:ℚ), (86639/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(5839/300000:ℚ), (86639/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(5839/300000 : ℝ)^p) : minorWeight p x y z≤(37582089/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(5839/300000:ℚ), (86639/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(5839/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight18First p hp y hy)
  have boundY : minorWeight p (86639/300000 : ℝ) y (5839/300000 : ℝ)≤minorWeight p (86639/300000 : ℝ) (47/25 : ℝ) (5839/300000 : ℝ) := by
    rw [minorWeight_swap p (86639/300000 : ℝ) y,minorWeight_swap p (86639/300000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(86639/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell2Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (86639/300000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (5839/300000:ℚ))
  have exactUpper : ((minor310Cell2Weight18Data.range (RatInterval.point (86639/300000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (5839/300000:ℚ))).hi:ℝ)≤
      (((37582089/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell2Weight19Corner0 : MinorBoxPowers := ⟨⟨(8791689191158,8793144553450),(8791689191158,8793144553450)⟩,⟨(8791689191158,8793144553450),(8791689191158,8793144553450)⟩,⟨(25343913185290,25374264241173),(25343913185290,25374264241173)⟩,⟨(9120761986616,9123781909510),(9120761986616,9123781909510)⟩,⟨(115314726416462,115384227490923),(115464718191325,115534346674867)⟩⟩
private theorem minor310Cell2Weight19Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (10046507/156250000 : ℝ)≤minorWeight p (287839/300000 : ℝ) (287839/300000 : ℝ) (404639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (287839/300000:ℚ))
    (RatInterval.point_contains (287839/300000:ℚ)) (RatInterval.point_contains (404639/300000:ℚ))
  have h0 : (((10046507/156250000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight19Corner0.range
    (RatInterval.point (287839/300000:ℚ)) (RatInterval.point (287839/300000:ℚ))
    (RatInterval.point (404639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight19Corner1 : MinorBoxPowers := ⟨⟨(8791689191158,8793144553450),(8791689191158,8793144553450)⟩,⟨(25343913185290,25374264241173),(25343913185290,25374264241173)⟩,⟨(25343913185290,25374264241173),(25343913185290,25374264241173)⟩,⟨(13306632170969,13320362734260),(13306632170969,13320362734260)⟩,⟨(199334227764193,199481270700828),(199683945978227,199831333209721)⟩⟩
private theorem minor310Cell2Weight19Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (10046507/156250000 : ℝ)≤minorWeight p (287839/300000 : ℝ) (404639/300000 : ℝ) (404639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (287839/300000:ℚ))
    (RatInterval.point_contains (404639/300000:ℚ)) (RatInterval.point_contains (404639/300000:ℚ))
  have h0 : (((10046507/156250000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight19Corner1.range
    (RatInterval.point (287839/300000:ℚ)) (RatInterval.point (404639/300000:ℚ))
    (RatInterval.point (404639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight19Corner2 : MinorBoxPowers := ⟨⟨(25343913185290,25374264241173),(25343913185290,25374264241173)⟩,⟨(8791689191158,8793144553450),(8791689191158,8793144553450)⟩,⟨(25343913185290,25374264241173),(25343913185290,25374264241173)⟩,⟨(13306632170969,13320362734260),(13306632170969,13320362734260)⟩,⟨(199334227764193,199481270700828),(199683945978227,199831333209721)⟩⟩
private theorem minor310Cell2Weight19Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (10046507/156250000 : ℝ)≤minorWeight p (404639/300000 : ℝ) (287839/300000 : ℝ) (404639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (404639/300000:ℚ))
    (RatInterval.point_contains (287839/300000:ℚ)) (RatInterval.point_contains (404639/300000:ℚ))
  have h0 : (((10046507/156250000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight19Corner2.range
    (RatInterval.point (404639/300000:ℚ)) (RatInterval.point (287839/300000:ℚ))
    (RatInterval.point (404639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight19Corner3 : MinorBoxPowers := ⟨⟨(25343913185290,25374264241173),(25343913185290,25374264241173)⟩,⟨(25343913185290,25374264241173),(25343913185290,25374264241173)⟩,⟨(25343913185290,25374264241173),(25343913185290,25374264241173)⟩,⟨(19407134178532,19453644731940),(19407134178532,19453644731940)⟩,⟨(300974327495412,301226931439466),(301579476713992,301832737950491)⟩⟩
private theorem minor310Cell2Weight19Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (10046507/156250000 : ℝ)≤minorWeight p (404639/300000 : ℝ) (404639/300000 : ℝ) (404639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (404639/300000:ℚ))
    (RatInterval.point_contains (404639/300000:ℚ)) (RatInterval.point_contains (404639/300000:ℚ))
  have h0 : (((10046507/156250000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight19Corner3.range
    (RatInterval.point (404639/300000:ℚ)) (RatInterval.point (404639/300000:ℚ))
    (RatInterval.point (404639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight19 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(287839/300000:ℚ), (404639/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(287839/300000:ℚ), (404639/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(287839/300000:ℚ), (404639/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (10046507/156250000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(287839/300000:ℚ), (404639/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight19Corner0Sound p hp) (minor310Cell2Weight19Corner1Sound p hp) (minor310Cell2Weight19Corner2Sound p hp) (minor310Cell2Weight19Corner3Sound p hp)


private def minor310Cell2Weight20Corner0 : MinorBoxPowers := ⟨⟨(4162375403323,4167067401361),(4162375403323,4167067401361)⟩,⟨(7845724831112,7848171871852),(7845724831112,7848171871852)⟩,⟨(12520379906527,12524002359094),(12520379906527,12524002359094)⟩,⟨(6703940560782,6713590795082),(6703940560782,6713590795082)⟩,⟨(45077998445896,45094728523989),(45111194588973,45127945173729)⟩⟩
private theorem minor310Cell2Weight20Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (327528787/2500000000 : ℝ)≤minorWeight p (226361/300000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (226361/300000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((327528787/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight20Corner0.range
    (RatInterval.point (226361/300000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight20Corner1 : MinorBoxPowers := ⟨⟨(4162375403323,4167067401361),(4162375403323,4167067401361)⟩,⟨(12520379906527,12524002359094),(12520379906527,12524002359094)⟩,⟨(12520379906527,12524002359094),(12520379906527,12524002359094)⟩,⟨(7923312051254,7929949200785),(7923312051254,7929949200785)⟩,⟨(60409727115928,60436507209364),(60451173422277,60477982110571)⟩⟩
private theorem minor310Cell2Weight20Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (327528787/2500000000 : ℝ)≤minorWeight p (226361/300000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (226361/300000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((327528787/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight20Corner1.range
    (RatInterval.point (226361/300000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight20Corner2 : MinorBoxPowers := ⟨⟨(8172348194282,8174468540384),(8172348194282,8174468540384)⟩,⟨(7845724831112,7848171871852),(7845724831112,7848171871852)⟩,⟨(12520379906527,12524002359094),(12520379906527,12524002359094)⟩,⟨(8531567275231,8536442463877),(8531567275231,8536442463877)⟩,⟨(58120048289327,58145259706987),(58148042598912,58173273063115)⟩⟩
private theorem minor310Cell2Weight20Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (327528787/2500000000 : ℝ)≤minorWeight p (281161/300000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (281161/300000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((327528787/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight20Corner2.range
    (RatInterval.point (281161/300000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight20Corner3 : MinorBoxPowers := ⟨⟨(8172348194282,8174468540384),(8172348194282,8174468540384)⟩,⟨(12520379906527,12524002359094),(12520379906527,12524002359094)⟩,⟨(12520379906527,12524002359094),(12520379906527,12524002359094)⟩,⟨(10083062426673,10083363537467),(10083062426673,10083363537467)⟩,⟨(74970003393501,75007229367296),(75005484368353,75042736709818)⟩⟩
private theorem minor310Cell2Weight20Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (327528787/2500000000 : ℝ)≤minorWeight p (281161/300000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (281161/300000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((327528787/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight20Corner3.range
    (RatInterval.point (281161/300000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight20 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(226361/300000:ℚ), (281161/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (327528787/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight20Corner0Sound p hp) (minor310Cell2Weight20Corner1Sound p hp) (minor310Cell2Weight20Corner2Sound p hp) (minor310Cell2Weight20Corner3Sound p hp)


private def minor310Cell2Weight21Corner0 : MinorBoxPowers := ⟨⟨(7845724831112,7848171871852),(7845724831112,7848171871852)⟩,⟨(7845724831112,7848171871852),(7845724831112,7848171871852)⟩,⟨(8172348194282,8174468540384),(8172348194282,8174468540384)⟩,⟨(8408126046875,8413371766306),(8408126046875,8413371766306)⟩,⟨(43046842140646,43062329128679),(43068079173159,43083579038138)⟩⟩
private theorem minor310Cell2Weight21Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1564200761/10000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (281161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (281161/300000:ℚ))
  have h0 : (((1564200761/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (281161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight21Corner1 : MinorBoxPowers := ⟨⟨(7845724831112,7848171871852),(7845724831112,7848171871852)⟩,⟨(12520379906527,12524002359094),(12520379906527,12524002359094)⟩,⟨(8172348194282,8174468540384),(8172348194282,8174468540384)⟩,⟨(9937469736142,9937693962967),(9937469736142,9937693962967)⟩,⟨(58120048289327,58145259706987),(58148042598912,58173273063115)⟩⟩
private theorem minor310Cell2Weight21Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1564200761/10000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (281161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (281161/300000:ℚ))
  have h0 : (((1564200761/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (281161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight21Corner2 : MinorBoxPowers := ⟨⟨(12520379906527,12524002359094),(12520379906527,12524002359094)⟩,⟨(7845724831112,7848171871852),(7845724831112,7848171871852)⟩,⟨(8172348194282,8174468540384),(8172348194282,8174468540384)⟩,⟨(9937469736142,9937693962967),(9937469736142,9937693962967)⟩,⟨(58120048289327,58145259706987),(58148042598912,58173273063115)⟩⟩
private theorem minor310Cell2Weight21Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1564200761/10000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (281161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (281161/300000:ℚ))
  have h0 : (((1564200761/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (281161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight21Corner3 : MinorBoxPowers := ⟨⟨(12520379906527,12524002359094),(12520379906527,12524002359094)⟩,⟨(12520379906527,12524002359094),(12520379906527,12524002359094)⟩,⟨(8172348194282,8174468540384),(8172348194282,8174468540384)⟩,⟨(11738190590493,11744983865157),(11738190590493,11744983865157)⟩,⟨(74970003393501,75007229367296),(75005484368353,75042736709818)⟩⟩
private theorem minor310Cell2Weight21Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1564200761/10000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (281161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (281161/300000:ℚ))
  have h0 : (((1564200761/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (281161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight21 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(226361/300000:ℚ), (281161/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1564200761/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(226361/300000:ℚ), (281161/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight21Corner0Sound p hp) (minor310Cell2Weight21Corner1Sound p hp) (minor310Cell2Weight21Corner2Sound p hp) (minor310Cell2Weight21Corner3Sound p hp)


private theorem minor310Cell2Weight22First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (96139/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (96139/300000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (96139/300000 : ℝ)
  have h2 : (⟨(96139/300000:ℚ), (96139/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (96139/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (58208860047/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (96139/300000:ℚ) (289722491915,291044300235)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(67665879634343/10000000000000:ℚ), (33916296489581/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67665879634343,67832592979162)) (right:=powerIntervalFromScaled (37/20:ℚ) (67665879634343,67832592979162)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(67665879634343/10000000000000:ℚ), (68123637279397/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(18743448658713/2500000000000:ℚ), (7575348465469/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(57944498383/2000000000000:ℚ), (58208860047/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (96139/300000:ℚ) (289722491915,291044300235)) (right:=powerIntervalFromScaled (96139/300000:ℚ) (289722491915,291044300235)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(595089998393/5000000000000:ℚ), (1196774162567/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14755404094457/2000000000000:ℚ), (4660206541119/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14755404094457/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight22Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((96139/300000 : ℝ)^p+(37/20 : ℝ)^p) (96139/300000 : ℝ) := by
  let v0 : ℝ := (96139/300000 : ℝ)
  have h0 : (⟨(96139/300000:ℚ), (96139/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (96139/300000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(57944498383/2000000000000:ℚ), (58208860047/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (96139/300000:ℚ) (289722491915,291044300235)) (right:=powerIntervalFromScaled (96139/300000:ℚ) (289722491915,291044300235)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(67665879634343/10000000000000:ℚ), (33916296489581/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67665879634343,67832592979162)) (right:=powerIntervalFromScaled (37/20:ℚ) (67665879634343,67832592979162)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(33977801063129/5000000000000:ℚ), (68123637279397/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(75294807155893/10000000000000:ℚ), (7575348465469/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(595089998393/5000000000000:ℚ), (1196774162567/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(37049016496663/5000000000000:ℚ), (4660206541119/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (37049016496663/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell2Weight22Data : MinorBoxPowers := ⟨⟨(289722491915,291044300235),(289722491915,291044300235)⟩,⟨(289722491915,291044300235),(289722491915,291044300235)⟩,⟨(67665879634343,67832592979162),(67665879634343,67832592979162)⟩,⟨(795886321780,803165072955),(795886321780,803165072955)⟩,⟨(251062924037267,251262410834715),(252109412735363,252309989662201)⟩⟩

private theorem minor310Cell2Weight22 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (96139/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (96139/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(31990589/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (96139/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (96139/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight22First p hp y hy)
  have boundY : minorWeight p (96139/300000 : ℝ) y (37/20 : ℝ)≤minorWeight p (96139/300000 : ℝ) (96139/300000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (96139/300000 : ℝ) y,minorWeight_swap p (96139/300000 : ℝ) (96139/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(96139/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell2Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (96139/300000:ℚ)) (RatInterval.point_contains (96139/300000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell2Weight22Data.range (RatInterval.point (96139/300000:ℚ)) (RatInterval.point (96139/300000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((31990589/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell2Weight23First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (96139/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (96139/300000 : ℝ)
  have h2 : (⟨(96139/300000:ℚ), (96139/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (96139/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(67665879634343/10000000000000:ℚ), (54140029938687/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67665879634343,67832592979162)) (right:=powerIntervalFromScaled (43/20:ℚ) (107949027310436,108280059877374)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(67665879634343/10000000000000:ℚ), (52871122987/4882812500:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(18743448658713/2500000000000:ℚ), (120407426583643/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(57944498383/2000000000000:ℚ), (58208860047/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (96139/300000:ℚ) (289722491915,291044300235)) (right:=powerIntervalFromScaled (96139/300000:ℚ) (289722491915,291044300235)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(595089998393/5000000000000:ℚ), (1196774162567/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14755404094457/2000000000000:ℚ), (119217246586857/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14755404094457/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight23Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((96139/300000 : ℝ)^p+(0 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (96139/300000 : ℝ)
  have h0 : (⟨(96139/300000:ℚ), (96139/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (96139/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(57944498383/2000000000000:ℚ), (58208860047/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (96139/300000:ℚ) (289722491915,291044300235)) (right:=powerIntervalFromScaled (96139/300000:ℚ) (289722491915,291044300235)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(57944498383/2000000000000:ℚ), (291044300237/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(321012521041/10000000000000:ℚ), (40455157733/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(67665879634343/10000000000000:ℚ), (33916296489581/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67665879634343,67832592979162)) (right:=powerIntervalFromScaled (37/20:ℚ) (67665879634343,67832592979162)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(277971433537881/10000000000000:ℚ), (55785524466063/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-139303304904637/5000000000000:ℚ), (-277647792276017/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-277647792276017/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell2Weight23Data : MinorBoxPowers := ⟨⟨(289722491915,291044300235),(289722491915,291044300235)⟩,⟨(67665879634343,67832592979162),(67665879634343,67832592979162)⟩,⟨(0,2),(0,2)⟩,⟨(5591398974219,5603103981981),(5591398974219,5603103981981)⟩,⟨(249276755324164,249474383954156),(250312081442388,250510786748308)⟩⟩

private theorem minor310Cell2Weight23 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (96139/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (96139/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(224774427/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (96139/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight23First p hp y hy)
  have boundY : minorWeight p (96139/300000 : ℝ) y (0 : ℝ)≤minorWeight p (96139/300000 : ℝ) (37/20 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (96139/300000 : ℝ) y,minorWeight_swap p (96139/300000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(96139/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell2Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (96139/300000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell2Weight23Data.range (RatInterval.point (96139/300000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((224774427/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell2Weight24Corner0 : MinorBoxPowers := ⟨⟨(7528076599884,7530824612367),(7528076599884,7530824612367)⟩,⟨(7528076599884,7530824612367),(7528076599884,7530824612367)⟩,⟨(28169872365410,28207445192124),(28169872365410,28207445192124)⟩,⟨(8163415037822,8169375992275),(8163415037822,8169375992275)⟩,⟨(116664669540117,116735319035686),(116859815973594,116930631803545)⟩⟩
private theorem minor310Cell2Weight24Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (290219381/5000000000 : ℝ)≤minorWeight p (273839/300000 : ℝ) (273839/300000 : ℝ) (418639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (273839/300000:ℚ))
    (RatInterval.point_contains (273839/300000:ℚ)) (RatInterval.point_contains (418639/300000:ℚ))
  have h0 : (((290219381/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight24Corner0.range
    (RatInterval.point (273839/300000:ℚ)) (RatInterval.point (273839/300000:ℚ))
    (RatInterval.point (418639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight24Corner1 : MinorBoxPowers := ⟨⟨(7528076599884,7530824612367),(7528076599884,7530824612367)⟩,⟨(28169872365410,28207445192124),(28169872365410,28207445192124)⟩,⟨(28169872365410,28207445192124),(28169872365410,28207445192124)⟩,⟨(13075023026864,13087684958514),(13075023026864,13087684958514)⟩,⟨(224628278122339,224800597486462),(225088238694687,225261024457235)⟩⟩
private theorem minor310Cell2Weight24Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (290219381/5000000000 : ℝ)≤minorWeight p (273839/300000 : ℝ) (418639/300000 : ℝ) (418639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (273839/300000:ℚ))
    (RatInterval.point_contains (418639/300000:ℚ)) (RatInterval.point_contains (418639/300000:ℚ))
  have h0 : (((290219381/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight24Corner1.range
    (RatInterval.point (273839/300000:ℚ)) (RatInterval.point (418639/300000:ℚ))
    (RatInterval.point (418639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight24Corner2 : MinorBoxPowers := ⟨⟨(28169872365410,28207445192124),(28169872365410,28207445192124)⟩,⟨(7528076599884,7530824612367),(7528076599884,7530824612367)⟩,⟨(28169872365410,28207445192124),(28169872365410,28207445192124)⟩,⟨(13075023026864,13087684958514),(13075023026864,13087684958514)⟩,⟨(224628278122339,224800597486462),(225088238694687,225261024457235)⟩⟩
private theorem minor310Cell2Weight24Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (290219381/5000000000 : ℝ)≤minorWeight p (418639/300000 : ℝ) (273839/300000 : ℝ) (418639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (418639/300000:ℚ))
    (RatInterval.point_contains (273839/300000:ℚ)) (RatInterval.point_contains (418639/300000:ℚ))
  have h0 : (((290219381/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight24Corner2.range
    (RatInterval.point (418639/300000:ℚ)) (RatInterval.point (273839/300000:ℚ))
    (RatInterval.point (418639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight24Corner3 : MinorBoxPowers := ⟨⟨(28169872365410,28207445192124),(28169872365410,28207445192124)⟩,⟨(28169872365410,28207445192124),(28169872365410,28207445192124)⟩,⟨(28169872365410,28207445192124),(28169872365410,28207445192124)⟩,⟨(20926473125333,20982333591967),(20926473125333,20982333591967)⟩,⟨(359401529586113,359718897077499),(360206392381795,360524669337465)⟩⟩
private theorem minor310Cell2Weight24Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (290219381/5000000000 : ℝ)≤minorWeight p (418639/300000 : ℝ) (418639/300000 : ℝ) (418639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (418639/300000:ℚ))
    (RatInterval.point_contains (418639/300000:ℚ)) (RatInterval.point_contains (418639/300000:ℚ))
  have h0 : (((290219381/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight24Corner3.range
    (RatInterval.point (418639/300000:ℚ)) (RatInterval.point (418639/300000:ℚ))
    (RatInterval.point (418639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight24 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(273839/300000:ℚ), (418639/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(273839/300000:ℚ), (418639/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(273839/300000:ℚ), (418639/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (290219381/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(273839/300000:ℚ), (418639/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight24Corner0Sound p hp) (minor310Cell2Weight24Corner1Sound p hp) (minor310Cell2Weight24Corner2Sound p hp) (minor310Cell2Weight24Corner3Sound p hp)


private def minor310Cell2Weight25Corner0 : MinorBoxPowers := ⟨⟨(3882874051653,3887598305896),(3882874051653,3887598305896)⟩,⟨(7456530745141,7459344197713),(7456530745141,7459344197713)⟩,⟨(13071383470960,13075890094516),(13071383470960,13075890094516)⟩,⟨(6421664693457,6431903800283),(6421664693457,6431903800283)⟩,⟨(44715597420517,44732104021210),(44752630440044,44769159844313)⟩⟩
private theorem minor310Cell2Weight25Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (154824487/1250000000 : ℝ)≤minorWeight p (73787/100000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (73787/100000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((154824487/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight25Corner0.range
    (RatInterval.point (73787/100000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight25Corner1 : MinorBoxPowers := ⟨⟨(3882874051653,3887598305896),(3882874051653,3887598305896)⟩,⟨(13071383470960,13075890094516),(13071383470960,13075890094516)⟩,⟨(13071383470960,13075890094516),(13071383470960,13075890094516)⟩,⟨(7848955423957,7855796725316),(7848955423957,7855796725316)⟩,⟨(63292358304284,63321143650726),(63340964394334,63369783834562)⟩⟩
private theorem minor310Cell2Weight25Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (154824487/1250000000 : ℝ)≤minorWeight p (73787/100000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (73787/100000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((154824487/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight25Corner1.range
    (RatInterval.point (73787/100000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight25Corner2 : MinorBoxPowers := ⟨⟨(8633171324561,8634802384318),(8633171324561,8634802384318)⟩,⟨(7456530745141,7459344197713),(7456530745141,7459344197713)⟩,⟨(13071383470960,13075890094516),(13071383470960,13075890094516)⟩,⟨(8543700340712,8548538762564),(8543700340712,8548538762564)⟩,⟨(60263817315123,60290496797516),(60294865261397,60321566145387)⟩⟩
private theorem minor310Cell2Weight25Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (154824487/1250000000 : ℝ)≤minorWeight p (95387/100000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (95387/100000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((154824487/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight25Corner2.range
    (RatInterval.point (95387/100000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight25Corner3 : MinorBoxPowers := ⟨⟨(8633171324561,8634802384318),(8633171324561,8634802384318)⟩,⟨(13071383470960,13075890094516),(13071383470960,13075890094516)⟩,⟨(13071383470960,13075890094516),(13071383470960,13075890094516)⟩,⟨(10441011697689,10442638526151),(10441011697689,10442638526151)⟩,⟨(80984343571906,81026096711872),(81025948161780,81067733012132)⟩⟩
private theorem minor310Cell2Weight25Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (154824487/1250000000 : ℝ)≤minorWeight p (95387/100000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (95387/100000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((154824487/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight25Corner3.range
    (RatInterval.point (95387/100000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight25 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(73787/100000:ℚ), (95387/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (154824487/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight25Corner0Sound p hp) (minor310Cell2Weight25Corner1Sound p hp) (minor310Cell2Weight25Corner2Sound p hp) (minor310Cell2Weight25Corner3Sound p hp)


private def minor310Cell2Weight26Corner0 : MinorBoxPowers := ⟨⟨(7456530745141,7459344197713),(7456530745141,7459344197713)⟩,⟨(7456530745141,7459344197713),(7456530745141,7459344197713)⟩,⟨(8633171324561,8634802384318),(8633171324561,8634802384318)⟩,⟨(8107893893407,8114013489550),(8107893893407,8114013489550)⟩,⟨(42089815946655,42104725348634),(42111591661625,42126514146523)⟩⟩
private theorem minor310Cell2Weight26Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1493100671/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (95387/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (95387/100000:ℚ))
  have h0 : (((1493100671/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (95387/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight26Corner1 : MinorBoxPowers := ⟨⟨(7456530745141,7459344197713),(7456530745141,7459344197713)⟩,⟨(13071383470960,13075890094516),(13071383470960,13075890094516)⟩,⟨(8633171324561,8634802384318),(8633171324561,8634802384318)⟩,⟨(9909968954992,9910291350684),(9909968954992,9910291350684)⟩,⟨(60263817315123,60290496797516),(60294865261397,60321566145387)⟩⟩
private theorem minor310Cell2Weight26Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1493100671/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (95387/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (95387/100000:ℚ))
  have h0 : (((1493100671/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (95387/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight26Corner2 : MinorBoxPowers := ⟨⟨(13071383470960,13075890094516),(13071383470960,13075890094516)⟩,⟨(7456530745141,7459344197713),(7456530745141,7459344197713)⟩,⟨(8633171324561,8634802384318),(8633171324561,8634802384318)⟩,⟨(9909968954992,9910291350684),(9909968954992,9910291350684)⟩,⟨(60263817315123,60290496797516),(60294865261397,60321566145387)⟩⟩
private theorem minor310Cell2Weight26Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1493100671/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (95387/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (95387/100000:ℚ))
  have h0 : (((1493100671/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (95387/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight26Corner3 : MinorBoxPowers := ⟨⟨(13071383470960,13075890094516),(13071383470960,13075890094516)⟩,⟨(13071383470960,13075890094516),(13071383470960,13075890094516)⟩,⟨(8633171324561,8634802384318),(8633171324561,8634802384318)⟩,⟨(12104228663400,12112576456974),(12104228663400,12112576456974)⟩,⟨(80984343571906,81026096711872),(81025948161780,81067733012132)⟩⟩
private theorem minor310Cell2Weight26Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1493100671/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (95387/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (95387/100000:ℚ))
  have h0 : (((1493100671/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (95387/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight26 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(73787/100000:ℚ), (95387/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1493100671/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(73787/100000:ℚ), (95387/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight26Corner0Sound p hp) (minor310Cell2Weight26Corner1Sound p hp) (minor310Cell2Weight26Corner2Sound p hp) (minor310Cell2Weight26Corner3Sound p hp)


private theorem minor310Cell2Weight27First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (35213/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (35213/100000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (35213/100000 : ℝ)
  have h2 : (⟨(35213/100000:ℚ), (35213/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35213/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (390079392011/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (35213/100000:ℚ) (388454197942,390079392011)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(32156729928649/5000000000000:ℚ), (64467697498909/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64313459857298,64467697498909)) (right:=powerIntervalFromScaled (91/50:ℚ) (64313459857298,64467697498909)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(32156729928649/5000000000000:ℚ), (1621444422273/250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(35629656760943/5000000000000:ℚ), (4507615493919/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(194227098971/5000000000000:ℚ), (390079392011/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35213/100000:ℚ) (388454197942,390079392011)) (right:=powerIntervalFromScaled (35213/100000:ℚ) (388454197942,390079392011)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(319153969029/2000000000000:ℚ), (32080129199/200000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(4353456691371/625000000000:ℚ), (70526078057559/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (4353456691371/625000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight27Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((35213/100000 : ℝ)^p+(91/50 : ℝ)^p) (35213/100000 : ℝ) := by
  let v0 : ℝ := (35213/100000 : ℝ)
  have h0 : (⟨(35213/100000:ℚ), (35213/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35213/100000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(194227098971/5000000000000:ℚ), (390079392011/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35213/100000:ℚ) (388454197942,390079392011)) (right:=powerIntervalFromScaled (35213/100000:ℚ) (388454197942,390079392011)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(32156729928649/5000000000000:ℚ), (64467697498909/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64313459857298,64467697498909)) (right:=powerIntervalFromScaled (91/50:ℚ) (64313459857298,64467697498909)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1617547851381/250000000000:ℚ), (1621444422273/250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14337944154641/2000000000000:ℚ), (4507615493919/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(319153969029/2000000000000:ℚ), (32080129199/200000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(14017142862651/2000000000000:ℚ), (70526078057559/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (14017142862651/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell2Weight27Data : MinorBoxPowers := ⟨⟨(388454197942,390079392011),(388454197942,390079392011)⟩,⟨(388454197942,390079392011),(388454197942,390079392011)⟩,⟨(64313459857298,64467697498909),(64313459857298,64467697498909)⟩,⟨(981448535743,989677979398),(981448535743,989677979398)⟩,⟨(231891157305379,232070868026839),(232833540844824,233014214771020)⟩⟩

private theorem minor310Cell2Weight27 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (35213/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (35213/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(42678557/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (35213/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (35213/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight27First p hp y hy)
  have boundY : minorWeight p (35213/100000 : ℝ) y (91/50 : ℝ)≤minorWeight p (35213/100000 : ℝ) (35213/100000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (35213/100000 : ℝ) y,minorWeight_swap p (35213/100000 : ℝ) (35213/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(35213/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell2Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (35213/100000:ℚ)) (RatInterval.point_contains (35213/100000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell2Weight27Data.range (RatInterval.point (35213/100000:ℚ)) (RatInterval.point (35213/100000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((42678557/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell2Weight28First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (35213/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (35213/100000 : ℝ)
  have h2 : (⟨(35213/100000:ℚ), (35213/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35213/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(32156729928649/5000000000000:ℚ), (113051572635333/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64313459857298,64467697498909)) (right:=powerIntervalFromScaled (109/50:ℚ) (112699705745846,113051572635333)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(32156729928649/5000000000000:ℚ), (22610314527067/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(35629656760943/5000000000000:ℚ), (125713348770493/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(194227098971/5000000000000:ℚ), (390079392011/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35213/100000:ℚ) (388454197942,390079392011)) (right:=powerIntervalFromScaled (35213/100000:ℚ) (388454197942,390079392011)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(319153969029/2000000000000:ℚ), (32080129199/200000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(4353456691371/625000000000:ℚ), (31029394731337/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (4353456691371/625000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight28Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((35213/100000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (35213/100000 : ℝ)
  have h0 : (⟨(35213/100000:ℚ), (35213/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35213/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(194227098971/5000000000000:ℚ), (390079392011/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35213/100000:ℚ) (388454197942,390079392011)) (right:=powerIntervalFromScaled (35213/100000:ℚ) (388454197942,390079392011)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(194227098971/5000000000000:ℚ), (390079392013/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(430407251319/10000000000000:ℚ), (433768283919/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(32156729928649/5000000000000:ℚ), (64467697498909/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64313459857298,64467697498909)) (right:=powerIntervalFromScaled (91/50:ℚ) (64313459857298,64467697498909)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(13209984654689/500000000000:ℚ), (132545586057757/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-52932152972839/2000000000000:ℚ), (-263765924809861/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-263765924809861/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell2Weight28Data : MinorBoxPowers := ⟨⟨(388454197942,390079392011),(388454197942,390079392011)⟩,⟨(64313459857298,64467697498909),(64313459857298,64467697498909)⟩,⟨(0,2),(0,2)⟩,⟨(6097238021261,6108098775071),(6097238021261,6108098775071)⟩,⟨(229573317377277,229750663075251),(230502193885200,230680486678642)⟩⟩

private theorem minor310Cell2Weight28 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (35213/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (35213/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(266063097/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (35213/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight28First p hp y hy)
  have boundY : minorWeight p (35213/100000 : ℝ) y (0 : ℝ)≤minorWeight p (35213/100000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (35213/100000 : ℝ) y,minorWeight_swap p (35213/100000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(35213/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell2Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (35213/100000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell2Weight28Data.range (RatInterval.point (35213/100000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((266063097/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell2Weight29Corner0 : MinorBoxPowers := ⟨⟨(6393792670897,6397469397978),(6393792670897,6397469397978)⟩,⟨(6393792670897,6397469397978),(6393792670897,6397469397978)⟩,⟨(31202235513578,31247964187940),(31202235513578,31247964187940)⟩,⟨(7264149492031,7272506339297),(7264149492031,7272506339297)⟩,⟨(120144975032129,120218602949870),(120388383667809,120462220831830)⟩⟩
private theorem minor310Cell2Weight29Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (250594199/5000000000 : ℝ)≤minorWeight p (86613/100000 : ℝ) (86613/100000 : ℝ) (144213/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (86613/100000:ℚ))
    (RatInterval.point_contains (86613/100000:ℚ)) (RatInterval.point_contains (144213/100000:ℚ))
  have h0 : (((250594199/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight29Corner0.range
    (RatInterval.point (86613/100000:ℚ)) (RatInterval.point (86613/100000:ℚ))
    (RatInterval.point (144213/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight29Corner1 : MinorBoxPowers := ⟨⟨(6393792670897,6397469397978),(6393792670897,6397469397978)⟩,⟨(31202235513578,31247964187940),(31202235513578,31247964187940)⟩,⟨(31202235513578,31247964187940),(31202235513578,31247964187940)⟩,⟨(12794371064686,12805758048530),(12794371064686,12805758048530)⟩,⟨(254486138949576,254689195690382),(255076996665843,255280670743956)⟩⟩
private theorem minor310Cell2Weight29Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (250594199/5000000000 : ℝ)≤minorWeight p (86613/100000 : ℝ) (144213/100000 : ℝ) (144213/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (86613/100000:ℚ))
    (RatInterval.point_contains (144213/100000:ℚ)) (RatInterval.point_contains (144213/100000:ℚ))
  have h0 : (((250594199/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight29Corner1.range
    (RatInterval.point (86613/100000:ℚ)) (RatInterval.point (144213/100000:ℚ))
    (RatInterval.point (144213/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight29Corner2 : MinorBoxPowers := ⟨⟨(31202235513578,31247964187940),(31202235513578,31247964187940)⟩,⟨(6393792670897,6397469397978),(6393792670897,6397469397978)⟩,⟨(31202235513578,31247964187940),(31202235513578,31247964187940)⟩,⟨(12794371064686,12805758048530),(12794371064686,12805758048530)⟩,⟨(254486138949576,254689195690382),(255076996665843,255280670743956)⟩⟩
private theorem minor310Cell2Weight29Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (250594199/5000000000 : ℝ)≤minorWeight p (144213/100000 : ℝ) (86613/100000 : ℝ) (144213/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (144213/100000:ℚ))
    (RatInterval.point_contains (86613/100000:ℚ)) (RatInterval.point_contains (144213/100000:ℚ))
  have h0 : (((250594199/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight29Corner2.range
    (RatInterval.point (144213/100000:ℚ)) (RatInterval.point (86613/100000:ℚ))
    (RatInterval.point (144213/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight29Corner3 : MinorBoxPowers := ⟨⟨(31202235513578,31247964187940),(31202235513578,31247964187940)⟩,⟨(31202235513578,31247964187940),(31202235513578,31247964187940)⟩,⟨(31202235513578,31247964187940),(31202235513578,31247964187940)⟩,⟨(22508874286763,22574898737607),(22508874286763,22574898737607)⟩,⟨(426673432810279,427068260906157),(427723388171822,428119447150224)⟩⟩
private theorem minor310Cell2Weight29Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (250594199/5000000000 : ℝ)≤minorWeight p (144213/100000 : ℝ) (144213/100000 : ℝ) (144213/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (144213/100000:ℚ))
    (RatInterval.point_contains (144213/100000:ℚ)) (RatInterval.point_contains (144213/100000:ℚ))
  have h0 : (((250594199/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight29Corner3.range
    (RatInterval.point (144213/100000:ℚ)) (RatInterval.point (144213/100000:ℚ))
    (RatInterval.point (144213/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight29 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(86613/100000:ℚ), (144213/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(86613/100000:ℚ), (144213/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(86613/100000:ℚ), (144213/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (250594199/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(86613/100000:ℚ), (144213/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight29Corner0Sound p hp) (minor310Cell2Weight29Corner1Sound p hp) (minor310Cell2Weight29Corner2Sound p hp) (minor310Cell2Weight29Corner3Sound p hp)


private def minor310Cell2Weight30Corner0 : MinorBoxPowers := ⟨⟨(3616393177083,3621124112263),(3616393177083,3621124112263)⟩,⟨(7080652582113,7083795150651),(7080652582113,7083795150651)⟩,⟨(13638605267616,13644053359926),(13638605267616,13644053359926)⟩,⟨(6145927117963,6156698450853),(6145927117963,6156698450853)⟩,⟨(44484850810068,44501215496073),(44525726266217,44542116070140)⟩⟩
private theorem minor310Cell2Weight30Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (58432707/500000000 : ℝ)≤minorWeight p (216361/300000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (216361/300000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((58432707/500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight30Corner0.range
    (RatInterval.point (216361/300000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight30Corner1 : MinorBoxPowers := ⟨⟨(3616393177083,3621124112263),(3616393177083,3621124112263)⟩,⟨(13638605267616,13644053359926),(13638605267616,13644053359926)⟩,⟨(13638605267616,13644053359926),(13638605267616,13644053359926)⟩,⟨(7769249056473,7776306390900),(7769249056473,7776306390900)⟩,⟨(66392920402166,66423898712789),(66449292371143,66480310888177)⟩⟩
private theorem minor310Cell2Weight30Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (58432707/500000000 : ℝ)≤minorWeight p (216361/300000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (216361/300000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((58432707/500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight30Corner1.range
    (RatInterval.point (216361/300000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight30Corner2 : MinorBoxPowers := ⟨⟨(9111317504760,9112407505697),(9111317504760,9112407505697)⟩,⟨(7080652582113,7083795150651),(7080652582113,7083795150651)⟩,⟨(13638605267616,13644053359926),(13638605267616,13644053359926)⟩,⟨(8550361979833,8555180188656),(8550361979833,8555180188656)⟩,⟨(62603804649188,62632108015343),(62637904188285,62666231379972)⟩⟩
private theorem minor310Cell2Weight30Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (58432707/500000000 : ℝ)≤minorWeight p (291161/300000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (291161/300000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((58432707/500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight30Corner2.range
    (RatInterval.point (291161/300000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight30Corner3 : MinorBoxPowers := ⟨⟨(9111317504760,9112407505697),(9111317504760,9112407505697)⟩,⟨(13638605267616,13644053359926),(13638605267616,13644053359926)⟩,⟨(13638605267616,13644053359926),(13638605267616,13644053359926)⟩,⟨(10805743192948,10808766597667),(10805743192948,10808766597667)⟩,⟨(87385318169432,87432010432557),(87433630730670,87480360723485)⟩⟩
private theorem minor310Cell2Weight30Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (58432707/500000000 : ℝ)≤minorWeight p (291161/300000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (291161/300000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((58432707/500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight30Corner3.range
    (RatInterval.point (291161/300000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight30 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(216361/300000:ℚ), (291161/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (58432707/500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight30Corner0Sound p hp) (minor310Cell2Weight30Corner1Sound p hp) (minor310Cell2Weight30Corner2Sound p hp) (minor310Cell2Weight30Corner3Sound p hp)


private def minor310Cell2Weight31Corner0 : MinorBoxPowers := ⟨⟨(7080652582113,7083795150651),(7080652582113,7083795150651)⟩,⟨(7080652582113,7083795150651),(7080652582113,7083795150651)⟩,⟨(9111317504760,9112407505697),(9111317504760,9112407505697)⟩,⟨(7813658577448,7820595905997),(7813658577448,7820595905997)⟩,⟨(41272241291033,41286661514374),(41294193898880,41308627205280)⟩⟩
private theorem minor310Cell2Weight31Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (713099689/5000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (291161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (291161/300000:ℚ))
  have h0 : (((713099689/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (291161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight31Corner1 : MinorBoxPowers := ⟨⟨(7080652582113,7083795150651),(7080652582113,7083795150651)⟩,⟨(13638605267616,13644053359926),(13638605267616,13644053359926)⟩,⟨(9111317504760,9112407505697),(9111317504760,9112407505697)⟩,⟨(9877477940311,9877915965826),(9877477940311,9877915965826)⟩,⟨(62603804649188,62632108015343),(62637904188285,62666231379972)⟩⟩
private theorem minor310Cell2Weight31Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (713099689/5000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (291161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (291161/300000:ℚ))
  have h0 : (((713099689/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (291161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight31Corner2 : MinorBoxPowers := ⟨⟨(13638605267616,13644053359926),(13638605267616,13644053359926)⟩,⟨(7080652582113,7083795150651),(7080652582113,7083795150651)⟩,⟨(9111317504760,9112407505697),(9111317504760,9112407505697)⟩,⟨(9877477940311,9877915965826),(9877477940311,9877915965826)⟩,⟨(62603804649188,62632108015343),(62637904188285,62666231379972)⟩⟩
private theorem minor310Cell2Weight31Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (713099689/5000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (291161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (291161/300000:ℚ))
  have h0 : (((713099689/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (291161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight31Corner3 : MinorBoxPowers := ⟨⟨(13638605267616,13644053359926),(13638605267616,13644053359926)⟩,⟨(13638605267616,13644053359926),(13638605267616,13644053359926)⟩,⟨(9111317504760,9112407505697),(9111317504760,9112407505697)⟩,⟨(12476443611295,12486413310013),(12476443611295,12486413310013)⟩,⟨(87385318169432,87432010432557),(87433630730670,87480360723485)⟩⟩
private theorem minor310Cell2Weight31Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (713099689/5000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (291161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (291161/300000:ℚ))
  have h0 : (((713099689/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (291161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight31 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(216361/300000:ℚ), (291161/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (713099689/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(216361/300000:ℚ), (291161/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight31Corner0Sound p hp) (minor310Cell2Weight31Corner1Sound p hp) (minor310Cell2Weight31Corner2Sound p hp) (minor310Cell2Weight31Corner3Sound p hp)


private theorem minor310Cell2Weight32First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (115139/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (115139/300000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (115139/300000 : ℝ)
  have h2 : (⟨(115139/300000:ℚ), (115139/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (115139/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (509784380663/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (115139/300000:ℚ) (507835351478,509784380663)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(61075526612437/10000000000000:ℚ), (15304482217013/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61075526612437,61217928868052)) (right:=powerIntervalFromScaled (179/100:ℚ) (61075526612437,61217928868052)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(61075526612437/10000000000000:ℚ), (12345542649743/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3383584174329/500000000000:ℚ), (17160304283143/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(253917675739/5000000000000:ℚ), (509784380663/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (115139/300000:ℚ) (507835351478,509784380663)) (right:=powerIntervalFromScaled (115139/300000:ℚ) (507835351478,509784380663)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2086187623871/10000000000000:ℚ), (2096233373287/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(65575450113293/10000000000000:ℚ), (66555029508701/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (65575450113293/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight32Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((115139/300000 : ℝ)^p+(179/100 : ℝ)^p) (115139/300000 : ℝ) := by
  let v0 : ℝ := (115139/300000 : ℝ)
  have h0 : (⟨(115139/300000:ℚ), (115139/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (115139/300000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(253917675739/5000000000000:ℚ), (509784380663/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (115139/300000:ℚ) (507835351478,509784380663)) (right:=powerIntervalFromScaled (115139/300000:ℚ) (507835351478,509784380663)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(61075526612437/10000000000000:ℚ), (15304482217013/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61075526612437,61217928868052)) (right:=powerIntervalFromScaled (179/100:ℚ) (61075526612437,61217928868052)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12316672392783/2000000000000:ℚ), (12345542649743/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(68234365056017/10000000000000:ℚ), (17160304283143/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2086187623871/10000000000000:ℚ), (2096233373287/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(6613813168273/1000000000000:ℚ), (66555029508701/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (6613813168273/1000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell2Weight32Data : MinorBoxPowers := ⟨⟨(507835351478,509784380663),(507835351478,509784380663)⟩,⟨(507835351478,509784380663),(507835351478,509784380663)⟩,⟨(61075526612437,61217928868052),(61075526612437,61217928868052)⟩,⟨(1188614613635,1197755726421),(1188614613635,1197755726421)⟩,⟨(214240907970310,214402757376717),(215088761815470,215251461240043)⟩⟩

private theorem minor310Cell2Weight32 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (115139/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (115139/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(27953479/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (115139/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (115139/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight32First p hp y hy)
  have boundY : minorWeight p (115139/300000 : ℝ) y (179/100 : ℝ)≤minorWeight p (115139/300000 : ℝ) (115139/300000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (115139/300000 : ℝ) y,minorWeight_swap p (115139/300000 : ℝ) (115139/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(115139/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell2Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (115139/300000:ℚ)) (RatInterval.point_contains (115139/300000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell2Weight32Data.range (RatInterval.point (115139/300000:ℚ)) (RatInterval.point (115139/300000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((27953479/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell2Weight33First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (115139/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (115139/300000 : ℝ)
  have h2 : (⟨(115139/300000:ℚ), (115139/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (115139/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(61075526612437/10000000000000:ℚ), (117963800422809/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61075526612437,61217928868052)) (right:=powerIntervalFromScaled (221/100:ℚ) (117590215592631,117963800422809)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(61075526612437/10000000000000:ℚ), (117963800422811/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3383584174329/500000000000:ℚ), (65587873035083/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(253917675739/5000000000000:ℚ), (509784380663/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (115139/300000:ℚ) (507835351478,509784380663)) (right:=powerIntervalFromScaled (115139/300000:ℚ) (507835351478,509784380663)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2086187623871/10000000000000:ℚ), (2096233373287/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(65575450113293/10000000000000:ℚ), (25817911689259/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (65575450113293/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight33Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((115139/300000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (115139/300000 : ℝ)
  have h0 : (⟨(115139/300000:ℚ), (115139/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (115139/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(253917675739/5000000000000:ℚ), (509784380663/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (115139/300000:ℚ) (507835351478,509784380663)) (right:=powerIntervalFromScaled (115139/300000:ℚ) (507835351478,509784380663)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(253917675739/5000000000000:ℚ), (101956876133/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(562681569437/10000000000000:ℚ), (5668802313/100000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(61075526612437/10000000000000:ℚ), (15304482217013/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61075526612437,61217928868052)) (right:=powerIntervalFromScaled (179/100:ℚ) (61075526612437,61217928868052)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(250898263323891/10000000000000:ℚ), (25172812350543/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-251165441935993/10000000000000:ℚ), (-250331383092591/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-250331383092591/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell2Weight33Data : MinorBoxPowers := ⟨⟨(507835351478,509784380663),(507835351478,509784380663)⟩,⟨(61075526612437,61217928868052),(61075526612437,61217928868052)⟩,⟨(0,2),(0,2)⟩,⟨(6587082505770,6596981805026),(6587082505770,6596981805026)⟩,⟨(211308363890962,211467279670378),(212140272310646,212300019291706)⟩⟩

private theorem minor310Cell2Weight33 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (115139/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (115139/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(312196909/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (115139/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight33First p hp y hy)
  have boundY : minorWeight p (115139/300000 : ℝ) y (0 : ℝ)≤minorWeight p (115139/300000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (115139/300000 : ℝ) y,minorWeight_swap p (115139/300000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(115139/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell2Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (115139/300000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell2Weight33Data.range (RatInterval.point (115139/300000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((312196909/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell2Weight34Corner0 : MinorBoxPowers := ⟨⟨(5381506693184,5385794353359),(5381506693184,5385794353359)⟩,⟨(5381506693184,5385794353359),(5381506693184,5385794353359)⟩,⟨(34448664123292,34503545683615),(34448664123292,34503545683615)⟩,⟨(6422286352928,6432524211109),(6422286352928,6432524211109)⟩,⟨(125798118067140,125876636598372),(126094577620615,126173354377338)⟩⟩
private theorem minor310Cell2Weight34Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (429224587/10000000000 : ℝ)≤minorWeight p (245839/300000 : ℝ) (245839/300000 : ℝ) (446639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (245839/300000:ℚ))
    (RatInterval.point_contains (245839/300000:ℚ)) (RatInterval.point_contains (446639/300000:ℚ))
  have h0 : (((429224587/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight34Corner0.range
    (RatInterval.point (245839/300000:ℚ)) (RatInterval.point (245839/300000:ℚ))
    (RatInterval.point (446639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight34Corner1 : MinorBoxPowers := ⟨⟨(5381506693184,5385794353359),(5381506693184,5385794353359)⟩,⟨(34448664123292,34503545683615),(34448664123292,34503545683615)⟩,⟨(34448664123292,34503545683615),(34448664123292,34503545683615)⟩,⟨(12465001192703,12474920425645),(12465001192703,12474920425645)⟩,⟨(289420337569482,289660450249830),(290166519695537,290407435699991)⟩⟩
private theorem minor310Cell2Weight34Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (429224587/10000000000 : ℝ)≤minorWeight p (245839/300000 : ℝ) (446639/300000 : ℝ) (446639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (245839/300000:ℚ))
    (RatInterval.point_contains (446639/300000:ℚ)) (RatInterval.point_contains (446639/300000:ℚ))
  have h0 : (((429224587/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight34Corner1.range
    (RatInterval.point (245839/300000:ℚ)) (RatInterval.point (446639/300000:ℚ))
    (RatInterval.point (446639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight34Corner2 : MinorBoxPowers := ⟨⟨(34448664123292,34503545683615),(34448664123292,34503545683615)⟩,⟨(5381506693184,5385794353359),(5381506693184,5385794353359)⟩,⟨(34448664123292,34503545683615),(34448664123292,34503545683615)⟩,⟨(12465001192703,12474920425645),(12465001192703,12474920425645)⟩,⟨(289420337569482,289660450249830),(290166519695537,290407435699991)⟩⟩
private theorem minor310Cell2Weight34Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (429224587/10000000000 : ℝ)≤minorWeight p (446639/300000 : ℝ) (245839/300000 : ℝ) (446639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (446639/300000:ℚ))
    (RatInterval.point_contains (245839/300000:ℚ)) (RatInterval.point_contains (446639/300000:ℚ))
  have h0 : (((429224587/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight34Corner2.range
    (RatInterval.point (446639/300000:ℚ)) (RatInterval.point (245839/300000:ℚ))
    (RatInterval.point (446639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight34Corner3 : MinorBoxPowers := ⟨⟨(34448664123292,34503545683615),(34448664123292,34503545683615)⟩,⟨(34448664123292,34503545683615),(34448664123292,34503545683615)⟩,⟨(34448664123292,34503545683615),(34448664123292,34503545683615)⟩,⟨(24154787395252,24231812640236),(24154787395252,24231812640236)⟩,⟨(503776581175545,504263399045246),(505124249890823,505612702925491)⟩⟩
private theorem minor310Cell2Weight34Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (429224587/10000000000 : ℝ)≤minorWeight p (446639/300000 : ℝ) (446639/300000 : ℝ) (446639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (446639/300000:ℚ))
    (RatInterval.point_contains (446639/300000:ℚ)) (RatInterval.point_contains (446639/300000:ℚ))
  have h0 : (((429224587/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight34Corner3.range
    (RatInterval.point (446639/300000:ℚ)) (RatInterval.point (446639/300000:ℚ))
    (RatInterval.point (446639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight34 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(245839/300000:ℚ), (446639/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(245839/300000:ℚ), (446639/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(245839/300000:ℚ), (446639/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (429224587/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(245839/300000:ℚ), (446639/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight34Corner0Sound p hp) (minor310Cell2Weight34Corner1Sound p hp) (minor310Cell2Weight34Corner2Sound p hp) (minor310Cell2Weight34Corner3Sound p hp)


private def minor310Cell2Weight35Corner0 : MinorBoxPowers := ⟨⟨(3362606159444,3367319999546),(3362606159444,3367319999546)⟩,⟨(6717846493203,6721282431452),(6717846493203,6721282431452)⟩,⟨(14222292769522,14228741406012),(14222292769522,14228741406012)⟩,⟨(5876700189675,5887948326089),(5876700189675,5887948326089)⟩,⟨(44383949594746,44400252316741),(44428702510611,44445032708653)⟩⟩
private theorem minor310Cell2Weight35Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1100588347/10000000000 : ℝ)≤minorWeight p (211361/300000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (211361/300000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1100588347/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight35Corner0.range
    (RatInterval.point (211361/300000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight35Corner1 : MinorBoxPowers := ⟨⟨(3362606159444,3367319999546),(3362606159444,3367319999546)⟩,⟨(14222292769522,14228741406012),(14222292769522,14228741406012)⟩,⟨(14222292769522,14228741406012),(14222292769522,14228741406012)⟩,⟨(7684210347963,7691494932746),(7684210347963,7691494932746)⟩,⟨(69720897209182,69754269031274),(69785695351180,69819114171700)⟩⟩
private theorem minor310Cell2Weight35Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1100588347/10000000000 : ℝ)≤minorWeight p (211361/300000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (211361/300000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1100588347/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight35Corner1.range
    (RatInterval.point (211361/300000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight35Corner2 : MinorBoxPowers := ⟨⟨(9607123640926,9607618583839),(9607123640926,9607618583839)⟩,⟨(6717846493203,6721282431452),(6717846493203,6721282431452)⟩,⟨(14222292769522,14228741406012),(14222292769522,14228741406012)⟩,⟨(8551550903075,8556365502458),(8551550903075,8556365502458)⟩,⟨(65148528512719,65178622304752),(65185683412275,65215803529815)⟩⟩
private theorem minor310Cell2Weight35Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1100588347/10000000000 : ℝ)≤minorWeight p (296161/300000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (296161/300000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1100588347/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight35Corner2.range
    (RatInterval.point (296161/300000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight35Corner3 : MinorBoxPowers := ⟨⟨(9607123640926,9607618583839),(9607123640926,9607618583839)⟩,⟨(14222292769522,14228741406012),(14222292769522,14228741406012)⟩,⟨(14222292769522,14228741406012),(14222292769522,14228741406012)⟩,⟨(11177279123403,11181771031302),(11177279123403,11181771031302)⟩,⟨(94191727531622,94243798533527),(94247369109557,94299484594245)⟩⟩
private theorem minor310Cell2Weight35Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1100588347/10000000000 : ℝ)≤minorWeight p (296161/300000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (296161/300000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1100588347/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight35Corner3.range
    (RatInterval.point (296161/300000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight35 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(211361/300000:ℚ), (296161/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1100588347/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight35Corner0Sound p hp) (minor310Cell2Weight35Corner1Sound p hp) (minor310Cell2Weight35Corner2Sound p hp) (minor310Cell2Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell2Weight36Corner0 : MinorBoxPowers := ⟨⟨(6717846493203,6721282431452),(6717846493203,6721282431452)⟩,⟨(6717846493203,6721282431452),(6717846493203,6721282431452)⟩,⟨(9607123640926,9607618583839),(9607123640926,9607618583839)⟩,⟨(7525397813025,7533097725375),(7525397813025,7533097725375)⟩,⟨(40590574040694,40604589452357),(40612354814621,40626383117506)⟩⟩
private theorem minor310Cell2Weight36Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1363194481/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (296161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (296161/300000:ℚ))
  have h0 : (((1363194481/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (296161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight36Corner1 : MinorBoxPowers := ⟨⟨(6717846493203,6721282431452),(6717846493203,6721282431452)⟩,⟨(14222292769522,14228741406012),(14222292769522,14228741406012)⟩,⟨(9607123640926,9607618583839),(9607123640926,9607618583839)⟩,⟨(9840001681382,9840572602493),(9840001681382,9840572602493)⟩,⟨(65148528512719,65178622304752),(65185683412275,65215803529815)⟩⟩
private theorem minor310Cell2Weight36Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1363194481/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (296161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (296161/300000:ℚ))
  have h0 : (((1363194481/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (296161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight36Corner2 : MinorBoxPowers := ⟨⟨(14222292769522,14228741406012),(14222292769522,14228741406012)⟩,⟨(6717846493203,6721282431452),(6717846493203,6721282431452)⟩,⟨(9607123640926,9607618583839),(9607123640926,9607618583839)⟩,⟨(9840001681382,9840572602493),(9840001681382,9840572602493)⟩,⟨(65148528512719,65178622304752),(65185683412275,65215803529815)⟩⟩
private theorem minor310Cell2Weight36Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1363194481/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (296161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (296161/300000:ℚ))
  have h0 : (((1363194481/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (296161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight36Corner3 : MinorBoxPowers := ⟨⟨(14222292769522,14228741406012),(14222292769522,14228741406012)⟩,⟨(14222292769522,14228741406012),(14222292769522,14228741406012)⟩,⟨(9607123640926,9607618583839),(9607123640926,9607618583839)⟩,⟨(12854853697003,12866513571154),(12854853697003,12866513571154)⟩,⟨(94191727531622,94243798533527),(94247369109557,94299484594245)⟩⟩
private theorem minor310Cell2Weight36Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1363194481/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (296161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (296161/300000:ℚ))
  have h0 : (((1363194481/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (296161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight36 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(211361/300000:ℚ), (296161/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1363194481/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(211361/300000:ℚ), (296161/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight36Corner0Sound p hp) (minor310Cell2Weight36Corner1Sound p hp) (minor310Cell2Weight36Corner2Sound p hp) (minor310Cell2Weight36Corner3Sound p hp)


private theorem minor310Cell2Weight37First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (124639/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (124639/300000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (124639/300000 : ℝ)
  have h2 : (⟨(124639/300000:ℚ), (124639/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (124639/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (652228294819/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (124639/300000:ℚ) (649940748383,652228294819)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(57949990828593/10000000000000:ℚ), (58081178817659/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (57949990828593,58081178817659)) (right:=powerIntervalFromScaled (44/25:ℚ) (57949990828593,58081178817659)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(57949990828593/10000000000000:ℚ), (29366703556239/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(64208589838081/10000000000000:ℚ), (16327887177269/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(649940748383/10000000000000:ℚ), (652228294819/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (124639/300000:ℚ) (649940748383,652228294819)) (right:=powerIntervalFromScaled (124639/300000:ℚ) (649940748383,652228294819)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2669956594357/10000000000000:ℚ), (335245343537/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(12305325417957/2000000000000:ℚ), (62641592114719/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (12305325417957/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight37Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((124639/300000 : ℝ)^p+(44/25 : ℝ)^p) (124639/300000 : ℝ) := by
  let v0 : ℝ := (124639/300000 : ℝ)
  have h0 : (⟨(124639/300000:ℚ), (124639/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (124639/300000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(649940748383/10000000000000:ℚ), (652228294819/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (124639/300000:ℚ) (649940748383,652228294819)) (right:=powerIntervalFromScaled (124639/300000:ℚ) (649940748383,652228294819)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(57949990828593/10000000000000:ℚ), (58081178817659/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (57949990828593,58081178817659)) (right:=powerIntervalFromScaled (44/25:ℚ) (57949990828593,58081178817659)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3662495723561/625000000000:ℚ), (29366703556239/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(64928724187289/10000000000000:ℚ), (16327887177269/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2669956594357/10000000000000:ℚ), (335245343537/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(62246761438993/10000000000000:ℚ), (62641592114719/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (62246761438993/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell2Weight37Data : MinorBoxPowers := ⟨⟨(649940748383,652228294819),(649940748383,652228294819)⟩,⟨(649940748383,652228294819),(649940748383,652228294819)⟩,⟨(57949990828593,58081178817659),(57949990828593,58081178817659)⟩,⟨(1417805730899,1427803577755),(1417805730899,1427803577755)⟩,⟨(198044329532103,198190103884601),(198806497184310,198953020860887)⟩⟩

private theorem minor310Cell2Weight37 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (124639/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (124639/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(72095151/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (124639/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (124639/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight37First p hp y hy)
  have boundY : minorWeight p (124639/300000 : ℝ) y (44/25 : ℝ)≤minorWeight p (124639/300000 : ℝ) (124639/300000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (124639/300000 : ℝ) y,minorWeight_swap p (124639/300000 : ℝ) (124639/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(124639/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell2Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (124639/300000:ℚ)) (RatInterval.point_contains (124639/300000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell2Weight37Data.range (RatInterval.point (124639/300000:ℚ)) (RatInterval.point (124639/300000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((72095151/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell2Weight38First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (124639/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (124639/300000 : ℝ)
  have h2 : (⟨(124639/300000:ℚ), (124639/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (124639/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(57949990828593/10000000000000:ℚ), (123018898212199/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (57949990828593,58081178817659)) (right:=powerIntervalFromScaled (56/25:ℚ) (122622690529841,123018898212199)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(57949990828593/10000000000000:ℚ), (123018898212201/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(64208589838081/10000000000000:ℚ), (2137453356437/156250000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(649940748383/10000000000000:ℚ), (652228294819/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (124639/300000:ℚ) (649940748383,652228294819)) (right:=powerIntervalFromScaled (124639/300000:ℚ) (649940748383,652228294819)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2669956594357/10000000000000:ℚ), (335245343537/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(12305325417957/2000000000000:ℚ), (134127058217611/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (12305325417957/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight38Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((124639/300000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (124639/300000 : ℝ)
  have h0 : (⟨(124639/300000:ℚ), (124639/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (124639/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(649940748383/10000000000000:ℚ), (652228294819/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (124639/300000:ℚ) (649940748383,652228294819)) (right:=powerIntervalFromScaled (124639/300000:ℚ) (649940748383,652228294819)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(649940748383/10000000000000:ℚ), (652228294821/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(90016793651/1250000000000:ℚ), (725277863841/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(57949990828593/10000000000000:ℚ), (58081178817659/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (57949990828593,58081178817659)) (right:=powerIntervalFromScaled (44/25:ℚ) (57949990828593,58081178817659)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(11902928116193/500000000000:ℚ), (119414903649107/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-119054836474503/5000000000000:ℚ), (-237333284460019/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-237333284460019/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell2Weight38Data : MinorBoxPowers := ⟨⟨(649940748383,652228294819),(649940748383,652228294819)⟩,⟨(57949990828593,58081178817659),(57949990828593,58081178817659)⟩,⟨(0,2),(0,2)⟩,⟨(7060223515545,7069069783164),(7060223515545,7069069783164)⟩,⟨(194412003543166,194554216768397),(195155740677743,195298681709049)⟩⟩

private theorem minor310Cell2Weight38 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (124639/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (124639/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(181806413/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (124639/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight38First p hp y hy)
  have boundY : minorWeight p (124639/300000 : ℝ) y (0 : ℝ)≤minorWeight p (124639/300000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (124639/300000 : ℝ) y,minorWeight_swap p (124639/300000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(124639/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell2Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (124639/300000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell2Weight38Data.range (RatInterval.point (124639/300000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((181806413/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell2Weight39Corner0 : MinorBoxPowers := ⟨⟨(4483932098816,4488557224813),(4483932098816,4488557224813)⟩,⟨(4483932098816,4488557224813),(4483932098816,4488557224813)⟩,⟨(37916846519142,37981942189425),(37916846519142,37981942189425)⟩,⟨(5637117587697,5648752833371),(5637117587697,5648752833371)⟩,⟨(133708175836478,133793642066768),(134064195422774,134149977125300)⟩⟩
private theorem minor310Cell2Weight39Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (364950683/10000000000 : ℝ)≤minorWeight p (231839/300000 : ℝ) (231839/300000 : ℝ) (460639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (231839/300000:ℚ))
    (RatInterval.point_contains (231839/300000:ℚ)) (RatInterval.point_contains (460639/300000:ℚ))
  have h0 : (((364950683/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight39Corner0.range
    (RatInterval.point (231839/300000:ℚ)) (RatInterval.point (231839/300000:ℚ))
    (RatInterval.point (460639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight39Corner1 : MinorBoxPowers := ⟨⟨(4483932098816,4488557224813),(4483932098816,4488557224813)⟩,⟨(37916846519142,37981942189425),(37916846519142,37981942189425)⟩,⟨(37916846519142,37981942189425),(37916846519142,37981942189425)⟩,⟨(12087308224627,12095583265019),(12087308224627,12095583265019)⟩,⟨(329988292731589,330272737878499),(330918402675779,331203879285996)⟩⟩
private theorem minor310Cell2Weight39Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (364950683/10000000000 : ℝ)≤minorWeight p (231839/300000 : ℝ) (460639/300000 : ℝ) (460639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (231839/300000:ℚ))
    (RatInterval.point_contains (460639/300000:ℚ)) (RatInterval.point_contains (460639/300000:ℚ))
  have h0 : (((364950683/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight39Corner1.range
    (RatInterval.point (231839/300000:ℚ)) (RatInterval.point (460639/300000:ℚ))
    (RatInterval.point (460639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight39Corner2 : MinorBoxPowers := ⟨⟨(37916846519142,37981942189425),(37916846519142,37981942189425)⟩,⟨(4483932098816,4488557224813),(4483932098816,4488557224813)⟩,⟨(37916846519142,37981942189425),(37916846519142,37981942189425)⟩,⟨(12087308224627,12095583265019),(12087308224627,12095583265019)⟩,⟨(329988292731589,330272737878499),(330918402675779,331203879285996)⟩⟩
private theorem minor310Cell2Weight39Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (364950683/10000000000 : ℝ)≤minorWeight p (460639/300000 : ℝ) (231839/300000 : ℝ) (460639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (460639/300000:ℚ))
    (RatInterval.point_contains (231839/300000:ℚ)) (RatInterval.point_contains (460639/300000:ℚ))
  have h0 : (((364950683/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight39Corner2.range
    (RatInterval.point (460639/300000:ℚ)) (RatInterval.point (231839/300000:ℚ))
    (RatInterval.point (460639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight39Corner3 : MinorBoxPowers := ⟨⟨(37916846519142,37981942189425),(37916846519142,37981942189425)⟩,⟨(37916846519142,37981942189425),(37916846519142,37981942189425)⟩,⟨(37916846519142,37981942189425),(37916846519142,37981942189425)⟩,⟨(25864650910917,25953536048324),(25864650910917,25953536048324)⟩,⟨(591770843166057,592366192392384),(593476857827186,594074344816178)⟩⟩
private theorem minor310Cell2Weight39Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (364950683/10000000000 : ℝ)≤minorWeight p (460639/300000 : ℝ) (460639/300000 : ℝ) (460639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (460639/300000:ℚ))
    (RatInterval.point_contains (460639/300000:ℚ)) (RatInterval.point_contains (460639/300000:ℚ))
  have h0 : (((364950683/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight39Corner3.range
    (RatInterval.point (460639/300000:ℚ)) (RatInterval.point (460639/300000:ℚ))
    (RatInterval.point (460639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight39 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(231839/300000:ℚ), (460639/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(231839/300000:ℚ), (460639/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(231839/300000:ℚ), (460639/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (364950683/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(231839/300000:ℚ), (460639/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight39Corner0Sound p hp) (minor310Cell2Weight39Corner1Sound p hp) (minor310Cell2Weight39Corner2Sound p hp) (minor310Cell2Weight39Corner3Sound p hp)


private def minor310Cell2Weight40Corner0 : MinorBoxPowers := ⟨⟨(3121187222994,3125861956649),(3121187222994,3125861956649)⟩,⟨(6367869086928,6371564179117),(6367869086928,6371564179117)⟩,⟨(14822693812799,14830203862722),(14822693812799,14830203862722)⟩,⟨(5613955862654,5625626617953),(5613955862654,5625626617953)⟩,⟨(44411552260163,44427871927497),(44460246723633,44476596294921)⟩⟩
private theorem minor310Cell2Weight40Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1034640003/10000000000 : ℝ)≤minorWeight p (68787/100000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (68787/100000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1034640003/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight40Corner0.range
    (RatInterval.point (68787/100000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight40Corner1 : MinorBoxPowers := ⟨⟨(3121187222994,3125861956649),(3121187222994,3125861956649)⟩,⟨(14822693812799,14830203862722),(14822693812799,14830203862722)⟩,⟨(14822693812799,14830203862722),(14822693812799,14830203862722)⟩,⟨(7593858148771,7601380483013),(7593858148771,7601380483013)⟩,⟨(73286163532100,73322142957922),(73360105045894,73396139011980)⟩⟩
private theorem minor310Cell2Weight40Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1034640003/10000000000 : ℝ)≤minorWeight p (68787/100000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (68787/100000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1034640003/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight40Corner1.range
    (RatInterval.point (68787/100000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight40Corner2 : MinorBoxPowers := ⟨⟨(10120770919405,10120927287774),(10120770919405,10120927287774)⟩,⟨(6367869086928,6371564179117),(6367869086928,6371564179117)⟩,⟨(14822693812799,14830203862722),(14822693812799,14830203862722)⟩,⟨(8547266880443,8552094482864),(8547266880443,8552094482864)⟩,⟨(67906445386151,67938507258271),(67947803003566,67979894602013)⟩⟩
private theorem minor310Cell2Weight40Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1034640003/10000000000 : ℝ)≤minorWeight p (100387/100000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (100387/100000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1034640003/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight40Corner2.range
    (RatInterval.point (100387/100000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight40Corner3 : MinorBoxPowers := ⟨⟨(10120770919405,10120927287774),(10120770919405,10120927287774)⟩,⟨(14822693812799,14830203862722),(14822693812799,14830203862722)⟩,⟨(14822693812799,14830203862722),(14822693812799,14830203862722)⟩,⟨(11555641443295,11561674839940),(11555641443295,11561674839940)⟩,⟨(101422327530582,101480245282504),(101487296118108,101545266994768)⟩⟩
private theorem minor310Cell2Weight40Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1034640003/10000000000 : ℝ)≤minorWeight p (100387/100000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (100387/100000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1034640003/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight40Corner3.range
    (RatInterval.point (100387/100000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight40 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(68787/100000:ℚ), (100387/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1034640003/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight40Corner0Sound p hp) (minor310Cell2Weight40Corner1Sound p hp) (minor310Cell2Weight40Corner2Sound p hp) (minor310Cell2Weight40Corner3Sound p hp)


private def minor310Cell2Weight41Corner0 : MinorBoxPowers := ⟨⟨(6367869086928,6371564179117),(6367869086928,6371564179117)⟩,⟨(6367869086928,6371564179117),(6367869086928,6371564179117)⟩,⟨(10120770919405,10120927287774),(10120770919405,10120927287774)⟩,⟨(7243089022383,7251497375775),(7243089022383,7251497375775)⟩,⟨(40041307497548,40054998775774),(40063497234672,40077201571676)⟩⟩
private theorem minor310Cell2Weight41Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (2607601/20000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (100387/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (100387/100000:ℚ))
  have h0 : (((2607601/20000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (100387/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight41Corner1 : MinorBoxPowers := ⟨⟨(6367869086928,6371564179117),(6367869086928,6371564179117)⟩,⟨(14822693812799,14830203862722),(14822693812799,14830203862722)⟩,⟨(10120770919405,10120927287774),(10120770919405,10120927287774)⟩,⟨(9797545962338,9798266818657),(9797545962338,9798266818657)⟩,⟨(67906445386151,67938507258271),(67947803003566,67979894602013)⟩⟩
private theorem minor310Cell2Weight41Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (2607601/20000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (100387/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (100387/100000:ℚ))
  have h0 : (((2607601/20000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (100387/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight41Corner2 : MinorBoxPowers := ⟨⟨(14822693812799,14830203862722),(14822693812799,14830203862722)⟩,⟨(6367869086928,6371564179117),(6367869086928,6371564179117)⟩,⟨(10120770919405,10120927287774),(10120770919405,10120927287774)⟩,⟨(9797545962338,9798266818657),(9797545962338,9798266818657)⟩,⟨(67906445386151,67938507258271),(67947803003566,67979894602013)⟩⟩
private theorem minor310Cell2Weight41Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (2607601/20000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (100387/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (100387/100000:ℚ))
  have h0 : (((2607601/20000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (100387/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight41Corner3 : MinorBoxPowers := ⟨⟨(14822693812799,14830203862722),(14822693812799,14830203862722)⟩,⟨(14822693812799,14830203862722),(14822693812799,14830203862722)⟩,⟨(10120770919405,10120927287774),(10120770919405,10120927287774)⟩,⟨(13239476989993,13252896186628),(13239476989993,13252896186628)⟩,⟨(101422327530582,101480245282504),(101487296118108,101545266994768)⟩⟩
private theorem minor310Cell2Weight41Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (2607601/20000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (100387/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (100387/100000:ℚ))
  have h0 : (((2607601/20000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (100387/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight41 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(68787/100000:ℚ), (100387/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (2607601/20000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(68787/100000:ℚ), (100387/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight41Corner0Sound p hp) (minor310Cell2Weight41Corner1Sound p hp) (minor310Cell2Weight41Corner2Sound p hp) (minor310Cell2Weight41Corner3Sound p hp)


private theorem minor310Cell2Weight42First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (44713/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (44713/100000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (44713/100000 : ℝ)
  have h2 : (⟨(44713/100000:ℚ), (44713/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44713/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (163899744313/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (44713/100000:ℚ) (816864487039,819498721565)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(27467383606421/5000000000000:ℚ), (13763835758211/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (54934767212842,55055343032844)) (right:=powerIntervalFromScaled (173/100:ℚ) (54934767212842,55055343032844)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(27467383606421/5000000000000:ℚ), (55874841754409/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15216930517957/2500000000000:ℚ), (62132824030903/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(816864487039/10000000000000:ℚ), (163899744313/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44713/100000:ℚ) (816864487039,819498721565)) (right:=powerIntervalFromScaled (44713/100000:ℚ) (816864487039,819498721565)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(838919828189/2500000000000:ℚ), (842444685769/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(3593621458047/625000000000:ℚ), (58777144718147/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (3593621458047/625000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight42Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((44713/100000 : ℝ)^p+(173/100 : ℝ)^p) (44713/100000 : ℝ) := by
  let v0 : ℝ := (44713/100000 : ℝ)
  have h0 : (⟨(44713/100000:ℚ), (44713/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44713/100000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(816864487039/10000000000000:ℚ), (163899744313/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44713/100000:ℚ) (816864487039,819498721565)) (right:=powerIntervalFromScaled (44713/100000:ℚ) (816864487039,819498721565)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(27467383606421/5000000000000:ℚ), (13763835758211/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (54934767212842,55055343032844)) (right:=powerIntervalFromScaled (173/100:ℚ) (54934767212842,55055343032844)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(55751631699881/10000000000000:ℚ), (55874841754409/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15443201980867/2500000000000:ℚ), (62132824030903/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(838919828189/2500000000000:ℚ), (842444685769/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(7300378647549/1250000000000:ℚ), (58777144718147/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (7300378647549/1250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell2Weight42Data : MinorBoxPowers := ⟨⟨(816864487039,819498721565),(816864487039,819498721565)⟩,⟨(816864487039,819498721565),(816864487039,819498721565)⟩,⟨(54934767212842,55055343032844),(54934767212842,55055343032844)⟩,⟨(1669416849977,1680201322421),(1669416849977,1680201322421)⟩,⟨(183234875218319,183366236815787),(183919497500941,184051519049370)⟩⟩

private theorem minor310Cell2Weight42 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (44713/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (44713/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(9169659/1000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (44713/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (44713/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight42First p hp y hy)
  have boundY : minorWeight p (44713/100000 : ℝ) y (173/100 : ℝ)≤minorWeight p (44713/100000 : ℝ) (44713/100000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (44713/100000 : ℝ) y,minorWeight_swap p (44713/100000 : ℝ) (44713/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(44713/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell2Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (44713/100000:ℚ)) (RatInterval.point_contains (44713/100000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell2Weight42Data.range (RatInterval.point (44713/100000:ℚ)) (RatInterval.point (44713/100000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((9169659/1000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell2Weight43First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (44713/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (44713/100000 : ℝ)
  have h2 : (⟨(44713/100000:ℚ), (44713/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44713/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(27467383606421/5000000000000:ℚ), (25643804850983/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (54934767212842,55055343032844)) (right:=powerIntervalFromScaled (227/100:ℚ) (127799267367105,128219024254915)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(27467383606421/5000000000000:ℚ), (128219024254917/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15216930517957/2500000000000:ℚ), (35644888742867/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(816864487039/10000000000000:ℚ), (163899744313/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44713/100000:ℚ) (816864487039,819498721565)) (right:=powerIntervalFromScaled (44713/100000:ℚ) (816864487039,819498721565)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(838919828189/2500000000000:ℚ), (842444685769/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(3593621458047/625000000000:ℚ), (17402984457339/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (3593621458047/625000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight43Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((44713/100000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (44713/100000 : ℝ)
  have h0 : (⟨(44713/100000:ℚ), (44713/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44713/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(816864487039/10000000000000:ℚ), (163899744313/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44713/100000:ℚ) (816864487039,819498721565)) (right:=powerIntervalFromScaled (44713/100000:ℚ) (816864487039,819498721565)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(816864487039/10000000000000:ℚ), (819498721567/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(905085851639/10000000000000:ℚ), (911282578383/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(27467383606421/5000000000000:ℚ), (13763835758211/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (54934767212842,55055343032844)) (right:=powerIntervalFromScaled (173/100:ℚ) (54934767212842,55055343032844)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(112836011855177/5000000000000:ℚ), (45277514110211/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-28185310587427/1250000000000:ℚ), (-224760741131971/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-224760741131971/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell2Weight43Data : MinorBoxPowers := ⟨⟨(816864487039,819498721565),(816864487039,819498721565)⟩,⟨(54934767212842,55055343032844),(54934767212842,55055343032844)⟩,⟨(0,2),(0,2)⟩,⟨(7516050042575,7523774029019),(7516050042575,7523774029019)⟩,⟨(178816070826322,178943188140106),(179479778707679,179607531813339)⟩⟩

private theorem minor310Cell2Weight43 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (44713/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (44713/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(420754913/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (44713/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight43First p hp y hy)
  have boundY : minorWeight p (44713/100000 : ℝ) y (0 : ℝ)≤minorWeight p (44713/100000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (44713/100000 : ℝ) y,minorWeight_swap p (44713/100000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(44713/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell2Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (44713/100000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell2Weight43Data.range (RatInterval.point (44713/100000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((420754913/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell2Weight44Corner0 : MinorBoxPowers := ⟨⟨(3693828692701,3698560208565),(3693828692701,3698560208565)⟩,⟨(3693828692701,3698560208565),(3693828692701,3698560208565)⟩,⟨(41614497104853,41690933488150),(41614497104853,41690933488150)⟩,⟨(4907903116659,4920484476586),(4907903116659,4920484476586)⟩,⟨(143996983911678,144091658998399),(144420864035004,144515922490876)⟩⟩
private theorem minor310Cell2Weight44Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (38535783/1250000000 : ℝ)≤minorWeight p (72613/100000 : ℝ) (72613/100000 : ℝ) (158213/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (72613/100000:ℚ))
    (RatInterval.point_contains (72613/100000:ℚ)) (RatInterval.point_contains (158213/100000:ℚ))
  have h0 : (((38535783/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight44Corner0.range
    (RatInterval.point (72613/100000:ℚ)) (RatInterval.point (72613/100000:ℚ))
    (RatInterval.point (158213/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight44Corner1 : MinorBoxPowers := ⟨⟨(3693828692701,3698560208565),(3693828692701,3698560208565)⟩,⟨(41614497104853,41690933488150),(41614497104853,41690933488150)⟩,⟨(41614497104853,41690933488150),(41614497104853,41690933488150)⟩,⟨(11661764112185,11668237992735),(11661764112185,11668237992735)⟩,⟨(376791445855762,377128560645958),(377938697546580,378277122174915)⟩⟩
private theorem minor310Cell2Weight44Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (38535783/1250000000 : ℝ)≤minorWeight p (72613/100000 : ℝ) (158213/100000 : ℝ) (158213/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (72613/100000:ℚ))
    (RatInterval.point_contains (158213/100000:ℚ)) (RatInterval.point_contains (158213/100000:ℚ))
  have h0 : (((38535783/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight44Corner1.range
    (RatInterval.point (72613/100000:ℚ)) (RatInterval.point (158213/100000:ℚ))
    (RatInterval.point (158213/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight44Corner2 : MinorBoxPowers := ⟨⟨(41614497104853,41690933488150),(41614497104853,41690933488150)⟩,⟨(3693828692701,3698560208565),(3693828692701,3698560208565)⟩,⟨(41614497104853,41690933488150),(41614497104853,41690933488150)⟩,⟨(11661764112185,11668237992735),(11661764112185,11668237992735)⟩,⟨(376791445855762,377128560645958),(377938697546580,378277122174915)⟩⟩
private theorem minor310Cell2Weight44Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (38535783/1250000000 : ℝ)≤minorWeight p (158213/100000 : ℝ) (72613/100000 : ℝ) (158213/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (158213/100000:ℚ))
    (RatInterval.point_contains (72613/100000:ℚ)) (RatInterval.point_contains (158213/100000:ℚ))
  have h0 : (((38535783/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight44Corner2.range
    (RatInterval.point (158213/100000:ℚ)) (RatInterval.point (72613/100000:ℚ))
    (RatInterval.point (158213/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight44Corner3 : MinorBoxPowers := ⟨⟨(41614497104853,41690933488150),(41614497104853,41690933488150)⟩,⟨(41614497104853,41690933488150),(41614497104853,41690933488150)⟩,⟨(41614497104853,41690933488150),(41614497104853,41690933488150)⟩,⟨(27638892644707,27740518632672),(27638892644707,27740518632672)⟩,⟨(691792306785964,692514931911492),(693926128656273,694651509892111)⟩⟩
private theorem minor310Cell2Weight44Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (38535783/1250000000 : ℝ)≤minorWeight p (158213/100000 : ℝ) (158213/100000 : ℝ) (158213/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (158213/100000:ℚ))
    (RatInterval.point_contains (158213/100000:ℚ)) (RatInterval.point_contains (158213/100000:ℚ))
  have h0 : (((38535783/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight44Corner3.range
    (RatInterval.point (158213/100000:ℚ)) (RatInterval.point (158213/100000:ℚ))
    (RatInterval.point (158213/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight44 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(72613/100000:ℚ), (158213/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(72613/100000:ℚ), (158213/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(72613/100000:ℚ), (158213/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (38535783/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(72613/100000:ℚ), (158213/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight44Corner0Sound p hp) (minor310Cell2Weight44Corner1Sound p hp) (minor310Cell2Weight44Corner2Sound p hp) (minor310Cell2Weight44Corner3Sound p hp)


private def minor310Cell2Weight45Corner0 : MinorBoxPowers := ⟨⟨(2891811454135,2896426799368),(2891811454135,2896426799368)⟩,⟨(6030477436055,6034398977519),(6030477436055,6034398977519)⟩,⟨(15440056592325,15448690734751),(15440056592325,15448690734751)⟩,⟨(5357665676618,5369706118446),(5357665676618,5369706118446)⟩,⟨(44566774276182,44583189313368),(44619503185283,44635950649959)⟩⟩
private theorem minor310Cell2Weight45Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (121374741/1250000000 : ℝ)≤minorWeight p (201361/300000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (201361/300000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((121374741/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight45Corner0.range
    (RatInterval.point (201361/300000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight45Corner1 : MinorBoxPowers := ⟨⟨(2891811454135,2896426799368),(2891811454135,2896426799368)⟩,⟨(15440056592325,15448690734751),(15440056592325,15448690734751)⟩,⟨(15440056592325,15448690734751),(15440056592325,15448690734751)⟩,⟨(7498212821281,7505982629629),(7498212821281,7505982629629)⟩,⟨(77098977883634,77137793264687),(77182839680673,77221717969038)⟩⟩
private theorem minor310Cell2Weight45Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (121374741/1250000000 : ℝ)≤minorWeight p (201361/300000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (201361/300000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((121374741/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight45Corner1.range
    (RatInterval.point (201361/300000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight45Corner2 : MinorBoxPowers := ⟨⟨(10652200425038,10653066638939),(10652200425038,10653066638939)⟩,⟨(6030477436055,6034398977519),(6030477436055,6034398977519)⟩,⟨(15440056592325,15448690734751),(15440056592325,15448690734751)⟩,⟨(8537510740884,8542367926789),(8537510740884,8542367926789)⟩,⟨(70885584990419,70919803818888),(70935298846561,70969553934455)⟩⟩
private theorem minor310Cell2Weight45Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (121374741/1250000000 : ℝ)≤minorWeight p (306161/300000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (306161/300000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((121374741/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight45Corner2.range
    (RatInterval.point (306161/300000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight45Corner3 : MinorBoxPowers := ⟨⟨(10652200425038,10653066638939),(10652200425038,10653066638939)⟩,⟨(15440056592325,15448690734751),(15440056592325,15448690734751)⟩,⟨(15440056592325,15448690734751),(15440056592325,15448690734751)⟩,⟨(11940851856696,11948500776842),(11940851856696,11948500776842)⟩,⟨(109095368810770,109159630037104),(109175323993223,109239652037828)⟩⟩
private theorem minor310Cell2Weight45Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (121374741/1250000000 : ℝ)≤minorWeight p (306161/300000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (306161/300000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((121374741/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight45Corner3.range
    (RatInterval.point (306161/300000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight45 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(201361/300000:ℚ), (306161/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (121374741/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight45Corner0Sound p hp) (minor310Cell2Weight45Corner1Sound p hp) (minor310Cell2Weight45Corner2Sound p hp) (minor310Cell2Weight45Corner3Sound p hp)


private def minor310Cell2Weight46Corner0 : MinorBoxPowers := ⟨⟨(6030477436055,6034398977519),(6030477436055,6034398977519)⟩,⟨(6030477436055,6034398977519),(6030477436055,6034398977519)⟩,⟨(10652200425038,10653066638939),(10652200425038,10653066638939)⟩,⟨(6966709327098,6975772995030),(6966709327098,6975772995030)⟩,⟨(39620737017387,39634181362895),(39646237077998,39659696364319)⟩⟩
private theorem minor310Cell2Weight46Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1247745769/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (306161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (306161/300000:ℚ))
  have h0 : (((1247745769/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (306161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight46Corner1 : MinorBoxPowers := ⟨⟨(6030477436055,6034398977519),(6030477436055,6034398977519)⟩,⟨(15440056592325,15448690734751),(15440056592325,15448690734751)⟩,⟨(10652200425038,10653066638939),(10652200425038,10653066638939)⟩,⟨(9750117374168,9751004947750),(9750117374168,9751004947750)⟩,⟨(70885584990419,70919803818888),(70935298846561,70969553934455)⟩⟩
private theorem minor310Cell2Weight46Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1247745769/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (306161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (306161/300000:ℚ))
  have h0 : (((1247745769/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (306161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight46Corner2 : MinorBoxPowers := ⟨⟨(15440056592325,15448690734751),(15440056592325,15448690734751)⟩,⟨(6030477436055,6034398977519),(6030477436055,6034398977519)⟩,⟨(10652200425038,10653066638939),(10652200425038,10653066638939)⟩,⟨(9750117374168,9751004947750),(9750117374168,9751004947750)⟩,⟨(70885584990419,70919803818888),(70935298846561,70969553934455)⟩⟩
private theorem minor310Cell2Weight46Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1247745769/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (306161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (306161/300000:ℚ))
  have h0 : (((1247745769/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (306161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight46Corner3 : MinorBoxPowers := ⟨⟨(15440056592325,15448690734751),(15440056592325,15448690734751)⟩,⟨(15440056592325,15448690734751),(15440056592325,15448690734751)⟩,⟨(10652200425038,10653066638939),(10652200425038,10653066638939)⟩,⟨(13630331370984,13645579906759),(13630331370984,13645579906759)⟩,⟨(109095368810770,109159630037104),(109175323993223,109239652037828)⟩⟩
private theorem minor310Cell2Weight46Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1247745769/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (306161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (306161/300000:ℚ))
  have h0 : (((1247745769/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (306161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight46 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(201361/300000:ℚ), (306161/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1247745769/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(201361/300000:ℚ), (306161/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight46Corner0Sound p hp) (minor310Cell2Weight46Corner1Sound p hp) (minor310Cell2Weight46Corner2Sound p hp) (minor310Cell2Weight46Corner3Sound p hp)


private theorem minor310Cell2Weight47First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (143639/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (143639/300000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (143639/300000 : ℝ)
  have h2 : (⟨(143639/300000:ℚ), (143639/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (143639/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1013700534443/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (143639/300000:ℚ) (1010718651080,1013700534443)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(52027774307903/10000000000000:ℚ), (1629322537893/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52027774307903,52138321212576)) (right:=powerIntervalFromScaled (17/10:ℚ) (52027774307903,52138321212576)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(52027774307903/10000000000000:ℚ), (53152021747019/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14411693483289/2500000000000:ℚ), (29552524091343/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(25267966277/250000000000:ℚ), (1013700534443/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (143639/300000:ℚ) (1010718651080,1013700534443)) (right:=powerIntervalFromScaled (143639/300000:ℚ) (1010718651080,1013700534443)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1038008054659/2500000000000:ℚ), (416833659763/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(26739218667763/5000000000000:ℚ), (1099060319281/200000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (26739218667763/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight47Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((143639/300000 : ℝ)^p+(17/10 : ℝ)^p) (143639/300000 : ℝ) := by
  let v0 : ℝ := (143639/300000 : ℝ)
  have h0 : (⟨(143639/300000:ℚ), (143639/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (143639/300000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(25267966277/250000000000:ℚ), (1013700534443/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (143639/300000:ℚ) (1010718651080,1013700534443)) (right:=powerIntervalFromScaled (143639/300000:ℚ) (1010718651080,1013700534443)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(52027774307903/10000000000000:ℚ), (1629322537893/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52027774307903,52138321212576)) (right:=powerIntervalFromScaled (17/10:ℚ) (52027774307903,52138321212576)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(53038492958983/10000000000000:ℚ), (53152021747019/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(58766650198553/10000000000000:ℚ), (29552524091343/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1038008054659/2500000000000:ℚ), (416833659763/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(54598313600923/10000000000000:ℚ), (1099060319281/200000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (54598313600923/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell2Weight47Data : MinorBoxPowers := ⟨⟨(1010718651080,1013700534443),(1010718651080,1013700534443)⟩,⟨(1010718651080,1013700534443),(1010718651080,1013700534443)⟩,⟨(52027774307903,52138321212576),(52027774307903,52138321212576)⟩,⟨(1943820182029,1955306653100),(1943820182029,1955306653100)⟩,⟨(169747549516344,169866041586565),(170362094560937,170481167431933)⟩⟩

private theorem minor310Cell2Weight47 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (143639/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (143639/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(23037819/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (143639/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (143639/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight47First p hp y hy)
  have boundY : minorWeight p (143639/300000 : ℝ) y (17/10 : ℝ)≤minorWeight p (143639/300000 : ℝ) (143639/300000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (143639/300000 : ℝ) y,minorWeight_swap p (143639/300000 : ℝ) (143639/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(143639/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell2Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (143639/300000:ℚ)) (RatInterval.point_contains (143639/300000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell2Weight47Data.range (RatInterval.point (143639/300000:ℚ)) (RatInterval.point (143639/300000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((23037819/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell2Weight48First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (143639/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (143639/300000 : ℝ)
  have h2 : (⟨(143639/300000:ℚ), (143639/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (143639/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(52027774307903/10000000000000:ℚ), (133566340042353/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52027774307903,52138321212576)) (right:=powerIntervalFromScaled (23/10:ℚ) (133122086007202,133566340042353)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(52027774307903/10000000000000:ℚ), (26713268008471/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14411693483289/2500000000000:ℚ), (148525770127099/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(25267966277/250000000000:ℚ), (1013700534443/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (143639/300000:ℚ) (1010718651080,1013700534443)) (right:=powerIntervalFromScaled (143639/300000:ℚ) (1010718651080,1013700534443)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1038008054659/2500000000000:ℚ), (416833659763/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(26739218667763/5000000000000:ℚ), (144373737908463/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (26739218667763/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight48Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((143639/300000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (143639/300000 : ℝ)
  have h0 : (⟨(143639/300000:ℚ), (143639/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (143639/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(25267966277/250000000000:ℚ), (1013700534443/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (143639/300000:ℚ) (1010718651080,1013700534443)) (right:=powerIntervalFromScaled (143639/300000:ℚ) (1010718651080,1013700534443)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(25267966277/250000000000:ℚ), (202740106889/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(279969066349/2500000000000:ℚ), (1127234994303/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(52027774307903/10000000000000:ℚ), (1629322537893/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52027774307903,52138321212576)) (right:=powerIntervalFromScaled (17/10:ℚ) (52027774307903,52138321212576)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(42746019371373/2000000000000:ℚ), (214392776826113/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-213272900560717/10000000000000:ℚ), (-106301430931281/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-106301430931281/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell2Weight48Data : MinorBoxPowers := ⟨⟨(1010718651080,1013700534443),(1010718651080,1013700534443)⟩,⟨(52027774307903,52138321212576),(52027774307903,52138321212576)⟩,⟨(0,2),(0,2)⟩,⟨(7954030354866,7960582432925),(7954030354866,7960582432925)⟩,⟨(164454176409931,164567688695746),(165045372253223,165159438651158)⟩⟩

private theorem minor310Cell2Weight48 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (143639/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (143639/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(242030413/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (143639/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight48First p hp y hy)
  have boundY : minorWeight p (143639/300000 : ℝ) y (0 : ℝ)≤minorWeight p (143639/300000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (143639/300000 : ℝ) y,minorWeight_swap p (143639/300000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(143639/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell2Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (143639/300000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell2Weight48Data.range (RatInterval.point (143639/300000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((242030413/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell2Weight49Corner0 : MinorBoxPowers := ⟨⟨(3004005136564,3008652342755),(3004005136564,3008652342755)⟩,⟨(3004005136564,3008652342755),(3004005136564,3008652342755)⟩,⟨(45549355654682,45638325897313),(45549355654682,45638325897313)⟩,⟨(4233867284312,4246977031137),(4233867284312,4246977031137)⟩,⟨(156820080873075,156926485702063),(157322013487467,157428882855459)⟩⟩
private theorem minor310Cell2Weight49Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (258836261/10000000000 : ℝ)≤minorWeight p (203839/300000 : ℝ) (203839/300000 : ℝ) (488639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (203839/300000:ℚ))
    (RatInterval.point_contains (203839/300000:ℚ)) (RatInterval.point_contains (488639/300000:ℚ))
  have h0 : (((258836261/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight49Corner0.range
    (RatInterval.point (203839/300000:ℚ)) (RatInterval.point (203839/300000:ℚ))
    (RatInterval.point (488639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight49Corner1 : MinorBoxPowers := ⟨⟨(3004005136564,3008652342755),(3004005136564,3008652342755)⟩,⟨(45549355654682,45638325897313),(45549355654682,45638325897313)⟩,⟨(45549355654682,45638325897313),(45549355654682,45638325897313)⟩,⟨(11188927251278,11193465930202),(11188927251278,11193465930202)⟩,⟨(430474581290712,430873868556872),(431877262685807,432278197548973)⟩⟩
private theorem minor310Cell2Weight49Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (258836261/10000000000 : ℝ)≤minorWeight p (203839/300000 : ℝ) (488639/300000 : ℝ) (488639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (203839/300000:ℚ))
    (RatInterval.point_contains (488639/300000:ℚ)) (RatInterval.point_contains (488639/300000:ℚ))
  have h0 : (((258836261/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight49Corner1.range
    (RatInterval.point (203839/300000:ℚ)) (RatInterval.point (488639/300000:ℚ))
    (RatInterval.point (488639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight49Corner2 : MinorBoxPowers := ⟨⟨(45549355654682,45638325897313),(45549355654682,45638325897313)⟩,⟨(3004005136564,3008652342755),(3004005136564,3008652342755)⟩,⟨(45549355654682,45638325897313),(45549355654682,45638325897313)⟩,⟨(11188927251278,11193465930202),(11188927251278,11193465930202)⟩,⟨(430474581290712,430873868556872),(431877262685807,432278197548973)⟩⟩
private theorem minor310Cell2Weight49Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (258836261/10000000000 : ℝ)≤minorWeight p (488639/300000 : ℝ) (203839/300000 : ℝ) (488639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (488639/300000:ℚ))
    (RatInterval.point_contains (203839/300000:ℚ)) (RatInterval.point_contains (488639/300000:ℚ))
  have h0 : (((258836261/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight49Corner2.range
    (RatInterval.point (488639/300000:ℚ)) (RatInterval.point (203839/300000:ℚ))
    (RatInterval.point (488639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight49Corner3 : MinorBoxPowers := ⟨⟨(45549355654682,45638325897313),(45549355654682,45638325897313)⟩,⟨(45549355654682,45638325897313),(45549355654682,45638325897313)⟩,⟨(45549355654682,45638325897313),(45549355654682,45638325897313)⟩,⟨(29477930329410,29593199577794),(29477930329410,29593199577794)⟩,⟨(805056194278519,805927243784395),(807696977962803,808571537250637)⟩⟩
private theorem minor310Cell2Weight49Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (258836261/10000000000 : ℝ)≤minorWeight p (488639/300000 : ℝ) (488639/300000 : ℝ) (488639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (488639/300000:ℚ))
    (RatInterval.point_contains (488639/300000:ℚ)) (RatInterval.point_contains (488639/300000:ℚ))
  have h0 : (((258836261/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight49Corner3.range
    (RatInterval.point (488639/300000:ℚ)) (RatInterval.point (488639/300000:ℚ))
    (RatInterval.point (488639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight49 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(203839/300000:ℚ), (488639/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(203839/300000:ℚ), (488639/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(203839/300000:ℚ), (488639/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (258836261/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(203839/300000:ℚ), (488639/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight49Corner0Sound p hp) (minor310Cell2Weight49Corner1Sound p hp) (minor310Cell2Weight49Corner2Sound p hp) (minor310Cell2Weight49Corner3Sound p hp)


private def minor310Cell2Weight50Corner0 : MinorBoxPowers := ⟨⟨(2674154819947,2678692188244),(2674154819947,2678692188244)⟩,⟨(5705429084754,5709545862284),(5705429084754,5709545862284)⟩,⟨(16074629657504,16084452397139),(16074629657504,16084452397139)⟩,⟨(5107800743280,5120159206374),(5107800743280,5120159206374)⟩,⟨(44849176501577,44865765390880),(44906061450038,44922685411930)⟩⟩
private theorem minor310Cell2Weight50Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (909803089/10000000000 : ℝ)≤minorWeight p (196361/300000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (196361/300000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((909803089/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight50Corner0.range
    (RatInterval.point (196361/300000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight50Corner1 : MinorBoxPowers := ⟨⟨(2674154819947,2678692188244),(2674154819947,2678692188244)⟩,⟨(16074629657504,16084452397139),(16074629657504,16084452397139)⟩,⟨(16074629657504,16084452397139),(16074629657504,16084452397139)⟩,⟨(7397296307612,7405322481710),(7397296307612,7405322481710)⟩,⟨(81169975506360,81211870172835),(81264597116938,81306563963596)⟩⟩
private theorem minor310Cell2Weight50Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (909803089/10000000000 : ℝ)≤minorWeight p (196361/300000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (196361/300000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((909803089/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight50Corner1.range
    (RatInterval.point (196361/300000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight50Corner2 : MinorBoxPowers := ⟨⟨(11202243616278,11203880517566),(11202243616278,11203880517566)⟩,⟨(5705429084754,5709545862284),(5705429084754,5709545862284)⟩,⟨(16074629657504,16084452397139),(16074629657504,16084452397139)⟩,⟨(8522284374403,8527187651219),(8522284374403,8527187651219)⟩,⟨(74097724103852,74134303150898),(74156461896915,74193084427713)⟩⟩
private theorem minor310Cell2Weight50Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (909803089/10000000000 : ℝ)≤minorWeight p (311161/300000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (311161/300000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((909803089/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight50Corner2.range
    (RatInterval.point (311161/300000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight50Corner3 : MinorBoxPowers := ⟨⟨(11202243616278,11203880517566),(11202243616278,11203880517566)⟩,⟨(16074629657504,16084452397139),(16074629657504,16084452397139)⟩,⟨(16074629657504,16084452397139),(16074629657504,16084452397139)⟩,⟨(12332931823821,12342271342150),(12332931823821,12342271342150)⟩,⟨(117233579058519,117304713692233),(117330183464986,117401400545920)⟩⟩
private theorem minor310Cell2Weight50Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (909803089/10000000000 : ℝ)≤minorWeight p (311161/300000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (311161/300000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((909803089/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight50Corner3.range
    (RatInterval.point (311161/300000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight50 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(196361/300000:ℚ), (311161/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (909803089/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight50Corner0Sound p hp) (minor310Cell2Weight50Corner1Sound p hp) (minor310Cell2Weight50Corner2Sound p hp) (minor310Cell2Weight50Corner3Sound p hp)


private def minor310Cell2Weight51Corner0 : MinorBoxPowers := ⟨⟨(5705429084754,5709545862284),(5705429084754,5709545862284)⟩,⟨(5705429084754,5709545862284),(5705429084754,5709545862284)⟩,⟨(11202243616278,11203880517566),(11202243616278,11203880517566)⟩,⟨(6696235538746,6705902421672),(6696235538746,6705902421672)⟩,⟨(39328264938240,39341538210631),(39357078883913,39370368986441)⟩⟩
private theorem minor310Cell2Weight51Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1194826847/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (311161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (311161/300000:ℚ))
  have h0 : (((1194826847/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (311161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight51Corner1 : MinorBoxPowers := ⟨⟨(5705429084754,5709545862284),(5705429084754,5709545862284)⟩,⟨(16074629657504,16084452397139),(16074629657504,16084452397139)⟩,⟨(11202243616278,11203880517566),(11202243616278,11203880517566)⟩,⟨(9697723328545,9698794112016),(9697723328545,9698794112016)⟩,⟨(74097724103852,74134303150898),(74156461896915,74193084427713)⟩⟩
private theorem minor310Cell2Weight51Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1194826847/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (311161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (311161/300000:ℚ))
  have h0 : (((1194826847/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (311161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight51Corner2 : MinorBoxPowers := ⟨⟨(16074629657504,16084452397139),(16074629657504,16084452397139)⟩,⟨(5705429084754,5709545862284),(5705429084754,5709545862284)⟩,⟨(11202243616278,11203880517566),(11202243616278,11203880517566)⟩,⟨(9697723328545,9698794112016),(9697723328545,9698794112016)⟩,⟨(74097724103852,74134303150898),(74156461896915,74193084427713)⟩⟩
private theorem minor310Cell2Weight51Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1194826847/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (311161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (311161/300000:ℚ))
  have h0 : (((1194826847/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (311161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight51Corner3 : MinorBoxPowers := ⟨⟨(16074629657504,16084452397139),(16074629657504,16084452397139)⟩,⟨(16074629657504,16084452397139),(16074629657504,16084452397139)⟩,⟨(11202243616278,11203880517566),(11202243616278,11203880517566)⟩,⟨(14027434536365,14044583290544),(14027434536365,14044583290544)⟩,⟨(117233579058519,117304713692233),(117330183464986,117401400545920)⟩⟩
private theorem minor310Cell2Weight51Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (1194826847/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (311161/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (311161/300000:ℚ))
  have h0 : (((1194826847/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (311161/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight51 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(196361/300000:ℚ), (311161/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1194826847/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(196361/300000:ℚ), (311161/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight51Corner0Sound p hp) (minor310Cell2Weight51Corner1Sound p hp) (minor310Cell2Weight51Corner2Sound p hp) (minor310Cell2Weight51Corner3Sound p hp)


private theorem minor310Cell2Weight52First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (153139/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (153139/300000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (153139/300000 : ℝ)
  have h2 : (⟨(153139/300000:ℚ), (153139/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (153139/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (49478191739/400000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (153139/300000:ℚ) (1233632169927,1236954793475)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(49226934551427/10000000000000:ℚ), (24664008565717/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49226934551427,49328017131434)) (right:=powerIntervalFromScaled (167/100:ℚ) (49226934551427,49328017131434)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(49226934551427/10000000000000:ℚ), (50564971924909/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(54543443482981/10000000000000:ℚ), (56228248780499/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1233632169927/10000000000000:ℚ), (49478191739/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (153139/300000:ℚ) (1233632169927,1236954793475)) (right:=powerIntervalFromScaled (153139/300000:ℚ) (1233632169927,1236954793475)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(253388047703/500000000000:ℚ), (508635811077/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(49457085372211/10000000000000:ℚ), (51160487826439/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (49457085372211/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight52Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((153139/300000 : ℝ)^p+(167/100 : ℝ)^p) (153139/300000 : ℝ) := by
  let v0 : ℝ := (153139/300000 : ℝ)
  have h0 : (⟨(153139/300000:ℚ), (153139/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (153139/300000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1233632169927/10000000000000:ℚ), (49478191739/400000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (153139/300000:ℚ) (1233632169927,1236954793475)) (right:=powerIntervalFromScaled (153139/300000:ℚ) (1233632169927,1236954793475)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(49226934551427/10000000000000:ℚ), (24664008565717/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49226934551427,49328017131434)) (right:=powerIntervalFromScaled (167/100:ℚ) (49226934551427,49328017131434)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(25230283360677/5000000000000:ℚ), (50564971924909/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(2795515396363/500000000000:ℚ), (56228248780499/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(253388047703/500000000000:ℚ), (508635811077/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(5082394981649/1000000000000:ℚ), (51160487826439/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (5082394981649/1000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell2Weight52Data : MinorBoxPowers := ⟨⟨(1233632169927,1236954793475),(1233632169927,1236954793475)⟩,⟨(1233632169927,1236954793475),(1233632169927,1236954793475)⟩,⟨(49226934551427,49328017131434),(49226934551427,49328017131434)⟩,⟨(2241367982680,2253457892888),(2241367982680,2253457892888)⟩,⟨(157519196245045,157626248213960),(158070489776662,158178052593291)⟩⟩

private theorem minor310Cell2Weight52 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (153139/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (153139/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(17882407/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (153139/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (153139/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight52First p hp y hy)
  have boundY : minorWeight p (153139/300000 : ℝ) y (167/100 : ℝ)≤minorWeight p (153139/300000 : ℝ) (153139/300000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (153139/300000 : ℝ) y,minorWeight_swap p (153139/300000 : ℝ) (153139/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(153139/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell2Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (153139/300000:ℚ)) (RatInterval.point_contains (153139/300000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell2Weight52Data.range (RatInterval.point (153139/300000:ℚ)) (RatInterval.point (153139/300000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((17882407/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell2Weight53First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (153139/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (153139/300000 : ℝ)
  have h2 : (⟨(153139/300000:ℚ), (153139/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (153139/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(49226934551427/10000000000000:ℚ), (139063010267837/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49226934551427,49328017131434)) (right:=powerIntervalFromScaled (233/100:ℚ) (138593289409563,139063010267837)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(49226934551427/10000000000000:ℚ), (139063010267839/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(54543443482981/10000000000000:ℚ), (154638067417837/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1233632169927/10000000000000:ℚ), (49478191739/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (153139/300000:ℚ) (1233632169927,1236954793475)) (right:=powerIntervalFromScaled (153139/300000:ℚ) (1233632169927,1236954793475)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(253388047703/500000000000:ℚ), (508635811077/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(49457085372211/10000000000000:ℚ), (149570306463777/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (49457085372211/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight53Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((153139/300000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (153139/300000 : ℝ)
  have h0 : (⟨(153139/300000:ℚ), (153139/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (153139/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1233632169927/10000000000000:ℚ), (49478191739/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (153139/300000:ℚ) (1233632169927,1236954793475)) (right:=powerIntervalFromScaled (153139/300000:ℚ) (1233632169927,1236954793475)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1233632169927/10000000000000:ℚ), (1236954793477/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1366864444279/10000000000000:ℚ), (1375493730347/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(49226934551427/10000000000000:ℚ), (24664008565717/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49226934551427,49328017131434)) (right:=powerIntervalFromScaled (167/100:ℚ) (49226934551427,49328017131434)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(101112123568631/5000000000000:ℚ), (202836806444457/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-100734971000089/5000000000000:ℚ), (-40169750681383/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-40169750681383/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell2Weight53Data : MinorBoxPowers := ⟨⟨(1233632169927,1236954793475),(1233632169927,1236954793475)⟩,⟨(49226934551427,49328017131434),(49226934551427,49328017131434)⟩,⟨(0,2),(0,2)⟩,⟨(8373698076656,8379045982676),(8373698076656,8379045982676)⟩,⟨(151261769131868,151363056519315),(151787375143127,151889144318659)⟩⟩

private theorem minor310Cell2Weight53 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (153139/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (153139/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(34621463/625000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (153139/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight53First p hp y hy)
  have boundY : minorWeight p (153139/300000 : ℝ) y (0 : ℝ)≤minorWeight p (153139/300000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (153139/300000 : ℝ) y,minorWeight_swap p (153139/300000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(153139/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell2Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (153139/300000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell2Weight53Data.range (RatInterval.point (153139/300000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((34621463/625000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell2Weight54Corner0 : MinorBoxPowers := ⟨⟨(2407321734401,2411732190407),(2407321734401,2411732190407)⟩,⟨(2407321734401,2411732190407),(2407321734401,2411732190407)⟩,⟨(49729186644461,49831951572627),(49729186644461,49831951572627)⟩,⟨(3614194682028,3627449951133),(3614194682028,3627449951133)⟩,⟨(172362632519145,172483599856894),(172954826900963,173076356135775)⟩⟩
private theorem minor310Cell2Weight54Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (208820821/10000000000 : ℝ)≤minorWeight p (189839/300000 : ℝ) (189839/300000 : ℝ) (502639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (189839/300000:ℚ))
    (RatInterval.point_contains (189839/300000:ℚ)) (RatInterval.point_contains (502639/300000:ℚ))
  have h0 : (((208820821/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight54Corner0.range
    (RatInterval.point (189839/300000:ℚ)) (RatInterval.point (189839/300000:ℚ))
    (RatInterval.point (502639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight54Corner1 : MinorBoxPowers := ⟨⟨(2407321734401,2411732190407),(2407321734401,2411732190407)⟩,⟨(49729186644461,49831951572627),(49729186644461,49831951572627)⟩,⟨(49729186644461,49831951572627),(49729186644461,49831951572627)⟩,⟨(10669454475794,10671950720785),(10669454475794,10671950720785)⟩,⟨(491725337722150,492197573297713),(493427301881330,493901592496197)⟩⟩
private theorem minor310Cell2Weight54Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (208820821/10000000000 : ℝ)≤minorWeight p (189839/300000 : ℝ) (502639/300000 : ℝ) (502639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (189839/300000:ℚ))
    (RatInterval.point_contains (502639/300000:ℚ)) (RatInterval.point_contains (502639/300000:ℚ))
  have h0 : (((208820821/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight54Corner1.range
    (RatInterval.point (189839/300000:ℚ)) (RatInterval.point (502639/300000:ℚ))
    (RatInterval.point (502639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight54Corner2 : MinorBoxPowers := ⟨⟨(49729186644461,49831951572627),(49729186644461,49831951572627)⟩,⟨(2407321734401,2411732190407),(2407321734401,2411732190407)⟩,⟨(49729186644461,49831951572627),(49729186644461,49831951572627)⟩,⟨(10669454475794,10671950720785),(10669454475794,10671950720785)⟩,⟨(491725337722150,492197573297713),(493427301881330,493901592496197)⟩⟩
private theorem minor310Cell2Weight54Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (208820821/10000000000 : ℝ)≤minorWeight p (502639/300000 : ℝ) (189839/300000 : ℝ) (502639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (502639/300000:ℚ))
    (RatInterval.point_contains (189839/300000:ℚ)) (RatInterval.point_contains (502639/300000:ℚ))
  have h0 : (((208820821/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight54Corner2.range
    (RatInterval.point (502639/300000:ℚ)) (RatInterval.point (189839/300000:ℚ))
    (RatInterval.point (502639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight54Corner3 : MinorBoxPowers := ⟨⟨(49729186644461,49831951572627),(49729186644461,49831951572627)⟩,⟨(49729186644461,49831951572627),(49729186644461,49831951572627)⟩,⟨(49729186644461,49831951572627),(49729186644461,49831951572627)⟩,⟨(31382172144252,31512008125382),(31382172144252,31512008125382)⟩,⟨(932859796050043,933903033951107),(936097302892135,937144961445181)⟩⟩
private theorem minor310Cell2Weight54Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (208820821/10000000000 : ℝ)≤minorWeight p (502639/300000 : ℝ) (502639/300000 : ℝ) (502639/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (502639/300000:ℚ))
    (RatInterval.point_contains (502639/300000:ℚ)) (RatInterval.point_contains (502639/300000:ℚ))
  have h0 : (((208820821/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight54Corner3.range
    (RatInterval.point (502639/300000:ℚ)) (RatInterval.point (502639/300000:ℚ))
    (RatInterval.point (502639/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight54 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(189839/300000:ℚ), (502639/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(189839/300000:ℚ), (502639/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(189839/300000:ℚ), (502639/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (208820821/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(189839/300000:ℚ), (502639/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight54Corner0Sound p hp) (minor310Cell2Weight54Corner1Sound p hp) (minor310Cell2Weight54Corner2Sound p hp) (minor310Cell2Weight54Corner3Sound p hp)


private def minor310Cell2Weight55Corner0 : MinorBoxPowers := ⟨⟨(2467894187587,2472336647257),(2467894187587,2472336647257)⟩,⟨(5392482055968,5396764327893),(5392482055968,5396764327893)⟩,⟨(16726661908133,16737739590977),(16726661908133,16737739590977)⟩,⟨(4864331732029,4876957833468),(4864331732029,4876957833468)⟩,⟨(45258752584338,45275594394748),(45319943883769,45336823559658)⟩⟩
private theorem minor310Cell2Weight55Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (21278841/250000000 : ℝ)≤minorWeight p (63787/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (63787/100000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((21278841/250000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight55Corner0.range
    (RatInterval.point (63787/100000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight55Corner1 : MinorBoxPowers := ⟨⟨(2467894187587,2472336647257),(2467894187587,2472336647257)⟩,⟨(16726661908133,16737739590977),(16726661908133,16737739590977)⟩,⟨(16726661908133,16737739590977),(16726661908133,16737739590977)⟩,⟨(7291132204878,7299422742309),(7291132204878,7299422742309)⟩,⟨(85510161749455,85555394734704),(85616448323232,85661763753418)⟩⟩
private theorem minor310Cell2Weight55Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (21278841/250000000 : ℝ)≤minorWeight p (63787/100000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (63787/100000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((21278841/250000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight55Corner1.range
    (RatInterval.point (63787/100000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight55Corner2 : MinorBoxPowers := ⟨⟨(11771237602777,11773708367154),(11771237602777,11773708367154)⟩,⟨(5392482055968,5396764327893),(5392482055968,5396764327893)⟩,⟨(16726661908133,16737739590977),(16726661908133,16737739590977)⟩,⟨(8501590736917,8506556497895),(8501590736917,8506556497895)⟩,⟨(77553364927734,77592521427113),(77621854916743,77661062890093)⟩⟩
private theorem minor310Cell2Weight55Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (21278841/250000000 : ℝ)≤minorWeight p (105387/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (105387/100000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((21278841/250000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight55Corner2.range
    (RatInterval.point (105387/100000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight55Corner3 : MinorBoxPowers := ⟨⟨(11771237602777,11773708367154),(11771237602777,11773708367154)⟩,⟨(16726661908133,16737739590977),(16726661908133,16737739590977)⟩,⟨(16726661908133,16737739590977),(16726661908133,16737739590977)⟩,⟨(12731902567078,12743008789162),(12731902567078,12743008789162)⟩,⟨(125858286641869,125936857567878),(125973324391968,126051995512558)⟩⟩
private theorem minor310Cell2Weight55Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (21278841/250000000 : ℝ)≤minorWeight p (105387/100000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (105387/100000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((21278841/250000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight55Corner3.range
    (RatInterval.point (105387/100000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight55 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(63787/100000:ℚ), (105387/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (21278841/250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight55Corner0Sound p hp) (minor310Cell2Weight55Corner1Sound p hp) (minor310Cell2Weight55Corner2Sound p hp) (minor310Cell2Weight55Corner3Sound p hp)


private def minor310Cell2Weight56Corner0 : MinorBoxPowers := ⟨⟨(5392482055968,5396764327893),(5392482055968,5396764327893)⟩,⟨(5392482055968,5396764327893),(5392482055968,5396764327893)⟩,⟨(11771237602777,11773708367154),(11771237602777,11773708367154)⟩,⟨(6431644149123,6441863185440),(6431644149123,6441863185440)⟩,⟨(39162327958965,39175504409497),(39194487927547,39207683129440)⟩⟩
private theorem minor310Cell2Weight56Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (286207369/2500000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (105387/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (105387/100000:ℚ))
  have h0 : (((286207369/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (105387/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight56Corner1 : MinorBoxPowers := ⟨⟨(5392482055968,5396764327893),(5392482055968,5396764327893)⟩,⟨(16726661908133,16737739590977),(16726661908133,16737739590977)⟩,⟨(11771237602777,11773708367154),(11771237602777,11773708367154)⟩,⟨(9640372073561,9641642237700),(9640372073561,9641642237700)⟩,⟨(77553364927734,77592521427113),(77621854916743,77661062890093)⟩⟩
private theorem minor310Cell2Weight56Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (286207369/2500000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (105387/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (105387/100000:ℚ))
  have h0 : (((286207369/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (105387/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight56Corner2 : MinorBoxPowers := ⟨⟨(16726661908133,16737739590977),(16726661908133,16737739590977)⟩,⟨(5392482055968,5396764327893),(5392482055968,5396764327893)⟩,⟨(11771237602777,11773708367154),(11771237602777,11773708367154)⟩,⟨(9640372073561,9641642237700),(9640372073561,9641642237700)⟩,⟨(77553364927734,77592521427113),(77621854916743,77661062890093)⟩⟩
private theorem minor310Cell2Weight56Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (286207369/2500000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (105387/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (105387/100000:ℚ))
  have h0 : (((286207369/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (105387/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight56Corner3 : MinorBoxPowers := ⟨⟨(16726661908133,16737739590977),(16726661908133,16737739590977)⟩,⟨(16726661908133,16737739590977),(16726661908133,16737739590977)⟩,⟨(11771237602777,11773708367154),(11771237602777,11773708367154)⟩,⟨(14430804002466,14449924710058),(14430804002466,14449924710058)⟩,⟨(125858286641869,125936857567878),(125973324391968,126051995512558)⟩⟩
private theorem minor310Cell2Weight56Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (286207369/2500000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (105387/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (105387/100000:ℚ))
  have h0 : (((286207369/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (105387/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight56 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(63787/100000:ℚ), (105387/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (286207369/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(63787/100000:ℚ), (105387/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight56Corner0Sound p hp) (minor310Cell2Weight56Corner1Sound p hp) (minor310Cell2Weight56Corner2Sound p hp) (minor310Cell2Weight56Corner3Sound p hp)


private theorem minor310Cell2Weight57First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (54213/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (54213/100000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (54213/100000 : ℝ)
  have h2 : (⟨(54213/100000:ℚ), (54213/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (54213/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1491397783981/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (54213/100000:ℚ) (1487749822811,1491397783981)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(46530174337259/10000000000000:ℚ), (46622338703427/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46530174337259,46622338703427)) (right:=powerIntervalFromScaled (41/25:ℚ) (46530174337259,46622338703427)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(46530174337259/10000000000000:ℚ), (3007108530463/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(25777716582841/5000000000000:ℚ), (26751237486999/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1487749822811/10000000000000:ℚ), (1491397783981/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (54213/100000:ℚ) (1487749822811,1491397783981)) (right:=powerIntervalFromScaled (54213/100000:ℚ) (1487749822811,1491397783981)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6111676272107/10000000000000:ℚ), (613262768773/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(709731335593/156250000000:ℚ), (47390798701891/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (709731335593/156250000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight57Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((54213/100000 : ℝ)^p+(41/25 : ℝ)^p) (54213/100000 : ℝ) := by
  let v0 : ℝ := (54213/100000 : ℝ)
  have h0 : (⟨(54213/100000:ℚ), (54213/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (54213/100000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1487749822811/10000000000000:ℚ), (1491397783981/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (54213/100000:ℚ) (1487749822811,1491397783981)) (right:=powerIntervalFromScaled (54213/100000:ℚ) (1487749822811,1491397783981)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(46530174337259/10000000000000:ℚ), (46622338703427/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46530174337259,46622338703427)) (right:=powerIntervalFromScaled (41/25:ℚ) (46530174337259,46622338703427)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4801792416007/1000000000000:ℚ), (3007108530463/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(53203859969357/10000000000000:ℚ), (26751237486999/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(6111676272107/10000000000000:ℚ), (613262768773/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(47071232281627/10000000000000:ℚ), (47390798701891/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (47071232281627/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell2Weight57Data : MinorBoxPowers := ⟨⟨(1487749822811,1491397783981),(1487749822811,1491397783981)⟩,⟨(1487749822811,1491397783981),(1487749822811,1491397783981)⟩,⟨(46530174337259,46622338703427),(46530174337259,46622338703427)⟩,⟨(2562394844964,2574976230356),(2562394844964,2574976230356)⟩,⟨(146488823972562,146585757133476),(146983079498435,147080461795706)⟩⟩

private theorem minor310Cell2Weight57 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (54213/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (54213/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(87889853/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (54213/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (54213/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight57First p hp y hy)
  have boundY : minorWeight p (54213/100000 : ℝ) y (41/25 : ℝ)≤minorWeight p (54213/100000 : ℝ) (54213/100000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (54213/100000 : ℝ) y,minorWeight_swap p (54213/100000 : ℝ) (54213/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(54213/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell2Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (54213/100000:ℚ)) (RatInterval.point_contains (54213/100000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell2Weight57Data.range (RatInterval.point (54213/100000:ℚ)) (RatInterval.point (54213/100000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((87889853/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell2Weight58First (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (54213/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (54213/100000 : ℝ)
  have h2 : (⟨(54213/100000:ℚ), (54213/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (54213/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(46530174337259/10000000000000:ℚ), (144711202789501/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46530174337259,46622338703427)) (right:=powerIntervalFromScaled (59/25:ℚ) (144215023554685,144711202789501)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(46530174337259/10000000000000:ℚ), (144711202789503/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(25777716582841/5000000000000:ℚ), (20114857187741/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1487749822811/10000000000000:ℚ), (1491397783981/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (54213/100000:ℚ) (1487749822811,1491397783981)) (right:=powerIntervalFromScaled (54213/100000:ℚ) (1487749822811,1491397783981)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6111676272107/10000000000000:ℚ), (613262768773/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(709731335593/156250000000:ℚ), (154807181229821/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (709731335593/156250000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell2Weight58Second (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((54213/100000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (54213/100000 : ℝ)
  have h0 : (⟨(54213/100000:ℚ), (54213/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (54213/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(277/250:ℚ), (139/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1027/250:ℚ), (514/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1487749822811/10000000000000:ℚ), (1491397783981/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (54213/100000:ℚ) (1487749822811,1491397783981)) (right:=powerIntervalFromScaled (54213/100000:ℚ) (1487749822811,1491397783981)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1487749822811/10000000000000:ℚ), (1491397783983/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(824213401837/5000000000000:ℚ), (165843433579/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(46530174337259/10000000000000:ℚ), (46622338703427/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46530174337259,46622338703427)) (right:=powerIntervalFromScaled (41/25:ℚ) (46530174337259,46622338703427)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(191145956177459/10000000000000:ℚ), (47927764187123/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-95031314972409/5000000000000:ℚ), (-189487521841669/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-189487521841669/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell2Weight58Data : MinorBoxPowers := ⟨⟨(1487749822811,1491397783981),(1487749822811,1491397783981)⟩,⟨(46530174337259,46622338703427),(46530174337259,46622338703427)⟩,⟨(0,2),(0,2)⟩,⟨(8774641564563,8778768483958),(8774641564563,8778768483958)⟩,⟨(139176209919984,139266546840100),(139642582811556,139733337638949)⟩⟩

private theorem minor310Cell2Weight58 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (54213/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (54213/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(315383229/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (54213/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell2Weight58First p hp y hy)
  have boundY : minorWeight p (54213/100000 : ℝ) y (0 : ℝ)≤minorWeight p (54213/100000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (54213/100000 : ℝ) y,minorWeight_swap p (54213/100000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(54213/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell2Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell2Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (54213/100000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell2Weight58Data.range (RatInterval.point (54213/100000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((315383229/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell2Weight59Corner0 : MinorBoxPowers := ⟨⟨(1896693579334,1900750871274),(1896693579334,1900750871274)⟩,⟨(1896693579334,1900750871274),(1896693579334,1900750871274)⟩,⟨(54161778618978,54279667849200),(54161778618978,54279667849200)⟩,⟨(3048025148705,3061079397504),(3048025148705,3061079397504)⟩,⟨(190835496570155,190974219748423),(191532327290470,191671729166717)⟩⟩
private theorem minor310Cell2Weight59Corner0Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (79511599/5000000000 : ℝ)≤minorWeight p (58613/100000 : ℝ) (58613/100000 : ℝ) (172213/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (58613/100000:ℚ))
    (RatInterval.point_contains (58613/100000:ℚ)) (RatInterval.point_contains (172213/100000:ℚ))
  have h0 : (((79511599/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight59Corner0.range
    (RatInterval.point (58613/100000:ℚ)) (RatInterval.point (58613/100000:ℚ))
    (RatInterval.point (172213/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight59Corner1 : MinorBoxPowers := ⟨⟨(1896693579334,1900750871274),(1896693579334,1900750871274)⟩,⟨(54161778618978,54279667849200),(54161778618978,54279667849200)⟩,⟨(54161778618978,54279667849200),(54161778618978,54279667849200)⟩,⟨(10104116621960,10104494451281),(10104116621960,10104494451281)⟩,⟨(561273904339772,561831246788468),(563325086526146,563884972675328)⟩⟩
private theorem minor310Cell2Weight59Corner1Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (79511599/5000000000 : ℝ)≤minorWeight p (58613/100000 : ℝ) (172213/100000 : ℝ) (172213/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (58613/100000:ℚ))
    (RatInterval.point_contains (172213/100000:ℚ)) (RatInterval.point_contains (172213/100000:ℚ))
  have h0 : (((79511599/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight59Corner1.range
    (RatInterval.point (58613/100000:ℚ)) (RatInterval.point (172213/100000:ℚ))
    (RatInterval.point (172213/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight59Corner2 : MinorBoxPowers := ⟨⟨(54161778618978,54279667849200),(54161778618978,54279667849200)⟩,⟨(1896693579334,1900750871274),(1896693579334,1900750871274)⟩,⟨(54161778618978,54279667849200),(54161778618978,54279667849200)⟩,⟨(10104116621960,10104494451281),(10104116621960,10104494451281)⟩,⟨(561273904339772,561831246788468),(563325086526146,563884972675328)⟩⟩
private theorem minor310Cell2Weight59Corner2Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (79511599/5000000000 : ℝ)≤minorWeight p (172213/100000 : ℝ) (58613/100000 : ℝ) (172213/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (172213/100000:ℚ))
    (RatInterval.point_contains (58613/100000:ℚ)) (RatInterval.point_contains (172213/100000:ℚ))
  have h0 : (((79511599/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight59Corner2.range
    (RatInterval.point (172213/100000:ℚ)) (RatInterval.point (58613/100000:ℚ))
    (RatInterval.point (172213/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell2Weight59Corner3 : MinorBoxPowers := ⟨⟨(54161778618978,54279667849200),(54161778618978,54279667849200)⟩,⟨(54161778618978,54279667849200),(54161778618978,54279667849200)⟩,⟨(54161778618978,54279667849200),(54161778618978,54279667849200)⟩,⟨(33352017198085,33497364074983),(33352017198085,33497364074983)⟩,⟨(1076585423352437,1077827451588900),(1080520984466207,1081768525763938)⟩⟩
private theorem minor310Cell2Weight59Corner3Sound (p : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p) :
    (79511599/5000000000 : ℝ)≤minorWeight p (172213/100000 : ℝ) (172213/100000 : ℝ) (172213/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell2Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (172213/100000:ℚ))
    (RatInterval.point_contains (172213/100000:ℚ)) (RatInterval.point_contains (172213/100000:ℚ))
  have h0 : (((79511599/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell2Weight59Corner3.range
    (RatInterval.point (172213/100000:ℚ)) (RatInterval.point (172213/100000:ℚ))
    (RatInterval.point (172213/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell2Weight59 (p x y z : ℝ) (hp : (⟨(777/250:ℚ), (389/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(58613/100000:ℚ), (172213/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(58613/100000:ℚ), (172213/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(58613/100000:ℚ), (172213/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (79511599/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(777/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(58613/100000:ℚ), (172213/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell2Weight59Corner0Sound p hp) (minor310Cell2Weight59Corner1Sound p hp) (minor310Cell2Weight59Corner2Sound p hp) (minor310Cell2Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((246361/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((261161/300000 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (800020449/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((246361/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((261161/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1897694831/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((34339/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((58139/300000 : ℚ) : ℝ))) (hy : (((34339/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((58139/300000 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(7651581/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((34339/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((58139/300000 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((34339/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((58139/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(34339/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(100016553/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((329839/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((362639/300000 : ℚ) : ℝ))) (hy : (((329839/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((362639/300000 : ℚ) : ℝ))) (hz : (((329839/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((362639/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (894037019/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((241361/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((266161/300000 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (95639491/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((241361/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((266161/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (451540257/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((24839/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((67639/300000 : ℚ) : ℝ))) (hy : (((24839/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((67639/300000 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(1157289/1000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((24839/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((67639/300000 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((24839/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((67639/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(24839/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(125886137/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((315839/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((376639/300000 : ℚ) : ℝ))) (hy : (((315839/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((376639/300000 : ℚ) : ℝ))) (hz : (((315839/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((376639/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (398879357/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((78787/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((90387/100000 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (364096783/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((78787/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((90387/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (21504393/125000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((5113/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((25713/100000 : ℚ) : ℝ))) (hy : (((5113/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((25713/100000 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(3351317/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((5113/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((25713/100000 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((5113/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((25713/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(5113/100000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(77535751/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((100613/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((130213/100000 : ℚ) : ℝ))) (hy : (((100613/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((130213/100000 : ℚ) : ℝ))) (hz : (((100613/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((130213/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (714815267/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((231361/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((276161/300000 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (345713223/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((231361/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((276161/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1639830329/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((5839/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((86639/300000 : ℚ) : ℝ))) (hy : (((5839/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((86639/300000 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(2932869/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((5839/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((86639/300000 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((5839/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((86639/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(5839/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(37582089/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((287839/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((404639/300000 : ℚ) : ℝ))) (hy : (((287839/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((404639/300000 : ℚ) : ℝ))) (hz : (((287839/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((404639/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (10046507/156250000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((226361/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((281161/300000 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (327528787/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((226361/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((281161/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1564200761/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((96139/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((96139/300000 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(31990589/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((96139/300000 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((96139/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(224774427/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((273839/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((418639/300000 : ℚ) : ℝ))) (hy : (((273839/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((418639/300000 : ℚ) : ℝ))) (hz : (((273839/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((418639/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (290219381/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((73787/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((95387/100000 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (154824487/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((73787/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((95387/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1493100671/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((35213/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((35213/100000 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(42678557/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((35213/100000 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((35213/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(266063097/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((86613/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((144213/100000 : ℚ) : ℝ))) (hy : (((86613/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((144213/100000 : ℚ) : ℝ))) (hz : (((86613/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((144213/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (250594199/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((216361/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((291161/300000 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (58432707/500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((216361/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((291161/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (713099689/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((115139/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((115139/300000 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(27953479/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((115139/300000 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((115139/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(312196909/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((245839/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((446639/300000 : ℚ) : ℝ))) (hy : (((245839/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((446639/300000 : ℚ) : ℝ))) (hz : (((245839/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((446639/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (429224587/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((211361/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((296161/300000 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1100588347/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((211361/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((296161/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1363194481/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((124639/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((124639/300000 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(72095151/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((124639/300000 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((124639/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(181806413/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((231839/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((460639/300000 : ℚ) : ℝ))) (hy : (((231839/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((460639/300000 : ℚ) : ℝ))) (hz : (((231839/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((460639/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (364950683/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((68787/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((100387/100000 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1034640003/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((68787/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((100387/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (2607601/20000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((44713/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((44713/100000 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(9169659/1000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((44713/100000 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((44713/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(420754913/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((72613/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((158213/100000 : ℚ) : ℝ))) (hy : (((72613/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((158213/100000 : ℚ) : ℝ))) (hz : (((72613/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((158213/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (38535783/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((201361/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((306161/300000 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (121374741/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((201361/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((306161/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1247745769/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((143639/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((143639/300000 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(23037819/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((143639/300000 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((143639/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(242030413/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((203839/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((488639/300000 : ℚ) : ℝ))) (hy : (((203839/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((488639/300000 : ℚ) : ℝ))) (hz : (((203839/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((488639/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (258836261/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((196361/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((311161/300000 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (909803089/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((196361/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((311161/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1194826847/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((153139/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((153139/300000 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(17882407/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((153139/300000 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((153139/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(34621463/625000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((189839/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((502639/300000 : ℚ) : ℝ))) (hy : (((189839/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((502639/300000 : ℚ) : ℝ))) (hz : (((189839/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((502639/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (208820821/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((63787/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((105387/100000 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (21278841/250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((63787/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((105387/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (286207369/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((54213/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((54213/100000 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(87889853/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((54213/100000 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((54213/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(315383229/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((777/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((389/125 : ℚ) : ℝ)))
    (hx : (((58613/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((172213/100000 : ℚ) : ℝ))) (hy : (((58613/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((172213/100000 : ℚ) : ℝ))) (hz : (((58613/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((172213/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (79511599/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell2Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell2Weight59⟩

#print axioms solution
