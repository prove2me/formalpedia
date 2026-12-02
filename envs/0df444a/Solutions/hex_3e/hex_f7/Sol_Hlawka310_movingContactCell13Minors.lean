-- Prove2me | solution 1 for Hlawka310.movingContactCell13Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:50:35.849208+00:00
-- url     : https://prove2.me/submissions/d3e13518-c1c7-425e-9246-bbab22812479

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

private def minor310Cell13Weight0Corner0 : MinorBoxPowers := ⟨⟨(5170120008347,5174444594579),(5170120008347,5174444594579)⟩,⟨(9534210658753,9534787062606),(9534210658753,9534787062606)⟩,⟨(10480474971503,10481099149015),(10480474971503,10481099149015)⟩,⟨(7717407741762,7724329982994),(7717407741762,7724329982994)⟩,⟨(47316479230184,47334056038184),(47333948272786,47351535746738)⟩⟩
private theorem minor310Cell13Weight0Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (99111203/625000000 : ℝ)≤minorWeight p (60853/75000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (60853/75000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((99111203/625000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight0Corner0.range
    (RatInterval.point (60853/75000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight0Corner1 : MinorBoxPowers := ⟨⟨(5170120008347,5174444594579),(5170120008347,5174444594579)⟩,⟨(10480474971503,10481099149015),(10480474971503,10481099149015)⟩,⟨(10480474971503,10481099149015),(10480474971503,10481099149015)⟩,⟨(7989763215668,7995970104139),(7989763215668,7995970104139)⟩,⟨(50346300078970,50365749364199),(50364369479957,50383830065829)⟩⟩
private theorem minor310Cell13Weight0Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (99111203/625000000 : ℝ)≤minorWeight p (60853/75000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (60853/75000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((99111203/625000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight0Corner1.range
    (RatInterval.point (60853/75000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight0Corner2 : MinorBoxPowers := ⟨⟨(6228778775780,6232517202390),(6228778775780,6232517202390)⟩,⟨(9534210658753,9534787062606),(9534210658753,9534787062606)⟩,⟨(10480474971503,10481099149015),(10480474971503,10481099149015)⟩,⟨(8262374108514,8267832883848),(8262374108514,8267832883848)⟩,⟨(50711230001359,50730907814376),(50727290828681,50746978713830)⟩⟩
private theorem minor310Cell13Weight0Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (99111203/625000000 : ℝ)≤minorWeight p (64553/75000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (64553/75000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((99111203/625000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight0Corner2.range
    (RatInterval.point (64553/75000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight0Corner3 : MinorBoxPowers := ⟨⟨(6228778775780,6232517202390),(6228778775780,6232517202390)⟩,⟨(10480474971503,10481099149015),(10480474971503,10481099149015)⟩,⟨(10480474971503,10481099149015),(10480474971503,10481099149015)⟩,⟨(8553962021349,8558586273608),(8553962021349,8558586273608)⟩,⟨(53825855807992,53847509175694),(53842468917076,53864132940019)⟩⟩
private theorem minor310Cell13Weight0Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (99111203/625000000 : ℝ)≤minorWeight p (64553/75000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (64553/75000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((99111203/625000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight0Corner3.range
    (RatInterval.point (64553/75000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight0 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(60853/75000:ℚ), (64553/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (99111203/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight0Corner0Sound p hp) (minor310Cell13Weight0Corner1Sound p hp) (minor310Cell13Weight0Corner2Sound p hp) (minor310Cell13Weight0Corner3Sound p hp)


private def minor310Cell13Weight1Corner0 : MinorBoxPowers := ⟨⟨(9534210658753,9534787062606),(9534210658753,9534787062606)⟩,⟨(9534210658753,9534787062606),(9534210658753,9534787062606)⟩,⟨(6228778775780,6232517202390),(6228778775780,6232517202390)⟩,⟨(9656607174675,9657774816972),(9656607174675,9657774816972)⟩,⟨(47672353694749,47690148090026),(47687865365480,47705669259320)⟩⟩
private theorem minor310Cell13Weight1Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (480328213/2500000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (64553/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (64553/75000:ℚ))
  have h0 : (((480328213/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (64553/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight1Corner1 : MinorBoxPowers := ⟨⟨(9534210658753,9534787062606),(9534210658753,9534787062606)⟩,⟨(10480474971503,10481099149015),(10480474971503,10481099149015)⟩,⟨(6228778775780,6232517202390),(6228778775780,6232517202390)⟩,⟨(9997399045649,9997408044328),(9997399045649,9997408044328)⟩,⟨(50711230001359,50730907814376),(50727290828681,50746978713830)⟩⟩
private theorem minor310Cell13Weight1Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (480328213/2500000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (64553/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (64553/75000:ℚ))
  have h0 : (((480328213/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (64553/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight1Corner2 : MinorBoxPowers := ⟨⟨(10480474971503,10481099149015),(10480474971503,10481099149015)⟩,⟨(9534210658753,9534787062606),(9534210658753,9534787062606)⟩,⟨(6228778775780,6232517202390),(6228778775780,6232517202390)⟩,⟨(9997399045649,9997408044328),(9997399045649,9997408044328)⟩,⟨(50711230001359,50730907814376),(50727290828681,50746978713830)⟩⟩
private theorem minor310Cell13Weight1Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (480328213/2500000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (64553/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (64553/75000:ℚ))
  have h0 : (((480328213/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (64553/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight1Corner3 : MinorBoxPowers := ⟨⟨(10480474971503,10481099149015),(10480474971503,10481099149015)⟩,⟨(10480474971503,10481099149015),(10480474971503,10481099149015)⟩,⟨(6228778775780,6232517202390),(6228778775780,6232517202390)⟩,⟨(10348985092209,10350217821855),(10348985092209,10350217821855)⟩,⟨(53825855807992,53847509175694),(53842468917076,53864132940019)⟩⟩
private theorem minor310Cell13Weight1Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (480328213/2500000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (64553/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (64553/75000:ℚ))
  have h0 : (((480328213/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (64553/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight1 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(60853/75000:ℚ), (64553/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (480328213/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(60853/75000:ℚ), (64553/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight1Corner0Sound p hp) (minor310Cell13Weight1Corner1Sound p hp) (minor310Cell13Weight1Corner2Sound p hp) (minor310Cell13Weight1Corner3Sound p hp)


private theorem minor310Cell13Weight2First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(4661/37500:ℚ), (1909/9375:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (1909/9375 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (1909/9375 : ℝ)
  have h2 : (⟨(1909/9375:ℚ), (1909/9375:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1909/9375:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(86687681/62500000000:ℚ), (66289817457/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4661/37500:ℚ) (13870028960,13986194922)) (right:=powerIntervalFromScaled (1909/9375:ℚ) (65869165547,66289817457)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(10594185131127/1250000000000:ℚ), (84983655852467/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (84753481049016,84983655852467)) (right:=powerIntervalFromScaled (197/100:ℚ) (84753481049016,84983655852467)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10595918884747/1250000000000:ℚ), (21262486417481/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(24412997110457/2500000000000:ℚ), (98317737194433/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(65869165547/10000000000000:ℚ), (66289817457/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1909/9375:ℚ) (65869165547,66289817457)) (right:=powerIntervalFromScaled (1909/9375:ℚ) (65869165547,66289817457)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(273488775351/10000000000000:ℚ), (34437560169/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(24344121990119/2500000000000:ℚ), (49022124209541/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (24344121990119/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight2Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((1909/9375 : ℝ)^p+(197/100 : ℝ)^p) (1909/9375 : ℝ) := by
  let v0 : ℝ := (1909/9375 : ℝ)
  have h0 : (⟨(1909/9375:ℚ), (1909/9375:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1909/9375:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(65869165547/10000000000000:ℚ), (66289817457/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1909/9375:ℚ) (65869165547,66289817457)) (right:=powerIntervalFromScaled (1909/9375:ℚ) (65869165547,66289817457)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(10594185131127/1250000000000:ℚ), (84983655852467/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (84753481049016,84983655852467)) (right:=powerIntervalFromScaled (197/100:ℚ) (84753481049016,84983655852467)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(84819350214563/10000000000000:ℚ), (21262486417481/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(12213986430897/1250000000000:ℚ), (98317737194433/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(273488775351/10000000000000:ℚ), (34437560169/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(1522443608841/156250000000:ℚ), (49022124209541/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1522443608841/156250000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell13Weight2Data : MinorBoxPowers := ⟨⟨(65869165547,66289817457),(65869165547,66289817457)⟩,⟨(65869165547,66289817457),(65869165547,66289817457)⟩,⟨(84753481049016,84983655852467),(84753481049016,84983655852467)⟩,⟨(252363019703,255596579842),(252363019703,255596579842)⟩,⟨(365581258731347,365895787490234),(367257029428348,367573401639566)⟩⟩

private theorem minor310Cell13Weight2 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4661/37500:ℚ), (1909/9375:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(4661/37500:ℚ), (1909/9375:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(6991513/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(4661/37500:ℚ), (1909/9375:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(4661/37500:ℚ), (1909/9375:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight2First p hp y hy)
  have boundY : minorWeight p (1909/9375 : ℝ) y (197/100 : ℝ)≤minorWeight p (1909/9375 : ℝ) (1909/9375 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (1909/9375 : ℝ) y,minorWeight_swap p (1909/9375 : ℝ) (1909/9375 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(1909/9375 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell13Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (1909/9375:ℚ)) (RatInterval.point_contains (1909/9375:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell13Weight2Data.range (RatInterval.point (1909/9375:ℚ)) (RatInterval.point (1909/9375:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((6991513/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell13Weight3First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(4661/37500 : ℝ)^p) (1909/9375 : ℝ) := by
  let v0 : ℝ := (4661/37500 : ℝ)
  have h0 : (⟨(4661/37500:ℚ), (4661/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4661/37500:ℚ)
  let v2 : ℝ := (1909/9375 : ℝ)
  have h2 : (⟨(1909/9375:ℚ), (1909/9375:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1909/9375:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(10594185131127/1250000000000:ℚ), (93423793003507/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (84753481049016,84983655852467)) (right:=powerIntervalFromScaled (203/100:ℚ) (93159577770318,93423793003507)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(86687681/62500000000:ℚ), (6993097461/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4661/37500:ℚ) (13870028960,13986194922)) (right:=powerIntervalFromScaled (4661/37500:ℚ) (13870028960,13986194922)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10595918884747/1250000000000:ℚ), (93437779198429/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(24412997110457/2500000000000:ℚ), (13501759094173/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(65869165547/10000000000000:ℚ), (66289817457/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1909/9375:ℚ) (65869165547,66289817457)) (right:=powerIntervalFromScaled (1909/9375:ℚ) (65869165547,66289817457)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(273488775351/10000000000000:ℚ), (34437560169/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(24344121990119/2500000000000:ℚ), (107740583978033/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (24344121990119/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight3Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((1909/9375 : ℝ)^p+(4661/37500 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (1909/9375 : ℝ)
  have h0 : (⟨(1909/9375:ℚ), (1909/9375:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1909/9375:ℚ)
  let v2 : ℝ := (4661/37500 : ℝ)
  have h2 : (⟨(4661/37500:ℚ), (4661/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4661/37500:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(65869165547/10000000000000:ℚ), (66289817457/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1909/9375:ℚ) (65869165547,66289817457)) (right:=powerIntervalFromScaled (1909/9375:ℚ) (65869165547,66289817457)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(86687681/62500000000:ℚ), (6993097461/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4661/37500:ℚ) (13870028960,13986194922)) (right:=powerIntervalFromScaled (4661/37500:ℚ) (13870028960,13986194922)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(79739194507/10000000000000:ℚ), (80276012379/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(11482444009/1250000000000:ℚ), (92799070311/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(10594185131127/1250000000000:ℚ), (84983655852467/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (84753481049016,84983655852467)) (right:=powerIntervalFromScaled (197/100:ℚ) (84753481049016,84983655852467)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(175948226657757/5000000000000:ℚ), (353192073722853/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-353100214170781/10000000000000:ℚ), (-351803654245203/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-351803654245203/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell13Weight3Data : MinorBoxPowers := ⟨⟨(65869165547,66289817457),(65869165547,66289817457)⟩,⟨(84753481049016,84983655852467),(84753481049016,84983655852467)⟩,⟨(13870028960,13986194922),(13870028960,13986194922)⟩,⟨(3478690692035,3491424150446),(3478690692035,3491424150446)⟩,⟨(365204490346318,365518604889189),(366877351223588,367193305604521)⟩⟩

private theorem minor310Cell13Weight3 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4661/37500:ℚ), (1909/9375:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(4661/37500:ℚ), (1909/9375:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(4661/37500 : ℝ)^p) : minorWeight p x y z≤(11950237/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(4661/37500:ℚ), (1909/9375:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(4661/37500 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight3First p hp y hy)
  have boundY : minorWeight p (1909/9375 : ℝ) y (4661/37500 : ℝ)≤minorWeight p (1909/9375 : ℝ) (197/100 : ℝ) (4661/37500 : ℝ) := by
    rw [minorWeight_swap p (1909/9375 : ℝ) y,minorWeight_swap p (1909/9375 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(1909/9375 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell13Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (1909/9375:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (4661/37500:ℚ))
  have exactUpper : ((minor310Cell13Weight3Data.range (RatInterval.point (1909/9375:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (4661/37500:ℚ))).hi:ℝ)≤
      (((11950237/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell13Weight4Corner0 : MinorBoxPowers := ⟨⟨(13867119628514,13872874188954),(13867119628514,13872874188954)⟩,⟨(13867119628514,13872874188954),(13867119628514,13872874188954)⟩,⟨(18649379004795,18664134598777),(18649379004795,18664134598777)⟩,⟨(12699508480327,12710050720444),(12699508480327,12710050720444)⟩,⟨(132226697517643,132308302662720),(132352714321572,132434427384811)⟩⟩
private theorem minor310Cell13Weight4Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (868235617/10000000000 : ℝ)≤minorWeight p (83197/75000 : ℝ) (83197/75000 : ℝ) (91397/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (83197/75000:ℚ))
    (RatInterval.point_contains (83197/75000:ℚ)) (RatInterval.point_contains (91397/75000:ℚ))
  have h0 : (((868235617/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight4Corner0.range
    (RatInterval.point (83197/75000:ℚ)) (RatInterval.point (83197/75000:ℚ))
    (RatInterval.point (91397/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight4Corner1 : MinorBoxPowers := ⟨⟨(13867119628514,13872874188954),(13867119628514,13872874188954)⟩,⟨(18649379004795,18664134598777),(18649379004795,18664134598777)⟩,⟨(18649379004795,18664134598777),(18649379004795,18664134598777)⟩,⟨(14151956224882,14169030816623),(14151956224882,14169030816623)⟩,⟨(155966209325487,156068623434038),(156147144358942,156249720566350)⟩⟩
private theorem minor310Cell13Weight4Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (868235617/10000000000 : ℝ)≤minorWeight p (83197/75000 : ℝ) (91397/75000 : ℝ) (91397/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (83197/75000:ℚ))
    (RatInterval.point_contains (91397/75000:ℚ)) (RatInterval.point_contains (91397/75000:ℚ))
  have h0 : (((868235617/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight4Corner1.range
    (RatInterval.point (83197/75000:ℚ)) (RatInterval.point (91397/75000:ℚ))
    (RatInterval.point (91397/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight4Corner2 : MinorBoxPowers := ⟨⟨(18649379004795,18664134598777),(18649379004795,18664134598777)⟩,⟨(13867119628514,13872874188954),(13867119628514,13872874188954)⟩,⟨(18649379004795,18664134598777),(18649379004795,18664134598777)⟩,⟨(14151956224882,14169030816623),(14151956224882,14169030816623)⟩,⟨(155966209325487,156068623434038),(156147144358942,156249720566350)⟩⟩
private theorem minor310Cell13Weight4Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (868235617/10000000000 : ℝ)≤minorWeight p (91397/75000 : ℝ) (83197/75000 : ℝ) (91397/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (91397/75000:ℚ))
    (RatInterval.point_contains (83197/75000:ℚ)) (RatInterval.point_contains (91397/75000:ℚ))
  have h0 : (((868235617/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight4Corner2.range
    (RatInterval.point (91397/75000:ℚ)) (RatInterval.point (83197/75000:ℚ))
    (RatInterval.point (91397/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight4Corner3 : MinorBoxPowers := ⟨⟨(18649379004795,18664134598777),(18649379004795,18664134598777)⟩,⟨(18649379004795,18664134598777),(18649379004795,18664134598777)⟩,⟨(18649379004795,18664134598777),(18649379004795,18664134598777)⟩,⟨(15770520985220,15795486477444),(15770520985220,15795486477444)⟩,⟨(181271540588381,181397088522083),(181512951296231,181638724195137)⟩⟩
private theorem minor310Cell13Weight4Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (868235617/10000000000 : ℝ)≤minorWeight p (91397/75000 : ℝ) (91397/75000 : ℝ) (91397/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (91397/75000:ℚ))
    (RatInterval.point_contains (91397/75000:ℚ)) (RatInterval.point_contains (91397/75000:ℚ))
  have h0 : (((868235617/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight4Corner3.range
    (RatInterval.point (91397/75000:ℚ)) (RatInterval.point (91397/75000:ℚ))
    (RatInterval.point (91397/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight4 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(83197/75000:ℚ), (91397/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(83197/75000:ℚ), (91397/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(83197/75000:ℚ), (91397/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (868235617/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(83197/75000:ℚ), (91397/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight4Corner0Sound p hp) (minor310Cell13Weight4Corner1Sound p hp) (minor310Cell13Weight4Corner2Sound p hp) (minor310Cell13Weight4Corner3Sound p hp)


private def minor310Cell13Weight5Corner0 : MinorBoxPowers := ⟨⟨(4842312779037,4846765534288),(4842312779037,4846765534288)⟩,⟨(9083465966692,9084572734814),(9083465966692,9084572734814)⟩,⟨(10976476002954,10977773885617),(10976476002954,10977773885617)⟩,⟨(7401968808120,7409678015212),(7401968808120,7409678015212)⟩,⟨(46426624054432,46443659602382),(46448139305953,46465187892894)⟩⟩
private theorem minor310Cell13Weight5Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (377349429/2500000000 : ℝ)≤minorWeight p (59603/75000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (59603/75000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((377349429/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight5Corner0.range
    (RatInterval.point (59603/75000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight5Corner1 : MinorBoxPowers := ⟨⟨(4842312779037,4846765534288),(4842312779037,4846765534288)⟩,⟨(10976476002954,10977773885617),(10976476002954,10977773885617)⟩,⟨(10976476002954,10977773885617),(10976476002954,10977773885617)⟩,⟨(7933758152567,7940114793948),(7933758152567,7940114793948)⟩,⟨(52518327386528,52539146014246),(52541576538029,52562409940847)⟩⟩
private theorem minor310Cell13Weight5Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (377349429/2500000000 : ℝ)≤minorWeight p (59603/75000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (59603/75000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((377349429/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight5Corner1.range
    (RatInterval.point (59603/75000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight5Corner2 : MinorBoxPowers := ⟨⟨(6617440764541,6620904516176),(6617440764541,6620904516176)⟩,⟨(9083465966692,9084572734814),(9083465966692,9084572734814)⟩,⟨(10976476002954,10977773885617),(10976476002954,10977773885617)⟩,⟨(8299068063315,8304423748247),(8299068063315,8304423748247)⟩,⟨(52130119102331,52150691383722),(52149417235654,52170001746826)⟩⟩
private theorem minor310Cell13Weight5Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (377349429/2500000000 : ℝ)≤minorWeight p (65803/75000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (65803/75000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((377349429/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight5Corner2.range
    (RatInterval.point (65803/75000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight5Corner3 : MinorBoxPowers := ⟨⟨(6617440764541,6620904516176),(6617440764541,6620904516176)⟩,⟨(10976476002954,10977773885617),(10976476002954,10977773885617)⟩,⟨(10976476002954,10977773885617),(10976476002954,10977773885617)⟩,⟨(8895308885092,8898912708932),(8895308885092,8898912708932)⟩,⟨(58504457129649,58529158334130),(58525338524072,58550053537649)⟩⟩
private theorem minor310Cell13Weight5Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (377349429/2500000000 : ℝ)≤minorWeight p (65803/75000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (65803/75000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((377349429/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight5Corner3.range
    (RatInterval.point (65803/75000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight5 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(59603/75000:ℚ), (65803/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (377349429/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight5Corner0Sound p hp) (minor310Cell13Weight5Corner1Sound p hp) (minor310Cell13Weight5Corner2Sound p hp) (minor310Cell13Weight5Corner3Sound p hp)


private def minor310Cell13Weight6Corner0 : MinorBoxPowers := ⟨⟨(9083465966692,9084572734814),(9083465966692,9084572734814)⟩,⟨(9083465966692,9084572734814),(9083465966692,9084572734814)⟩,⟨(6617440764541,6620904516176),(6617440764541,6620904516176)⟩,⟨(9320007237838,9322278554833),(9320007237838,9322278554833)⟩,⟨(46057399400232,46074211557625),(46075154113477,46091976996783)⟩⟩
private theorem minor310Cell13Weight6Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1828309303/10000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (65803/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (65803/75000:ℚ))
  have h0 : (((1828309303/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (65803/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight6Corner1 : MinorBoxPowers := ⟨⟨(9083465966692,9084572734814),(9083465966692,9084572734814)⟩,⟨(10976476002954,10977773885617),(10976476002954,10977773885617)⟩,⟨(6617440764541,6620904516176),(6617440764541,6620904516176)⟩,⟨(9989596730544,9989632709353),(9989596730544,9989632709353)⟩,⟨(52130119102331,52150691383722),(52149417235654,52170001746826)⟩⟩
private theorem minor310Cell13Weight6Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1828309303/10000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (65803/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (65803/75000:ℚ))
  have h0 : (((1828309303/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (65803/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight6Corner2 : MinorBoxPowers := ⟨⟨(10976476002954,10977773885617),(10976476002954,10977773885617)⟩,⟨(9083465966692,9084572734814),(9083465966692,9084572734814)⟩,⟨(6617440764541,6620904516176),(6617440764541,6620904516176)⟩,⟨(9989596730544,9989632709353),(9989596730544,9989632709353)⟩,⟨(52130119102331,52150691383722),(52149417235654,52170001746826)⟩⟩
private theorem minor310Cell13Weight6Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1828309303/10000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (65803/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (65803/75000:ℚ))
  have h0 : (((1828309303/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (65803/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight6Corner3 : MinorBoxPowers := ⟨⟨(10976476002954,10977773885617),(10976476002954,10977773885617)⟩,⟨(10976476002954,10977773885617),(10976476002954,10977773885617)⟩,⟨(6617440764541,6620904516176),(6617440764541,6620904516176)⟩,⟨(10704760760019,10707292418593),(10704760760019,10707292418593)⟩,⟨(58504457129649,58529158334130),(58525338524072,58550053537649)⟩⟩
private theorem minor310Cell13Weight6Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1828309303/10000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (65803/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (65803/75000:ℚ))
  have h0 : (((1828309303/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (65803/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight6 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(59603/75000:ℚ), (65803/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1828309303/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(59603/75000:ℚ), (65803/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight6Corner0Sound p hp) (minor310Cell13Weight6Corner1Sound p hp) (minor310Cell13Weight6Corner2Sound p hp) (minor310Cell13Weight6Corner3Sound p hp)


private theorem minor310Cell13Weight7First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(6947/75000:ℚ), (17647/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (17647/75000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (17647/75000 : ℝ)
  have h2 : (⟨(17647/75000:ℚ), (17647/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17647/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(548300861/1000000000000:ℚ), (52273735233/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6947/75000:ℚ) (5483008610,5535437913)) (right:=powerIntervalFromScaled (17647/75000:ℚ) (103944129849,104547470466)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1261743507719/156250000000:ℚ), (16193184172037/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (80751584494016,80965920860185)) (right:=powerIntervalFromScaled (97/50:ℚ) (80751584494016,80965920860185)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(40378533751313/5000000000000:ℚ), (81070468330651/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3721285670521/400000000000:ℚ), (93717461390233/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(103944129849/10000000000000:ℚ), (52273735233/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17647/75000:ℚ) (103944129849,104547470466)) (right:=powerIntervalFromScaled (17647/75000:ℚ) (103944129849,104547470466)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(431576027133/10000000000000:ℚ), (434499287257/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(11574705309471/1250000000000:ℚ), (932858853631/100000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (11574705309471/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight7Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((17647/75000 : ℝ)^p+(97/50 : ℝ)^p) (17647/75000 : ℝ) := by
  let v0 : ℝ := (17647/75000 : ℝ)
  have h0 : (⟨(17647/75000:ℚ), (17647/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17647/75000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(103944129849/10000000000000:ℚ), (52273735233/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17647/75000:ℚ) (103944129849,104547470466)) (right:=powerIntervalFromScaled (17647/75000:ℚ) (103944129849,104547470466)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(1261743507719/156250000000:ℚ), (16193184172037/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (80751584494016,80965920860185)) (right:=powerIntervalFromScaled (97/50:ℚ) (80751584494016,80965920860185)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(16171105724773/2000000000000:ℚ), (81070468330651/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(23286392243673/2500000000000:ℚ), (93717461390233/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(431576027133/10000000000000:ℚ), (434499287257/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(18542213937487/2000000000000:ℚ), (932858853631/100000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (18542213937487/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell13Weight7Data : MinorBoxPowers := ⟨⟨(103944129849,104547470466),(103944129849,104547470466)⟩,⟨(103944129849,104547470466),(103944129849,104547470466)⟩,⟨(80751584494016,80965920860185),(80751584494016,80965920860185)⟩,⟨(352501887463,356605937387),(352501887463,356605937387)⟩,⟨(337582057113869,337866063633207),(339095818517953,339381461397731)⟩⟩

private theorem minor310Cell13Weight7 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6947/75000:ℚ), (17647/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(6947/75000:ℚ), (17647/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(5281767/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(6947/75000:ℚ), (17647/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(6947/75000:ℚ), (17647/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight7First p hp y hy)
  have boundY : minorWeight p (17647/75000 : ℝ) y (97/50 : ℝ)≤minorWeight p (17647/75000 : ℝ) (17647/75000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (17647/75000 : ℝ) y,minorWeight_swap p (17647/75000 : ℝ) (17647/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(17647/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell13Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (17647/75000:ℚ)) (RatInterval.point_contains (17647/75000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell13Weight7Data.range (RatInterval.point (17647/75000:ℚ)) (RatInterval.point (17647/75000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((5281767/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell13Weight8First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(6947/75000 : ℝ)^p) (17647/75000 : ℝ) := by
  let v0 : ℝ := (6947/75000 : ℝ)
  have h0 : (⟨(6947/75000:ℚ), (6947/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6947/75000:ℚ)
  let v2 : ℝ := (17647/75000 : ℝ)
  have h2 : (⟨(17647/75000:ℚ), (17647/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17647/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1261743507719/156250000000:ℚ), (97850927707867/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (80751584494016,80965920860185)) (right:=powerIntervalFromScaled (103/50:ℚ) (97568466374055,97850927707867)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(548300861/1000000000000:ℚ), (5535437913/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6947/75000:ℚ) (5483008610,5535437913)) (right:=powerIntervalFromScaled (6947/75000:ℚ) (5483008610,5535437913)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(40378533751313/5000000000000:ℚ), (4892823157289/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3721285670521/400000000000:ℚ), (56561035698261/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(103944129849/10000000000000:ℚ), (52273735233/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17647/75000:ℚ) (103944129849,104547470466)) (right:=powerIntervalFromScaled (17647/75000:ℚ) (103944129849,104547470466)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(431576027133/10000000000000:ℚ), (434499287257/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(11574705309471/1250000000000:ℚ), (112690495369389/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (11574705309471/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight8Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((17647/75000 : ℝ)^p+(6947/75000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (17647/75000 : ℝ)
  have h0 : (⟨(17647/75000:ℚ), (17647/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17647/75000:ℚ)
  let v2 : ℝ := (6947/75000 : ℝ)
  have h2 : (⟨(6947/75000:ℚ), (6947/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6947/75000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(103944129849/10000000000000:ℚ), (52273735233/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17647/75000:ℚ) (103944129849,104547470466)) (right:=powerIntervalFromScaled (17647/75000:ℚ) (103944129849,104547470466)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(548300861/1000000000000:ℚ), (5535437913/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6947/75000:ℚ) (5483008610,5535437913)) (right:=powerIntervalFromScaled (6947/75000:ℚ) (5483008610,5535437913)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(109427138459/10000000000000:ℚ), (110082908379/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(7878753969/625000000000:ℚ), (127255842087/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1261743507719/156250000000:ℚ), (16193184172037/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (80751584494016,80965920860185)) (right:=powerIntervalFromScaled (97/50:ℚ) (80751584494016,80965920860185)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(167640289409577/5000000000000:ℚ), (336494367094929/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-13454732281257/400000000000:ℚ), (-335153322977067/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-335153322977067/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell13Weight8Data : MinorBoxPowers := ⟨⟨(103944129849,104547470466),(103944129849,104547470466)⟩,⟨(80751584494016,80965920860185),(80751584494016,80965920860185)⟩,⟨(5483008610,5535437913),(5483008610,5535437913)⟩,⟨(4039052732208,4051742881373),(4039052732208,4051742881373)⟩,⟨(336891478058864,337174738608292),(338400114611757,338685005241618)⟩⟩

private theorem minor310Cell13Weight8 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6947/75000:ℚ), (17647/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(6947/75000:ℚ), (17647/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(6947/75000 : ℝ)^p) : minorWeight p x y z≤(120268489/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(6947/75000:ℚ), (17647/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(6947/75000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight8First p hp y hy)
  have boundY : minorWeight p (17647/75000 : ℝ) y (6947/75000 : ℝ)≤minorWeight p (17647/75000 : ℝ) (97/50 : ℝ) (6947/75000 : ℝ) := by
    rw [minorWeight_swap p (17647/75000 : ℝ) y,minorWeight_swap p (17647/75000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(17647/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell13Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (17647/75000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (6947/75000:ℚ))
  have exactUpper : ((minor310Cell13Weight8Data.range (RatInterval.point (17647/75000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (6947/75000:ℚ))).hi:ℝ)≤
      (((120268489/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell13Weight9Corner0 : MinorBoxPowers := ⟨⟨(12110219057840,12113161899718),(12110219057840,12113161899718)⟩,⟨(12110219057840,12113161899718),(12110219057840,12113161899718)⟩,⟨(20994557467635,21014327181631),(20994557467635,21014327181631)⟩,⟨(11502206404520,11507797267455),(11502206404520,11507797267455)⟩,⟨(126669131734096,126746006461252),(126790099167969,126867076246875)⟩⟩
private theorem minor310Cell13Weight9Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (193858753/2500000000 : ℝ)≤minorWeight p (79697/75000 : ℝ) (79697/75000 : ℝ) (94897/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (79697/75000:ℚ))
    (RatInterval.point_contains (79697/75000:ℚ)) (RatInterval.point_contains (94897/75000:ℚ))
  have h0 : (((193858753/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight9Corner0.range
    (RatInterval.point (79697/75000:ℚ)) (RatInterval.point (79697/75000:ℚ))
    (RatInterval.point (94897/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight9Corner1 : MinorBoxPowers := ⟨⟨(12110219057840,12113161899718),(12110219057840,12113161899718)⟩,⟨(20994557467635,21014327181631),(20994557467635,21014327181631)⟩,⟨(20994557467635,21014327181631),(20994557467635,21014327181631)⟩,⟨(14064194490815,14080859051784),(14064194490815,14080859051784)⟩,⟨(171305847553405,171422177023971),(171532271149541,171648808556632)⟩⟩
private theorem minor310Cell13Weight9Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (193858753/2500000000 : ℝ)≤minorWeight p (79697/75000 : ℝ) (94897/75000 : ℝ) (94897/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (79697/75000:ℚ))
    (RatInterval.point_contains (94897/75000:ℚ)) (RatInterval.point_contains (94897/75000:ℚ))
  have h0 : (((193858753/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight9Corner1.range
    (RatInterval.point (79697/75000:ℚ)) (RatInterval.point (94897/75000:ℚ))
    (RatInterval.point (94897/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight9Corner2 : MinorBoxPowers := ⟨⟨(20994557467635,21014327181631),(20994557467635,21014327181631)⟩,⟨(12110219057840,12113161899718),(12110219057840,12113161899718)⟩,⟨(20994557467635,21014327181631),(20994557467635,21014327181631)⟩,⟨(14064194490815,14080859051784),(14064194490815,14080859051784)⟩,⟨(171305847553405,171422177023971),(171532271149541,171648808556632)⟩⟩
private theorem minor310Cell13Weight9Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (193858753/2500000000 : ℝ)≤minorWeight p (94897/75000 : ℝ) (79697/75000 : ℝ) (94897/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (94897/75000:ℚ))
    (RatInterval.point_contains (79697/75000:ℚ)) (RatInterval.point_contains (94897/75000:ℚ))
  have h0 : (((193858753/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight9Corner2.range
    (RatInterval.point (94897/75000:ℚ)) (RatInterval.point (79697/75000:ℚ))
    (RatInterval.point (94897/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight9Corner3 : MinorBoxPowers := ⟨⟨(20994557467635,21014327181631),(20994557467635,21014327181631)⟩,⟨(20994557467635,21014327181631),(20994557467635,21014327181631)⟩,⟨(20994557467635,21014327181631),(20994557467635,21014327181631)⟩,⟨(17196836825823,17229239186976),(17196836825823,17229239186976)⟩,⟨(221255351023134,221419137346683),(221606057931414,221770187801302)⟩⟩
private theorem minor310Cell13Weight9Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (193858753/2500000000 : ℝ)≤minorWeight p (94897/75000 : ℝ) (94897/75000 : ℝ) (94897/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (94897/75000:ℚ))
    (RatInterval.point_contains (94897/75000:ℚ)) (RatInterval.point_contains (94897/75000:ℚ))
  have h0 : (((193858753/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight9Corner3.range
    (RatInterval.point (94897/75000:ℚ)) (RatInterval.point (94897/75000:ℚ))
    (RatInterval.point (94897/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight9 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(79697/75000:ℚ), (94897/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(79697/75000:ℚ), (94897/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(79697/75000:ℚ), (94897/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (193858753/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(79697/75000:ℚ), (94897/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight9Corner0Sound p hp) (minor310Cell13Weight9Corner1Sound p hp) (minor310Cell13Weight9Corner2Sound p hp) (minor310Cell13Weight9Corner3Sound p hp)


private def minor310Cell13Weight10Corner0 : MinorBoxPowers := ⟨⟨(4528997446997,4533546432972),(4528997446997,4533546432972)⟩,⟨(8647501394446,8649094201212),(8647501394446,8649094201212)⟩,⟨(11488267713977,11490290603112),(11488267713977,11490290603112)⟩,⟨(7093851993045,7102285101699),(7093851993045,7102285101699)⟩,⟨(45683998075655,45700585035303),(45709448366014,45726050651585)⟩⟩
private theorem minor310Cell13Weight10Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (358262531/2500000000 : ℝ)≤minorWeight p (19451/25000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (19451/25000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((358262531/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight10Corner0.range
    (RatInterval.point (19451/25000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight10Corner1 : MinorBoxPowers := ⟨⟨(4528997446997,4533546432972),(4528997446997,4533546432972)⟩,⟨(11488267713977,11490290603112),(11488267713977,11490290603112)⟩,⟨(11488267713977,11490290603112),(11488267713977,11490290603112)⟩,⟨(7872209753431,7878729396186),(7872209753431,7878729396186)⟩,⟨(54882035164186,54904368362148),(54910895922741,54933247766135)⟩⟩
private theorem minor310Cell13Weight10Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (358262531/2500000000 : ℝ)≤minorWeight p (19451/25000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (19451/25000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((358262531/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight10Corner1.range
    (RatInterval.point (19451/25000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight10Corner2 : MinorBoxPowers := ⟨⟨(7022351011324,7025497863216),(7022351011324,7025497863216)⟩,⟨(8647501394446,8649094201212),(8647501394446,8649094201212)⟩,⟨(11488267713977,11490290603112),(11488267713977,11490290603112)⟩,⟨(8330144434645,8335412373669),(8330144434645,8335412373669)⟩,⟨(53720602387591,53742188276835),(53743113955128,53764714272500)⟩⟩
private theorem minor310Cell13Weight10Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (358262531/2500000000 : ℝ)≤minorWeight p (22351/25000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (22351/25000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((358262531/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight10Corner2.range
    (RatInterval.point (22351/25000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight10Corner3 : MinorBoxPowers := ⟨⟨(7022351011324,7025497863216),(7022351011324,7025497863216)⟩,⟨(11488267713977,11490290603112),(11488267713977,11490290603112)⟩,⟨(11488267713977,11490290603112),(11488267713977,11490290603112)⟩,⟨(9244151742973,9246666045839),(9244151742973,9246666045839)⟩,⟨(63510338279474,63538399523383),(63535964223445,63564042917291)⟩⟩
private theorem minor310Cell13Weight10Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (358262531/2500000000 : ℝ)≤minorWeight p (22351/25000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (22351/25000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((358262531/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight10Corner3.range
    (RatInterval.point (22351/25000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight10 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(19451/25000:ℚ), (22351/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (358262531/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight10Corner0Sound p hp) (minor310Cell13Weight10Corner1Sound p hp) (minor310Cell13Weight10Corner2Sound p hp) (minor310Cell13Weight10Corner3Sound p hp)


private def minor310Cell13Weight11Corner0 : MinorBoxPowers := ⟨⟨(8647501394446,8649094201212),(8647501394446,8649094201212)⟩,⟨(8647501394446,8649094201212),(8647501394446,8649094201212)⟩,⟨(7022351011324,7025497863216),(7022351011324,7025497863216)⟩,⟨(8990167743234,8993479895063),(8990167743234,8993479895063)⟩,⟨(44606407584072,44622348763641),(44625955914569,44641908754108)⟩⟩
private theorem minor310Cell13Weight11Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (17411349/100000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (22351/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (22351/25000:ℚ))
  have h0 : (((17411349/100000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (22351/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight11Corner1 : MinorBoxPowers := ⟨⟨(8647501394446,8649094201212),(8647501394446,8649094201212)⟩,⟨(11488267713977,11490290603112),(11488267713977,11490290603112)⟩,⟨(7022351011324,7025497863216),(7022351011324,7025497863216)⟩,⟨(9976594699558,9976675592238),(9976594699558,9976675592238)⟩,⟨(53720602387591,53742188276835),(53743113955128,53764714272500)⟩⟩
private theorem minor310Cell13Weight11Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (17411349/100000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (22351/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (22351/25000:ℚ))
  have h0 : (((17411349/100000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (22351/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight11Corner2 : MinorBoxPowers := ⟨⟨(11488267713977,11490290603112),(11488267713977,11490290603112)⟩,⟨(8647501394446,8649094201212),(8647501394446,8649094201212)⟩,⟨(7022351011324,7025497863216),(7022351011324,7025497863216)⟩,⟨(9976594699558,9976675592238),(9976594699558,9976675592238)⟩,⟨(53720602387591,53742188276835),(53743113955128,53764714272500)⟩⟩
private theorem minor310Cell13Weight11Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (17411349/100000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (22351/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (22351/25000:ℚ))
  have h0 : (((17411349/100000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (22351/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight11Corner3 : MinorBoxPowers := ⟨⟨(11488267713977,11490290603112),(11488267713977,11490290603112)⟩,⟨(11488267713977,11490290603112),(11488267713977,11490290603112)⟩,⟨(7022351011324,7025497863216),(7022351011324,7025497863216)⟩,⟨(11067357356007,11071255247066),(11067357356007,11071255247066)⟩,⟨(63510338279474,63538399523383),(63535964223445,63564042917291)⟩⟩
private theorem minor310Cell13Weight11Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (17411349/100000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (22351/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (22351/25000:ℚ))
  have h0 : (((17411349/100000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (22351/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight11 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(19451/25000:ℚ), (22351/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (17411349/100000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(19451/25000:ℚ), (22351/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight11Corner0Sound p hp) (minor310Cell13Weight11Corner1Sound p hp) (minor310Cell13Weight11Corner2Sound p hp) (minor310Cell13Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell13Weight12First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(381/6250:ℚ), (3337/12500:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (3337/12500 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (3337/12500 : ℝ)
  have h2 : (⟨(3337/12500:ℚ), (3337/12500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3337/12500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(91512813/625000000000:ℚ), (155653325017/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (381/6250:ℚ) (1464205008,1480681701)) (right:=powerIntervalFromScaled (3337/12500:ℚ) (154833234769,155653325017)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(19220168123851/2500000000000:ℚ), (77079929193161/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (76880672495404,77079929193161)) (right:=powerIntervalFromScaled (191/100:ℚ) (76880672495404,77079929193161)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(19220534175103/2500000000000:ℚ), (38617791259089/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(44284110739437/5000000000000:ℚ), (44642166695507/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(154833234769/10000000000000:ℚ), (155653325017/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3337/12500:ℚ) (154833234769,155653325017)) (right:=powerIntervalFromScaled (3337/12500:ℚ) (154833234769,155653325017)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(16071689769/250000000000:ℚ), (646895218771/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(87921326260103/10000000000000:ℚ), (44320732900127/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (87921326260103/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight12Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((3337/12500 : ℝ)^p+(191/100 : ℝ)^p) (3337/12500 : ℝ) := by
  let v0 : ℝ := (3337/12500 : ℝ)
  have h0 : (⟨(3337/12500:ℚ), (3337/12500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3337/12500:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(154833234769/10000000000000:ℚ), (155653325017/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3337/12500:ℚ) (154833234769,155653325017)) (right:=powerIntervalFromScaled (3337/12500:ℚ) (154833234769,155653325017)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(19220168123851/2500000000000:ℚ), (77079929193161/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (76880672495404,77079929193161)) (right:=powerIntervalFromScaled (191/100:ℚ) (76880672495404,77079929193161)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(77035505730173/10000000000000:ℚ), (38617791259089/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(88744902601159/10000000000000:ℚ), (44642166695507/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(16071689769/250000000000:ℚ), (646895218771/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(22024501845597/2500000000000:ℚ), (44320732900127/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (22024501845597/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell13Weight12Data : MinorBoxPowers := ⟨⟨(154833234769,155653325017),(154833234769,155653325017)⟩,⟨(154833234769,155653325017),(154833234769,155653325017)⟩,⟨(76880672495404,77079929193161),(76880672495404,77079929193161)⟩,⟨(472001740085,477014993716),(472001740085,477014993716)⟩,⟨(311557827176765,311813962080928),(312923516102446,313181101077534)⟩⟩

private theorem minor310Cell13Weight12 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(381/6250:ℚ), (3337/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(381/6250:ℚ), (3337/12500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(15310641/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(381/6250:ℚ), (3337/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(381/6250:ℚ), (3337/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight12First p hp y hy)
  have boundY : minorWeight p (3337/12500 : ℝ) y (191/100 : ℝ)≤minorWeight p (3337/12500 : ℝ) (3337/12500 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (3337/12500 : ℝ) y,minorWeight_swap p (3337/12500 : ℝ) (3337/12500 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(3337/12500 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell13Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (3337/12500:ℚ)) (RatInterval.point_contains (3337/12500:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell13Weight12Data.range (RatInterval.point (3337/12500:ℚ)) (RatInterval.point (3337/12500:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((15310641/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell13Weight13First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(381/6250 : ℝ)^p) (3337/12500 : ℝ) := by
  let v0 : ℝ := (381/6250 : ℝ)
  have h0 : (⟨(381/6250:ℚ), (381/6250:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (381/6250:ℚ)
  let v2 : ℝ := (3337/12500 : ℝ)
  have h2 : (⟨(3337/12500:ℚ), (3337/12500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3337/12500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(19220168123851/2500000000000:ℚ), (25604817672109/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (76880672495404,77079929193161)) (right:=powerIntervalFromScaled (209/100:ℚ) (102117716273021,102419270688436)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(91512813/625000000000:ℚ), (1480681701/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (381/6250:ℚ) (1464205008,1480681701)) (right:=powerIntervalFromScaled (381/6250:ℚ) (1464205008,1480681701)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(19220534175103/2500000000000:ℚ), (102420751370137/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(44284110739437/5000000000000:ℚ), (118398388583879/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(154833234769/10000000000000:ℚ), (155653325017/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3337/12500:ℚ) (154833234769,155653325017)) (right:=powerIntervalFromScaled (3337/12500:ℚ) (154833234769,155653325017)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(16071689769/250000000000:ℚ), (646895218771/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(87921326260103/10000000000000:ℚ), (117755520993119/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (87921326260103/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight13Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((3337/12500 : ℝ)^p+(381/6250 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (3337/12500 : ℝ)
  have h0 : (⟨(3337/12500:ℚ), (3337/12500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3337/12500:ℚ)
  let v2 : ℝ := (381/6250 : ℝ)
  have h2 : (⟨(381/6250:ℚ), (381/6250:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (381/6250:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(154833234769/10000000000000:ℚ), (155653325017/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3337/12500:ℚ) (154833234769,155653325017)) (right:=powerIntervalFromScaled (3337/12500:ℚ) (154833234769,155653325017)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(91512813/625000000000:ℚ), (1480681701/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (381/6250:ℚ) (1464205008,1480681701)) (right:=powerIntervalFromScaled (381/6250:ℚ) (1464205008,1480681701)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(156297439777/10000000000000:ℚ), (78567003359/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(180054650623/10000000000000:ℚ), (181646911767/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(19220168123851/2500000000000:ℚ), (77079929193161/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (76880672495404,77079929193161)) (right:=powerIntervalFromScaled (191/100:ℚ) (76880672495404,77079929193161)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(319208552200917/10000000000000:ℚ), (160172092863389/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-64032826215231/2000000000000:ℚ), (-6380538105783/200000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-6380538105783/200000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell13Weight13Data : MinorBoxPowers := ⟨⟨(154833234769,155653325017),(154833234769,155653325017)⟩,⟨(76880672495404,77079929193161),(76880672495404,77079929193161)⟩,⟨(1464205008,1480681701),(1464205008,1480681701)⟩,⟨(4590356045668,4602740116901),(4590356045668,4602740116901)⟩,⟨(310516862565423,310771893148175),(311875240352036,312131712153918)⟩⟩

private theorem minor310Cell13Weight13 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(381/6250:ℚ), (3337/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(381/6250:ℚ), (3337/12500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(381/6250 : ℝ)^p) : minorWeight p x y z≤(148228347/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(381/6250:ℚ), (3337/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(381/6250 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight13First p hp y hy)
  have boundY : minorWeight p (3337/12500 : ℝ) y (381/6250 : ℝ)≤minorWeight p (3337/12500 : ℝ) (191/100 : ℝ) (381/6250 : ℝ) := by
    rw [minorWeight_swap p (3337/12500 : ℝ) y,minorWeight_swap p (3337/12500 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(3337/12500 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell13Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (3337/12500:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (381/6250:ℚ))
  have exactUpper : ((minor310Cell13Weight13Data.range (RatInterval.point (3337/12500:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (381/6250:ℚ))).hi:ℝ)≤
      (((148228347/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell13Weight14Corner0 : MinorBoxPowers := ⟨⟨(10511751192958,10512416985406),(10511751192958,10512416985406)⟩,⟨(10511751192958,10512416985406),(10511751192958,10512416985406)⟩,⟨(23533456146166,23559029454455),(23533456146166,23559029454455)⟩,⟨(10371551019596,10372864886123),(10371551019596,10372864886123)⟩,⟨(123582466092199,123656738581384),(123708063132185,123782441150177)⟩⟩
private theorem minor310Cell13Weight14Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (347697407/5000000000 : ℝ)≤minorWeight p (25399/25000 : ℝ) (25399/25000 : ℝ) (32799/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (25399/25000:ℚ))
    (RatInterval.point_contains (25399/25000:ℚ)) (RatInterval.point_contains (32799/25000:ℚ))
  have h0 : (((347697407/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight14Corner0.range
    (RatInterval.point (25399/25000:ℚ)) (RatInterval.point (25399/25000:ℚ))
    (RatInterval.point (32799/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight14Corner1 : MinorBoxPowers := ⟨⟨(10511751192958,10512416985406),(10511751192958,10512416985406)⟩,⟨(23533456146166,23559029454455),(23533456146166,23559029454455)⟩,⟨(23533456146166,23559029454455),(23533456146166,23559029454455)⟩,⟨(13924075789149,13940089667709),(13924075789149,13940089667709)⟩,⟨(190249454351265,190383419490814),(190537622719297,190671859734562)⟩⟩
private theorem minor310Cell13Weight14Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (347697407/5000000000 : ℝ)≤minorWeight p (25399/25000 : ℝ) (32799/25000 : ℝ) (32799/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (25399/25000:ℚ))
    (RatInterval.point_contains (32799/25000:ℚ)) (RatInterval.point_contains (32799/25000:ℚ))
  have h0 : (((347697407/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight14Corner1.range
    (RatInterval.point (25399/25000:ℚ)) (RatInterval.point (32799/25000:ℚ))
    (RatInterval.point (32799/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight14Corner2 : MinorBoxPowers := ⟨⟨(23533456146166,23559029454455),(23533456146166,23559029454455)⟩,⟨(10511751192958,10512416985406),(10511751192958,10512416985406)⟩,⟨(23533456146166,23559029454455),(23533456146166,23559029454455)⟩,⟨(13924075789149,13940089667709),(13924075789149,13940089667709)⟩,⟨(190249454351265,190383419490814),(190537622719297,190671859734562)⟩⟩
private theorem minor310Cell13Weight14Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (347697407/5000000000 : ℝ)≤minorWeight p (32799/25000 : ℝ) (25399/25000 : ℝ) (32799/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (32799/25000:ℚ))
    (RatInterval.point_contains (25399/25000:ℚ)) (RatInterval.point_contains (32799/25000:ℚ))
  have h0 : (((347697407/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight14Corner2.range
    (RatInterval.point (32799/25000:ℚ)) (RatInterval.point (25399/25000:ℚ))
    (RatInterval.point (32799/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight14Corner3 : MinorBoxPowers := ⟨⟨(23533456146166,23559029454455),(23533456146166,23559029454455)⟩,⟨(23533456146166,23559029454455),(23533456146166,23559029454455)⟩,⟨(23533456146166,23559029454455),(23533456146166,23559029454455)⟩,⟨(18693432276005,18734081864282),(18693432276005,18734081864282)⟩,⟨(268115785658655,268326577822378),(268606243802151,268817538960925)⟩⟩
private theorem minor310Cell13Weight14Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (347697407/5000000000 : ℝ)≤minorWeight p (32799/25000 : ℝ) (32799/25000 : ℝ) (32799/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (32799/25000:ℚ))
    (RatInterval.point_contains (32799/25000:ℚ)) (RatInterval.point_contains (32799/25000:ℚ))
  have h0 : (((347697407/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight14Corner3.range
    (RatInterval.point (32799/25000:ℚ)) (RatInterval.point (32799/25000:ℚ))
    (RatInterval.point (32799/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight14 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(25399/25000:ℚ), (32799/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(25399/25000:ℚ), (32799/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(25399/25000:ℚ), (32799/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (347697407/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(25399/25000:ℚ), (32799/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight14Corner0Sound p hp) (minor310Cell13Weight14Corner1Sound p hp) (minor310Cell13Weight14Corner2Sound p hp) (minor310Cell13Weight14Corner3Sound p hp)


private def minor310Cell13Weight15Corner0 : MinorBoxPowers := ⟨⟨(4229823256548,4234438504158),(4229823256548,4234438504158)⟩,⟨(8226053050067,8228089263457),(8226053050067,8228089263457)⟩,⟨(12016115310642,12018916300730),(12016115310642,12018916300730)⟩,⟨(6793016912254,6802112238898),(6793016912254,6802112238898)⟩,⟨(45084767826499,45100994919090),(45114075377273,45130320026394)⟩⟩
private theorem minor310Cell13Weight15Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (339324947/2500000000 : ℝ)≤minorWeight p (57103/75000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (57103/75000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((339324947/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight15Corner0.range
    (RatInterval.point (57103/75000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight15Corner1 : MinorBoxPowers := ⟨⟨(4229823256548,4234438504158),(4229823256548,4234438504158)⟩,⟨(12016115310642,12018916300730),(12016115310642,12018916300730)⟩,⟨(12016115310642,12018916300730),(12016115310642,12018916300730)⟩,⟨(7805136045358,7811831430917),(7805136045358,7811831430917)⟩,⟨(57445901820521,57469905339670),(57480852796338,57504879277406)⟩⟩
private theorem minor310Cell13Weight15Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (339324947/2500000000 : ℝ)≤minorWeight p (57103/75000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (57103/75000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((339324947/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight15Corner1.range
    (RatInterval.point (57103/75000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight15Corner2 : MinorBoxPowers := ⟨⟨(7443866842055,7446652394307),(7443866842055,7446652394307)⟩,⟨(8226053050067,8228089263457),(8226053050067,8228089263457)⟩,⟨(12016115310642,12018916300730),(12016115310642,12018916300730)⟩,⟨(8355594646814,8360790427700),(8355594646814,8360790427700)⟩,⟨(55489444424771,55512170800787),(55515155470175,55537898524232)⟩⟩
private theorem minor310Cell13Weight15Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (339324947/2500000000 : ℝ)≤minorWeight p (68303/75000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (68303/75000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((339324947/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight15Corner2.range
    (RatInterval.point (68303/75000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight15Corner3 : MinorBoxPowers := ⟨⟨(7443866842055,7446652394307),(7443866842055,7446652394307)⟩,⟨(12016115310642,12018916300730),(12016115310642,12018916300730)⟩,⟨(12016115310642,12018916300730),(12016115310642,12018916300730)⟩,⟨(9600528572305,9601882938204),(9600528572305,9601882938204)⟩,⟨(68860933285850,68892690191173),(68891813694942,68923592225665)⟩⟩
private theorem minor310Cell13Weight15Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (339324947/2500000000 : ℝ)≤minorWeight p (68303/75000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (68303/75000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((339324947/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight15Corner3.range
    (RatInterval.point (68303/75000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight15 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(57103/75000:ℚ), (68303/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (339324947/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight15Corner0Sound p hp) (minor310Cell13Weight15Corner1Sound p hp) (minor310Cell13Weight15Corner2Sound p hp) (minor310Cell13Weight15Corner3Sound p hp)


private def minor310Cell13Weight16Corner0 : MinorBoxPowers := ⟨⟨(8226053050067,8228089263457),(8226053050067,8228089263457)⟩,⟨(8226053050067,8228089263457),(8226053050067,8228089263457)⟩,⟨(7443866842055,7446652394307),(7443866842055,7446652394307)⟩,⟨(8667055897524,8671347180200),(8667055897524,8671347180200)⟩,⟨(43313428127178,43328602677028),(43334347749748,43349534630484)⟩⟩
private theorem minor310Cell13Weight16Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1659345451/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (68303/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (68303/75000:ℚ))
  have h0 : (((1659345451/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (68303/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight16Corner1 : MinorBoxPowers := ⟨⟨(8226053050067,8228089263457),(8226053050067,8228089263457)⟩,⟨(12016115310642,12018916300730),(12016115310642,12018916300730)⟩,⟨(7443866842055,7446652394307),(7443866842055,7446652394307)⟩,⟨(9958395697626,9958539358306),(9958395697626,9958539358306)⟩,⟨(55489444424771,55512170800787),(55515155470175,55537898524232)⟩⟩
private theorem minor310Cell13Weight16Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1659345451/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (68303/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (68303/75000:ℚ))
  have h0 : (((1659345451/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (68303/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight16Corner2 : MinorBoxPowers := ⟨⟨(12016115310642,12018916300730),(12016115310642,12018916300730)⟩,⟨(8226053050067,8228089263457),(8226053050067,8228089263457)⟩,⟨(7443866842055,7446652394307),(7443866842055,7446652394307)⟩,⟨(9958395697626,9958539358306),(9958395697626,9958539358306)⟩,⟨(55489444424771,55512170800787),(55515155470175,55537898524232)⟩⟩
private theorem minor310Cell13Weight16Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1659345451/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (68303/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (68303/75000:ℚ))
  have h0 : (((1659345451/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (68303/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight16Corner3 : MinorBoxPowers := ⟨⟨(12016115310642,12018916300730),(12016115310642,12018916300730)⟩,⟨(12016115310642,12018916300730),(12016115310642,12018916300730)⟩,⟨(7443866842055,7446652394307),(7443866842055,7446652394307)⟩,⟨(11436804926616,11442137450488),(11436804926616,11442137450488)⟩,⟨(68860933285850,68892690191173),(68891813694942,68923592225665)⟩⟩
private theorem minor310Cell13Weight16Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1659345451/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (68303/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (68303/75000:ℚ))
  have h0 : (((1659345451/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (68303/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight16 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(57103/75000:ℚ), (68303/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1659345451/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(57103/75000:ℚ), (68303/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight16Corner0Sound p hp) (minor310Cell13Weight16Corner1Sound p hp) (minor310Cell13Weight16Corner2Sound p hp) (minor310Cell13Weight16Corner3Sound p hp)


private theorem minor310Cell13Weight17First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(2197/75000:ℚ), (22397/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (22397/75000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (22397/75000 : ℝ)
  have h2 : (⟨(22397/75000:ℚ), (22397/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22397/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(18114749/1250000000000:ℚ), (221618139687/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2197/75000:ℚ) (144917992,146978984)) (right:=powerIntervalFromScaled (22397/75000:ℚ) (220549368872,221618139687)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(18284603601557/2500000000000:ℚ), (916541607969/125000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (73138414406228,73323328637520)) (right:=powerIntervalFromScaled (47/25:ℚ) (73138414406228,73323328637520)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3656927966211/500000000000:ℚ), (73544946777207/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(84255620341501/10000000000000:ℚ), (21254489618613/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(27568671109/1250000000000:ℚ), (221618139687/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22397/75000:ℚ) (220549368872,221618139687)) (right:=powerIntervalFromScaled (22397/75000:ℚ) (220549368872,221618139687)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(228930244889/2500000000000:ℚ), (46052249427/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(83334575352961/10000000000000:ℚ), (5256389843431/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (83334575352961/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight17Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((22397/75000 : ℝ)^p+(47/25 : ℝ)^p) (22397/75000 : ℝ) := by
  let v0 : ℝ := (22397/75000 : ℝ)
  have h0 : (⟨(22397/75000:ℚ), (22397/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22397/75000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(27568671109/1250000000000:ℚ), (221618139687/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22397/75000:ℚ) (220549368872,221618139687)) (right:=powerIntervalFromScaled (22397/75000:ℚ) (220549368872,221618139687)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(18284603601557/2500000000000:ℚ), (916541607969/125000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (73138414406228,73323328637520)) (right:=powerIntervalFromScaled (47/25:ℚ) (73138414406228,73323328637520)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(733589637751/100000000000:ℚ), (73544946777207/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(16901905253783/2000000000000:ℚ), (21254489618613/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(228930244889/2500000000000:ℚ), (46052249427/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(668707850243/80000000000:ℚ), (5256389843431/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (668707850243/80000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell13Weight17Data : MinorBoxPowers := ⟨⟨(220549368872,221618139687),(220549368872,221618139687)⟩,⟨(220549368872,221618139687),(220549368872,221618139687)⟩,⟨(73138414406228,73323328637520),(73138414406228,73323328637520)⟩,⟨(611641989442,617584323536),(611641989442,617584323536)⟩,⟨(287426952690625,287657707921172),(288657579415185,288889617562911)⟩⟩

private theorem minor310Cell13Weight17 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2197/75000:ℚ), (22397/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(2197/75000:ℚ), (22397/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(10743327/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(2197/75000:ℚ), (22397/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(2197/75000:ℚ), (22397/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight17First p hp y hy)
  have boundY : minorWeight p (22397/75000 : ℝ) y (47/25 : ℝ)≤minorWeight p (22397/75000 : ℝ) (22397/75000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (22397/75000 : ℝ) y,minorWeight_swap p (22397/75000 : ℝ) (22397/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(22397/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell13Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (22397/75000:ℚ)) (RatInterval.point_contains (22397/75000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell13Weight17Data.range (RatInterval.point (22397/75000:ℚ)) (RatInterval.point (22397/75000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((10743327/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell13Weight18First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(2197/75000 : ℝ)^p) (22397/75000 : ℝ) := by
  let v0 : ℝ := (2197/75000 : ℝ)
  have h0 : (⟨(2197/75000:ℚ), (2197/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2197/75000:ℚ)
  let v2 : ℝ := (22397/75000 : ℝ)
  have h2 : (⟨(22397/75000:ℚ), (22397/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22397/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(18284603601557/2500000000000:ℚ), (107131201856007/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (73138414406228,73323328637520)) (right:=powerIntervalFromScaled (53/25:ℚ) (106809684849458,107131201856007)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(18114749/1250000000000:ℚ), (18372373/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2197/75000:ℚ) (144917992,146978984)) (right:=powerIntervalFromScaled (2197/75000:ℚ) (144917992,146978984)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3656927966211/500000000000:ℚ), (107131348834991/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(84255620341501/10000000000000:ℚ), (495375357013/40000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(27568671109/1250000000000:ℚ), (221618139687/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22397/75000:ℚ) (220549368872,221618139687)) (right:=powerIntervalFromScaled (22397/75000:ℚ) (220549368872,221618139687)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(228930244889/2500000000000:ℚ), (46052249427/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(83334575352961/10000000000000:ℚ), (61464059136847/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (83334575352961/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight18Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((22397/75000 : ℝ)^p+(2197/75000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (22397/75000 : ℝ)
  have h0 : (⟨(22397/75000:ℚ), (22397/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22397/75000:ℚ)
  let v2 : ℝ := (2197/75000 : ℝ)
  have h2 : (⟨(2197/75000:ℚ), (2197/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2197/75000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(27568671109/1250000000000:ℚ), (221618139687/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22397/75000:ℚ) (220549368872,221618139687)) (right:=powerIntervalFromScaled (22397/75000:ℚ) (220549368872,221618139687)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(18114749/1250000000000:ℚ), (18372373/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2197/75000:ℚ) (144917992,146978984)) (right:=powerIntervalFromScaled (2197/75000:ℚ) (144917992,146978984)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(13793392929/625000000000:ℚ), (221765118671/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(254239818467/10000000000000:ℚ), (500704057/19531250000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(18284603601557/2500000000000:ℚ), (916541607969/125000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (73138414406228,73323328637520)) (right:=powerIntervalFromScaled (47/25:ℚ) (73138414406228,73323328637520)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(151835348307329/5000000000000:ℚ), (152365876908767/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-304477513999067/10000000000000:ℚ), (-151707168068737/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-151707168068737/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell13Weight18Data : MinorBoxPowers := ⟨⟨(220549368872,221618139687),(220549368872,221618139687)⟩,⟨(73138414406228,73323328637520),(73138414406228,73323328637520)⟩,⟨(144917992,146978984),(144917992,146978984)⟩,⟨(5130682259638,5142543501303),(5130682259638,5142543501303)⟩,⟨(285979635279738,286208883308241),(287200737550588,287431257090883)⟩⟩

private theorem minor310Cell13Weight18 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2197/75000:ℚ), (22397/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(2197/75000:ℚ), (22397/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(2197/75000 : ℝ)^p) : minorWeight p x y z≤(89911009/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(2197/75000:ℚ), (22397/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(2197/75000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight18First p hp y hy)
  have boundY : minorWeight p (22397/75000 : ℝ) y (2197/75000 : ℝ)≤minorWeight p (22397/75000 : ℝ) (47/25 : ℝ) (2197/75000 : ℝ) := by
    rw [minorWeight_swap p (22397/75000 : ℝ) y,minorWeight_swap p (22397/75000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(22397/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell13Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (22397/75000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (2197/75000:ℚ))
  have exactUpper : ((minor310Cell13Weight18Data.range (RatInterval.point (22397/75000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (2197/75000:ℚ))).hi:ℝ)≤
      (((89911009/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell13Weight19Corner0 : MinorBoxPowers := ⟨⟨(9062597509166,9063728156688),(9062597509166,9063728156688)⟩,⟨(9062597509166,9063728156688),(9062597509166,9063728156688)⟩,⟨(26274328412742,26306557798303),(26274328412742,26306557798303)⟩,⟨(9304316644616,9306638398122),(9304316644616,9306638398122)⟩,⟨(122848567857208,122922224323743),(123009197614864,123082988822078)⟩⟩
private theorem minor310Cell13Weight19Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (312997879/5000000000 : ℝ)≤minorWeight p (72697/75000 : ℝ) (72697/75000 : ℝ) (101897/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (72697/75000:ℚ))
    (RatInterval.point_contains (72697/75000:ℚ)) (RatInterval.point_contains (101897/75000:ℚ))
  have h0 : (((312997879/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight19Corner0.range
    (RatInterval.point (72697/75000:ℚ)) (RatInterval.point (72697/75000:ℚ))
    (RatInterval.point (101897/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight19Corner1 : MinorBoxPowers := ⟨⟨(9062597509166,9063728156688),(9062597509166,9063728156688)⟩,⟨(26274328412742,26306557798303),(26274328412742,26306557798303)⟩,⟨(26274328412742,26306557798303),(26274328412742,26306557798303)⟩,⟨(13731809662526,13746938711901),(13731809662526,13746938711901)⟩,⟨(213203060893846,213358996341470),(213585130292212,213741436629826)⟩⟩
private theorem minor310Cell13Weight19Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (312997879/5000000000 : ℝ)≤minorWeight p (72697/75000 : ℝ) (101897/75000 : ℝ) (101897/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (72697/75000:ℚ))
    (RatInterval.point_contains (101897/75000:ℚ)) (RatInterval.point_contains (101897/75000:ℚ))
  have h0 : (((312997879/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight19Corner1.range
    (RatInterval.point (72697/75000:ℚ)) (RatInterval.point (101897/75000:ℚ))
    (RatInterval.point (101897/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight19Corner2 : MinorBoxPowers := ⟨⟨(26274328412742,26306557798303),(26274328412742,26306557798303)⟩,⟨(9062597509166,9063728156688),(9062597509166,9063728156688)⟩,⟨(26274328412742,26306557798303),(26274328412742,26306557798303)⟩,⟨(13731809662526,13746938711901),(13731809662526,13746938711901)⟩,⟨(213203060893846,213358996341470),(213585130292212,213741436629826)⟩⟩
private theorem minor310Cell13Weight19Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (312997879/5000000000 : ℝ)≤minorWeight p (101897/75000 : ℝ) (72697/75000 : ℝ) (101897/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (101897/75000:ℚ))
    (RatInterval.point_contains (72697/75000:ℚ)) (RatInterval.point_contains (101897/75000:ℚ))
  have h0 : (((312997879/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight19Corner2.range
    (RatInterval.point (101897/75000:ℚ)) (RatInterval.point (72697/75000:ℚ))
    (RatInterval.point (101897/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight19Corner3 : MinorBoxPowers := ⟨⟨(26274328412742,26306557798303),(26274328412742,26306557798303)⟩,⟨(26274328412742,26306557798303),(26274328412742,26306557798303)⟩,⟨(26274328412742,26306557798303),(26274328412742,26306557798303)⟩,⟨(20261085532875,20310822510329),(20261085532875,20310822510329)⟩,⟨(322726528589815,322994563755279),(323392958024616,323661706226617)⟩⟩
private theorem minor310Cell13Weight19Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (312997879/5000000000 : ℝ)≤minorWeight p (101897/75000 : ℝ) (101897/75000 : ℝ) (101897/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (101897/75000:ℚ))
    (RatInterval.point_contains (101897/75000:ℚ)) (RatInterval.point_contains (101897/75000:ℚ))
  have h0 : (((312997879/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight19Corner3.range
    (RatInterval.point (101897/75000:ℚ)) (RatInterval.point (101897/75000:ℚ))
    (RatInterval.point (101897/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight19 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(72697/75000:ℚ), (101897/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(72697/75000:ℚ), (101897/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(72697/75000:ℚ), (101897/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (312997879/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(72697/75000:ℚ), (101897/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight19Corner0Sound p hp) (minor310Cell13Weight19Corner1Sound p hp) (minor310Cell13Weight19Corner2Sound p hp) (minor310Cell13Weight19Corner3Sound p hp)


private def minor310Cell13Weight20Corner0 : MinorBoxPowers := ⟨⟨(3944440622342,3949094095341),(3944440622342,3949094095341)⟩,⟨(7818857687466,7821296348484),(7818857687466,7821296348484)⟩,⟨(12560284578320,12563918576285),(12560284578320,12563918576285)⟩,⟨(6499422693235,6509119946383),(6499422693235,6509119946383)⟩,⟨(44625636760129,44641589409286),(44658756177719,44674728586192)⟩⟩
private theorem minor310Cell13Weight20Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1282639151/10000000000 : ℝ)≤minorWeight p (55853/75000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (55853/75000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1282639151/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight20Corner0.range
    (RatInterval.point (55853/75000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight20Corner1 : MinorBoxPowers := ⟨⟨(3944440622342,3949094095341),(3944440622342,3949094095341)⟩,⟨(12560284578320,12563918576285),(12560284578320,12563918576285)⟩,⟨(12560284578320,12563918576285),(12560284578320,12563918576285)⟩,⟨(7732556893468,7739440205441),(7732556893468,7739440205441)⟩,⟨(60218862530427,60244703365587),(60260431566566,60286300180533)⟩⟩
private theorem minor310Cell13Weight20Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1282639151/10000000000 : ℝ)≤minorWeight p (55853/75000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (55853/75000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1282639151/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight20Corner1.range
    (RatInterval.point (55853/75000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight20Corner2 : MinorBoxPowers := ⟨⟨(7882346623438,7884724268124),(7882346623438,7884724268124)⟩,⟨(7818857687466,7821296348484),(7818857687466,7821296348484)⟩,⟨(12560284578320,12563918576285),(12560284578320,12563918576285)⟩,⟨(8375411708898,8380551117870),(8375411708898,8380551117870)⟩,⟨(57443969365628,57467971615350),(57472875056369,57496896295814)⟩⟩
private theorem minor310Cell13Weight20Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1282639151/10000000000 : ℝ)≤minorWeight p (69553/75000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (69553/75000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1282639151/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight20Corner2.range
    (RatInterval.point (69553/75000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight20Corner3 : MinorBoxPowers := ⟨⟨(7882346623438,7884724268124),(7882346623438,7884724268124)⟩,⟨(12560284578320,12563918576285),(12560284578320,12563918576285)⟩,⟨(12560284578320,12563918576285),(12560284578320,12563918576285)⟩,⟨(9964476939264,9964599638609),(9964476939264,9964599638609)⟩,⟨(74574318823624,74610131650707),(74610998770141,74646837983326)⟩⟩
private theorem minor310Cell13Weight20Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1282639151/10000000000 : ℝ)≤minorWeight p (69553/75000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (69553/75000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1282639151/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight20Corner3.range
    (RatInterval.point (69553/75000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight20 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(55853/75000:ℚ), (69553/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1282639151/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight20Corner0Sound p hp) (minor310Cell13Weight20Corner1Sound p hp) (minor310Cell13Weight20Corner2Sound p hp) (minor310Cell13Weight20Corner3Sound p hp)


private def minor310Cell13Weight21Corner0 : MinorBoxPowers := ⟨⟨(7818857687466,7821296348484),(7818857687466,7821296348484)⟩,⟨(7818857687466,7821296348484),(7818857687466,7821296348484)⟩,⟨(7882346623438,7884724268124),(7882346623438,7884724268124)⟩,⟨(8350638551028,8355848404765),(8350638551028,8355848404765)⟩,⟨(42173026877796,42187532915515),(42194919348061,42209438150533)⟩⟩
private theorem minor310Cell13Weight21Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (791268159/5000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (69553/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (69553/75000:ℚ))
  have h0 : (((791268159/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (69553/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight21Corner1 : MinorBoxPowers := ⟨⟨(7818857687466,7821296348484),(7818857687466,7821296348484)⟩,⟨(12560284578320,12563918576285),(12560284578320,12563918576285)⟩,⟨(7882346623438,7884724268124),(7882346623438,7884724268124)⟩,⟨(9935003574983,9935227746163),(9935003574983,9935227746163)⟩,⟨(57443969365628,57467971615350),(57472875056369,57496896295814)⟩⟩
private theorem minor310Cell13Weight21Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (791268159/5000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (69553/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (69553/75000:ℚ))
  have h0 : (((791268159/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (69553/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight21Corner2 : MinorBoxPowers := ⟨⟨(12560284578320,12563918576285),(12560284578320,12563918576285)⟩,⟨(7818857687466,7821296348484),(7818857687466,7821296348484)⟩,⟨(7882346623438,7884724268124),(7882346623438,7884724268124)⟩,⟨(9935003574983,9935227746163),(9935003574983,9935227746163)⟩,⟨(57443969365628,57467971615350),(57472875056369,57496896295814)⟩⟩
private theorem minor310Cell13Weight21Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (791268159/5000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (69553/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (69553/75000:ℚ))
  have h0 : (((791268159/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (69553/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight21Corner3 : MinorBoxPowers := ⟨⟨(12560284578320,12563918576285),(12560284578320,12563918576285)⟩,⟨(12560284578320,12563918576285),(12560284578320,12563918576285)⟩,⟨(7882346623438,7884724268124),(7882346623438,7884724268124)⟩,⟨(11813133219579,11819969865992),(11813133219579,11819969865992)⟩,⟨(74574318823624,74610131650707),(74610998770141,74646837983326)⟩⟩
private theorem minor310Cell13Weight21Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (791268159/5000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (69553/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (69553/75000:ℚ))
  have h0 : (((791268159/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (69553/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight21 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(55853/75000:ℚ), (69553/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (791268159/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(55853/75000:ℚ), (69553/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight21Corner0Sound p hp) (minor310Cell13Weight21Corner1Sound p hp) (minor310Cell13Weight21Corner2Sound p hp) (minor310Cell13Weight21Corner3Sound p hp)


private theorem minor310Cell13Weight22First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (6193/18750:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (6193/18750 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (6193/18750 : ℝ)
  have h2 : (⟨(6193/18750:ℚ), (6193/18750:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6193/18750:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (60897882277/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (6193/18750:ℚ) (303143174267,304489411385)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(69522485137573/10000000000000:ℚ), (69693772736287/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69522485137573,69693772736287)) (right:=powerIntervalFromScaled (37/20:ℚ) (69522485137573,69693772736287)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(69522485137573/10000000000000:ℚ), (8749782768459/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(20022475719621/2500000000000:ℚ), (80917991042709/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(303143174267/10000000000000:ℚ), (60897882277/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6193/18750:ℚ) (303143174267,304489411385)) (right:=powerIntervalFromScaled (6193/18750:ℚ) (303143174267,304489411385)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(314662614889/2500000000000:ℚ), (1265457993717/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(78824444884767/10000000000000:ℚ), (79659340583153/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (78824444884767/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight22Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((6193/18750 : ℝ)^p+(37/20 : ℝ)^p) (6193/18750 : ℝ) := by
  let v0 : ℝ := (6193/18750 : ℝ)
  have h0 : (⟨(6193/18750:ℚ), (6193/18750:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6193/18750:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(303143174267/10000000000000:ℚ), (60897882277/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6193/18750:ℚ) (303143174267,304489411385)) (right:=powerIntervalFromScaled (6193/18750:ℚ) (303143174267,304489411385)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(69522485137573/10000000000000:ℚ), (69693772736287/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69522485137573,69693772736287)) (right:=powerIntervalFromScaled (37/20:ℚ) (69522485137573,69693772736287)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(436410176949/62500000000:ℚ), (8749782768459/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(80439123815239/10000000000000:ℚ), (80917991042709/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(314662614889/2500000000000:ℚ), (1265457993717/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(39586832910761/5000000000000:ℚ), (79659340583153/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (39586832910761/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell13Weight22Data : MinorBoxPowers := ⟨⟨(303143174267,304489411385),(303143174267,304489411385)⟩,⟨(303143174267,304489411385),(303143174267,304489411385)⟩,⟨(69522485137573,69693772736287),(69522485137573,69693772736287)⟩,⟨(772140541746,779013811423),(772140541746,779013811423)⟩,⟨(265108937049899,265316650210751),(266216612428281,266425458900833)⟩⟩

private theorem minor310Cell13Weight22 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (6193/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (6193/18750:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(29384669/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (6193/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (6193/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight22First p hp y hy)
  have boundY : minorWeight p (6193/18750 : ℝ) y (37/20 : ℝ)≤minorWeight p (6193/18750 : ℝ) (6193/18750 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (6193/18750 : ℝ) y,minorWeight_swap p (6193/18750 : ℝ) (6193/18750 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(6193/18750 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell13Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (6193/18750:ℚ)) (RatInterval.point_contains (6193/18750:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell13Weight22Data.range (RatInterval.point (6193/18750:ℚ)) (RatInterval.point (6193/18750:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((29384669/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell13Weight23First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (6193/18750 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (6193/18750 : ℝ)
  have h2 : (⟨(6193/18750:ℚ), (6193/18750:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6193/18750:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(69522485137573/10000000000000:ℚ), (111989106456851/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69522485137573,69693772736287)) (right:=powerIntervalFromScaled (43/20:ℚ) (111646734634916,111989106456851)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(69522485137573/10000000000000:ℚ), (111989106456853/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(20022475719621/2500000000000:ℚ), (129459407064123/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(303143174267/10000000000000:ℚ), (60897882277/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6193/18750:ℚ) (303143174267,304489411385)) (right:=powerIntervalFromScaled (6193/18750:ℚ) (303143174267,304489411385)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(314662614889/2500000000000:ℚ), (1265457993717/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(78824444884767/10000000000000:ℚ), (128200756604567/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (78824444884767/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight23Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((6193/18750 : ℝ)^p+(0 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (6193/18750 : ℝ)
  have h0 : (⟨(6193/18750:ℚ), (6193/18750:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6193/18750:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(303143174267/10000000000000:ℚ), (60897882277/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6193/18750:ℚ) (303143174267,304489411385)) (right:=powerIntervalFromScaled (6193/18750:ℚ) (303143174267,304489411385)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(303143174267/10000000000000:ℚ), (304489411387/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(69844187351/2000000000000:ℚ), (87997439891/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(69522485137573/10000000000000:ℚ), (69693772736287/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69522485137573,69693772736287)) (right:=powerIntervalFromScaled (37/20:ℚ) (69522485137573,69693772736287)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(288657358291203/10000000000000:ℚ), (289647319492009/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-144649049277627/5000000000000:ℚ), (-288305368531639/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-288305368531639/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell13Weight23Data : MinorBoxPowers := ⟨⟨(303143174267,304489411385),(303143174267,304489411385)⟩,⟨(69522485137573,69693772736287),(69522485137573,69693772736287)⟩,⟨(0,2),(0,2)⟩,⟨(5658465808877,5669625980558),(5658465808877,5669625980558)⟩,⟨(263183401183239,263389146880753),(264279256350076,264486121352787)⟩⟩

private theorem minor310Cell13Weight23 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (6193/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (6193/18750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(53856227/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (6193/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight23First p hp y hy)
  have boundY : minorWeight p (6193/18750 : ℝ) y (0 : ℝ)≤minorWeight p (6193/18750 : ℝ) (37/20 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (6193/18750 : ℝ) y,minorWeight_swap p (6193/18750 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(6193/18750 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell13Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (6193/18750:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell13Weight23Data.range (RatInterval.point (6193/18750:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((53856227/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell13Weight24Corner0 : MinorBoxPowers := ⟨⟨(7755718989372,7758217682749),(7755718989372,7758217682749)⟩,⟨(7755718989372,7758217682749),(7755718989372,7758217682749)⟩,⟨(29225472400595,29265274886979),(29225472400595,29265274886979)⟩,⟨(8301185496420,8306535215388),(8301185496420,8306535215388)⟩,⟨(124423499069972,124498478790323),(124633237946160,124708394249728)⟩⟩
private theorem minor310Cell13Weight24Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (558903013/10000000000 : ℝ)≤minorWeight p (69197/75000 : ℝ) (69197/75000 : ℝ) (105397/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (69197/75000:ℚ))
    (RatInterval.point_contains (69197/75000:ℚ)) (RatInterval.point_contains (105397/75000:ℚ))
  have h0 : (((558903013/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight24Corner0.range
    (RatInterval.point (69197/75000:ℚ)) (RatInterval.point (69197/75000:ℚ))
    (RatInterval.point (105397/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight24Corner1 : MinorBoxPowers := ⟨⟨(7755718989372,7758217682749),(7755718989372,7758217682749)⟩,⟨(29225472400595,29265274886979),(29225472400595,29265274886979)⟩,⟨(29225472400595,29265274886979),(29225472400595,29265274886979)⟩,⟨(13487688370983,13501707496165),(13487688370983,13501707496165)⟩,⟨(240638465811347,240821433220176),(241140839624106,241324309270872)⟩⟩
private theorem minor310Cell13Weight24Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (558903013/10000000000 : ℝ)≤minorWeight p (69197/75000 : ℝ) (105397/75000 : ℝ) (105397/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (69197/75000:ℚ))
    (RatInterval.point_contains (105397/75000:ℚ)) (RatInterval.point_contains (105397/75000:ℚ))
  have h0 : (((558903013/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight24Corner1.range
    (RatInterval.point (69197/75000:ℚ)) (RatInterval.point (105397/75000:ℚ))
    (RatInterval.point (105397/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight24Corner2 : MinorBoxPowers := ⟨⟨(29225472400595,29265274886979),(29225472400595,29265274886979)⟩,⟨(7755718989372,7758217682749),(7755718989372,7758217682749)⟩,⟨(29225472400595,29265274886979),(29225472400595,29265274886979)⟩,⟨(13487688370983,13501707496165),(13487688370983,13501707496165)⟩,⟨(240638465811347,240821433220176),(241140839624106,241324309270872)⟩⟩
private theorem minor310Cell13Weight24Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (558903013/10000000000 : ℝ)≤minorWeight p (105397/75000 : ℝ) (69197/75000 : ℝ) (105397/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (105397/75000:ℚ))
    (RatInterval.point_contains (69197/75000:ℚ)) (RatInterval.point_contains (105397/75000:ℚ))
  have h0 : (((558903013/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight24Corner2.range
    (RatInterval.point (105397/75000:ℚ)) (RatInterval.point (69197/75000:ℚ))
    (RatInterval.point (105397/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight24Corner3 : MinorBoxPowers := ⟨⟨(29225472400595,29265274886979),(29225472400595,29265274886979)⟩,⟨(29225472400595,29265274886979),(29225472400595,29265274886979)⟩,⟨(29225472400595,29265274886979),(29225472400595,29265274886979)⟩,⟨(21900555752272,21960249580083),(21900555752272,21960249580083)⟩,⟨(386035857539283,386373010840055),(386920963876941,387259102135196)⟩⟩
private theorem minor310Cell13Weight24Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (558903013/10000000000 : ℝ)≤minorWeight p (105397/75000 : ℝ) (105397/75000 : ℝ) (105397/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (105397/75000:ℚ))
    (RatInterval.point_contains (105397/75000:ℚ)) (RatInterval.point_contains (105397/75000:ℚ))
  have h0 : (((558903013/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight24Corner3.range
    (RatInterval.point (105397/75000:ℚ)) (RatInterval.point (105397/75000:ℚ))
    (RatInterval.point (105397/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight24 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(69197/75000:ℚ), (105397/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(69197/75000:ℚ), (105397/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(69197/75000:ℚ), (105397/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (558903013/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(69197/75000:ℚ), (105397/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight24Corner0Sound p hp) (minor310Cell13Weight24Corner1Sound p hp) (minor310Cell13Weight24Corner2Sound p hp) (minor310Cell13Weight24Corner3Sound p hp)


private def minor310Cell13Weight25Corner0 : MinorBoxPowers := ⟨⟨(3672501150956,3677166709013),(3672501150956,3677166709013)⟩,⟨(7425652715099,7428454516961),(7425652715099,7428454516961)⟩,⟨(13121041874717,13125565619011),(13121041874717,13125565619011)⟩,⟨(6213027961012,6223268252901),(6213027961012,6223268252901)⟩,⟨(44303838119079,44319599087156),(44340755553373,44356538483214)⟩⟩
private theorem minor310Cell13Weight25Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (604744981/5000000000 : ℝ)≤minorWeight p (18201/25000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (18201/25000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((604744981/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight25Corner0.range
    (RatInterval.point (18201/25000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight25Corner1 : MinorBoxPowers := ⟨⟨(3672501150956,3677166709013),(3672501150956,3677166709013)⟩,⟨(13121041874717,13125565619011),(13121041874717,13125565619011)⟩,⟨(13121041874717,13125565619011),(13121041874717,13125565619011)⟩,⟨(7654494057119,7661576869192),(7654494057119,7661576869192)⟩,⟨(63210301043129,63238158161467),(63259067824206,63286958097114)⟩⟩
private theorem minor310Cell13Weight25Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (604744981/5000000000 : ℝ)≤minorWeight p (18201/25000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (18201/25000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((604744981/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight25Corner1.range
    (RatInterval.point (18201/25000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight25Corner2 : MinorBoxPowers := ⟨⟨(8338149746849,8340070635553),(8338149746849,8340070635553)⟩,⟨(7425652715099,7428454516961),(7425652715099,7428454516961)⟩,⟨(13121041874717,13125565619011),(13121041874717,13125565619011)⟩,⟨(8389590197270,8394689174593),(8389590197270,8394689174593)⟩,⟨(59592060631675,59617483436415),(59624164506036,59649608683519)⟩⟩
private theorem minor310Cell13Weight25Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (604744981/5000000000 : ℝ)≤minorWeight p (23601/25000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23601/25000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((604744981/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight25Corner2.range
    (RatInterval.point (23601/25000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight25Corner3 : MinorBoxPowers := ⟨⟨(8338149746849,8340070635553),(8338149746849,8340070635553)⟩,⟨(13121041874717,13125565619011),(13121041874717,13125565619011)⟩,⟨(13121041874717,13125565619011),(13121041874717,13125565619011)⟩,⟨(10334852008688,10336034009450),(10334852008688,10336034009450)⟩,⟨(80669227529321,80709482434108),(80712288784503,80752575475033)⟩⟩
private theorem minor310Cell13Weight25Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (604744981/5000000000 : ℝ)≤minorWeight p (23601/25000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23601/25000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((604744981/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight25Corner3.range
    (RatInterval.point (23601/25000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight25 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(18201/25000:ℚ), (23601/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (604744981/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight25Corner0Sound p hp) (minor310Cell13Weight25Corner1Sound p hp) (minor310Cell13Weight25Corner2Sound p hp) (minor310Cell13Weight25Corner3Sound p hp)


private def minor310Cell13Weight26Corner0 : MinorBoxPowers := ⟨⟨(7425652715099,7428454516961),(7425652715099,7428454516961)⟩,⟨(7425652715099,7428454516961),(7425652715099,7428454516961)⟩,⟨(8338149746849,8340070635553),(8338149746849,8340070635553)⟩,⟨(8040882188074,8046951205783),(8040882188074,8046951205783)⟩,⟨(41180291837922,41194221923120),(41202779354283,41216722423179)⟩⟩
private theorem minor310Cell13Weight26Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (302067683/2000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (23601/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (23601/25000:ℚ))
  have h0 : (((302067683/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (23601/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight26Corner1 : MinorBoxPowers := ⟨⟨(7425652715099,7428454516961),(7425652715099,7428454516961)⟩,⟨(13121041874717,13125565619011),(13121041874717,13125565619011)⟩,⟨(8338149746849,8340070635553),(8338149746849,8340070635553)⟩,⟨(9906423294541,9906745574884),(9906423294541,9906745574884)⟩,⟨(59592060631675,59617483436415),(59624164506036,59649608683519)⟩⟩
private theorem minor310Cell13Weight26Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (302067683/2000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (23601/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (23601/25000:ℚ))
  have h0 : (((302067683/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (23601/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight26Corner2 : MinorBoxPowers := ⟨⟨(13121041874717,13125565619011),(13121041874717,13125565619011)⟩,⟨(7425652715099,7428454516961),(7425652715099,7428454516961)⟩,⟨(8338149746849,8340070635553),(8338149746849,8340070635553)⟩,⟨(9906423294541,9906745574884),(9906423294541,9906745574884)⟩,⟨(59592060631675,59617483436415),(59624164506036,59649608683519)⟩⟩
private theorem minor310Cell13Weight26Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (302067683/2000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (23601/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (23601/25000:ℚ))
  have h0 : (((302067683/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (23601/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight26Corner3 : MinorBoxPowers := ⟨⟨(13121041874717,13125565619011),(13121041874717,13125565619011)⟩,⟨(13121041874717,13125565619011),(13121041874717,13125565619011)⟩,⟨(8338149746849,8340070635553),(8338149746849,8340070635553)⟩,⟨(12196371691049,12204783031917),(12196371691049,12204783031917)⟩,⟨(80669227529321,80709482434108),(80712288784503,80752575475033)⟩⟩
private theorem minor310Cell13Weight26Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (302067683/2000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (23601/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (23601/25000:ℚ))
  have h0 : (((302067683/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (23601/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight26 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(18201/25000:ℚ), (23601/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (302067683/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(18201/25000:ℚ), (23601/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight26Corner0Sound p hp) (minor310Cell13Weight26Corner1Sound p hp) (minor310Cell13Weight26Corner2Sound p hp) (minor310Cell13Weight26Corner3Sound p hp)


private theorem minor310Cell13Weight27First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (9049/25000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (9049/25000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (9049/25000 : ℝ)
  have h2 : (⟨(9049/25000:ℚ), (9049/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9049/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (406348018873/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (9049/25000:ℚ) (404699612943,406348018873)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(66030565233689/10000000000000:ℚ), (1654723021671/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66030565233689,66188920866840)) (right:=powerIntervalFromScaled (91/50:ℚ) (66030565233689,66188920866840)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(66030565233689/10000000000000:ℚ), (66595268885713/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(76067211149209/10000000000000:ℚ), (15396826166377/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(404699612943/10000000000000:ℚ), (406348018873/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9049/25000:ℚ) (404699612943,406348018873)) (right:=powerIntervalFromScaled (9049/25000:ℚ) (404699612943,406348018873)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1680312792939/10000000000000:ℚ), (1688782366437/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(18594607195693/2500000000000:ℚ), (37651909019473/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (18594607195693/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight27Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((9049/25000 : ℝ)^p+(91/50 : ℝ)^p) (9049/25000 : ℝ) := by
  let v0 : ℝ := (9049/25000 : ℝ)
  have h0 : (⟨(9049/25000:ℚ), (9049/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9049/25000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(404699612943/10000000000000:ℚ), (406348018873/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9049/25000:ℚ) (404699612943,406348018873)) (right:=powerIntervalFromScaled (9049/25000:ℚ) (404699612943,406348018873)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(66030565233689/10000000000000:ℚ), (1654723021671/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66030565233689,66188920866840)) (right:=powerIntervalFromScaled (91/50:ℚ) (66030565233689,66188920866840)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(8304408105829/1250000000000:ℚ), (66595268885713/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1913335627583/250000000000:ℚ), (15396826166377/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1680312792939/10000000000000:ℚ), (1688782366437/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(74844642736883/10000000000000:ℚ), (37651909019473/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (74844642736883/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell13Weight27Data : MinorBoxPowers := ⟨⟨(404699612943,406348018873),(404699612943,406348018873)⟩,⟨(404699612943,406348018873),(404699612943,406348018873)⟩,⟨(66030565233689,66188920866840),(66030565233689,66188920866840)⟩,⟨(954164511957,961953269947),(954164511957,961953269947)⟩,⟨(244524485549191,244711344422356),(245520450473876,245708309095005)⟩⟩

private theorem minor310Cell13Weight27 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (9049/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (9049/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(39339753/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (9049/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (9049/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight27First p hp y hy)
  have boundY : minorWeight p (9049/25000 : ℝ) y (91/50 : ℝ)≤minorWeight p (9049/25000 : ℝ) (9049/25000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (9049/25000 : ℝ) y,minorWeight_swap p (9049/25000 : ℝ) (9049/25000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(9049/25000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell13Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (9049/25000:ℚ)) (RatInterval.point_contains (9049/25000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell13Weight27Data.range (RatInterval.point (9049/25000:ℚ)) (RatInterval.point (9049/25000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((39339753/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell13Weight28First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (9049/25000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (9049/25000 : ℝ)
  have h2 : (⟨(9049/25000:ℚ), (9049/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9049/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(66030565233689/10000000000000:ℚ), (14624421876113/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66030565233689,66188920866840)) (right:=powerIntervalFromScaled (109/50:ℚ) (116631233248387,116995375008904)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(66030565233689/10000000000000:ℚ), (58497687504453/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(76067211149209/10000000000000:ℚ), (16905831688787/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(404699612943/10000000000000:ℚ), (406348018873/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9049/25000:ℚ) (404699612943,406348018873)) (right:=powerIntervalFromScaled (9049/25000:ℚ) (404699612943,406348018873)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1680312792939/10000000000000:ℚ), (1688782366437/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(18594607195693/2500000000000:ℚ), (133566340717357/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (18594607195693/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight28Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((9049/25000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (9049/25000 : ℝ)
  have h0 : (⟨(9049/25000:ℚ), (9049/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9049/25000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(404699612943/10000000000000:ℚ), (406348018873/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9049/25000:ℚ) (404699612943,406348018873)) (right:=powerIntervalFromScaled (9049/25000:ℚ) (404699612943,406348018873)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(404699612943/10000000000000:ℚ), (3250784151/80000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(46621395411/1000000000000:ℚ), (23486915491/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(66030565233689/10000000000000:ℚ), (1654723021671/250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66030565233689,66188920866840)) (right:=powerIntervalFromScaled (91/50:ℚ) (66030565233689,66188920866840)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(68539726712569/2500000000000:ℚ), (68770288780647/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-137307470584239/5000000000000:ℚ), (-34211146067557/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-34211146067557/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell13Weight28Data : MinorBoxPowers := ⟨⟨(404699612943,406348018873),(404699612943,406348018873)⟩,⟨(66030565233689,66188920866840),(66030565233689,66188920866840)⟩,⟨(0,2),(0,2)⟩,⟨(6172401305712,6182714985461),(6172401305712,6182714985461)⟩,⟨(242038279703355,242222647170189),(243020006087823,243205356608198)⟩⟩

private theorem minor310Cell13Weight28 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (9049/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (9049/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(51088737/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (9049/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight28First p hp y hy)
  have boundY : minorWeight p (9049/25000 : ℝ) y (0 : ℝ)≤minorWeight p (9049/25000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (9049/25000 : ℝ) y,minorWeight_swap p (9049/25000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(9049/25000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell13Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (9049/25000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell13Weight28Data.range (RatInterval.point (9049/25000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((51088737/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell13Weight29Corner0 : MinorBoxPowers := ⟨⟨(6583856728895,6587345381199),(6583856728895,6587345381199)⟩,⟨(6583856728895,6587345381199),(6583856728895,6587345381199)⟩,⟨(32395229695654,32443588340366),(32395229695654,32443588340366)⟩,⟨(7362471787453,7370276303930),(7362471787453,7370276303930)⟩,⟨(128313722624614,128391991211078),(128576063523064,128654554922271)⟩⟩
private theorem minor310Cell13Weight29Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (60195601/1250000000 : ℝ)≤minorWeight p (21899/25000 : ℝ) (21899/25000 : ℝ) (36299/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (21899/25000:ℚ))
    (RatInterval.point_contains (21899/25000:ℚ)) (RatInterval.point_contains (36299/25000:ℚ))
  have h0 : (((60195601/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight29Corner0.range
    (RatInterval.point (21899/25000:ℚ)) (RatInterval.point (21899/25000:ℚ))
    (RatInterval.point (36299/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight29Corner1 : MinorBoxPowers := ⟨⟨(6583856728895,6587345381199),(6583856728895,6587345381199)⟩,⟨(32395229695654,32443588340366),(32395229695654,32443588340366)⟩,⟨(32395229695654,32443588340366),(32395229695654,32443588340366)⟩,⟨(13192091168758,13204786984780),(13192091168758,13204786984780)⟩,⟨(273080161506047,273296054784090),(273725618087870,273942176195203)⟩⟩
private theorem minor310Cell13Weight29Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (60195601/1250000000 : ℝ)≤minorWeight p (21899/25000 : ℝ) (36299/25000 : ℝ) (36299/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (21899/25000:ℚ))
    (RatInterval.point_contains (36299/25000:ℚ)) (RatInterval.point_contains (36299/25000:ℚ))
  have h0 : (((60195601/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight29Corner1.range
    (RatInterval.point (21899/25000:ℚ)) (RatInterval.point (36299/25000:ℚ))
    (RatInterval.point (36299/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight29Corner2 : MinorBoxPowers := ⟨⟨(32395229695654,32443588340366),(32395229695654,32443588340366)⟩,⟨(6583856728895,6587345381199),(6583856728895,6587345381199)⟩,⟨(32395229695654,32443588340366),(32395229695654,32443588340366)⟩,⟨(13192091168758,13204786984780),(13192091168758,13204786984780)⟩,⟨(273080161506047,273296054784090),(273725618087870,273942176195203)⟩⟩
private theorem minor310Cell13Weight29Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (60195601/1250000000 : ℝ)≤minorWeight p (36299/25000 : ℝ) (21899/25000 : ℝ) (36299/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (36299/25000:ℚ))
    (RatInterval.point_contains (21899/25000:ℚ)) (RatInterval.point_contains (36299/25000:ℚ))
  have h0 : (((60195601/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight29Corner2.range
    (RatInterval.point (36299/25000:ℚ)) (RatInterval.point (21899/25000:ℚ))
    (RatInterval.point (36299/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight29Corner3 : MinorBoxPowers := ⟨⟨(32395229695654,32443588340366),(32395229695654,32443588340366)⟩,⟨(32395229695654,32443588340366),(32395229695654,32443588340366)⟩,⟨(32395229695654,32443588340366),(32395229695654,32443588340366)⟩,⟨(23612584145875,23683133103546),(23612584145875,23683133103546)⟩,⟨(459070121887183,459490085999109),(460223868959251,460645164830526)⟩⟩
private theorem minor310Cell13Weight29Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (60195601/1250000000 : ℝ)≤minorWeight p (36299/25000 : ℝ) (36299/25000 : ℝ) (36299/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (36299/25000:ℚ))
    (RatInterval.point_contains (36299/25000:ℚ)) (RatInterval.point_contains (36299/25000:ℚ))
  have h0 : (((60195601/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight29Corner3.range
    (RatInterval.point (36299/25000:ℚ)) (RatInterval.point (36299/25000:ℚ))
    (RatInterval.point (36299/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight29 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(21899/25000:ℚ), (36299/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(21899/25000:ℚ), (36299/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(21899/25000:ℚ), (36299/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (60195601/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(21899/25000:ℚ), (36299/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight29Corner0Sound p hp) (minor310Cell13Weight29Corner1Sound p hp) (minor310Cell13Weight29Corner2Sound p hp) (minor310Cell13Weight29Corner3Sound p hp)


private def minor310Cell13Weight30Corner0 : MinorBoxPowers := ⟨⟨(3413657663375,3418311024544),(3413657663375,3418311024544)⟩,⟨(7046176204926,7049303471996),(7046176204926,7049303471996)⟩,⟨(13698654123100,13704126202591),(13698654123100,13704126202591)⟩,⟨(5933790823270,5944516681775),(5933790823270,5944516681775)⟩,⟨(44117126562615,44132776570896),(44157859029411,44173533228283)⟩⟩
private theorem minor310Cell13Weight30Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1138205317/10000000000 : ℝ)≤minorWeight p (53353/75000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (53353/75000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1138205317/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight30Corner0.range
    (RatInterval.point (53353/75000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight30Corner1 : MinorBoxPowers := ⟨⟨(3413657663375,3418311024544),(3413657663375,3418311024544)⟩,⟨(13698654123100,13704126202591),(13698654123100,13704126202591)⟩,⟨(13698654123100,13704126202591),(13698654123100,13704126202591)⟩,⟨(7570971252850,7578264475220),(7570971252850,7578264475220)⟩,⟨(66430041681195,66460106758239),(66486640467018,66516744696237)⟩⟩
private theorem minor310Cell13Weight30Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1138205317/10000000000 : ℝ)≤minorWeight p (53353/75000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (53353/75000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1138205317/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight30Corner1.range
    (RatInterval.point (53353/75000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight30Corner2 : MinorBoxPowers := ⟨⟨(8811636612769,8813049624550),(8811636612769,8813049624550)⟩,⟨(7046176204926,7049303471996),(7046176204926,7049303471996)⟩,⟨(13698654123100,13704126202591),(13698654123100,13704126202591)⟩,⟨(8398126242138,8403200838033),(8398126242138,8403200838033)⟩,⟨(61942159973840,61969158113426),(61977473227576,62004495203241)⟩⟩
private theorem minor310Cell13Weight30Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1138205317/10000000000 : ℝ)≤minorWeight p (72053/75000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (72053/75000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1138205317/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight30Corner2.range
    (RatInterval.point (72053/75000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight30Corner3 : MinorBoxPowers := ⟨⟨(8811636612769,8813049624550),(8811636612769,8813049624550)⟩,⟨(13698654123100,13704126202591),(13698654123100,13704126202591)⟩,⟨(13698654123100,13704126202591),(13698654123100,13704126202591)⟩,⟨(10712675529069,10715236558003),(10712675529069,10715236558003)⟩,⟨(87165061380787,87210171710711),(87215123994111,87260272205254)⟩⟩
private theorem minor310Cell13Weight30Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1138205317/10000000000 : ℝ)≤minorWeight p (72053/75000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (72053/75000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1138205317/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight30Corner3.range
    (RatInterval.point (72053/75000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight30 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(53353/75000:ℚ), (72053/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1138205317/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight30Corner0Sound p hp) (minor310Cell13Weight30Corner1Sound p hp) (minor310Cell13Weight30Corner2Sound p hp) (minor310Cell13Weight30Corner3Sound p hp)


private def minor310Cell13Weight31Corner0 : MinorBoxPowers := ⟨⟨(7046176204926,7049303471996),(7046176204926,7049303471996)⟩,⟨(7046176204926,7049303471996),(7046176204926,7049303471996)⟩,⟨(8811636612769,8813049624550),(8811636612769,8813049624550)⟩,⟨(7737752916917,7744622852899),(7737752916917,7744622852899)⟩,⟨(40330838521738,40344280319726),(40353560672843,40367015476812)⟩⟩
private theorem minor310Cell13Weight31Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1442414651/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (72053/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (72053/75000:ℚ))
  have h0 : (((1442414651/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (72053/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight31Corner1 : MinorBoxPowers := ⟨⟨(7046176204926,7049303471996),(7046176204926,7049303471996)⟩,⟨(13698654123100,13704126202591),(13698654123100,13704126202591)⟩,⟨(8811636612769,8813049624550),(8811636612769,8813049624550)⟩,⟨(9872660941450,9873098753352),(9872660941450,9873098753352)⟩,⟨(61942159973840,61969158113426),(61977473227576,62004495203241)⟩⟩
private theorem minor310Cell13Weight31Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1442414651/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (72053/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (72053/75000:ℚ))
  have h0 : (((1442414651/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (72053/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight31Corner2 : MinorBoxPowers := ⟨⟨(13698654123100,13704126202591),(13698654123100,13704126202591)⟩,⟨(7046176204926,7049303471996),(7046176204926,7049303471996)⟩,⟨(8811636612769,8813049624550),(8811636612769,8813049624550)⟩,⟨(9872660941450,9873098753352),(9872660941450,9873098753352)⟩,⟨(61942159973840,61969158113426),(61977473227576,62004495203241)⟩⟩
private theorem minor310Cell13Weight31Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1442414651/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (72053/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (72053/75000:ℚ))
  have h0 : (((1442414651/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (72053/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight31Corner3 : MinorBoxPowers := ⟨⟨(13698654123100,13704126202591),(13698654123100,13704126202591)⟩,⟨(13698654123100,13704126202591),(13698654123100,13704126202591)⟩,⟨(8811636612769,8813049624550),(8811636612769,8813049624550)⟩,⟨(12586549512469,12596607194805),(12586549512469,12596607194805)⟩,⟨(87165061380787,87210171710711),(87215123994111,87260272205254)⟩⟩
private theorem minor310Cell13Weight31Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1442414651/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (72053/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (72053/75000:ℚ))
  have h0 : (((1442414651/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (72053/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight31 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(53353/75000:ℚ), (72053/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1442414651/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(53353/75000:ℚ), (72053/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight31Corner0Sound p hp) (minor310Cell13Weight31Corner1Sound p hp) (minor310Cell13Weight31Corner2Sound p hp) (minor310Cell13Weight31Corner3Sound p hp)


private theorem minor310Cell13Weight32First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (14761/37500:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (14761/37500 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (14761/37500 : ℝ)
  have h2 : (⟨(14761/37500:ℚ), (14761/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14761/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (105861094313/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (14761/37500:ℚ) (527335151077,529305471565)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(100256545519/16000000000:ℚ), (31403219160337/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62660340949375,62806438320674)) (right:=powerIntervalFromScaled (179/100:ℚ) (62660340949375,62806438320674)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(100256545519/16000000000:ℚ), (63335743792239/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(902308909671/125000000000:ℚ), (73216119823829/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(527335151077/10000000000000:ℚ), (105861094313/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14761/37500:ℚ) (527335151077,529305471565)) (right:=powerIntervalFromScaled (14761/37500:ℚ) (527335151077,529305471565)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2189495547271/10000000000000:ℚ), (87991741593/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(13996983846771/2000000000000:ℚ), (35513312138279/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (13996983846771/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight32Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((14761/37500 : ℝ)^p+(179/100 : ℝ)^p) (14761/37500 : ℝ) := by
  let v0 : ℝ := (14761/37500 : ℝ)
  have h0 : (⟨(14761/37500:ℚ), (14761/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14761/37500:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(527335151077/10000000000000:ℚ), (105861094313/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14761/37500:ℚ) (527335151077,529305471565)) (right:=powerIntervalFromScaled (14761/37500:ℚ) (527335151077,529305471565)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(100256545519/16000000000:ℚ), (31403219160337/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62660340949375,62806438320674)) (right:=powerIntervalFromScaled (179/100:ℚ) (62660340949375,62806438320674)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15796919025113/2500000000000:ℚ), (63335743792239/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1819805071693/250000000000:ℚ), (73216119823829/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2189495547271/10000000000000:ℚ), (87991741593/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(14118481865579/2000000000000:ℚ), (35513312138279/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (14118481865579/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell13Weight32Data : MinorBoxPowers := ⟨⟨(527335151077,529305471565),(527335151077,529305471565)⟩,⟨(527335151077,529305471565),(527335151077,529305471565)⟩,⟨(62660340949375,62806438320674),(62660340949375,62806438320674)⟩,⟨(1158338237483,1167010374396),(1158338237483,1167010374396)⟩,⟨(225595630841580,225763678121439),(226490287539708,226659215621040)⟩⟩

private theorem minor310Cell13Weight32 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (14761/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (14761/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(25865093/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (14761/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (14761/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight32First p hp y hy)
  have boundY : minorWeight p (14761/37500 : ℝ) y (179/100 : ℝ)≤minorWeight p (14761/37500 : ℝ) (14761/37500 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (14761/37500 : ℝ) y,minorWeight_swap p (14761/37500 : ℝ) (14761/37500 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(14761/37500 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell13Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (14761/37500:ℚ)) (RatInterval.point_contains (14761/37500:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell13Weight32Data.range (RatInterval.point (14761/37500:ℚ)) (RatInterval.point (14761/37500:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((25865093/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell13Weight33First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (14761/37500 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (14761/37500 : ℝ)
  have h2 : (⟨(14761/37500:ℚ), (14761/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14761/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(100256545519/16000000000:ℚ), (6107620161981/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62660340949375,62806438320674)) (right:=powerIntervalFromScaled (221/100:ℚ) (121765553336036,122152403239620)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(100256545519/16000000000:ℚ), (61076201619811/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(902308909671/125000000000:ℚ), (35302044536251/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(527335151077/10000000000000:ℚ), (105861094313/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14761/37500:ℚ) (527335151077,529305471565)) (right:=powerIntervalFromScaled (14761/37500:ℚ) (527335151077,529305471565)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2189495547271/10000000000000:ℚ), (87991741593/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(13996983846771/2000000000000:ℚ), (139018682597733/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (13996983846771/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight33Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((14761/37500 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (14761/37500 : ℝ)
  have h0 : (⟨(14761/37500:ℚ), (14761/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14761/37500:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(527335151077/10000000000000:ℚ), (105861094313/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14761/37500:ℚ) (527335151077,529305471565)) (right:=powerIntervalFromScaled (14761/37500:ℚ) (527335151077,529305471565)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(527335151077/10000000000000:ℚ), (529305471567/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(15187252351/250000000000:ℚ), (152969281283/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(100256545519/16000000000:ℚ), (31403219160337/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62660340949375,62806438320674)) (right:=powerIntervalFromScaled (179/100:ℚ) (62660340949375,62806438320674)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(52033147124361/2000000000000:ℚ), (130511778830361/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-130208033783341/5000000000000:ℚ), (-259553858496673/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-259553858496673/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell13Weight33Data : MinorBoxPowers := ⟨⟨(527335151077,529305471565),(527335151077,529305471565)⟩,⟨(62660340949375,62806438320674),(62660340949375,62806438320674)⟩,⟨(0,2),(0,2)⟩,⟨(6671381868234,6680731998100),(6671381868234,6680731998100)⟩,⟨(222462611318230,222627580810449),(223340520198966,223506351065463)⟩⟩

private theorem minor310Cell13Weight33 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (14761/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (14761/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(150154041/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (14761/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight33First p hp y hy)
  have boundY : minorWeight p (14761/37500 : ℝ) y (0 : ℝ)≤minorWeight p (14761/37500 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (14761/37500 : ℝ) y,minorWeight_swap p (14761/37500 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(14761/37500 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell13Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (14761/37500:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell13Weight33Data.range (RatInterval.point (14761/37500:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((150154041/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell13Weight34Corner0 : MinorBoxPowers := ⟨⟨(5539148361318,5543297215297),(5539148361318,5543297215297)⟩,⟨(5539148361318,5543297215297),(5539148361318,5543297215297)⟩,⟨(35791984108921,35849949460524),(35791984108921,35849949460524)⟩,⟨(6487140417399,6496861867706),(6487140417399,6496861867706)⟩,⟨(134569581586235,134653197796497),(134889874737524,134973766640156)⟩⟩
private theorem minor310Cell13Weight34Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (803683/19531250 : ℝ)≤minorWeight p (62197/75000 : ℝ) (62197/75000 : ℝ) (112397/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (62197/75000:ℚ))
    (RatInterval.point_contains (62197/75000:ℚ)) (RatInterval.point_contains (112397/75000:ℚ))
  have h0 : (((803683/19531250:ℚ):ℚ):ℝ)≤(minor310Cell13Weight34Corner0.range
    (RatInterval.point (62197/75000:ℚ)) (RatInterval.point (62197/75000:ℚ))
    (RatInterval.point (112397/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight34Corner1 : MinorBoxPowers := ⟨⟨(5539148361318,5543297215297),(5539148361318,5543297215297)⟩,⟨(35791984108921,35849949460524),(35791984108921,35849949460524)⟩,⟨(35791984108921,35849949460524),(35791984108921,35849949460524)⟩,⟨(12845490081063,12856663720934),(12845490081063,12856663720934)⟩,⟨(311101393368545,311357043956131),(311916913152787,312173429191312)⟩⟩
private theorem minor310Cell13Weight34Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (803683/19531250 : ℝ)≤minorWeight p (62197/75000 : ℝ) (112397/75000 : ℝ) (112397/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (62197/75000:ℚ))
    (RatInterval.point_contains (112397/75000:ℚ)) (RatInterval.point_contains (112397/75000:ℚ))
  have h0 : (((803683/19531250:ℚ):ℚ):ℝ)≤(minor310Cell13Weight34Corner1.range
    (RatInterval.point (62197/75000:ℚ)) (RatInterval.point (112397/75000:ℚ))
    (RatInterval.point (112397/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight34Corner2 : MinorBoxPowers := ⟨⟨(35791984108921,35849949460524),(35791984108921,35849949460524)⟩,⟨(5539148361318,5543297215297),(5539148361318,5543297215297)⟩,⟨(35791984108921,35849949460524),(35791984108921,35849949460524)⟩,⟨(12845490081063,12856663720934),(12845490081063,12856663720934)⟩,⟨(311101393368545,311357043956131),(311916913152787,312173429191312)⟩⟩
private theorem minor310Cell13Weight34Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (803683/19531250 : ℝ)≤minorWeight p (112397/75000 : ℝ) (62197/75000 : ℝ) (112397/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (112397/75000:ℚ))
    (RatInterval.point_contains (62197/75000:ℚ)) (RatInterval.point_contains (112397/75000:ℚ))
  have h0 : (((803683/19531250:ℚ):ℚ):ℝ)≤(minor310Cell13Weight34Corner2.range
    (RatInterval.point (112397/75000:ℚ)) (RatInterval.point (62197/75000:ℚ))
    (RatInterval.point (112397/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight34Corner3 : MinorBoxPowers := ⟨⟨(35791984108921,35849949460524),(35791984108921,35849949460524)⟩,⟨(35791984108921,35849949460524),(35791984108921,35849949460524)⟩,⟨(35791984108921,35849949460524),(35791984108921,35849949460524)⟩,⟨(25397894981107,25480225707737),(25397894981107,25480225707737)⟩,⟨(542937257224133,543455733517445),(544417693249899,544937937861710)⟩⟩
private theorem minor310Cell13Weight34Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (803683/19531250 : ℝ)≤minorWeight p (112397/75000 : ℝ) (112397/75000 : ℝ) (112397/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (112397/75000:ℚ))
    (RatInterval.point_contains (112397/75000:ℚ)) (RatInterval.point_contains (112397/75000:ℚ))
  have h0 : (((803683/19531250:ℚ):ℚ):ℝ)≤(minor310Cell13Weight34Corner3.range
    (RatInterval.point (112397/75000:ℚ)) (RatInterval.point (112397/75000:ℚ))
    (RatInterval.point (112397/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight34 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(62197/75000:ℚ), (112397/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(62197/75000:ℚ), (112397/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(62197/75000:ℚ), (112397/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (803683/19531250 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(62197/75000:ℚ), (112397/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight34Corner0Sound p hp) (minor310Cell13Weight34Corner1Sound p hp) (minor310Cell13Weight34Corner2Sound p hp) (minor310Cell13Weight34Corner3Sound p hp)


private def minor310Cell13Weight35Corner0 : MinorBoxPowers := ⟨⟨(3167564218418,3172182921003),(3167564218418,3172182921003)⟩,⟨(6680166901618,6683583568104),(6680166901618,6683583568104)⟩,⟨(14293388805684,14299869678362),(14293388805684,14299869678362)⟩,⟨(5661668854815,5672824235658),(5661668854815,5672824235658)⟩,⟨(44063768552770,44079386885887),(44108363417918,44124008223033)⟩⟩
private theorem minor310Cell13Weight35Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1069073171/10000000000 : ℝ)≤minorWeight p (52103/75000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (52103/75000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1069073171/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight35Corner0.range
    (RatInterval.point (52103/75000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight35Corner1 : MinorBoxPowers := ⟨⟨(3167564218418,3172182921003),(3167564218418,3172182921003)⟩,⟨(14293388805684,14299869678362),(14293388805684,14299869678362)⟩,⟨(14293388805684,14299869678362),(14293388805684,14299869678362)⟩,⟨(7482014224670,7489528048841),(7482014224670,7489528048841)⟩,⟨(69888341598396,69920819761410),(69953464078240,69985988080595)⟩⟩
private theorem minor310Cell13Weight35Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1069073171/10000000000 : ℝ)≤minorWeight p (52103/75000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (52103/75000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1069073171/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight35Corner1.range
    (RatInterval.point (52103/75000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight35Corner2 : MinorBoxPowers := ⟨⟨(9303168615726,9304020325483),(9303168615726,9304020325483)⟩,⟨(6680166901618,6683583568104),(6680166901618,6683583568104)⟩,⟨(14293388805684,14299869678362),(14293388805684,14299869678362)⟩,⟨(8401017517987,8406083848768),(8401017517987,8406083848768)⟩,⟨(64503266012745,64532005187392),(64541806826082,64570572388883)⟩⟩
private theorem minor310Cell13Weight35Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1069073171/10000000000 : ℝ)≤minorWeight p (73303/75000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (73303/75000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1069073171/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight35Corner2.range
    (RatInterval.point (73303/75000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight35Corner3 : MinorBoxPowers := ⟨⟨(9303168615726,9304020325483),(9303168615726,9304020325483)⟩,⟨(14293388805684,14299869678362),(14293388805684,14299869678362)⟩,⟨(14293388805684,14299869678362),(14293388805684,14299869678362)⟩,⟨(11098105308905,11102120979370),(11098105308905,11102120979370)⟩,⟨(94081905140367,94132312769351),(94139629056272,94190081417986)⟩⟩
private theorem minor310Cell13Weight35Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1069073171/10000000000 : ℝ)≤minorWeight p (73303/75000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (73303/75000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1069073171/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight35Corner3.range
    (RatInterval.point (73303/75000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight35 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(52103/75000:ℚ), (73303/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1069073171/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight35Corner0Sound p hp) (minor310Cell13Weight35Corner1Sound p hp) (minor310Cell13Weight35Corner2Sound p hp) (minor310Cell13Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell13Weight36Corner0 : MinorBoxPowers := ⟨⟨(6680166901618,6683583568104),(6680166901618,6683583568104)⟩,⟨(6680166901618,6683583568104),(6680166901618,6683583568104)⟩,⟨(9303168615726,9304020325483),(9303168615726,9304020325483)⟩,⟨(7441216459218,7448830238043),(7441216459218,7448830238043)⟩,⟨(39620814346449,39633851283153),(39643424849859,39656474632636)⟩⟩
private theorem minor310Cell13Weight36Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1378456773/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (73303/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (73303/75000:ℚ))
  have h0 : (((1378456773/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (73303/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight36Corner1 : MinorBoxPowers := ⟨⟨(6680166901618,6683583568104),(6680166901618,6683583568104)⟩,⟨(14293388805684,14299869678362),(14293388805684,14299869678362)⟩,⟨(9303168615726,9304020325483),(9303168615726,9304020325483)⟩,⟨(9833723734896,9834294291758),(9833723734896,9834294291758)⟩,⟨(64503266012745,64532005187392),(64541806826082,64570572388883)⟩⟩
private theorem minor310Cell13Weight36Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1378456773/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (73303/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (73303/75000:ℚ))
  have h0 : (((1378456773/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (73303/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight36Corner2 : MinorBoxPowers := ⟨⟨(14293388805684,14299869678362),(14293388805684,14299869678362)⟩,⟨(6680166901618,6683583568104),(6680166901618,6683583568104)⟩,⟨(9303168615726,9304020325483),(9303168615726,9304020325483)⟩,⟨(9833723734896,9834294291758),(9833723734896,9834294291758)⟩,⟨(64503266012745,64532005187392),(64541806826082,64570572388883)⟩⟩
private theorem minor310Cell13Weight36Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1378456773/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (73303/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (73303/75000:ℚ))
  have h0 : (((1378456773/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (73303/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight36Corner3 : MinorBoxPowers := ⟨⟨(14293388805684,14299869678362),(14293388805684,14299869678362)⟩,⟨(14293388805684,14299869678362),(14293388805684,14299869678362)⟩,⟨(9303168615726,9304020325483),(9303168615726,9304020325483)⟩,⟨(12983695577186,12995472316153),(12983695577186,12995472316153)⟩,⟨(94081905140367,94132312769351),(94139629056272,94190081417986)⟩⟩
private theorem minor310Cell13Weight36Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1378456773/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (73303/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (73303/75000:ℚ))
  have h0 : (((1378456773/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (73303/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight36 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(52103/75000:ℚ), (73303/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1378456773/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(52103/75000:ℚ), (73303/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight36Corner0Sound p hp) (minor310Cell13Weight36Corner1Sound p hp) (minor310Cell13Weight36Corner2Sound p hp) (minor310Cell13Weight36Corner3Sound p hp)


private theorem minor310Cell13Weight37First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (31897/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (31897/75000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (31897/75000 : ℝ)
  have h2 : (⟨(31897/75000:ℚ), (31897/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31897/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (675501609921/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (31897/75000:ℚ) (673195404599,675501609921)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(29704752164857/5000000000000:ℚ), (59543996385587/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59409504329714,59543996385587)) (right:=powerIntervalFromScaled (44/25:ℚ) (59409504329714,59543996385587)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(29704752164857/5000000000000:ℚ), (15054874498877/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(6843974898783/1000000000000:ℚ), (8701717460351/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(673195404599/10000000000000:ℚ), (675501609921/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31897/75000:ℚ) (673195404599,675501609921)) (right:=powerIntervalFromScaled (31897/75000:ℚ) (673195404599,675501609921)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(559021463979/2000000000000:ℚ), (175461543177/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(32816182148499/5000000000000:ℚ), (66818632362913/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (32816182148499/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight37Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((31897/75000 : ℝ)^p+(44/25 : ℝ)^p) (31897/75000 : ℝ) := by
  let v0 : ℝ := (31897/75000 : ℝ)
  have h0 : (⟨(31897/75000:ℚ), (31897/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31897/75000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(673195404599/10000000000000:ℚ), (675501609921/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31897/75000:ℚ) (673195404599,675501609921)) (right:=powerIntervalFromScaled (31897/75000:ℚ) (673195404599,675501609921)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(29704752164857/5000000000000:ℚ), (59543996385587/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59409504329714,59543996385587)) (right:=powerIntervalFromScaled (44/25:ℚ) (59409504329714,59543996385587)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(60082699734313/10000000000000:ℚ), (15054874498877/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8651908761741/1250000000000:ℚ), (8701717460351/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(559021463979/2000000000000:ℚ), (175461543177/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(8300985675387/1250000000000:ℚ), (66818632362913/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (8300985675387/1250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell13Weight37Data : MinorBoxPowers := ⟨⟨(673195404599,675501609921),(673195404599,675501609921)⟩,⟨(673195404599,675501609921),(673195404599,675501609921)⟩,⟨(59409504329714,59543996385587),(59409504329714,59543996385587)⟩,⟨(1385249446837,1394756765833),(1385249446837,1394756765833)⟩,⟨(208245899901552,208397038189567),(209048844614013,209200758032078)⟩⟩

private theorem minor310Cell13Weight37 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (31897/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (31897/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(33488217/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (31897/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (31897/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight37First p hp y hy)
  have boundY : minorWeight p (31897/75000 : ℝ) y (44/25 : ℝ)≤minorWeight p (31897/75000 : ℝ) (31897/75000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (31897/75000 : ℝ) y,minorWeight_swap p (31897/75000 : ℝ) (31897/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(31897/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell13Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (31897/75000:ℚ)) (RatInterval.point_contains (31897/75000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell13Weight37Data.range (RatInterval.point (31897/75000:ℚ)) (RatInterval.point (31897/75000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((33488217/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell13Weight38First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (31897/75000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (31897/75000 : ℝ)
  have h2 : (⟨(31897/75000:ℚ), (31897/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31897/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(29704752164857/5000000000000:ℚ), (15932824003173/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59409504329714,59543996385587)) (right:=powerIntervalFromScaled (56/25:ℚ) (127052072512467,127462592025384)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(29704752164857/5000000000000:ℚ), (63731296012693/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(6843974898783/1000000000000:ℚ), (147346756381347/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(673195404599/10000000000000:ℚ), (675501609921/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31897/75000:ℚ) (673195404599,675501609921)) (right:=powerIntervalFromScaled (31897/75000:ℚ) (673195404599,675501609921)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(559021463979/2000000000000:ℚ), (175461543177/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(32816182148499/5000000000000:ℚ), (36137912265363/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (32816182148499/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight38Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((31897/75000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (31897/75000 : ℝ)
  have h0 : (⟨(31897/75000:ℚ), (31897/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31897/75000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(673195404599/10000000000000:ℚ), (675501609921/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31897/75000:ℚ) (673195404599,675501609921)) (right:=powerIntervalFromScaled (31897/75000:ℚ) (673195404599,675501609921)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(673195404599/10000000000000:ℚ), (675501609923/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(387760553049/5000000000000:ℚ), (780879861071/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(29704752164857/5000000000000:ℚ), (59543996385587/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59409504329714,59543996385587)) (right:=powerIntervalFromScaled (44/25:ℚ) (59409504329714,59543996385587)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(61667065494243/2500000000000:ℚ), (494929697957/20000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-123344663936201/5000000000000:ℚ), (-245887382115901/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-245887382115901/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell13Weight38Data : MinorBoxPowers := ⟨⟨(673195404599,675501609921),(673195404599,675501609921)⟩,⟨(59409504329714,59543996385587),(59409504329714,59543996385587)⟩,⟨(0,2),(0,2)⟩,⟨(7154456322736,7162750633236),(7154456322736,7162750633236)⟩,⟨(204377790821323,204525205422494),(205161436035681,205309603619606)⟩⟩

private theorem minor310Cell13Weight38 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (31897/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (31897/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(175233097/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (31897/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight38First p hp y hy)
  have boundY : minorWeight p (31897/75000 : ℝ) y (0 : ℝ)≤minorWeight p (31897/75000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (31897/75000 : ℝ) y,minorWeight_swap p (31897/75000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(31897/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell13Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (31897/75000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell13Weight38Data.range (RatInterval.point (31897/75000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((175233097/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell13Weight39Corner0 : MinorBoxPowers := ⟨⟨(4613796646903,4618322221894),(4613796646903,4618322221894)⟩,⟨(4613796646903,4618322221894),(4613796646903,4618322221894)⟩,⟨(39424160522031,39492852042971),(39424160522031,39492852042971)⟩,⟨(5674117585765,5685254287454),(5674117585765,5685254287454)⟩,⟨(143287695522814,143378879498705),(143673195147976,143764716744534)⟩⟩
private theorem minor310Cell13Weight39Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (349039913/10000000000 : ℝ)≤minorWeight p (58697/75000 : ℝ) (58697/75000 : ℝ) (115897/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (58697/75000:ℚ))
    (RatInterval.point_contains (58697/75000:ℚ)) (RatInterval.point_contains (115897/75000:ℚ))
  have h0 : (((349039913/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight39Corner0.range
    (RatInterval.point (58697/75000:ℚ)) (RatInterval.point (58697/75000:ℚ))
    (RatInterval.point (115897/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight39Corner1 : MinorBoxPowers := ⟨⟨(4613796646903,4618322221894),(4613796646903,4618322221894)⟩,⟨(39424160522031,39492852042971),(39424160522031,39492852042971)⟩,⟨(39424160522031,39492852042971),(39424160522031,39492852042971)⟩,⟨(12448457464223,12457927581533),(12448457464223,12457927581533)⟩,⟨(355326912190175,355630200871005),(356344136504241,356648537063324)⟩⟩
private theorem minor310Cell13Weight39Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (349039913/10000000000 : ℝ)≤minorWeight p (58697/75000 : ℝ) (115897/75000 : ℝ) (115897/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (58697/75000:ℚ))
    (RatInterval.point_contains (115897/75000:ℚ)) (RatInterval.point_contains (115897/75000:ℚ))
  have h0 : (((349039913/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight39Corner1.range
    (RatInterval.point (58697/75000:ℚ)) (RatInterval.point (115897/75000:ℚ))
    (RatInterval.point (115897/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight39Corner2 : MinorBoxPowers := ⟨⟨(39424160522031,39492852042971),(39424160522031,39492852042971)⟩,⟨(4613796646903,4618322221894),(4613796646903,4618322221894)⟩,⟨(39424160522031,39492852042971),(39424160522031,39492852042971)⟩,⟨(12448457464223,12457927581533),(12448457464223,12457927581533)⟩,⟨(355326912190175,355630200871005),(356344136504241,356648537063324)⟩⟩
private theorem minor310Cell13Weight39Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (349039913/10000000000 : ℝ)≤minorWeight p (115897/75000 : ℝ) (58697/75000 : ℝ) (115897/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (115897/75000:ℚ))
    (RatInterval.point_contains (58697/75000:ℚ)) (RatInterval.point_contains (115897/75000:ℚ))
  have h0 : (((349039913/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight39Corner2.range
    (RatInterval.point (115897/75000:ℚ)) (RatInterval.point (58697/75000:ℚ))
    (RatInterval.point (115897/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight39Corner3 : MinorBoxPowers := ⟨⟨(39424160522031,39492852042971),(39424160522031,39492852042971)⟩,⟨(39424160522031,39492852042971),(39424160522031,39492852042971)⟩,⟨(39424160522031,39492852042971),(39424160522031,39492852042971)⟩,⟨(27257196495259,27352263551252),(27257196495259,27352263551252)⟩,⟨(638830335579023,639465237119796),(640704474185376,641341687279256)⟩⟩
private theorem minor310Cell13Weight39Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (349039913/10000000000 : ℝ)≤minorWeight p (115897/75000 : ℝ) (115897/75000 : ℝ) (115897/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (115897/75000:ℚ))
    (RatInterval.point_contains (115897/75000:ℚ)) (RatInterval.point_contains (115897/75000:ℚ))
  have h0 : (((349039913/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight39Corner3.range
    (RatInterval.point (115897/75000:ℚ)) (RatInterval.point (115897/75000:ℚ))
    (RatInterval.point (115897/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight39 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(58697/75000:ℚ), (115897/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(58697/75000:ℚ), (115897/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(58697/75000:ℚ), (115897/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (349039913/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(58697/75000:ℚ), (115897/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight39Corner0Sound p hp) (minor310Cell13Weight39Corner1Sound p hp) (minor310Cell13Weight39Corner2Sound p hp) (minor310Cell13Weight39Corner3Sound p hp)


private def minor310Cell13Weight40Corner0 : MinorBoxPowers := ⟨⟨(2933876137183,2938439500955),(2933876137183,2938439500955)⟩,⟨(6327364232074,6331035820455),(6327364232074,6331035820455)⟩,⟨(14905513957197,14913065968684),(14905513957197,14913065968684)⟩,⟨(5396619081316,5408149380588),(5396619081316,5408149380588)⟩,⟨(44142531521905,44158196616875),(44191066144227,44206760071110)⟩⟩
private theorem minor310Cell13Weight40Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (978829/9765625 : ℝ)≤minorWeight p (16951/25000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (16951/25000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((978829/9765625:ℚ):ℚ):ℝ)≤(minor310Cell13Weight40Corner0.range
    (RatInterval.point (16951/25000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight40Corner1 : MinorBoxPowers := ⟨⟨(2933876137183,2938439500955),(2933876137183,2938439500955)⟩,⟨(14905513957197,14913065968684),(14905513957197,14913065968684)⟩,⟨(14905513957197,14913065968684),(14905513957197,14913065968684)⟩,⟨(7387650822336,7395394664108),(7387650822336,7395394664108)⟩,⟨(73595883352857,73630993931357),(73670281615803,73705445483120)⟩⟩
private theorem minor310Cell13Weight40Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (978829/9765625 : ℝ)≤minorWeight p (16951/25000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (16951/25000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((978829/9765625:ℚ):ℚ):ℝ)≤(minor310Cell13Weight40Corner1.range
    (RatInterval.point (16951/25000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight40Corner2 : MinorBoxPowers := ⟨⟨(9813108129717,9813342776960),(9813108129717,9813342776960)⟩,⟨(6327364232074,6331035820455),(6327364232074,6331035820455)⟩,⟨(14905513957197,14913065968684),(14905513957197,14913065968684)⟩,⟨(8398263237858,8403337442209),(8398263237858,8403337442209)⟩,⟨(67284932363976,67315590033816),(67326725269060,67357411975751)⟩⟩
private theorem minor310Cell13Weight40Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (978829/9765625 : ℝ)≤minorWeight p (24851/25000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (24851/25000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((978829/9765625:ℚ):ℚ):ℝ)≤(minor310Cell13Weight40Corner2.range
    (RatInterval.point (24851/25000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight40Corner3 : MinorBoxPowers := ⟨⟨(9813108129717,9813342776960),(9813108129717,9813342776960)⟩,⟨(14905513957197,14913065968684),(14905513957197,14913065968684)⟩,⟨(14905513957197,14913065968684),(14905513957197,14913065968684)⟩,⟨(11491176095073,11496723296660),(11491176095073,11496723296660)⟩,⟨(101440539861116,101496716564124),(101506626573361,101562855680260)⟩⟩
private theorem minor310Cell13Weight40Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (978829/9765625 : ℝ)≤minorWeight p (24851/25000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (24851/25000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((978829/9765625:ℚ):ℚ):ℝ)≤(minor310Cell13Weight40Corner3.range
    (RatInterval.point (24851/25000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight40 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(16951/25000:ℚ), (24851/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (978829/9765625 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight40Corner0Sound p hp) (minor310Cell13Weight40Corner1Sound p hp) (minor310Cell13Weight40Corner2Sound p hp) (minor310Cell13Weight40Corner3Sound p hp)


private def minor310Cell13Weight41Corner0 : MinorBoxPowers := ⟨⟨(6327364232074,6331035820455),(6327364232074,6331035820455)⟩,⟨(6327364232074,6331035820455),(6327364232074,6331035820455)⟩,⟨(9813108129717,9813342776960),(9813108129717,9813342776960)⟩,⟨(7151238139040,7159539864626),(7151238139040,7159539864626)⟩,⟨(39046901924139,39059613832408),(39069065362903,39081789785921)⟩⟩
private theorem minor310Cell13Weight41Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1318182559/10000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (24851/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (24851/25000:ℚ))
  have h0 : (((1318182559/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (24851/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight41Corner1 : MinorBoxPowers := ⟨⟨(6327364232074,6331035820455),(6327364232074,6331035820455)⟩,⟨(14905513957197,14913065968684),(14905513957197,14913065968684)⟩,⟨(9813108129717,9813342776960),(9813108129717,9813342776960)⟩,⟨(9789620042204,9790340315372),(9789620042204,9790340315372)⟩,⟨(67284932363976,67315590033816),(67326725269060,67357411975751)⟩⟩
private theorem minor310Cell13Weight41Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1318182559/10000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (24851/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (24851/25000:ℚ))
  have h0 : (((1318182559/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (24851/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight41Corner2 : MinorBoxPowers := ⟨⟨(14905513957197,14913065968684),(14905513957197,14913065968684)⟩,⟨(6327364232074,6331035820455),(6327364232074,6331035820455)⟩,⟨(9813108129717,9813342776960),(9813108129717,9813342776960)⟩,⟨(9789620042204,9790340315372),(9789620042204,9790340315372)⟩,⟨(67284932363976,67315590033816),(67326725269060,67357411975751)⟩⟩
private theorem minor310Cell13Weight41Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1318182559/10000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (24851/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (24851/25000:ℚ))
  have h0 : (((1318182559/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (24851/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight41Corner3 : MinorBoxPowers := ⟨⟨(14905513957197,14913065968684),(14905513957197,14913065968684)⟩,⟨(14905513957197,14913065968684),(14905513957197,14913065968684)⟩,⟨(9813108129717,9813342776960),(9813108129717,9813342776960)⟩,⟨(13387838506823,13401408078912),(13387838506823,13401408078912)⟩,⟨(101440539861116,101496716564124),(101506626573361,101562855680260)⟩⟩
private theorem minor310Cell13Weight41Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1318182559/10000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (24851/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (24851/25000:ℚ))
  have h0 : (((1318182559/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (24851/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight41 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(16951/25000:ℚ), (24851/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1318182559/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(16951/25000:ℚ), (24851/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight41Corner0Sound p hp) (minor310Cell13Weight41Corner1Sound p hp) (minor310Cell13Weight41Corner2Sound p hp) (minor310Cell13Weight41Corner3Sound p hp)


private theorem minor310Cell13Weight42First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (1428/3125:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (1428/3125 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (1428/3125 : ℝ)
  have h2 : (⟨(1428/3125:ℚ), (1428/3125:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1428/3125:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (847102652273/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (1428/3125:ℚ) (844453138735,847102652273)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(28137876646137/5000000000000:ℚ), (56399272430403/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56275753292274,56399272430403)) (right:=powerIntervalFromScaled (173/100:ℚ) (56275753292274,56399272430403)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(28137876646137/5000000000000:ℚ), (14311593770669/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(64829667792699/10000000000000:ℚ), (33088404797787/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(168890627747/2000000000000:ℚ), (847102652273/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1428/3125:ℚ) (844453138735,847102652273)) (right:=powerIntervalFromScaled (1428/3125:ℚ) (844453138735,847102652273)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3506169432027/10000000000000:ℚ), (3520558622847/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(15327277292463/2500000000000:ℚ), (62670640163547/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (15327277292463/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight42Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((1428/3125 : ℝ)^p+(173/100 : ℝ)^p) (1428/3125 : ℝ) := by
  let v0 : ℝ := (1428/3125 : ℝ)
  have h0 : (⟨(1428/3125:ℚ), (1428/3125:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1428/3125:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(168890627747/2000000000000:ℚ), (847102652273/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1428/3125:ℚ) (844453138735,847102652273)) (right:=powerIntervalFromScaled (1428/3125:ℚ) (844453138735,847102652273)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(28137876646137/5000000000000:ℚ), (56399272430403/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56275753292274,56399272430403)) (right:=powerIntervalFromScaled (173/100:ℚ) (56275753292274,56399272430403)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(57120206431009/10000000000000:ℚ), (14311593770669/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(32901238904261/5000000000000:ℚ), (33088404797787/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(3506169432027/10000000000000:ℚ), (3520558622847/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(2491276767427/400000000000:ℚ), (62670640163547/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (2491276767427/400000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell13Weight42Data : MinorBoxPowers := ⟨⟨(844453138735,847102652273),(844453138735,847102652273)⟩,⟨(844453138735,847102652273),(844453138735,847102652273)⟩,⟨(56275753292274,56399272430403),(56275753292274,56399272430403)⟩,⟨(1635454121013,1645732857346),(1635454121013,1645732857346)⟩,⟨(192400522074361,192536519171406),(193120578692362,193257257262848)⟩⟩

private theorem minor310Cell13Weight42 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (1428/3125:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (1428/3125:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(85536819/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (1428/3125:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (1428/3125:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight42First p hp y hy)
  have boundY : minorWeight p (1428/3125 : ℝ) y (173/100 : ℝ)≤minorWeight p (1428/3125 : ℝ) (1428/3125 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (1428/3125 : ℝ) y,minorWeight_swap p (1428/3125 : ℝ) (1428/3125 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(1428/3125 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell13Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (1428/3125:ℚ)) (RatInterval.point_contains (1428/3125:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell13Weight42Data.range (RatInterval.point (1428/3125:ℚ)) (RatInterval.point (1428/3125:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((85536819/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell13Weight43First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (1428/3125 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (1428/3125 : ℝ)
  have h2 : (⟨(1428/3125:ℚ), (1428/3125:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1428/3125:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(28137876646137/5000000000000:ℚ), (33232086833113/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56275753292274,56399272430403)) (right:=powerIntervalFromScaled (227/100:ℚ) (132493173303464,132928347332452)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(28137876646137/5000000000000:ℚ), (66464173666227/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(64829667792699/10000000000000:ℚ), (153665169516317/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(168890627747/2000000000000:ℚ), (847102652273/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1428/3125:ℚ) (844453138735,847102652273)) (right:=powerIntervalFromScaled (1428/3125:ℚ) (844453138735,847102652273)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3506169432027/10000000000000:ℚ), (3520558622847/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(15327277292463/2500000000000:ℚ), (15015900008429/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (15327277292463/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight43Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((1428/3125 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (1428/3125 : ℝ)
  have h0 : (⟨(1428/3125:ℚ), (1428/3125:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1428/3125:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(168890627747/2000000000000:ℚ), (847102652273/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1428/3125:ℚ) (844453138735,847102652273)) (right:=powerIntervalFromScaled (1428/3125:ℚ) (844453138735,847102652273)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(168890627747/2000000000000:ℚ), (33884106091/400000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(486405007911/5000000000000:ℚ), (97925066603/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(28137876646137/5000000000000:ℚ), (56399272430403/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56275753292274,56399272430403)) (right:=powerIntervalFromScaled (173/100:ℚ) (56275753292274,56399272430403)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(233656927669521/10000000000000:ℚ), (46879075244151/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-233422566204933/10000000000000:ℚ), (-232677677003491/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-232677677003491/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell13Weight43Data : MinorBoxPowers := ⟨⟨(844453138735,847102652273),(844453138735,847102652273)⟩,⟨(56275753292274,56399272430403),(56275753292274,56399272430403)⟩,⟨(0,2),(0,2)⟩,⟨(7620798487190,7627966565474),(7620798487190,7627966565474)⟩,⟨(187707341945157,187838913240611),(188405554302074,188537782271202)⟩⟩

private theorem minor310Cell13Weight43 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (1428/3125:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (1428/3125:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(25398469/625000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (1428/3125:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight43First p hp y hy)
  have boundY : minorWeight p (1428/3125 : ℝ) y (0 : ℝ)≤minorWeight p (1428/3125 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (1428/3125 : ℝ) y,minorWeight_swap p (1428/3125 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(1428/3125 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell13Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (1428/3125:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell13Weight43Data.range (RatInterval.point (1428/3125:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((25398469/625000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell13Weight44Corner0 : MinorBoxPowers := ⟨⟨(3800072558280,3804735514357),(3800072558280,3804735514357)⟩,⟨(3800072558280,3804735514357),(3800072558280,3804735514357)⟩,⟨(43300223799463,43380831256443),(43300223799463,43380831256443)⟩,⟨(4922287034459,4934374430153),(4922287034459,4934374430153)⟩,⟨(154606720133749,154707917891996),(155066666745944,155168275704838)⟩⟩
private theorem minor310Cell13Weight44Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (294123151/10000000000 : ℝ)≤minorWeight p (18399/25000 : ℝ) (18399/25000 : ℝ) (39799/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (18399/25000:ℚ))
    (RatInterval.point_contains (18399/25000:ℚ)) (RatInterval.point_contains (39799/25000:ℚ))
  have h0 : (((294123151/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight44Corner0.range
    (RatInterval.point (18399/25000:ℚ)) (RatInterval.point (18399/25000:ℚ))
    (RatInterval.point (39799/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight44Corner1 : MinorBoxPowers := ⟨⟨(3800072558280,3804735514357),(3800072558280,3804735514357)⟩,⟨(43300223799463,43380831256443),(43300223799463,43380831256443)⟩,⟨(43300223799463,43380831256443),(43300223799463,43380831256443)⟩,⟨(12001675746837,12009281767322),(12001675746837,12009281767322)⟩,⟨(406432227560234,406792199296963),(407687953494993,408049338205509)⟩⟩
private theorem minor310Cell13Weight44Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (294123151/10000000000 : ℝ)≤minorWeight p (18399/25000 : ℝ) (39799/25000 : ℝ) (39799/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (18399/25000:ℚ))
    (RatInterval.point_contains (39799/25000:ℚ)) (RatInterval.point_contains (39799/25000:ℚ))
  have h0 : (((294123151/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight44Corner1.range
    (RatInterval.point (18399/25000:ℚ)) (RatInterval.point (39799/25000:ℚ))
    (RatInterval.point (39799/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight44Corner2 : MinorBoxPowers := ⟨⟨(43300223799463,43380831256443),(43300223799463,43380831256443)⟩,⟨(3800072558280,3804735514357),(3800072558280,3804735514357)⟩,⟨(43300223799463,43380831256443),(43300223799463,43380831256443)⟩,⟨(12001675746837,12009281767322),(12001675746837,12009281767322)⟩,⟨(406432227560234,406792199296963),(407687953494993,408049338205509)⟩⟩
private theorem minor310Cell13Weight44Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (294123151/10000000000 : ℝ)≤minorWeight p (39799/25000 : ℝ) (18399/25000 : ℝ) (39799/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (39799/25000:ℚ))
    (RatInterval.point_contains (18399/25000:ℚ)) (RatInterval.point_contains (39799/25000:ℚ))
  have h0 : (((294123151/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight44Corner2.range
    (RatInterval.point (39799/25000:ℚ)) (RatInterval.point (18399/25000:ℚ))
    (RatInterval.point (39799/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight44Corner3 : MinorBoxPowers := ⟨⟨(43300223799463,43380831256443),(43300223799463,43380831256443)⟩,⟨(43300223799463,43380831256443),(43300223799463,43380831256443)⟩,⟨(43300223799463,43380831256443),(43300223799463,43380831256443)⟩,⟨(29191181733613,29299967181356),(29191181733613,29299967181356)⟩,⟨(748031150518408,748802817182326),(750375907938274,751150555199013)⟩⟩
private theorem minor310Cell13Weight44Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (294123151/10000000000 : ℝ)≤minorWeight p (39799/25000 : ℝ) (39799/25000 : ℝ) (39799/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (39799/25000:ℚ))
    (RatInterval.point_contains (39799/25000:ℚ)) (RatInterval.point_contains (39799/25000:ℚ))
  have h0 : (((294123151/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight44Corner3.range
    (RatInterval.point (39799/25000:ℚ)) (RatInterval.point (39799/25000:ℚ))
    (RatInterval.point (39799/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight44 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(18399/25000:ℚ), (39799/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(18399/25000:ℚ), (39799/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(18399/25000:ℚ), (39799/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (294123151/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(18399/25000:ℚ), (39799/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight44Corner0Sound p hp) (minor310Cell13Weight44Corner1Sound p hp) (minor310Cell13Weight44Corner2Sound p hp) (minor310Cell13Weight44Corner3Sound p hp)


private def minor310Cell13Weight45Corner0 : MinorBoxPowers := ⟨⟨(2712250028564,2716739115317),(2712250028564,2716739115317)⟩,⟨(5987508315217,5991401914417),(5987508315217,5991401914417)⟩,⟨(15535298158589,15543985560486),(15535298158589,15543985560486)⟩,⟨(5138597962308,5150450029307),(5138597962308,5150450029307)⟩,⟨(44352671866287,44368461886577),(44405253396144,44421074712654)⟩⟩
private theorem minor310Cell13Weight45Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (234530137/2500000000 : ℝ)≤minorWeight p (49603/75000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (49603/75000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((234530137/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight45Corner0.range
    (RatInterval.point (49603/75000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight45Corner1 : MinorBoxPowers := ⟨⟨(2712250028564,2716739115317),(2712250028564,2716739115317)⟩,⟨(15535298158589,15543985560486),(15535298158589,15543985560486)⟩,⟨(15535298158589,15543985560486),(15535298158589,15543985560486)⟩,⟨(7287911088453,7295893528898),(7287911088453,7295893528898)⟩,⟨(77563767840388,77601745123655),(77648257457719,77686296319607)⟩⟩
private theorem minor310Cell13Weight45Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (234530137/2500000000 : ℝ)≤minorWeight p (49603/75000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (49603/75000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((234530137/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight45Corner1.range
    (RatInterval.point (49603/75000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight45Corner2 : MinorBoxPowers := ⟨⟨(10341377952090,10341818494091),(10341377952090,10341818494091)⟩,⟨(5987508315217,5991401914417),(5987508315217,5991401914417)⟩,⟨(15535298158589,15543985560486),(15535298158589,15543985560486)⟩,⟨(8389864151414,8394962346710),(8389864151414,8394962346710)⟩,⟨(70295630016738,70328395105625),(70343976607960,70376775793505)⟩⟩
private theorem minor310Cell13Weight45Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (234530137/2500000000 : ℝ)≤minorWeight p (75803/75000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (75803/75000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((234530137/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight45Corner2.range
    (RatInterval.point (75803/75000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight45Corner3 : MinorBoxPowers := ⟨⟨(10341377952090,10341818494091),(10341377952090,10341818494091)⟩,⟨(15535298158589,15543985560486),(15535298158589,15543985560486)⟩,⟨(15535298158589,15543985560486),(15535298158589,15543985560486)⟩,⟨(11891922280999,11899079170663),(11891922280999,11899079170663)⟩,⟨(109260500569540,109322947851599),(109339607145127,109402118560855)⟩⟩
private theorem minor310Cell13Weight45Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (234530137/2500000000 : ℝ)≤minorWeight p (75803/75000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (75803/75000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((234530137/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight45Corner3.range
    (RatInterval.point (75803/75000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight45 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(49603/75000:ℚ), (75803/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (234530137/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight45Corner0Sound p hp) (minor310Cell13Weight45Corner1Sound p hp) (minor310Cell13Weight45Corner2Sound p hp) (minor310Cell13Weight45Corner3Sound p hp)


private def minor310Cell13Weight46Corner0 : MinorBoxPowers := ⟨⟨(5987508315217,5991401914417),(5987508315217,5991401914417)⟩,⟨(5987508315217,5991401914417),(5987508315217,5991401914417)⟩,⟨(10341377952090,10341818494091),(10341377952090,10341818494091)⟩,⟨(6867782871336,6876717836246),(6867782871336,6876717836246)⟩,⟨(38605038723097,38617501760069),(38628992417351,38641468914925)⟩⟩
private theorem minor310Cell13Weight46Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (252262147/2000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (75803/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (75803/75000:ℚ))
  have h0 : (((252262147/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (75803/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight46Corner1 : MinorBoxPowers := ⟨⟨(5987508315217,5991401914417),(5987508315217,5991401914417)⟩,⟨(15535298158589,15543985560486),(15535298158589,15543985560486)⟩,⟨(10341377952090,10341818494091),(10341377952090,10341818494091)⟩,⟨(9740359395349,9741246080641),(9740359395349,9741246080641)⟩,⟨(70295630016738,70328395105625),(70343976607960,70376775793505)⟩⟩
private theorem minor310Cell13Weight46Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (252262147/2000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (75803/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (75803/75000:ℚ))
  have h0 : (((252262147/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (75803/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight46Corner2 : MinorBoxPowers := ⟨⟨(15535298158589,15543985560486),(15535298158589,15543985560486)⟩,⟨(5987508315217,5991401914417),(5987508315217,5991401914417)⟩,⟨(10341377952090,10341818494091),(10341377952090,10341818494091)⟩,⟨(9740359395349,9741246080641),(9740359395349,9741246080641)⟩,⟨(70295630016738,70328395105625),(70343976607960,70376775793505)⟩⟩
private theorem minor310Cell13Weight46Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (252262147/2000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (75803/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (75803/75000:ℚ))
  have h0 : (((252262147/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (75803/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight46Corner3 : MinorBoxPowers := ⟨⟨(15535298158589,15543985560486),(15535298158589,15543985560486)⟩,⟨(15535298158589,15543985560486),(15535298158589,15543985560486)⟩,⟨(10341377952090,10341818494091),(10341377952090,10341818494091)⟩,⟨(13799006657424,13814443893758),(13799006657424,13814443893758)⟩,⟨(109260500569540,109322947851599),(109339607145127,109402118560855)⟩⟩
private theorem minor310Cell13Weight46Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (252262147/2000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (75803/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (75803/75000:ℚ))
  have h0 : (((252262147/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (75803/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight46 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(49603/75000:ℚ), (75803/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (252262147/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(49603/75000:ℚ), (75803/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight46Corner0Sound p hp) (minor310Cell13Weight46Corner1Sound p hp) (minor310Cell13Weight46Corner2Sound p hp) (minor310Cell13Weight46Corner3Sound p hp)


private theorem minor310Cell13Weight47First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (36647/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (36647/75000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (36647/75000 : ℝ)
  have h2 : (⟨(36647/75000:ℚ), (36647/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36647/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1046299513557/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (36647/75000:ℚ) (1043306545494,1046299513557)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(53256791711901/10000000000000:ℚ), (13342487498089/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53256791711901,53369949992356)) (right:=powerIntervalFromScaled (17/10:ℚ) (53256791711901,53369949992356)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(53256791711901/10000000000000:ℚ), (54416249505913/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(61351824052109/10000000000000:ℚ), (15726296107209/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(521653272747/5000000000000:ℚ), (1046299513557/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36647/75000:ℚ) (1043306545494,1046299513557)) (right:=powerIntervalFromScaled (36647/75000:ℚ) (1043306545494,1046299513557)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4331808776891/10000000000000:ℚ), (4348420778343/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(28501701636883/5000000000000:ℚ), (11714675130389/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (28501701636883/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight47Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((36647/75000 : ℝ)^p+(17/10 : ℝ)^p) (36647/75000 : ℝ) := by
  let v0 : ℝ := (36647/75000 : ℝ)
  have h0 : (⟨(36647/75000:ℚ), (36647/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36647/75000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(521653272747/5000000000000:ℚ), (1046299513557/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36647/75000:ℚ) (1043306545494,1046299513557)) (right:=powerIntervalFromScaled (36647/75000:ℚ) (1043306545494,1046299513557)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(53256791711901/10000000000000:ℚ), (13342487498089/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53256791711901,53369949992356)) (right:=powerIntervalFromScaled (17/10:ℚ) (53256791711901,53369949992356)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10860019651479/2000000000000:ℚ), (54416249505913/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(62553713192519/10000000000000:ℚ), (15726296107209/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(4331808776891/10000000000000:ℚ), (4348420778343/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(1818915387943/312500000000:ℚ), (11714675130389/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1818915387943/312500000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell13Weight47Data : MinorBoxPowers := ⟨⟨(1043306545494,1046299513557),(1043306545494,1046299513557)⟩,⟨(1043306545494,1046299513557),(1043306545494,1046299513557)⟩,⟨(53256791711901,53369949992356),(53256791711901,53369949992356)⟩,⟨(1909480400447,1920451694169),(1909480400447,1920451694169)⟩,⟨(177986678554781,178109173084487),(178631932805233,178755025987217)⟩⟩

private theorem minor310Cell13Weight47 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (36647/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (36647/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(5394931/500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (36647/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (36647/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight47First p hp y hy)
  have boundY : minorWeight p (36647/75000 : ℝ) y (17/10 : ℝ)≤minorWeight p (36647/75000 : ℝ) (36647/75000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (36647/75000 : ℝ) y,minorWeight_swap p (36647/75000 : ℝ) (36647/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(36647/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell13Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (36647/75000:ℚ)) (RatInterval.point_contains (36647/75000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell13Weight47Data.range (RatInterval.point (36647/75000:ℚ)) (RatInterval.point (36647/75000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((5394931/500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell13Weight48First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (36647/75000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (36647/75000 : ℝ)
  have h2 : (⟨(36647/75000:ℚ), (36647/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36647/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(53256791711901/10000000000000:ℚ), (17319010019919/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53256791711901,53369949992356)) (right:=powerIntervalFromScaled (23/10:ℚ) (138091243090149,138552080159352)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(53256791711901/10000000000000:ℚ), (69276040079677/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(61351824052109/10000000000000:ℚ), (80083102332107/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(521653272747/5000000000000:ℚ), (1046299513557/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36647/75000:ℚ) (1043306545494,1046299513557)) (right:=powerIntervalFromScaled (36647/75000:ℚ) (1043306545494,1046299513557)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4331808776891/10000000000000:ℚ), (4348420778343/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(28501701636883/5000000000000:ℚ), (155834395887323/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (28501701636883/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight48Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((36647/75000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (36647/75000 : ℝ)
  have h0 : (⟨(36647/75000:ℚ), (36647/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36647/75000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(521653272747/5000000000000:ℚ), (1046299513557/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36647/75000:ℚ) (1043306545494,1046299513557)) (right:=powerIntervalFromScaled (36647/75000:ℚ) (1043306545494,1046299513557)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(521653272747/5000000000000:ℚ), (1046299513559/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1201889140409/10000000000000:ℚ), (48380889507/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(53256791711901/10000000000000:ℚ), (13342487498089/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53256791711901,53369949992356)) (right:=powerIntervalFromScaled (17/10:ℚ) (53256791711901,53369949992356)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(55280549796953/2500000000000:ℚ), (27725689021029/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-220603623027823/10000000000000:ℚ), (-219912676950137/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-219912676950137/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell13Weight48Data : MinorBoxPowers := ⟨⟨(1043306545494,1046299513557),(1043306545494,1046299513557)⟩,⟨(53256791711901,53369949992356),(53256791711901,53369949992356)⟩,⟨(0,2),(0,2)⟩,⟨(8069684502593,8075675344422),(8069684502593,8075675344422)⟩,⟨(172376956394429,172494270149778),(172997877928417,173115763002930)⟩⟩

private theorem minor310Cell13Weight48 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (36647/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (36647/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(93697853/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (36647/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight48First p hp y hy)
  have boundY : minorWeight p (36647/75000 : ℝ) y (0 : ℝ)≤minorWeight p (36647/75000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (36647/75000 : ℝ) y,minorWeight_swap p (36647/75000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(36647/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell13Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (36647/75000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell13Weight48Data.range (RatInterval.point (36647/75000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((93697853/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell13Weight49Corner0 : MinorBoxPowers := ⟨⟨(3090318704965,3094921615983),(3090318704965,3094921615983)⟩,⟨(3090318704965,3094921615983),(3090318704965,3094921615983)⟩,⟨(47428677761656,47522462585254),(47428677761656,47522462585254)⟩,⟨(4230485673337,4243097350497),(4230485673337,4243097350497)⟩,⟨(168702907889008,168816852110361),(169248643210597,169363086735116)⟩⟩
private theorem minor310Cell13Weight49Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (246322827/10000000000 : ℝ)≤minorWeight p (51697/75000 : ℝ) (51697/75000 : ℝ) (122897/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (51697/75000:ℚ))
    (RatInterval.point_contains (51697/75000:ℚ)) (RatInterval.point_contains (122897/75000:ℚ))
  have h0 : (((246322827/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight49Corner0.range
    (RatInterval.point (51697/75000:ℚ)) (RatInterval.point (51697/75000:ℚ))
    (RatInterval.point (122897/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight49Corner1 : MinorBoxPowers := ⟨⟨(3090318704965,3094921615983),(3090318704965,3094921615983)⟩,⟨(47428677761656,47522462585254),(47428677761656,47522462585254)⟩,⟨(47428677761656,47522462585254),(47428677761656,47522462585254)⟩,⟨(11505949908271,11511555597525),(11505949908271,11511555597525)⟩,⟨(465143081663564,465570063479127),(466679791368469,467108551970009)⟩⟩
private theorem minor310Cell13Weight49Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (246322827/10000000000 : ℝ)≤minorWeight p (51697/75000 : ℝ) (122897/75000 : ℝ) (122897/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (51697/75000:ℚ))
    (RatInterval.point_contains (122897/75000:ℚ)) (RatInterval.point_contains (122897/75000:ℚ))
  have h0 : (((246322827/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight49Corner1.range
    (RatInterval.point (51697/75000:ℚ)) (RatInterval.point (122897/75000:ℚ))
    (RatInterval.point (122897/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight49Corner2 : MinorBoxPowers := ⟨⟨(47428677761656,47522462585254),(47428677761656,47522462585254)⟩,⟨(3090318704965,3094921615983),(3090318704965,3094921615983)⟩,⟨(47428677761656,47522462585254),(47428677761656,47522462585254)⟩,⟨(11505949908271,11511555597525),(11505949908271,11511555597525)⟩,⟨(465143081663564,465570063479127),(466679791368469,467108551970009)⟩⟩
private theorem minor310Cell13Weight49Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (246322827/10000000000 : ℝ)≤minorWeight p (122897/75000 : ℝ) (51697/75000 : ℝ) (122897/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (122897/75000:ℚ))
    (RatInterval.point_contains (51697/75000:ℚ)) (RatInterval.point_contains (122897/75000:ℚ))
  have h0 : (((246322827/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight49Corner2.range
    (RatInterval.point (122897/75000:ℚ)) (RatInterval.point (51697/75000:ℚ))
    (RatInterval.point (122897/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight49Corner3 : MinorBoxPowers := ⟨⟨(47428677761656,47522462585254),(47428677761656,47522462585254)⟩,⟨(47428677761656,47522462585254),(47428677761656,47522462585254)⟩,⟨(47428677761656,47522462585254),(47428677761656,47522462585254)⟩,⟨(31200529319982,31324042322140),(31200529319982,31324042322140)⟩,⟨(871913836357643,872845262314681),(874817026112510,875752249048678)⟩⟩
private theorem minor310Cell13Weight49Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (246322827/10000000000 : ℝ)≤minorWeight p (122897/75000 : ℝ) (122897/75000 : ℝ) (122897/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (122897/75000:ℚ))
    (RatInterval.point_contains (122897/75000:ℚ)) (RatInterval.point_contains (122897/75000:ℚ))
  have h0 : (((246322827/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight49Corner3.range
    (RatInterval.point (122897/75000:ℚ)) (RatInterval.point (122897/75000:ℚ))
    (RatInterval.point (122897/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight49 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(51697/75000:ℚ), (122897/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(51697/75000:ℚ), (122897/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(51697/75000:ℚ), (122897/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (246322827/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(51697/75000:ℚ), (122897/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight49Corner0Sound p hp) (minor310Cell13Weight49Corner1Sound p hp) (minor310Cell13Weight49Corner2Sound p hp) (minor310Cell13Weight49Corner3Sound p hp)


private def minor310Cell13Weight50Corner0 : MinorBoxPowers := ⟨⟨(2502343815929,2506741389343),(2502343815929,2506741389343)⟩,⟨(5660339972112,5664424215394),(5660339972112,5664424215394)⟩,⟨(16183010530911,16192899498952),(16183010530911,16192899498952)⟩,⟨(4887561373405,4899683523805),(4887561373405,4899683523805)⟩,⟨(44693921831872,44709915226891),(44750687161284,44766714447297)⟩⟩
private theorem minor310Cell13Weight50Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (219148629/2500000000 : ℝ)≤minorWeight p (48353/75000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (48353/75000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((219148629/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight50Corner0.range
    (RatInterval.point (48353/75000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight50Corner1 : MinorBoxPowers := ⟨⟨(2502343815929,2506741389343),(2502343815929,2506741389343)⟩,⟨(16183010530911,16192899498952),(16183010530911,16192899498952)⟩,⟨(16183010530911,16192899498952),(16183010530911,16192899498952)⟩,⟨(7182827355270,7191056079487),(7182827355270,7191056079487)⟩,⟨(81803507623436,81844601624834),(81898970838640,81940135632358)⟩⟩
private theorem minor310Cell13Weight50Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (219148629/2500000000 : ℝ)≤minorWeight p (48353/75000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (48353/75000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((219148629/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight50Corner1.range
    (RatInterval.point (48353/75000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight50Corner2 : MinorBoxPowers := ⟨⟨(10888487745187,10889663999857),(10888487745187,10889663999857)⟩,⟨(5660339972112,5664424215394),(5660339972112,5664424215394)⟩,⟨(16183010530911,16192899498952),(16183010530911,16192899498952)⟩,⟨(8375822546782,8380960785365),(8375822546782,8380960785365)⟩,⟨(73546474580676,73581549779375),(73603764037385,73638880259686)⟩⟩
private theorem minor310Cell13Weight50Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (219148629/2500000000 : ℝ)≤minorWeight p (77053/75000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (77053/75000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((219148629/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight50Corner2.range
    (RatInterval.point (77053/75000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight50Corner3 : MinorBoxPowers := ⟨⟨(10888487745187,10889663999857),(10888487745187,10889663999857)⟩,⟨(16183010530911,16192899498952),(16183010530911,16192899498952)⟩,⟨(16183010530911,16192899498952),(16183010530911,16192899498952)⟩,⟨(12300377915168,12309223908529),(12300377915168,12309223908529)⟩,⟨(117564489507127,117633741945015),(117660342303779,117729674132151)⟩⟩
private theorem minor310Cell13Weight50Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (219148629/2500000000 : ℝ)≤minorWeight p (77053/75000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (77053/75000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((219148629/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight50Corner3.range
    (RatInterval.point (77053/75000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight50 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(48353/75000:ℚ), (77053/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (219148629/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight50Corner0Sound p hp) (minor310Cell13Weight50Corner1Sound p hp) (minor310Cell13Weight50Corner2Sound p hp) (minor310Cell13Weight50Corner3Sound p hp)


private def minor310Cell13Weight51Corner0 : MinorBoxPowers := ⟨⟨(5660339972112,5664424215394),(5660339972112,5664424215394)⟩,⟨(5660339972112,5664424215394),(5660339972112,5664424215394)⟩,⟨(10888487745187,10889663999857),(10888487745187,10889663999857)⟩,⟨(6590815149902,6600329844849),(6590815149902,6600329844849)⟩,⟨(38293417019566,38305705267653),(38320533841993,38332837275916)⟩⟩
private theorem minor310Cell13Weight51Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (603808183/5000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (77053/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (77053/75000:ℚ))
  have h0 : (((603808183/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (77053/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight51Corner1 : MinorBoxPowers := ⟨⟨(5660339972112,5664424215394),(5660339972112,5664424215394)⟩,⟨(16183010530911,16192899498952),(16183010530911,16192899498952)⟩,⟨(10888487745187,10889663999857),(10888487745187,10889663999857)⟩,⟨(9685952509944,9687021993729),(9685952509944,9687021993729)⟩,⟨(73546474580676,73581549779375),(73603764037385,73638880259686)⟩⟩
private theorem minor310Cell13Weight51Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (603808183/5000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (77053/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (77053/75000:ℚ))
  have h0 : (((603808183/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (77053/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight51Corner2 : MinorBoxPowers := ⟨⟨(16183010530911,16192899498952),(16183010530911,16192899498952)⟩,⟨(5660339972112,5664424215394),(5660339972112,5664424215394)⟩,⟨(10888487745187,10889663999857),(10888487745187,10889663999857)⟩,⟨(9685952509944,9687021993729),(9685952509944,9687021993729)⟩,⟨(73546474580676,73581549779375),(73603764037385,73638880259686)⟩⟩
private theorem minor310Cell13Weight51Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (603808183/5000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (77053/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (77053/75000:ℚ))
  have h0 : (((603808183/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (77053/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight51Corner3 : MinorBoxPowers := ⟨⟨(16183010530911,16192899498952),(16183010530911,16192899498952)⟩,⟨(16183010530911,16192899498952),(16183010530911,16192899498952)⟩,⟨(10888487745187,10889663999857),(10888487745187,10889663999857)⟩,⟨(14217228125382,14234608905139),(14217228125382,14234608905139)⟩,⟨(117564489507127,117633741945015),(117660342303779,117729674132151)⟩⟩
private theorem minor310Cell13Weight51Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (603808183/5000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (77053/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (77053/75000:ℚ))
  have h0 : (((603808183/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (77053/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight51 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(48353/75000:ℚ), (77053/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (603808183/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(48353/75000:ℚ), (77053/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight51Corner0Sound p hp) (minor310Cell13Weight51Corner1Sound p hp) (minor310Cell13Weight51Corner2Sound p hp) (minor310Cell13Weight51Corner3Sound p hp)


private theorem minor310Cell13Weight52First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (19511/37500:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (19511/37500 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (19511/37500 : ℝ)
  have h2 : (⟨(19511/37500:ℚ), (19511/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19511/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1275306341633/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (19511/37500:ℚ) (1271977743607,1275306341633)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(393361949283/78125000000:ℚ), (50453718867267/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50350329508224,50453718867267)) (right:=powerIntervalFromScaled (167/100:ℚ) (50350329508224,50453718867267)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(393361949283/78125000000:ℚ), (517290252089/100000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(29001789796737/5000000000000:ℚ), (59798753141489/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1271977743607/10000000000000:ℚ), (1275306341633/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19511/37500:ℚ) (1271977743607,1275306341633)) (right:=powerIntervalFromScaled (19511/37500:ℚ) (1271977743607,1275306341633)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(165039112233/312500000000:ℚ), (5300173155827/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(52703406437647/10000000000000:ℚ), (54517501550033/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (52703406437647/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight52Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((19511/37500 : ℝ)^p+(167/100 : ℝ)^p) (19511/37500 : ℝ) := by
  let v0 : ℝ := (19511/37500 : ℝ)
  have h0 : (⟨(19511/37500:ℚ), (19511/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19511/37500:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1271977743607/10000000000000:ℚ), (1275306341633/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19511/37500:ℚ) (1271977743607,1275306341633)) (right:=powerIntervalFromScaled (19511/37500:ℚ) (1271977743607,1275306341633)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(393361949283/78125000000:ℚ), (50453718867267/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50350329508224,50453718867267)) (right:=powerIntervalFromScaled (167/100:ℚ) (50350329508224,50453718867267)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(51622307251831/10000000000000:ℚ), (517290252089/100000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(59468897954109/10000000000000:ℚ), (59798753141489/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(165039112233/312500000000:ℚ), (5300173155827/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(27084362399141/5000000000000:ℚ), (54517501550033/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (27084362399141/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell13Weight52Data : MinorBoxPowers := ⟨⟨(1271977743607,1275306341633),(1271977743607,1275306341633)⟩,⟨(1271977743607,1275306341633),(1271977743607,1275306341633)⟩,⟨(50350329508224,50453718867267),(50350329508224,50453718867267)⟩,⟨(2207831777449,2219402105925),(2207831777449,2219402105925)⟩,⟨(164933794032357,165044301425575),(165511627809629,165622660769274)⟩⟩

private theorem minor310Cell13Weight52 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (19511/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (19511/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(33640803/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (19511/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (19511/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight52First p hp y hy)
  have boundY : minorWeight p (19511/37500 : ℝ) y (167/100 : ℝ)≤minorWeight p (19511/37500 : ℝ) (19511/37500 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (19511/37500 : ℝ) y,minorWeight_swap p (19511/37500 : ℝ) (19511/37500 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(19511/37500 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell13Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (19511/37500:ℚ)) (RatInterval.point_contains (19511/37500:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell13Weight52Data.range (RatInterval.point (19511/37500:ℚ)) (RatInterval.point (19511/37500:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((33640803/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell13Weight53First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (19511/37500 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (19511/37500 : ℝ)
  have h2 : (⟨(19511/37500:ℚ), (19511/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19511/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(393361949283/78125000000:ℚ), (36084051620173/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50350329508224,50453718867267)) (right:=powerIntervalFromScaled (233/100:ℚ) (143848674054510,144336206480692)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(393361949283/78125000000:ℚ), (72168103240347/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(29001789796737/5000000000000:ℚ), (166852654691683/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1271977743607/10000000000000:ℚ), (1275306341633/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19511/37500:ℚ) (1271977743607,1275306341633)) (right:=powerIntervalFromScaled (19511/37500:ℚ) (1271977743607,1275306341633)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(165039112233/312500000000:ℚ), (5300173155827/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(52703406437647/10000000000000:ℚ), (161571403100227/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (52703406437647/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight53Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((19511/37500 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (19511/37500 : ℝ)
  have h0 : (⟨(19511/37500:ℚ), (19511/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19511/37500:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1271977743607/10000000000000:ℚ), (1275306341633/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19511/37500:ℚ) (1271977743607,1275306341633)) (right:=powerIntervalFromScaled (19511/37500:ℚ) (1271977743607,1275306341633)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1271977743607/10000000000000:ℚ), (255061268327/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(293063672127/2000000000000:ℚ), (1474254130931/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(393361949283/78125000000:ℚ), (50453718867267/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50350329508224,50453718867267)) (right:=powerIntervalFromScaled (167/100:ℚ) (50350329508224,50453718867267)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(104527284059073/5000000000000:ℚ), (104842827806181/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-208220337251727/10000000000000:ℚ), (-41516062797443/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-41516062797443/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell13Weight53Data : MinorBoxPowers := ⟨⟨(1271977743607,1275306341633),(1271977743607,1275306341633)⟩,⟨(50350329508224,50453718867267),(50350329508224,50453718867267)⟩,⟨(0,2),(0,2)⟩,⟨(8500475707599,8505255640945),(8500475707599,8505255640945)⟩,⟨(158314546670745,158419068525447),(158865664588129,158970682309409)⟩⟩

private theorem minor310Cell13Weight53 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (19511/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (19511/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(268618893/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (19511/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight53First p hp y hy)
  have boundY : minorWeight p (19511/37500 : ℝ) y (0 : ℝ)≤minorWeight p (19511/37500 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (19511/37500 : ℝ) y,minorWeight_swap p (19511/37500 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(19511/37500 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell13Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (19511/37500:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell13Weight53Data.range (RatInterval.point (19511/37500:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((268618893/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell13Weight54Corner0 : MinorBoxPowers := ⟨⟨(2476953157825,2481338183621),(2476953157825,2481338183621)⟩,⟨(2476953157825,2481338183621),(2476953157825,2481338183621)⟩,⟨(51818064213924,51926360829005),(51818064213924,51926360829005)⟩,⟨(3597498440512,3610247237958),(3597498440512,3610247237958)⟩,⟨(185785680094378,185915447267793),(186430790969139,186561163267092)⟩⟩
private theorem minor310Cell13Weight54Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (96416059/5000000000 : ℝ)≤minorWeight p (48197/75000 : ℝ) (48197/75000 : ℝ) (126397/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (48197/75000:ℚ))
    (RatInterval.point_contains (48197/75000:ℚ)) (RatInterval.point_contains (126397/75000:ℚ))
  have h0 : (((96416059/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight54Corner0.range
    (RatInterval.point (48197/75000:ℚ)) (RatInterval.point (48197/75000:ℚ))
    (RatInterval.point (126397/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight54Corner1 : MinorBoxPowers := ⟨⟨(2476953157825,2481338183621),(2476953157825,2481338183621)⟩,⟨(51818064213924,51926360829005),(51818064213924,51926360829005)⟩,⟨(51818064213924,51926360829005),(51818064213924,51926360829005)⟩,⟨(10962223477991,10965720910480),(10962223477991,10965720910480)⟩,⟨(532235145843986,532740867805495),(534101568647568,534609511256716)⟩⟩
private theorem minor310Cell13Weight54Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (96416059/5000000000 : ℝ)≤minorWeight p (48197/75000 : ℝ) (126397/75000 : ℝ) (126397/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (48197/75000:ℚ))
    (RatInterval.point_contains (126397/75000:ℚ)) (RatInterval.point_contains (126397/75000:ℚ))
  have h0 : (((96416059/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight54Corner1.range
    (RatInterval.point (48197/75000:ℚ)) (RatInterval.point (126397/75000:ℚ))
    (RatInterval.point (126397/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight54Corner2 : MinorBoxPowers := ⟨⟨(51818064213924,51926360829005),(51818064213924,51926360829005)⟩,⟨(2476953157825,2481338183621),(2476953157825,2481338183621)⟩,⟨(51818064213924,51926360829005),(51818064213924,51926360829005)⟩,⟨(10962223477991,10965720910480),(10962223477991,10965720910480)⟩,⟨(532235145843986,532740867805495),(534101568647568,534609511256716)⟩⟩
private theorem minor310Cell13Weight54Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (96416059/5000000000 : ℝ)≤minorWeight p (126397/75000 : ℝ) (48197/75000 : ℝ) (126397/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (126397/75000:ℚ))
    (RatInterval.point_contains (48197/75000:ℚ)) (RatInterval.point_contains (126397/75000:ℚ))
  have h0 : (((96416059/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight54Corner2.range
    (RatInterval.point (126397/75000:ℚ)) (RatInterval.point (48197/75000:ℚ))
    (RatInterval.point (126397/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight54Corner3 : MinorBoxPowers := ⟨⟨(51818064213924,51926360829005),(51818064213924,51926360829005)⟩,⟨(51818064213924,51926360829005),(51818064213924,51926360829005)⟩,⟨(51818064213924,51926360829005),(51818064213924,51926360829005)⟩,⟨(33285904166906,33425180601148),(33285904166906,33425180601148)⟩,⟨(1011948520762742,1013065594587213),(1015509907114167,1016631765751050)⟩⟩
private theorem minor310Cell13Weight54Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (96416059/5000000000 : ℝ)≤minorWeight p (126397/75000 : ℝ) (126397/75000 : ℝ) (126397/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (126397/75000:ℚ))
    (RatInterval.point_contains (126397/75000:ℚ)) (RatInterval.point_contains (126397/75000:ℚ))
  have h0 : (((96416059/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight54Corner3.range
    (RatInterval.point (126397/75000:ℚ)) (RatInterval.point (126397/75000:ℚ))
    (RatInterval.point (126397/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight54 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(48197/75000:ℚ), (126397/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(48197/75000:ℚ), (126397/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(48197/75000:ℚ), (126397/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (96416059/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(48197/75000:ℚ), (126397/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight54Corner0Sound p hp) (minor310Cell13Weight54Corner1Sound p hp) (minor310Cell13Weight54Corner2Sound p hp) (minor310Cell13Weight54Corner3Sound p hp)


private def minor310Cell13Weight55Corner0 : MinorBoxPowers := ⟨⟨(2303816765034,2308107249811),(2303816765034,2308107249811)⟩,⟨(5345600736415,5349845778997),(5345600736415,5349845778997)⟩,⟨(16848920729332,16860079381377),(16848920729332,16860079381377)⟩,⟨(4643464587677,4655806617050),(4643464587677,4655806617050)⟩,⟨(45166475377630,45182751428033),(45227591237578,45243903930700)⟩⟩
private theorem minor310Cell13Weight55Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (817821317/10000000000 : ℝ)≤minorWeight p (15701/25000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (15701/25000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((817821317/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight55Corner0.range
    (RatInterval.point (15701/25000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight55Corner1 : MinorBoxPowers := ⟨⟨(2303816765034,2308107249811),(2303816765034,2308107249811)⟩,⟨(16848920729332,16860079381377),(16848920729332,16860079381377)⟩,⟨(16848920729332,16860079381377),(16848920729332,16860079381377)⟩,⟨(7072434352247,7080916085649),(7072434352247,7080916085649)⟩,⟨(86327020681568,86371497909551),(86434409704086,86478967951347)⟩⟩
private theorem minor310Cell13Weight55Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (817821317/10000000000 : ℝ)≤minorWeight p (15701/25000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (15701/25000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((817821317/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight55Corner1.range
    (RatInterval.point (15701/25000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight55Corner2 : MinorBoxPowers := ⟨⟨(11455034958856,11457009876439),(11455034958856,11457009876439)⟩,⟨(5345600736415,5349845778997),(5345600736415,5349845778997)⟩,⟨(16848920729332,16860079381377),(16848920729332,16860079381377)⟩,⟨(8356142256181,8361336481507),(8356142256181,8361336481507)⟩,⟨(77049497238986,77087100181633),(77116470187815,77154121834098)⟩⟩
private theorem minor310Cell13Weight55Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (817821317/10000000000 : ℝ)≤minorWeight p (26101/25000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (26101/25000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((817821317/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight55Corner2.range
    (RatInterval.point (26101/25000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight55Corner3 : MinorBoxPowers := ⟨⟨(11455034958856,11457009876439),(11455034958856,11457009876439)⟩,⟨(16848920729332,16860079381377),(16848920729332,16860079381377)⟩,⟨(16848920729332,16860079381377),(16848920729332,16860079381377)⟩,⟨(12716576709306,12727192472129),(12716576709306,12727192472129)⟩,⟨(126376428539376,126453055721801),(126490859869878,126567583809802)⟩⟩
private theorem minor310Cell13Weight55Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (817821317/10000000000 : ℝ)≤minorWeight p (26101/25000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (26101/25000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((817821317/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight55Corner3.range
    (RatInterval.point (26101/25000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight55 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(15701/25000:ℚ), (26101/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (817821317/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight55Corner0Sound p hp) (minor310Cell13Weight55Corner1Sound p hp) (minor310Cell13Weight55Corner2Sound p hp) (minor310Cell13Weight55Corner3Sound p hp)


private def minor310Cell13Weight56Corner0 : MinorBoxPowers := ⟨⟨(5345600736415,5349845778997),(5345600736415,5349845778997)⟩,⟨(5345600736415,5349845778997),(5345600736415,5349845778997)⟩,⟨(11455034958856,11457009876439),(11455034958856,11457009876439)⟩,⟨(6320299034749,6330341158330),(6320299034749,6330341158330)⟩,⟨(38111004293116,38123190506765),(38141313680753,38153516833836)⟩⟩
private theorem minor310Cell13Weight56Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (115689423/1000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (26101/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (26101/25000:ℚ))
  have h0 : (((115689423/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (26101/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight56Corner1 : MinorBoxPowers := ⟨⟨(5345600736415,5349845778997),(5345600736415,5349845778997)⟩,⟨(16848920729332,16860079381377),(16848920729332,16860079381377)⟩,⟨(11455034958856,11457009876439),(11455034958856,11457009876439)⟩,⟨(9626411306862,9627679631605),(9626411306862,9627679631605)⟩,⟨(77049497238986,77087100181633),(77116470187815,77154121834098)⟩⟩
private theorem minor310Cell13Weight56Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (115689423/1000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (26101/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (26101/25000:ℚ))
  have h0 : (((115689423/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (26101/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight56Corner2 : MinorBoxPowers := ⟨⟨(16848920729332,16860079381377),(16848920729332,16860079381377)⟩,⟨(5345600736415,5349845778997),(5345600736415,5349845778997)⟩,⟨(11455034958856,11457009876439),(11455034958856,11457009876439)⟩,⟨(9626411306862,9627679631605),(9626411306862,9627679631605)⟩,⟨(77049497238986,77087100181633),(77116470187815,77154121834098)⟩⟩
private theorem minor310Cell13Weight56Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (115689423/1000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (26101/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (26101/25000:ℚ))
  have h0 : (((115689423/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (26101/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight56Corner3 : MinorBoxPowers := ⟨⟨(16848920729332,16860079381377),(16848920729332,16860079381377)⟩,⟨(16848920729332,16860079381377),(16848920729332,16860079381377)⟩,⟨(11455034958856,11457009876439),(11455034958856,11457009876439)⟩,⟨(14642530753155,14661931997111),(14642530753155,14661931997111)⟩,⟨(126376428539376,126453055721801),(126490859869878,126567583809802)⟩⟩
private theorem minor310Cell13Weight56Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (115689423/1000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (26101/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (26101/25000:ℚ))
  have h0 : (((115689423/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (26101/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight56 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(15701/25000:ℚ), (26101/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (115689423/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(15701/25000:ℚ), (26101/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight56Corner0Sound p hp) (minor310Cell13Weight56Corner1Sound p hp) (minor310Cell13Weight56Corner2Sound p hp) (minor310Cell13Weight56Corner3Sound p hp)


private theorem minor310Cell13Weight57First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (13799/25000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (13799/25000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (13799/25000 : ℝ)
  have h2 : (⟨(13799/25000:ℚ), (13799/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13799/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (384089807637/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (13799/25000:ℚ) (1532711459450,1536359230548)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(9510816547201/2000000000000:ℚ), (23824137601323/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47554082736005,47648275202646)) (right:=powerIntervalFromScaled (41/25:ℚ) (47554082736005,47648275202646)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9510816547201/2000000000000:ℚ), (24592317216597/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(54782303311877/10000000000000:ℚ), (56857437404773/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(30654229189/200000000000:ℚ), (384089807637/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13799/25000:ℚ) (1532711459450,1536359230548)) (right:=powerIntervalFromScaled (13799/25000:ℚ) (1532711459450,1536359230548)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1590954494909/2500000000000:ℚ), (3192554481079/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(48397194349719/10000000000000:ℚ), (50493619425137/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (48397194349719/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight57Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((13799/25000 : ℝ)^p+(41/25 : ℝ)^p) (13799/25000 : ℝ) := by
  let v0 : ℝ := (13799/25000 : ℝ)
  have h0 : (⟨(13799/25000:ℚ), (13799/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13799/25000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(30654229189/200000000000:ℚ), (384089807637/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13799/25000:ℚ) (1532711459450,1536359230548)) (right:=powerIntervalFromScaled (13799/25000:ℚ) (1532711459450,1536359230548)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(9510816547201/2000000000000:ℚ), (23824137601323/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47554082736005,47648275202646)) (right:=powerIntervalFromScaled (41/25:ℚ) (47554082736005,47648275202646)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9817358839091/2000000000000:ℚ), (24592317216597/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14136996728291/2500000000000:ℚ), (56857437404773/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1590954494909/2500000000000:ℚ), (3192554481079/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(25081438975503/5000000000000:ℚ), (50493619425137/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (25081438975503/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell13Weight57Data : MinorBoxPowers := ⟨⟨(1532711459450,1536359230548),(1532711459450,1536359230548)⟩,⟨(1532711459450,1536359230548),(1532711459450,1536359230548)⟩,⟨(47554082736005,47648275202646),(47554082736005,47648275202646)⟩,⟨(2530989742167,2543051317828),(2530989742167,2543051317828)⟩,⟨(153173871319478,153273790186964),(153690996759094,153791376819309)⟩⟩

private theorem minor310Cell13Weight57 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (13799/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (13799/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(166023833/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (13799/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (13799/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight57First p hp y hy)
  have boundY : minorWeight p (13799/25000 : ℝ) y (41/25 : ℝ)≤minorWeight p (13799/25000 : ℝ) (13799/25000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (13799/25000 : ℝ) y,minorWeight_swap p (13799/25000 : ℝ) (13799/25000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(13799/25000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell13Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (13799/25000:ℚ)) (RatInterval.point_contains (13799/25000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell13Weight57Data.range (RatInterval.point (13799/25000:ℚ)) (RatInterval.point (13799/25000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((166023833/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell13Weight58First (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (13799/25000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (13799/25000 : ℝ)
  have h2 : (⟨(13799/25000:ℚ), (13799/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13799/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(9510816547201/2000000000000:ℚ), (15028314719231/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47554082736005,47648275202646)) (right:=powerIntervalFromScaled (59/25:ℚ) (149767863126238,150283147192310)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9510816547201/2000000000000:ℚ), (18785393399039/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(54782303311877/10000000000000:ℚ), (173727318154313/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(30654229189/200000000000:ℚ), (384089807637/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13799/25000:ℚ) (1532711459450,1536359230548)) (right:=powerIntervalFromScaled (13799/25000:ℚ) (1532711459450,1536359230548)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1590954494909/2500000000000:ℚ), (3192554481079/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(48397194349719/10000000000000:ℚ), (167363500174677/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (48397194349719/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell13Weight58Second (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((13799/25000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (13799/25000 : ℝ)
  have h0 : (⟨(13799/25000:ℚ), (13799/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13799/25000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(144/125:ℚ), (289/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(519/125:ℚ), (1039/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(30654229189/200000000000:ℚ), (384089807637/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13799/25000:ℚ) (1532711459450,1536359230548)) (right:=powerIntervalFromScaled (13799/25000:ℚ) (1532711459450,1536359230548)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(30654229189/200000000000:ℚ), (30727184611/200000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(882841800643/5000000000000:ℚ), (444007817629/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(9510816547201/2000000000000:ℚ), (23824137601323/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47554082736005,47648275202646)) (right:=powerIntervalFromScaled (41/25:ℚ) (47554082736005,47648275202646)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(49361137879973/2500000000000:ℚ), (198026231742197/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-196260548140911/10000000000000:ℚ), (-6114641257793/312500000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-6114641257793/312500000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell13Weight58Data : MinorBoxPowers := ⟨⟨(1532711459450,1536359230548),(1532711459450,1536359230548)⟩,⟨(47554082736005,47648275202646),(47554082736005,47648275202646)⟩,⟨(0,2),(0,2)⟩,⟨(8912605441361,8916156340791),(8912605441361,8916156340791)⟩,⟨(145450312939762,145543394125082),(145938493113192,146032003634646)⟩⟩

private theorem minor310Cell13Weight58 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (13799/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (13799/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(306501793/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (13799/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell13Weight58First p hp y hy)
  have boundY : minorWeight p (13799/25000 : ℝ) y (0 : ℝ)≤minorWeight p (13799/25000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (13799/25000 : ℝ) y,minorWeight_swap p (13799/25000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(13799/25000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell13Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell13Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (13799/25000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell13Weight58Data.range (RatInterval.point (13799/25000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((306501793/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell13Weight59Corner0 : MinorBoxPowers := ⟨⟨(1952473750500,1956520196744),(1952473750500,1956520196744)⟩,⟨(1952473750500,1956520196744),(1952473750500,1956520196744)⟩,⟨(56476962026642,56601179154980),(56476962026642,56601179154980)⟩,⟨(3022052200662,3034591415030),(3022052200662,3034591415030)⟩,⟨(206093385397268,206242449397032),(206853872613426,207003668851505)⟩⟩
private theorem minor310Cell13Weight59Corner0Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1140549/78125000 : ℝ)≤minorWeight p (14899/25000 : ℝ) (14899/25000 : ℝ) (43299/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (14899/25000:ℚ))
    (RatInterval.point_contains (14899/25000:ℚ)) (RatInterval.point_contains (43299/25000:ℚ))
  have h0 : (((1140549/78125000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight59Corner0.range
    (RatInterval.point (14899/25000:ℚ)) (RatInterval.point (14899/25000:ℚ))
    (RatInterval.point (43299/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight59Corner1 : MinorBoxPowers := ⟨⟨(1952473750500,1956520196744),(1952473750500,1956520196744)⟩,⟨(56476962026642,56601179154980),(56476962026642,56601179154980)⟩,⟨(56476962026642,56601179154980),(56476962026642,56601179154980)⟩,⟨(10371599174047,10372913213898),(10371599174047,10372913213898)⟩,⟨(608533933084175,609131652478038),(610785638887664,611386109555699)⟩⟩
private theorem minor310Cell13Weight59Corner1Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1140549/78125000 : ℝ)≤minorWeight p (14899/25000 : ℝ) (43299/25000 : ℝ) (43299/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (14899/25000:ℚ))
    (RatInterval.point_contains (43299/25000:ℚ)) (RatInterval.point_contains (43299/25000:ℚ))
  have h0 : (((1140549/78125000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight59Corner1.range
    (RatInterval.point (14899/25000:ℚ)) (RatInterval.point (43299/25000:ℚ))
    (RatInterval.point (43299/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight59Corner2 : MinorBoxPowers := ⟨⟨(56476962026642,56601179154980),(56476962026642,56601179154980)⟩,⟨(1952473750500,1956520196744),(1952473750500,1956520196744)⟩,⟨(56476962026642,56601179154980),(56476962026642,56601179154980)⟩,⟨(10371599174047,10372913213898),(10371599174047,10372913213898)⟩,⟨(608533933084175,609131652478038),(610785638887664,611386109555699)⟩⟩
private theorem minor310Cell13Weight59Corner2Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1140549/78125000 : ℝ)≤minorWeight p (43299/25000 : ℝ) (14899/25000 : ℝ) (43299/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43299/25000:ℚ))
    (RatInterval.point_contains (14899/25000:ℚ)) (RatInterval.point_contains (43299/25000:ℚ))
  have h0 : (((1140549/78125000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight59Corner2.range
    (RatInterval.point (43299/25000:ℚ)) (RatInterval.point (14899/25000:ℚ))
    (RatInterval.point (43299/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell13Weight59Corner3 : MinorBoxPowers := ⟨⟨(56476962026642,56601179154980),(56476962026642,56601179154980)⟩,⟨(56476962026642,56601179154980),(56476962026642,56601179154980)⟩,⟨(56476962026642,56601179154980),(56476962026642,56601179154980)⟩,⟨(35447958131819,35604060220867),(35447958131819,35604060220867)⟩,⟨(1169705010058547,1171036767714989),(1174037421493472,1175375150135545)⟩⟩
private theorem minor310Cell13Weight59Corner3Sound (p : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p) :
    (1140549/78125000 : ℝ)≤minorWeight p (43299/25000 : ℝ) (43299/25000 : ℝ) (43299/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell13Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43299/25000:ℚ))
    (RatInterval.point_contains (43299/25000:ℚ)) (RatInterval.point_contains (43299/25000:ℚ))
  have h0 : (((1140549/78125000:ℚ):ℚ):ℝ)≤(minor310Cell13Weight59Corner3.range
    (RatInterval.point (43299/25000:ℚ)) (RatInterval.point (43299/25000:ℚ))
    (RatInterval.point (43299/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell13Weight59 (p x y z : ℝ) (hp : (⟨(394/125:ℚ), (789/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(14899/25000:ℚ), (43299/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(14899/25000:ℚ), (43299/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(14899/25000:ℚ), (43299/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1140549/78125000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(394/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(14899/25000:ℚ), (43299/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell13Weight59Corner0Sound p hp) (minor310Cell13Weight59Corner1Sound p hp) (minor310Cell13Weight59Corner2Sound p hp) (minor310Cell13Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((60853/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((64553/75000 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (99111203/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((60853/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((64553/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (480328213/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((4661/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1909/9375 : ℚ) : ℝ))) (hy : (((4661/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((1909/9375 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(6991513/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((4661/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1909/9375 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((4661/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1909/9375 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(4661/37500 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(11950237/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((83197/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((91397/75000 : ℚ) : ℝ))) (hy : (((83197/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((91397/75000 : ℚ) : ℝ))) (hz : (((83197/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((91397/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (868235617/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((59603/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((65803/75000 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (377349429/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((59603/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((65803/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1828309303/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((6947/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((17647/75000 : ℚ) : ℝ))) (hy : (((6947/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((17647/75000 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(5281767/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((6947/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((17647/75000 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((6947/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((17647/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(6947/75000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(120268489/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((79697/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((94897/75000 : ℚ) : ℝ))) (hy : (((79697/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((94897/75000 : ℚ) : ℝ))) (hz : (((79697/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((94897/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (193858753/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((19451/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((22351/25000 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (358262531/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((19451/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((22351/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (17411349/100000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((381/6250 : ℚ) : ℝ) ≤ x ∧ x ≤ ((3337/12500 : ℚ) : ℝ))) (hy : (((381/6250 : ℚ) : ℝ) ≤ y ∧ y ≤ ((3337/12500 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(15310641/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((381/6250 : ℚ) : ℝ) ≤ x ∧ x ≤ ((3337/12500 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((381/6250 : ℚ) : ℝ) ≤ z ∧ z ≤ ((3337/12500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(381/6250 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(148228347/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((25399/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((32799/25000 : ℚ) : ℝ))) (hy : (((25399/25000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((32799/25000 : ℚ) : ℝ))) (hz : (((25399/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((32799/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (347697407/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((57103/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((68303/75000 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (339324947/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((57103/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((68303/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1659345451/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((2197/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((22397/75000 : ℚ) : ℝ))) (hy : (((2197/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((22397/75000 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(10743327/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((2197/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((22397/75000 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((2197/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((22397/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(2197/75000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(89911009/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((72697/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((101897/75000 : ℚ) : ℝ))) (hy : (((72697/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((101897/75000 : ℚ) : ℝ))) (hz : (((72697/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((101897/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (312997879/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((55853/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((69553/75000 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1282639151/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((55853/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((69553/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (791268159/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((6193/18750 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((6193/18750 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(29384669/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((6193/18750 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((6193/18750 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(53856227/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((69197/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((105397/75000 : ℚ) : ℝ))) (hy : (((69197/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((105397/75000 : ℚ) : ℝ))) (hz : (((69197/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((105397/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (558903013/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((18201/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23601/25000 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (604744981/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((18201/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23601/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (302067683/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((9049/25000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((9049/25000 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(39339753/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((9049/25000 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((9049/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(51088737/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((21899/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((36299/25000 : ℚ) : ℝ))) (hy : (((21899/25000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((36299/25000 : ℚ) : ℝ))) (hz : (((21899/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((36299/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (60195601/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((53353/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((72053/75000 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1138205317/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((53353/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((72053/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1442414651/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((14761/37500 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((14761/37500 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(25865093/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((14761/37500 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((14761/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(150154041/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((62197/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((112397/75000 : ℚ) : ℝ))) (hy : (((62197/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((112397/75000 : ℚ) : ℝ))) (hz : (((62197/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((112397/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (803683/19531250 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((52103/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((73303/75000 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1069073171/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((52103/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((73303/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1378456773/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((31897/75000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((31897/75000 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(33488217/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((31897/75000 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((31897/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(175233097/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((58697/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((115897/75000 : ℚ) : ℝ))) (hy : (((58697/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((115897/75000 : ℚ) : ℝ))) (hz : (((58697/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((115897/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (349039913/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((16951/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((24851/25000 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (978829/9765625 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((16951/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((24851/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1318182559/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1428/3125 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((1428/3125 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(85536819/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1428/3125 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1428/3125 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(25398469/625000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((18399/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((39799/25000 : ℚ) : ℝ))) (hy : (((18399/25000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((39799/25000 : ℚ) : ℝ))) (hz : (((18399/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((39799/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (294123151/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((49603/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((75803/75000 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (234530137/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((49603/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((75803/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (252262147/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((36647/75000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((36647/75000 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(5394931/500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((36647/75000 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((36647/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(93697853/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((51697/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((122897/75000 : ℚ) : ℝ))) (hy : (((51697/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((122897/75000 : ℚ) : ℝ))) (hz : (((51697/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((122897/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (246322827/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((48353/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((77053/75000 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (219148629/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((48353/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((77053/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (603808183/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((19511/37500 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((19511/37500 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(33640803/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((19511/37500 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((19511/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(268618893/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((48197/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((126397/75000 : ℚ) : ℝ))) (hy : (((48197/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((126397/75000 : ℚ) : ℝ))) (hz : (((48197/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((126397/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (96416059/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((15701/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((26101/25000 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (817821317/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((15701/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((26101/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (115689423/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((13799/25000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((13799/25000 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(166023833/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((13799/25000 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((13799/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(306501793/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((394/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((789/250 : ℚ) : ℝ)))
    (hx : (((14899/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43299/25000 : ℚ) : ℝ))) (hy : (((14899/25000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43299/25000 : ℚ) : ℝ))) (hz : (((14899/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43299/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1140549/78125000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell13Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell13Weight59⟩

#print axioms solution
