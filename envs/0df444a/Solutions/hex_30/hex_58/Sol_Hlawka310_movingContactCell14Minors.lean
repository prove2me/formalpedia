-- Prove2me | solution 1 for Hlawka310.movingContactCell14Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:56:42.834154+00:00
-- url     : https://prove2.me/submissions/eba98d1e-3245-42a8-9037-e00e8c548111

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

private def minor310Cell14Weight0Corner0 : MinorBoxPowers := ⟨⟨(5148717326643,5153045615170),(5148717326643,5153045615170)⟩,⟨(9533634289748,9534210658756),(9533634289748,9534210658756)⟩,⟨(10481099149012,10481723363697),(10481099149012,10481723363697)⟩,⟨(7701122518221,7708062469114),(7701122518221,7708062469114)⟩,⟨(47266521276343,47284018979135),(47284002573659,47301510915911)⟩⟩
private theorem minor310Cell14Weight0Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (792034323/5000000000 : ℝ)≤minorWeight p (243157/300000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (243157/300000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((792034323/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight0Corner0.range
    (RatInterval.point (243157/300000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight0Corner1 : MinorBoxPowers := ⟨⟨(5148717326643,5153045615170),(5148717326643,5153045615170)⟩,⟨(10481099149012,10481723363697),(10481099149012,10481723363697)⟩,⟨(10481099149012,10481723363697),(10481099149012,10481723363697)⟩,⟨(7973860146955,7980088138473),(7973860146955,7980088138473)⟩,⟨(50300383194775,50319749966268),(50318466616922,50337844662559)⟩⟩
private theorem minor310Cell14Weight0Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (792034323/5000000000 : ℝ)≤minorWeight p (243157/300000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (243157/300000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((792034323/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight0Corner1.range
    (RatInterval.point (243157/300000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight0Corner2 : MinorBoxPowers := ⟨⟨(6205636865578,6209385943385),(6205636865578,6209385943385)⟩,⟨(9533634289748,9534210658756),(9533634289748,9534210658756)⟩,⟨(10481099149012,10481723363697),(10481099149012,10481723363697)⟩,⟨(8247460803645,8252942343242),(8247460803645,8252942343242)⟩,⟨(50655789983009,50675378616995),(50671885867406,50691484563344)⟩⟩
private theorem minor310Cell14Weight0Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (792034323/5000000000 : ℝ)≤minorWeight p (257957/300000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (257957/300000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((792034323/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight0Corner2.range
    (RatInterval.point (257957/300000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight0Corner3 : MinorBoxPowers := ⟨⟨(6205636865578,6209385943385),(6205636865578,6209385943385)⟩,⟨(10481099149012,10481723363697),(10481099149012,10481723363697)⟩,⟨(10481099149012,10481723363697),(10481099149012,10481723363697)⟩,⟨(8539547171228,8544197399114),(8539547171228,8544197399114)⟩,⟨(53774550216102,53796110785978),(53791200572634,53812771788267)⟩⟩
private theorem minor310Cell14Weight0Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (792034323/5000000000 : ℝ)≤minorWeight p (257957/300000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (257957/300000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((792034323/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight0Corner3.range
    (RatInterval.point (257957/300000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight0 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(243157/300000:ℚ), (257957/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (792034323/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight0Corner0Sound p hp) (minor310Cell14Weight0Corner1Sound p hp) (minor310Cell14Weight0Corner2Sound p hp) (minor310Cell14Weight0Corner3Sound p hp)


private def minor310Cell14Weight1Corner0 : MinorBoxPowers := ⟨⟨(9533634289748,9534210658756),(9533634289748,9534210658756)⟩,⟨(9533634289748,9534210658756),(9533634289748,9534210658756)⟩,⟨(6205636865578,6209385943385),(6205636865578,6209385943385)⟩,⟨(9655439673551,9656607174678),(9655439673551,9656607174678)⟩,⟨(47613085180784,47630794096077),(47628629724634,47646348127637)⟩⟩
private theorem minor310Cell14Weight1Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1923375711/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (257957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (257957/300000:ℚ))
  have h0 : (((1923375711/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (257957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight1Corner1 : MinorBoxPowers := ⟨⟨(9533634289748,9534210658756),(9533634289748,9534210658756)⟩,⟨(10481099149012,10481723363697),(10481099149012,10481723363697)⟩,⟨(6205636865578,6209385943385),(6205636865578,6209385943385)⟩,⟨(9997390046981,9997399045652),(9997390046981,9997399045652)⟩,⟨(50655789983009,50675378616995),(50671885867406,50691484563344)⟩⟩
private theorem minor310Cell14Weight1Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1923375711/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (257957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (257957/300000:ℚ))
  have h0 : (((1923375711/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (257957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight1Corner2 : MinorBoxPowers := ⟨⟨(10481099149012,10481723363697),(10481099149012,10481723363697)⟩,⟨(9533634289748,9534210658756),(9533634289748,9534210658756)⟩,⟨(6205636865578,6209385943385),(6205636865578,6209385943385)⟩,⟨(9997390046981,9997399045652),(9997390046981,9997399045652)⟩,⟨(50655789983009,50675378616995),(50671885867406,50691484563344)⟩⟩
private theorem minor310Cell14Weight1Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1923375711/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (257957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (257957/300000:ℚ))
  have h0 : (((1923375711/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (257957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight1Corner3 : MinorBoxPowers := ⟨⟨(10481099149012,10481723363697),(10481099149012,10481723363697)⟩,⟨(10481099149012,10481723363697),(10481099149012,10481723363697)⟩,⟨(6205636865578,6209385943385),(6205636865578,6209385943385)⟩,⟨(10350217821852,10351450698335),(10350217821852,10351450698335)⟩,⟨(53774550216102,53796110785978),(53791200572634,53812771788267)⟩⟩
private theorem minor310Cell14Weight1Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1923375711/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (257957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (257957/300000:ℚ))
  have h0 : (((1923375711/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (257957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight1 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(243157/300000:ℚ), (257957/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1923375711/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(243157/300000:ℚ), (257957/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight1Corner0Sound p hp) (minor310Cell14Weight1Corner1Sound p hp) (minor310Cell14Weight1Corner2Sound p hp) (minor310Cell14Weight1Corner3Sound p hp)


private theorem minor310Cell14Weight2First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37543/300000:ℚ), (61343/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (61343/300000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (61343/300000 : ℝ)
  have h2 : (⟨(61343/300000:ℚ), (61343/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (61343/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(14054273187/10000000000000:ℚ), (66740844299/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37543/300000:ℚ) (14054273187,14171595910)) (right:=powerIntervalFromScaled (61343/300000:ℚ) (66318435351,66740844299)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(5311478490779/625000000000:ℚ), (5325903485511/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (84983655852464,85214455768176)) (right:=powerIntervalFromScaled (197/100:ℚ) (84983655852464,85214455768176)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(84997710125651/10000000000000:ℚ), (3411247864499/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(24564338226313/2500000000000:ℚ), (98926188070471/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(66318435351/10000000000000:ℚ), (66740844299/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (61343/300000:ℚ) (66318435351,66740844299)) (right:=powerIntervalFromScaled (61343/300000:ℚ) (66318435351,66740844299)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(137809708659/5000000000000:ℚ), (69410478071/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(12247463874121/1250000000000:ℚ), (98650568653153/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (12247463874121/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight2Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((61343/300000 : ℝ)^p+(197/100 : ℝ)^p) (61343/300000 : ℝ) := by
  let v0 : ℝ := (61343/300000 : ℝ)
  have h0 : (⟨(61343/300000:ℚ), (61343/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (61343/300000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(66318435351/10000000000000:ℚ), (66740844299/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (61343/300000:ℚ) (66318435351,66740844299)) (right:=powerIntervalFromScaled (61343/300000:ℚ) (66318435351,66740844299)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(5311478490779/625000000000:ℚ), (5325903485511/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (84983655852464,85214455768176)) (right:=powerIntervalFromScaled (197/100:ℚ) (84983655852464,85214455768176)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(17009994857563/2000000000000:ℚ), (3411247864499/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(49158885138357/5000000000000:ℚ), (98926188070471/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(137809708659/5000000000000:ℚ), (69410478071/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(9804012836443/1000000000000:ℚ), (98650568653153/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (9804012836443/1000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell14Weight2Data : MinorBoxPowers := ⟨⟨(66318435351,66740844299),(66318435351,66740844299)⟩,⟨(66318435351,66740844299),(66318435351,66740844299)⟩,⟨(84983655852464,85214455768176),(84983655852464,85214455768176)⟩,⟨(251590081431,254805246300),(251590081431,254805246300)⟩,⟨(367573817665575,367889660894580),(369259123735053,369576817953449)⟩⟩

private theorem minor310Cell14Weight2 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37543/300000:ℚ), (61343/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37543/300000:ℚ), (61343/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(1733021/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(37543/300000:ℚ), (61343/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37543/300000:ℚ), (61343/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight2First p hp y hy)
  have boundY : minorWeight p (61343/300000 : ℝ) y (197/100 : ℝ)≤minorWeight p (61343/300000 : ℝ) (61343/300000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (61343/300000 : ℝ) y,minorWeight_swap p (61343/300000 : ℝ) (61343/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(61343/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell14Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (61343/300000:ℚ)) (RatInterval.point_contains (61343/300000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell14Weight2Data.range (RatInterval.point (61343/300000:ℚ)) (RatInterval.point (61343/300000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((1733021/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell14Weight3First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37543/300000 : ℝ)^p) (61343/300000 : ℝ) := by
  let v0 : ℝ := (37543/300000 : ℝ)
  have h0 : (⟨(37543/300000:ℚ), (37543/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37543/300000:ℚ)
  let v2 : ℝ := (61343/300000 : ℝ)
  have h2 : (⟨(61343/300000:ℚ), (61343/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (61343/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(5311478490779/625000000000:ℚ), (93688757592703/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (84983655852464,85214455768176)) (right:=powerIntervalFromScaled (203/100:ℚ) (93423793003504,93688757592703)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(14054273187/10000000000000:ℚ), (1417159591/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37543/300000:ℚ) (14054273187,14171595910)) (right:=powerIntervalFromScaled (37543/300000:ℚ) (14054273187,14171595910)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(84997710125651/10000000000000:ℚ), (93702929188613/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(24564338226313/2500000000000:ℚ), (13586924732349/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(66318435351/10000000000000:ℚ), (66740844299/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (61343/300000:ℚ) (66318435351,66740844299)) (right:=powerIntervalFromScaled (61343/300000:ℚ) (66318435351,66740844299)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(137809708659/5000000000000:ℚ), (69410478071/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(12247463874121/1250000000000:ℚ), (54209889220737/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (12247463874121/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight3Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((61343/300000 : ℝ)^p+(37543/300000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (61343/300000 : ℝ)
  have h0 : (⟨(61343/300000:ℚ), (61343/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (61343/300000:ℚ)
  let v2 : ℝ := (37543/300000 : ℝ)
  have h2 : (⟨(37543/300000:ℚ), (37543/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37543/300000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(66318435351/10000000000000:ℚ), (66740844299/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (61343/300000:ℚ) (66318435351,66740844299)) (right:=powerIntervalFromScaled (61343/300000:ℚ) (66318435351,66740844299)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(14054273187/10000000000000:ℚ), (1417159591/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37543/300000:ℚ) (14054273187,14171595910)) (right:=powerIntervalFromScaled (37543/300000:ℚ) (14054273187,14171595910)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(40186354269/5000000000000:ℚ), (80912440209/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(92910851069/10000000000000:ℚ), (93858430643/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(5311478490779/625000000000:ℚ), (5325903485511/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (84983655852464,85214455768176)) (right:=powerIntervalFromScaled (197/100:ℚ) (84983655852464,85214455768176)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(8829801843071/250000000000:ℚ), (354492135995613/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-11074975785767/312500000000:ℚ), (-353098215292197/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-353098215292197/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell14Weight3Data : MinorBoxPowers := ⟨⟨(66318435351,66740844299),(66318435351,66740844299)⟩,⟨(84983655852464,85214455768176),(84983655852464,85214455768176)⟩,⟨(14054273187,14171595910),(14054273187,14171595910)⟩,⟨(3482792336673,3495482564952),(3482792336673,3495482564952)⟩,⟨(367194008158585,367509434493034),(368876387431464,369193661125210)⟩⟩

private theorem minor310Cell14Weight3 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37543/300000:ℚ), (61343/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37543/300000:ℚ), (61343/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37543/300000 : ℝ)^p) : minorWeight p x y z≤(47597217/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(37543/300000:ℚ), (61343/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37543/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight3First p hp y hy)
  have boundY : minorWeight p (61343/300000 : ℝ) y (37543/300000 : ℝ)≤minorWeight p (61343/300000 : ℝ) (197/100 : ℝ) (37543/300000 : ℝ) := by
    rw [minorWeight_swap p (61343/300000 : ℝ) y,minorWeight_swap p (61343/300000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(61343/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell14Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (61343/300000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (37543/300000:ℚ))
  have exactUpper : ((minor310Cell14Weight3Data.range (RatInterval.point (61343/300000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (37543/300000:ℚ))).hi:ℝ)≤
      (((47597217/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell14Weight4Corner0 : MinorBoxPowers := ⟨⟨(13906450629870,13912264136736),(13906450629870,13912264136736)⟩,⟨(13906450629870,13912264136736),(13906450629870,13912264136736)⟩,⟨(18705251428070,18720103440222),(18705251428070,18720103440222)⟩,⟨(12732578889791,12743226668833),(12732578889791,12743226668833)⟩,⟨(132954859778142,133036861061851),(133082265595585,133164375851591)⟩⟩
private theorem minor310Cell14Weight4Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (34641393/400000000 : ℝ)≤minorWeight p (333043/300000 : ℝ) (333043/300000 : ℝ) (365843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (333043/300000:ℚ))
    (RatInterval.point_contains (333043/300000:ℚ)) (RatInterval.point_contains (365843/300000:ℚ))
  have h0 : (((34641393/400000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight4Corner0.range
    (RatInterval.point (333043/300000:ℚ)) (RatInterval.point (333043/300000:ℚ))
    (RatInterval.point (365843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight4Corner1 : MinorBoxPowers := ⟨⟨(13906450629870,13912264136736),(13906450629870,13912264136736)⟩,⟨(18705251428070,18720103440222),(18705251428070,18720103440222)⟩,⟨(18705251428070,18720103440222),(18705251428070,18720103440222)⟩,⟨(14193017820299,14210225124298),(14193017820299,14210225124298)⟩,⟨(156845029524811,156947945476580),(157027787521105,157130866996233)⟩⟩
private theorem minor310Cell14Weight4Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (34641393/400000000 : ℝ)≤minorWeight p (333043/300000 : ℝ) (365843/300000 : ℝ) (365843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (333043/300000:ℚ))
    (RatInterval.point_contains (365843/300000:ℚ)) (RatInterval.point_contains (365843/300000:ℚ))
  have h0 : (((34641393/400000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight4Corner1.range
    (RatInterval.point (333043/300000:ℚ)) (RatInterval.point (365843/300000:ℚ))
    (RatInterval.point (365843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight4Corner2 : MinorBoxPowers := ⟨⟨(18705251428070,18720103440222),(18705251428070,18720103440222)⟩,⟨(13906450629870,13912264136736),(13906450629870,13912264136736)⟩,⟨(18705251428070,18720103440222),(18705251428070,18720103440222)⟩,⟨(14193017820299,14210225124298),(14193017820299,14210225124298)⟩,⟨(156845029524811,156947945476580),(157027787521105,157130866996233)⟩⟩
private theorem minor310Cell14Weight4Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (34641393/400000000 : ℝ)≤minorWeight p (365843/300000 : ℝ) (333043/300000 : ℝ) (365843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (365843/300000:ℚ))
    (RatInterval.point_contains (333043/300000:ℚ)) (RatInterval.point_contains (365843/300000:ℚ))
  have h0 : (((34641393/400000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight4Corner2.range
    (RatInterval.point (365843/300000:ℚ)) (RatInterval.point (333043/300000:ℚ))
    (RatInterval.point (365843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight4Corner3 : MinorBoxPowers := ⟨⟨(18705251428070,18720103440222),(18705251428070,18720103440222)⟩,⟨(18705251428070,18720103440222),(18705251428070,18720103440222)⟩,⟨(18705251428070,18720103440222),(18705251428070,18720103440222)⟩,⟨(15820970487672,15846104234895),(15820970487672,15846104234895)⟩,⟨(182312736572286,182438904750526),(182556448949634,182682843941674)⟩⟩
private theorem minor310Cell14Weight4Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (34641393/400000000 : ℝ)≤minorWeight p (365843/300000 : ℝ) (365843/300000 : ℝ) (365843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (365843/300000:ℚ))
    (RatInterval.point_contains (365843/300000:ℚ)) (RatInterval.point_contains (365843/300000:ℚ))
  have h0 : (((34641393/400000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight4Corner3.range
    (RatInterval.point (365843/300000:ℚ)) (RatInterval.point (365843/300000:ℚ))
    (RatInterval.point (365843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight4 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(333043/300000:ℚ), (365843/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(333043/300000:ℚ), (365843/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(333043/300000:ℚ), (365843/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (34641393/400000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(333043/300000:ℚ), (365843/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight4Corner0Sound p hp) (minor310Cell14Weight4Corner1Sound p hp) (minor310Cell14Weight4Corner2Sound p hp) (minor310Cell14Weight4Corner3Sound p hp)


private def minor310Cell14Weight5Corner0 : MinorBoxPowers := ⟨⟨(4821531674871,4825985978890),(4821531674871,4825985978890)⟩,⟨(9082359333409,9083465966695),(9082359333409,9083465966695)⟩,⟨(10977773885614,10979071921742),(10977773885614,10979071921742)⟩,⟨(7385094270054,7392817547797),(7385094270054,7392817547797)⟩,⟨(46379043696757,46396003301604),(46400564745689,46417537351644)⟩⟩
private theorem minor310Cell14Weight5Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (753722047/5000000000 : ℝ)≤minorWeight p (238157/300000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (238157/300000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((753722047/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight5Corner0.range
    (RatInterval.point (238157/300000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight5Corner1 : MinorBoxPowers := ⟨⟨(4821531674871,4825985978890),(4821531674871,4825985978890)⟩,⟨(10977773885614,10979071921742),(10977773885614,10979071921742)⟩,⟨(10977773885614,10979071921742),(10977773885614,10979071921742)⟩,⟨(7917571834421,7923949426258),(7917571834421,7923949426258)⟩,⟨(52479143875599,52499879998540),(52502403139032,52523153998408)⟩⟩
private theorem minor310Cell14Weight5Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (753722047/5000000000 : ℝ)≤minorWeight p (238157/300000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (238157/300000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((753722047/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight5Corner1.range
    (RatInterval.point (238157/300000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight5Corner2 : MinorBoxPowers := ⟨⟨(6593751898029,6597228828200),(6593751898029,6597228828200)⟩,⟨(9082359333409,9083465966695),(9082359333409,9083465966695)⟩,⟨(10977773885614,10979071921742),(10977773885614,10979071921742)⟩,⟨(8284396002911,8289774359507),(8284396002911,8289774359507)⟩,⟨(52073400005249,52093879456367),(52092742151910,52113233821721)⟩⟩
private theorem minor310Cell14Weight5Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (753722047/5000000000 : ℝ)≤minorWeight p (262957/300000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (262957/300000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((753722047/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight5Corner2.range
    (RatInterval.point (262957/300000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight5Corner3 : MinorBoxPowers := ⟨⟨(6593751898029,6597228828200),(6593751898029,6597228828200)⟩,⟨(10977773885614,10979071921742),(10977773885614,10979071921742)⟩,⟨(10977773885614,10979071921742),(10977773885614,10979071921742)⟩,⟨(8881714716060,8885347481543),(8881714716060,8885347481543)⟩,⟨(58456446008652,58481047122292),(58477377155700,58501992068891)⟩⟩
private theorem minor310Cell14Weight5Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (753722047/5000000000 : ℝ)≤minorWeight p (262957/300000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (262957/300000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((753722047/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight5Corner3.range
    (RatInterval.point (262957/300000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight5 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(238157/300000:ℚ), (262957/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (753722047/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight5Corner0Sound p hp) (minor310Cell14Weight5Corner1Sound p hp) (minor310Cell14Weight5Corner2Sound p hp) (minor310Cell14Weight5Corner3Sound p hp)


private def minor310Cell14Weight6Corner0 : MinorBoxPowers := ⟨⟨(9082359333409,9083465966695),(9082359333409,9083465966695)⟩,⟨(9082359333409,9083465966695),(9082359333409,9083465966695)⟩,⟨(6593751898029,6597228828200),(6593751898029,6597228828200)⟩,⟨(9317736474238,9320007237841),(9317736474238,9320007237841)⟩,⟨(45993193559977,46009920473515),(46010986683710,46027724310666)⟩⟩
private theorem minor310Cell14Weight6Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (228780509/1250000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (262957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (262957/300000:ℚ))
  have h0 : (((228780509/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (262957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight6Corner1 : MinorBoxPowers := ⟨⟨(9082359333409,9083465966695),(9082359333409,9083465966695)⟩,⟨(10977773885614,10979071921742),(10977773885614,10979071921742)⟩,⟨(6593751898029,6597228828200),(6593751898029,6597228828200)⟩,⟨(9989560751868,9989596730547),(9989560751868,9989596730547)⟩,⟨(52073400005249,52093879456367),(52092742151910,52113233821721)⟩⟩
private theorem minor310Cell14Weight6Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (228780509/1250000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (262957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (262957/300000:ℚ))
  have h0 : (((228780509/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (262957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight6Corner2 : MinorBoxPowers := ⟨⟨(10977773885614,10979071921742),(10977773885614,10979071921742)⟩,⟨(9082359333409,9083465966695),(9082359333409,9083465966695)⟩,⟨(6593751898029,6597228828200),(6593751898029,6597228828200)⟩,⟨(9989560751868,9989596730547),(9989560751868,9989596730547)⟩,⟨(52073400005249,52093879456367),(52092742151910,52113233821721)⟩⟩
private theorem minor310Cell14Weight6Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (228780509/1250000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (262957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (262957/300000:ℚ))
  have h0 : (((228780509/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (262957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight6Corner3 : MinorBoxPowers := ⟨⟨(10977773885614,10979071921742),(10977773885614,10979071921742)⟩,⟨(10977773885614,10979071921742),(10977773885614,10979071921742)⟩,⟨(6593751898029,6597228828200),(6593751898029,6597228828200)⟩,⟨(10707292418590,10709824675896),(10707292418590,10709824675896)⟩,⟨(58456446008652,58481047122292),(58477377155700,58501992068891)⟩⟩
private theorem minor310Cell14Weight6Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (228780509/1250000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (262957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (262957/300000:ℚ))
  have h0 : (((228780509/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (262957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight6 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(238157/300000:ℚ), (262957/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (228780509/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(238157/300000:ℚ), (262957/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight6Corner0Sound p hp) (minor310Cell14Weight6Corner1Sound p hp) (minor310Cell14Weight6Corner2Sound p hp) (minor310Cell14Weight6Corner3Sound p hp)


private theorem minor310Cell14Weight7First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(28043/300000:ℚ), (70843/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (70843/300000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (70843/300000 : ℝ)
  have h2 : (⟨(70843/300000:ℚ), (70843/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (70843/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(5590133331/10000000000000:ℚ), (105133827477/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (28043/300000:ℚ) (5590133331,5643380768)) (right:=powerIntervalFromScaled (70843/300000:ℚ) (104528610720,105133827477)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(40482960430091/5000000000000:ℚ), (1014760326657/125000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (80965920860182,81180826132560)) (right:=powerIntervalFromScaled (97/50:ℚ) (80965920860182,81180826132560)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(80971510993513/10000000000000:ℚ), (81285959960037/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(93603066708501/10000000000000:ℚ), (94291713553643/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(653303817/62500000000:ℚ), (105133827477/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (70843/300000:ℚ) (104528610720,105133827477)) (right:=powerIntervalFromScaled (70843/300000:ℚ) (104528610720,105133827477)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(54302613269/1250000000000:ℚ), (87471344461/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(23291427496549/2500000000000:ℚ), (93857292647491/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (23291427496549/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight7Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((70843/300000 : ℝ)^p+(97/50 : ℝ)^p) (70843/300000 : ℝ) := by
  let v0 : ℝ := (70843/300000 : ℝ)
  have h0 : (⟨(70843/300000:ℚ), (70843/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (70843/300000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(653303817/62500000000:ℚ), (105133827477/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (70843/300000:ℚ) (104528610720,105133827477)) (right:=powerIntervalFromScaled (70843/300000:ℚ) (104528610720,105133827477)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(40482960430091/5000000000000:ℚ), (1014760326657/125000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (80965920860182,81180826132560)) (right:=powerIntervalFromScaled (97/50:ℚ) (80965920860182,81180826132560)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(40535224735451/5000000000000:ℚ), (81285959960037/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(46858719794181/5000000000000:ℚ), (94291713553643/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(54302613269/1250000000000:ℚ), (87471344461/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(93280082866057/10000000000000:ℚ), (93857292647491/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (93280082866057/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell14Weight7Data : MinorBoxPowers := ⟨⟨(104528610720,105133827477),(104528610720,105133827477)⟩,⟨(104528610720,105133827477),(104528610720,105133827477)⟩,⟨(80965920860182,81180826132560),(80965920860182,81180826132560)⟩,⟨(351372362941,355453007962),(351372362941,355453007962)⟩,⟨(339381195966140,339666355115855),(340903381695844,341190183682722)⟩⟩

private theorem minor310Cell14Weight7 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(28043/300000:ℚ), (70843/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(28043/300000:ℚ), (70843/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(10473563/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(28043/300000:ℚ), (70843/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(28043/300000:ℚ), (70843/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight7First p hp y hy)
  have boundY : minorWeight p (70843/300000 : ℝ) y (97/50 : ℝ)≤minorWeight p (70843/300000 : ℝ) (70843/300000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (70843/300000 : ℝ) y,minorWeight_swap p (70843/300000 : ℝ) (70843/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(70843/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell14Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (70843/300000:ℚ)) (RatInterval.point_contains (70843/300000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell14Weight7Data.range (RatInterval.point (70843/300000:ℚ)) (RatInterval.point (70843/300000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((10473563/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell14Weight8First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(28043/300000 : ℝ)^p) (70843/300000 : ℝ) := by
  let v0 : ℝ := (28043/300000 : ℝ)
  have h0 : (⟨(28043/300000:ℚ), (28043/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28043/300000:ℚ)
  let v2 : ℝ := (70843/300000 : ℝ)
  have h2 : (⟨(70843/300000:ℚ), (70843/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (70843/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(40482960430091/5000000000000:ℚ), (24533551692261/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (80965920860182,81180826132560)) (right:=powerIntervalFromScaled (103/50:ℚ) (97850927707864,98134206769044)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(5590133331/10000000000000:ℚ), (176355649/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (28043/300000:ℚ) (5590133331,5643380768)) (right:=powerIntervalFromScaled (28043/300000:ℚ) (5590133331,5643380768)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(80971510993513/10000000000000:ℚ), (24534962537453/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(93603066708501/10000000000000:ℚ), (56921113086891/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(653303817/62500000000:ℚ), (105133827477/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (70843/300000:ℚ) (104528610720,105133827477)) (right:=powerIntervalFromScaled (70843/300000:ℚ) (104528610720,105133827477)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(54302613269/1250000000000:ℚ), (87471344461/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(23291427496549/2500000000000:ℚ), (11340780526763/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (23291427496549/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight8Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((70843/300000 : ℝ)^p+(28043/300000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (70843/300000 : ℝ)
  have h0 : (⟨(70843/300000:ℚ), (70843/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (70843/300000:ℚ)
  let v2 : ℝ := (28043/300000 : ℝ)
  have h2 : (⟨(28043/300000:ℚ), (28043/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28043/300000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(653303817/62500000000:ℚ), (105133827477/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (70843/300000:ℚ) (104528610720,105133827477)) (right:=powerIntervalFromScaled (70843/300000:ℚ) (104528610720,105133827477)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(5590133331/10000000000000:ℚ), (176355649/312500000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (28043/300000:ℚ) (5590133331,5643380768)) (right:=powerIntervalFromScaled (28043/300000:ℚ) (5590133331,5643380768)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(110118744051/10000000000000:ℚ), (22155441649/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(63648634061/5000000000000:ℚ), (25700312313/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(40482960430091/5000000000000:ℚ), (1014760326657/125000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (80965920860182,81180826132560)) (right:=powerIntervalFromScaled (97/50:ℚ) (80965920860182,81180826132560)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(84123591773729/2500000000000:ℚ), (6754244734229/200000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-2637382339401/78125000000:ℚ), (-336365865533351/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-336365865533351/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell14Weight8Data : MinorBoxPowers := ⟨⟨(104528610720,105133827477),(104528610720,105133827477)⟩,⟨(80965920860182,81180826132560),(80965920860182,81180826132560)⟩,⟨(5590133331,5643380768),(5590133331,5643380768)⟩,⟨(4043279895380,4055924822587),(4043279895380,4055924822587)⟩,⟨(338685257206656,338969665798226),(340202288930671,340488334052941)⟩⟩

private theorem minor310Cell14Weight8 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(28043/300000:ℚ), (70843/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(28043/300000:ℚ), (70843/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(28043/300000 : ℝ)^p) : minorWeight p x y z≤(59877493/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(28043/300000:ℚ), (70843/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(28043/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight8First p hp y hy)
  have boundY : minorWeight p (70843/300000 : ℝ) y (28043/300000 : ℝ)≤minorWeight p (70843/300000 : ℝ) (97/50 : ℝ) (28043/300000 : ℝ) := by
    rw [minorWeight_swap p (70843/300000 : ℝ) y,minorWeight_swap p (70843/300000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(70843/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell14Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (70843/300000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (28043/300000:ℚ))
  have exactUpper : ((minor310Cell14Weight8Data.range (RatInterval.point (70843/300000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (28043/300000:ℚ))).hi:ℝ)≤
      (((59877493/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell14Weight9Corner0 : MinorBoxPowers := ⟨⟨(12143767942191,12146757786004),(12143767942191,12146757786004)⟩,⟨(12143767942191,12146757786004),(12143767942191,12146757786004)⟩,⟨(21058912786718,21078799723734),(21058912786718,21078799723734)⟩,⟨(11529090720636,11534768435173),(11529090720636,11534768435173)⟩,⟨(127366839162241,127444089965930),(127489148193899,127566502358023)⟩⟩
private theorem minor310Cell14Weight9Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (48345579/625000000 : ℝ)≤minorWeight p (319043/300000 : ℝ) (319043/300000 : ℝ) (379843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (319043/300000:ℚ))
    (RatInterval.point_contains (319043/300000:ℚ)) (RatInterval.point_contains (379843/300000:ℚ))
  have h0 : (((48345579/625000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight9Corner0.range
    (RatInterval.point (319043/300000:ℚ)) (RatInterval.point (319043/300000:ℚ))
    (RatInterval.point (379843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight9Corner1 : MinorBoxPowers := ⟨⟨(12143767942191,12146757786004),(12143767942191,12146757786004)⟩,⟨(21058912786718,21078799723734),(21058912786718,21078799723734)⟩,⟨(21058912786718,21078799723734),(21058912786718,21078799723734)⟩,⟨(14104825872469,14121621676569),(14104825872469,14121621676569)⟩,⟨(172288442301935,172405349820866),(172517042715556,172634159900331)⟩⟩
private theorem minor310Cell14Weight9Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (48345579/625000000 : ℝ)≤minorWeight p (319043/300000 : ℝ) (379843/300000 : ℝ) (379843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (319043/300000:ℚ))
    (RatInterval.point_contains (379843/300000:ℚ)) (RatInterval.point_contains (379843/300000:ℚ))
  have h0 : (((48345579/625000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight9Corner1.range
    (RatInterval.point (319043/300000:ℚ)) (RatInterval.point (379843/300000:ℚ))
    (RatInterval.point (379843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight9Corner2 : MinorBoxPowers := ⟨⟨(21058912786718,21078799723734),(21058912786718,21078799723734)⟩,⟨(12143767942191,12146757786004),(12143767942191,12146757786004)⟩,⟨(21058912786718,21078799723734),(21058912786718,21078799723734)⟩,⟨(14104825872469,14121621676569),(14104825872469,14121621676569)⟩,⟨(172288442301935,172405349820866),(172517042715556,172634159900331)⟩⟩
private theorem minor310Cell14Weight9Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (48345579/625000000 : ℝ)≤minorWeight p (379843/300000 : ℝ) (319043/300000 : ℝ) (379843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (379843/300000:ℚ))
    (RatInterval.point_contains (319043/300000:ℚ)) (RatInterval.point_contains (379843/300000:ℚ))
  have h0 : (((48345579/625000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight9Corner2.range
    (RatInterval.point (379843/300000:ℚ)) (RatInterval.point (319043/300000:ℚ))
    (RatInterval.point (379843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight9Corner3 : MinorBoxPowers := ⟨⟨(21058912786718,21078799723734),(21058912786718,21078799723734)⟩,⟨(21058912786718,21078799723734),(21058912786718,21078799723734)⟩,⟨(21058912786718,21078799723734),(21058912786718,21078799723734)⟩,⟨(17256010704867,17288617443593),(17256010704867,17288617443593)⟩,⟨(222562721909704,222727332188537),(222916593337743,223081549799690)⟩⟩
private theorem minor310Cell14Weight9Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (48345579/625000000 : ℝ)≤minorWeight p (379843/300000 : ℝ) (379843/300000 : ℝ) (379843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (379843/300000:ℚ))
    (RatInterval.point_contains (379843/300000:ℚ)) (RatInterval.point_contains (379843/300000:ℚ))
  have h0 : (((48345579/625000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight9Corner3.range
    (RatInterval.point (379843/300000:ℚ)) (RatInterval.point (379843/300000:ℚ))
    (RatInterval.point (379843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight9 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(319043/300000:ℚ), (379843/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(319043/300000:ℚ), (379843/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(319043/300000:ℚ), (379843/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (48345579/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(319043/300000:ℚ), (379843/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight9Corner0Sound p hp) (minor310Cell14Weight9Corner1Sound p hp) (minor310Cell14Weight9Corner2Sound p hp) (minor310Cell14Weight9Corner3Sound p hp)


private def minor310Cell14Weight10Corner0 : MinorBoxPowers := ⟨⟨(4508851837799,4513400323349),(4508851837799,4513400323349)⟩,⟨(8645908881012,8647501394449),(8645908881012,8647501394449)⟩,⟨(11490290603109,11492313848440),(11490290603109,11492313848440)⟩,⟨(7076450410580,7084893809912),(7076450410580,7084893809912)⟩,⟨(45639117026237,45655631088856),(45664567373271,45681096713421)⟩⟩
private theorem minor310Cell14Weight10Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (71543937/500000000 : ℝ)≤minorWeight p (77719/100000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (77719/100000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((71543937/500000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight10Corner0.range
    (RatInterval.point (77719/100000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight10Corner1 : MinorBoxPowers := ⟨⟨(4508851837799,4513400323349),(4508851837799,4513400323349)⟩,⟨(11490290603109,11492313848440),(11490290603109,11492313848440)⟩,⟨(11490290603109,11492313848440),(11490290603109,11492313848440)⟩,⟨(7855728283261,7862268652784),(7855728283261,7862268652784)⟩,⟨(54850287652685,54872538527063),(54879156221578,54901425690777)⟩⟩
private theorem minor310Cell14Weight10Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (71543937/500000000 : ℝ)≤minorWeight p (77719/100000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (77719/100000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((71543937/500000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight10Corner1.range
    (RatInterval.point (77719/100000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight10Corner2 : MinorBoxPowers := ⟨⟨(6998139135232,7001301775610),(6998139135232,7001301775610)⟩,⟨(8645908881012,8647501394449),(8645908881012,8647501394449)⟩,⟨(11490290603109,11492313848440),(11490290603109,11492313848440)⟩,⟨(8315699355357,8320989818789),(8315699355357,8320989818789)⟩,⟨(53663002709286,53684491990627),(53685568003210,53707071701274)⟩⟩
private theorem minor310Cell14Weight10Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (71543937/500000000 : ℝ)≤minorWeight p (89319/100000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (89319/100000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((71543937/500000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight10Corner2.range
    (RatInterval.point (89319/100000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight10Corner3 : MinorBoxPowers := ⟨⟨(6998139135232,7001301775610),(6998139135232,7001301775610)⟩,⟨(11490290603109,11492313848440),(11490290603109,11492313848440)⟩,⟨(11490290603109,11492313848440),(11490290603109,11492313848440)⟩,⟨(9231446676049,9233992656442),(9231446676049,9233992656442)⟩,⟨(63466525105553,63494478858243),(63492215530719,63520186724560)⟩⟩
private theorem minor310Cell14Weight10Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (71543937/500000000 : ℝ)≤minorWeight p (89319/100000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (89319/100000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((71543937/500000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight10Corner3.range
    (RatInterval.point (89319/100000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight10 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(77719/100000:ℚ), (89319/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (71543937/500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight10Corner0Sound p hp) (minor310Cell14Weight10Corner1Sound p hp) (minor310Cell14Weight10Corner2Sound p hp) (minor310Cell14Weight10Corner3Sound p hp)


private def minor310Cell14Weight11Corner0 : MinorBoxPowers := ⟨⟨(8645908881012,8647501394449),(8645908881012,8647501394449)⟩,⟨(8645908881012,8647501394449),(8645908881012,8647501394449)⟩,⟨(6998139135232,7001301775610),(6998139135232,7001301775610)⟩,⟨(8986856811219,8990167743237),(8986856811219,8990167743237)⟩,⟨(44537764129489,44553620331015),(44557355988859,44573223836751)⟩⟩
private theorem minor310Cell14Weight11Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1742950677/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (89319/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (89319/100000:ℚ))
  have h0 : (((1742950677/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (89319/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight11Corner1 : MinorBoxPowers := ⟨⟨(8645908881012,8647501394449),(8645908881012,8647501394449)⟩,⟨(11490290603109,11492313848440),(11490290603109,11492313848440)⟩,⟨(6998139135232,7001301775610),(6998139135232,7001301775610)⟩,⟨(9976513807538,9976594699561),(9976513807538,9976594699561)⟩,⟨(53663002709286,53684491990627),(53685568003210,53707071701274)⟩⟩
private theorem minor310Cell14Weight11Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1742950677/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (89319/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (89319/100000:ℚ))
  have h0 : (((1742950677/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (89319/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight11Corner2 : MinorBoxPowers := ⟨⟨(11490290603109,11492313848440),(11490290603109,11492313848440)⟩,⟨(8645908881012,8647501394449),(8645908881012,8647501394449)⟩,⟨(6998139135232,7001301775610),(6998139135232,7001301775610)⟩,⟨(9976513807538,9976594699561),(9976513807538,9976594699561)⟩,⟨(53663002709286,53684491990627),(53685568003210,53707071701274)⟩⟩
private theorem minor310Cell14Weight11Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1742950677/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (89319/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (89319/100000:ℚ))
  have h0 : (((1742950677/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (89319/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight11Corner3 : MinorBoxPowers := ⟨⟨(11490290603109,11492313848440),(11490290603109,11492313848440)⟩,⟨(11490290603109,11492313848440),(11490290603109,11492313848440)⟩,⟨(6998139135232,7001301775610),(6998139135232,7001301775610)⟩,⟨(11071255247063,11075154510949),(11071255247063,11075154510949)⟩,⟨(63466525105553,63494478858243),(63492215530719,63520186724560)⟩⟩
private theorem minor310Cell14Weight11Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1742950677/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (89319/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (89319/100000:ℚ))
  have h0 : (((1742950677/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (89319/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight11 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(77719/100000:ℚ), (89319/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1742950677/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(77719/100000:ℚ), (89319/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight11Corner0Sound p hp) (minor310Cell14Weight11Corner1Sound p hp) (minor310Cell14Weight11Corner2Sound p hp) (minor310Cell14Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell14Weight12First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(6181/100000:ℚ), (26781/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (26781/100000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (26781/100000 : ℝ)
  have h2 : (⟨(26781/100000:ℚ), (26781/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (26781/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(60507/400000000:ℚ), (39098613449/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6181/100000:ℚ) (1512675000,1529612399)) (right:=powerIntervalFromScaled (26781/100000:ℚ) (155572436973,156394453796)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(38539964596579/5000000000000:ℚ), (7727970231761/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (77079929193158,77279702317610)) (right:=powerIntervalFromScaled (191/100:ℚ) (77079929193158,77279702317610)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(38540720934079/5000000000000:ℚ), (38718048385703/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8910614679959/1000000000000:ℚ), (89825872254831/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(155572436973/10000000000000:ℚ), (39098613449/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26781/100000:ℚ) (155572436973,156394453796)) (right:=powerIntervalFromScaled (26781/100000:ℚ) (155572436973,156394453796)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(646559048059/10000000000000:ℚ), (40662557987/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(44227772935899/5000000000000:ℚ), (22294828301693/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (44227772935899/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight12Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((26781/100000 : ℝ)^p+(191/100 : ℝ)^p) (26781/100000 : ℝ) := by
  let v0 : ℝ := (26781/100000 : ℝ)
  have h0 : (⟨(26781/100000:ℚ), (26781/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (26781/100000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(155572436973/10000000000000:ℚ), (39098613449/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26781/100000:ℚ) (155572436973,156394453796)) (right:=powerIntervalFromScaled (26781/100000:ℚ) (155572436973,156394453796)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(38539964596579/5000000000000:ℚ), (7727970231761/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (77079929193158,77279702317610)) (right:=powerIntervalFromScaled (191/100:ℚ) (77079929193158,77279702317610)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(77235501630131/10000000000000:ℚ), (38718048385703/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(89284239884431/10000000000000:ℚ), (89825872254831/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(646559048059/10000000000000:ℚ), (40662557987/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(88633638956639/10000000000000:ℚ), (22294828301693/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (88633638956639/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell14Weight12Data : MinorBoxPowers := ⟨⟨(155572436973,156394453796),(155572436973,156394453796)⟩,⟨(155572436973,156394453796),(155572436973,156394453796)⟩,⟨(77079929193158,77279702317610),(77079929193158,77279702317610)⟩,⟨(470498400803,475483594653),(470498400803,475483594653)⟩,⟨(313179999185953,313437142107707),(314553112815452,314811711352302)⟩⟩

private theorem minor310Cell14Weight12 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6181/100000:ℚ), (26781/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(6181/100000:ℚ), (26781/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(15182439/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(6181/100000:ℚ), (26781/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(6181/100000:ℚ), (26781/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight12First p hp y hy)
  have boundY : minorWeight p (26781/100000 : ℝ) y (191/100 : ℝ)≤minorWeight p (26781/100000 : ℝ) (26781/100000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (26781/100000 : ℝ) y,minorWeight_swap p (26781/100000 : ℝ) (26781/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(26781/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell14Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (26781/100000:ℚ)) (RatInterval.point_contains (26781/100000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell14Weight12Data.range (RatInterval.point (26781/100000:ℚ)) (RatInterval.point (26781/100000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((15182439/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell14Weight13First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(6181/100000 : ℝ)^p) (26781/100000 : ℝ) := by
  let v0 : ℝ := (6181/100000 : ℝ)
  have h0 : (⟨(6181/100000:ℚ), (6181/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6181/100000:ℚ)
  let v2 : ℝ := (26781/100000 : ℝ)
  have h2 : (⟨(26781/100000:ℚ), (26781/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (26781/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(38539964596579/5000000000000:ℚ), (25680428899099/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (77079929193158,77279702317610)) (right:=powerIntervalFromScaled (209/100:ℚ) (102419270688433,102721715596396)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(60507/400000000:ℚ), (1529612399/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6181/100000:ℚ) (1512675000,1529612399)) (right:=powerIntervalFromScaled (6181/100000:ℚ) (1512675000,1529612399)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(38540720934079/5000000000000:ℚ), (20544649041759/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8910614679959/1000000000000:ℚ), (119158964442203/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(155572436973/10000000000000:ℚ), (39098613449/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26781/100000:ℚ) (155572436973,156394453796)) (right:=powerIntervalFromScaled (26781/100000:ℚ) (155572436973,156394453796)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(646559048059/10000000000000:ℚ), (40662557987/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(44227772935899/5000000000000:ℚ), (3703512668567/312500000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (44227772935899/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight13Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((26781/100000 : ℝ)^p+(6181/100000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (26781/100000 : ℝ)
  have h0 : (⟨(26781/100000:ℚ), (26781/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (26781/100000:ℚ)
  let v2 : ℝ := (6181/100000 : ℝ)
  have h2 : (⟨(6181/100000:ℚ), (6181/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6181/100000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(155572436973/10000000000000:ℚ), (39098613449/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26781/100000:ℚ) (155572436973,156394453796)) (right:=powerIntervalFromScaled (26781/100000:ℚ) (155572436973,156394453796)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(60507/400000000:ℚ), (1529612399/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6181/100000:ℚ) (1512675000,1529612399)) (right:=powerIntervalFromScaled (6181/100000:ℚ) (1512675000,1529612399)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(157085111973/10000000000000:ℚ), (31584813239/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(567469967/31250000000:ℚ), (183191916787/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(38539964596579/5000000000000:ℚ), (7727970231761/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (77079929193158,77279702317610)) (right:=powerIntervalFromScaled (191/100:ℚ) (77079929193158,77279702317610)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(80086046431691/2500000000000:ℚ), (160741780820629/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-160650985625909/5000000000000:ℚ), (-320160993809977/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-320160993809977/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell14Weight13Data : MinorBoxPowers := ⟨⟨(155572436973,156394453796),(155572436973,156394453796)⟩,⟨(77079929193158,77279702317610),(77079929193158,77279702317610)⟩,⟨(1512675000,1529612399),(1512675000,1529612399)⟩,⟨(4594918173114,4607255967140),(4594918173114,4607255967140)⟩,⟨(312131379574525,312387411838758),(313497141894910,313754620887102)⟩⟩

private theorem minor310Cell14Weight13 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6181/100000:ℚ), (26781/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(6181/100000:ℚ), (26781/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(6181/100000 : ℝ)^p) : minorWeight p x y z≤(73803153/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(6181/100000:ℚ), (26781/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(6181/100000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight13First p hp y hy)
  have boundY : minorWeight p (26781/100000 : ℝ) y (6181/100000 : ℝ)≤minorWeight p (26781/100000 : ℝ) (191/100 : ℝ) (6181/100000 : ℝ) := by
    rw [minorWeight_swap p (26781/100000 : ℝ) y,minorWeight_swap p (26781/100000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(26781/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell14Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (26781/100000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (6181/100000:ℚ))
  have exactUpper : ((minor310Cell14Weight13Data.range (RatInterval.point (26781/100000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (6181/100000:ℚ))).hi:ℝ)≤
      (((73803153/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell14Weight14Corner0 : MinorBoxPowers := ⟨⟨(10540199626740,10540902482308),(10540199626740,10540902482308)⟩,⟨(10540199626740,10540902482308),(10540199626740,10540902482308)⟩,⟨(23607234890014,23632949597981),(23607234890014,23632949597981)⟩,⟨(10392940423569,10394326541448),(10392940423569,10394326541448)⟩,⟨(124267754557785,124342395819954),(124394717965067,124469465776013)⟩⟩
private theorem minor310Cell14Weight14Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (346867803/5000000000 : ℝ)≤minorWeight p (101681/100000 : ℝ) (101681/100000 : ℝ) (131281/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (101681/100000:ℚ))
    (RatInterval.point_contains (101681/100000:ℚ)) (RatInterval.point_contains (131281/100000:ℚ))
  have h0 : (((346867803/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight14Corner0.range
    (RatInterval.point (101681/100000:ℚ)) (RatInterval.point (101681/100000:ℚ))
    (RatInterval.point (131281/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight14Corner1 : MinorBoxPowers := ⟨⟨(10540199626740,10540902482308),(10540199626740,10540902482308)⟩,⟨(23607234890014,23632949597981),(23607234890014,23632949597981)⟩,⟨(23607234890014,23632949597981),(23607234890014,23632949597981)⟩,⟨(13964024037913,13980166844899),(13964024037913,13980166844899)⟩,⟨(191363967729822,191498610825971),(191654794682777,191789711807912)⟩⟩
private theorem minor310Cell14Weight14Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (346867803/5000000000 : ℝ)≤minorWeight p (101681/100000 : ℝ) (131281/100000 : ℝ) (131281/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (101681/100000:ℚ))
    (RatInterval.point_contains (131281/100000:ℚ)) (RatInterval.point_contains (131281/100000:ℚ))
  have h0 : (((346867803/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight14Corner1.range
    (RatInterval.point (101681/100000:ℚ)) (RatInterval.point (131281/100000:ℚ))
    (RatInterval.point (131281/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight14Corner2 : MinorBoxPowers := ⟨⟨(23607234890014,23632949597981),(23607234890014,23632949597981)⟩,⟨(10540199626740,10540902482308),(10540199626740,10540902482308)⟩,⟨(23607234890014,23632949597981),(23607234890014,23632949597981)⟩,⟨(13964024037913,13980166844899),(13964024037913,13980166844899)⟩,⟨(191363967729822,191498610825971),(191654794682777,191789711807912)⟩⟩
private theorem minor310Cell14Weight14Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (346867803/5000000000 : ℝ)≤minorWeight p (131281/100000 : ℝ) (101681/100000 : ℝ) (131281/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (131281/100000:ℚ))
    (RatInterval.point_contains (101681/100000:ℚ)) (RatInterval.point_contains (131281/100000:ℚ))
  have h0 : (((346867803/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight14Corner2.range
    (RatInterval.point (131281/100000:ℚ)) (RatInterval.point (101681/100000:ℚ))
    (RatInterval.point (131281/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight14Corner3 : MinorBoxPowers := ⟨⟨(23607234890014,23632949597981),(23607234890014,23632949597981)⟩,⟨(23607234890014,23632949597981),(23607234890014,23632949597981)⟩,⟨(23607234890014,23632949597981),(23607234890014,23632949597981)⟩,⟨(18762155788868,18803052245075),(18762155788868,18803052245075)⟩,⟨(269743986110295,269955860177692),(270238719081924,270451099837161)⟩⟩
private theorem minor310Cell14Weight14Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (346867803/5000000000 : ℝ)≤minorWeight p (131281/100000 : ℝ) (131281/100000 : ℝ) (131281/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (131281/100000:ℚ))
    (RatInterval.point_contains (131281/100000:ℚ)) (RatInterval.point_contains (131281/100000:ℚ))
  have h0 : (((346867803/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight14Corner3.range
    (RatInterval.point (131281/100000:ℚ)) (RatInterval.point (131281/100000:ℚ))
    (RatInterval.point (131281/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight14 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(101681/100000:ℚ), (131281/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(101681/100000:ℚ), (131281/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(101681/100000:ℚ), (131281/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (346867803/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(101681/100000:ℚ), (131281/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight14Corner0Sound p hp) (minor310Cell14Weight14Corner1Sound p hp) (minor310Cell14Weight14Corner2Sound p hp) (minor310Cell14Weight14Corner3Sound p hp)


private def minor310Cell14Weight15Corner0 : MinorBoxPowers := ⟨⟨(4210325146464,4214937952044),(4210325146464,4214937952044)⟩,⟨(8224017340585,8226053050070),(8224017340585,8226053050070)⟩,⟨(12018916300727,12021717943733),(12018916300727,12021717943733)⟩,⟨(6775149146094,6784250861881),(6775149146094,6784250861881)⟩,⟨(45042901400494,45059058534449),(45072204062810,45088378695243)⟩⟩
private theorem minor310Cell14Weight15Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (338734257/2500000000 : ℝ)≤minorWeight p (228157/300000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (228157/300000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((338734257/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight15Corner0.range
    (RatInterval.point (228157/300000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight15Corner1 : MinorBoxPowers := ⟨⟨(4210325146464,4214937952044),(4210325146464,4214937952044)⟩,⟨(12018916300727,12021717943733),(12018916300727,12021717943733)⟩,⟨(12018916300727,12021717943733),(12018916300727,12021717943733)⟩,⟨(7788348091924,7795063905595),(7788348091924,7795063905595)⟩,⟨(57422352248756,57446273839979),(57457310551767,57481255042672)⟩⟩
private theorem minor310Cell14Weight15Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (338734257/2500000000 : ℝ)≤minorWeight p (228157/300000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (228157/300000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((338734257/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight15Corner1.range
    (RatInterval.point (228157/300000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight15Corner2 : MinorBoxPowers := ⟨⟨(7419158030219,7421962058021),(7419158030219,7421962058021)⟩,⟨(8224017340585,8226053050070),(8224017340585,8226053050070)⟩,⟨(12018916300727,12021717943733),(12018916300727,12021717943733)⟩,⟨(8341361992418,8346580098296),(8341361992418,8346580098296)⟩,⟨(55431389954959,55454015823878),(55457165307464,55479807843385)⟩⟩
private theorem minor310Cell14Weight15Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (338734257/2500000000 : ℝ)≤minorWeight p (272957/300000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (272957/300000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((338734257/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight15Corner2.range
    (RatInterval.point (272957/300000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight15Corner3 : MinorBoxPowers := ⟨⟨(7419158030219,7421962058021),(7419158030219,7421962058021)⟩,⟨(12018916300727,12021717943733),(12018916300727,12021717943733)⟩,⟨(12018916300727,12021717943733),(12018916300727,12021717943733)⟩,⟨(9588782380556,9590170909652),(9588782380556,9590170909652)⟩,⟨(68822316237844,68853958194451),(68853278314797,68884941889782)⟩⟩
private theorem minor310Cell14Weight15Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (338734257/2500000000 : ℝ)≤minorWeight p (272957/300000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (272957/300000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((338734257/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight15Corner3.range
    (RatInterval.point (272957/300000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight15 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(228157/300000:ℚ), (272957/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (338734257/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight15Corner0Sound p hp) (minor310Cell14Weight15Corner1Sound p hp) (minor310Cell14Weight15Corner2Sound p hp) (minor310Cell14Weight15Corner3Sound p hp)


private def minor310Cell14Weight16Corner0 : MinorBoxPowers := ⟨⟨(8224017340585,8226053050070),(8224017340585,8226053050070)⟩,⟨(8224017340585,8226053050070),(8224017340585,8226053050070)⟩,⟨(7419158030219,7421962058021),(7419158030219,7421962058021)⟩,⟨(8662766738524,8667055897527),(8662766738524,8667055897527)⟩,⟨(43240804279980,43255894119713),(43261772286808,43276874443318)⟩⟩
private theorem minor310Cell14Weight16Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (830525303/5000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (272957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (272957/300000:ℚ))
  have h0 : (((830525303/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (272957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight16Corner1 : MinorBoxPowers := ⟨⟨(8224017340585,8226053050070),(8224017340585,8226053050070)⟩,⟨(12018916300727,12021717943733),(12018916300727,12021717943733)⟩,⟨(7419158030219,7421962058021),(7419158030219,7421962058021)⟩,⟨(9958252039022,9958395697629),(9958252039022,9958395697629)⟩,⟨(55431389954959,55454015823878),(55457165307464,55479807843385)⟩⟩
private theorem minor310Cell14Weight16Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (830525303/5000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (272957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (272957/300000:ℚ))
  have h0 : (((830525303/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (272957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight16Corner2 : MinorBoxPowers := ⟨⟨(12018916300727,12021717943733),(12018916300727,12021717943733)⟩,⟨(8224017340585,8226053050070),(8224017340585,8226053050070)⟩,⟨(7419158030219,7421962058021),(7419158030219,7421962058021)⟩,⟨(9958252039022,9958395697629),(9958252039022,9958395697629)⟩,⟨(55431389954959,55454015823878),(55457165307464,55479807843385)⟩⟩
private theorem minor310Cell14Weight16Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (830525303/5000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (272957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (272957/300000:ℚ))
  have h0 : (((830525303/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (272957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight16Corner3 : MinorBoxPowers := ⟨⟨(12018916300727,12021717943733),(12018916300727,12021717943733)⟩,⟨(12018916300727,12021717943733),(12018916300727,12021717943733)⟩,⟨(7419158030219,7421962058021),(7419158030219,7421962058021)⟩,⟨(11442137450485,11447472460699),(11442137450485,11447472460699)⟩,⟨(68822316237844,68853958194451),(68853278314797,68884941889782)⟩⟩
private theorem minor310Cell14Weight16Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (830525303/5000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (272957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (272957/300000:ℚ))
  have h0 : (((830525303/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (272957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight16 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(228157/300000:ℚ), (272957/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (830525303/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(228157/300000:ℚ), (272957/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight16Corner0Sound p hp) (minor310Cell14Weight16Corner1Sound p hp) (minor310Cell14Weight16Corner2Sound p hp) (minor310Cell14Weight16Corner3Sound p hp)


private theorem minor310Cell14Weight17First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(9043/300000:ℚ), (89843/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (89843/300000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (89843/300000 : ℝ)
  have h2 : (⟨(89843/300000:ℚ), (89843/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (89843/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(78201383/5000000000000:ℚ), (44507335347/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9043/300000:ℚ) (156402766,158608943)) (right:=powerIntervalFromScaled (89843/300000:ℚ) (221465994097,222536676735)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(73323328637517/10000000000000:ℚ), (57428679987/7812500000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (73323328637517,73508710383360)) (right:=powerIntervalFromScaled (47/25:ℚ) (73323328637517,73508710383360)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(73323485040283/10000000000000:ℚ), (14746249412019/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(84761948706567/10000000000000:ℚ), (85528246589711/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(221465994097/10000000000000:ℚ), (44507335347/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (89843/300000:ℚ) (221465994097,222536676735)) (right:=powerIntervalFromScaled (89843/300000:ℚ) (221465994097,222536676735)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(920412671467/10000000000000:ℚ), (462876287609/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(83836196131349/10000000000000:ℚ), (21151958479561/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (83836196131349/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight17Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((89843/300000 : ℝ)^p+(47/25 : ℝ)^p) (89843/300000 : ℝ) := by
  let v0 : ℝ := (89843/300000 : ℝ)
  have h0 : (⟨(89843/300000:ℚ), (89843/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (89843/300000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(221465994097/10000000000000:ℚ), (44507335347/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (89843/300000:ℚ) (221465994097,222536676735)) (right:=powerIntervalFromScaled (89843/300000:ℚ) (221465994097,222536676735)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(73323328637517/10000000000000:ℚ), (57428679987/7812500000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (73323328637517,73508710383360)) (right:=powerIntervalFromScaled (47/25:ℚ) (73323328637517,73508710383360)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(36772397315807/5000000000000:ℚ), (14746249412019/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17003556518829/2000000000000:ℚ), (85528246589711/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(920412671467/10000000000000:ℚ), (462876287609/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(84092030018927/10000000000000:ℚ), (21151958479561/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (84092030018927/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell14Weight17Data : MinorBoxPowers := ⟨⟨(221465994097,222536676735),(221465994097,222536676735)⟩,⟨(221465994097,222536676735),(221465994097,222536676735)⟩,⟨(73323328637517,73508710383360),(73323328637517,73508710383360)⟩,⟨(609764502247,615674596126),(609764502247,615674596126)⟩,⟨(288887611787962,289119246227349),(290124766069220,290357688152559)⟩⟩

private theorem minor310Cell14Weight17 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(9043/300000:ℚ), (89843/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(9043/300000:ℚ), (89843/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(5327977/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(9043/300000:ℚ), (89843/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(9043/300000:ℚ), (89843/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight17First p hp y hy)
  have boundY : minorWeight p (89843/300000 : ℝ) y (47/25 : ℝ)≤minorWeight p (89843/300000 : ℝ) (89843/300000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (89843/300000 : ℝ) y,minorWeight_swap p (89843/300000 : ℝ) (89843/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(89843/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell14Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (89843/300000:ℚ)) (RatInterval.point_contains (89843/300000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell14Weight17Data.range (RatInterval.point (89843/300000:ℚ)) (RatInterval.point (89843/300000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((5327977/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell14Weight18First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(9043/300000 : ℝ)^p) (89843/300000 : ℝ) := by
  let v0 : ℝ := (9043/300000 : ℝ)
  have h0 : (⟨(9043/300000:ℚ), (9043/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9043/300000:ℚ)
  let v2 : ℝ := (89843/300000 : ℝ)
  have h2 : (⟨(89843/300000:ℚ), (89843/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (89843/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(73323328637517/10000000000000:ℚ), (107453686688511/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (73323328637517,73508710383360)) (right:=powerIntervalFromScaled (53/25:ℚ) (107131201856004,107453686688511)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(78201383/5000000000000:ℚ), (158608943/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9043/300000:ℚ) (156402766,158608943)) (right:=powerIntervalFromScaled (9043/300000:ℚ) (156402766,158608943)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(73323485040283/10000000000000:ℚ), (53726922648727/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(84761948706567/10000000000000:ℚ), (124646460545047/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(221465994097/10000000000000:ℚ), (44507335347/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (89843/300000:ℚ) (221465994097,222536676735)) (right:=powerIntervalFromScaled (89843/300000:ℚ) (221465994097,222536676735)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(920412671467/10000000000000:ℚ), (462876287609/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(83836196131349/10000000000000:ℚ), (6186302393679/500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (83836196131349/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight18Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((89843/300000 : ℝ)^p+(9043/300000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (89843/300000 : ℝ)
  have h0 : (⟨(89843/300000:ℚ), (89843/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (89843/300000:ℚ)
  let v2 : ℝ := (9043/300000 : ℝ)
  have h2 : (⟨(9043/300000:ℚ), (9043/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9043/300000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(221465994097/10000000000000:ℚ), (44507335347/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (89843/300000:ℚ) (221465994097,222536676735)) (right:=powerIntervalFromScaled (89843/300000:ℚ) (221465994097,222536676735)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(78201383/5000000000000:ℚ), (158608943/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9043/300000:ℚ) (156402766,158608943)) (right:=powerIntervalFromScaled (9043/300000:ℚ) (156402766,158608943)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(221622396863/10000000000000:ℚ), (111347642839/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(256195490773/10000000000000:ℚ), (258326531387/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(73323328637517/10000000000000:ℚ), (57428679987/7812500000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (73323328637517,73508710383360)) (right:=powerIntervalFromScaled (47/25:ℚ) (73323328637517,73508710383360)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(3809146922719/125000000000:ℚ), (152898117597389/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-61108007940801/2000000000000:ℚ), (-304473427286133/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-304473427286133/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell14Weight18Data : MinorBoxPowers := ⟨⟨(221465994097,222536676735),(221465994097,222536676735)⟩,⟨(73323328637517,73508710383360),(73323328637517,73508710383360)⟩,⟨(156402766,158608943),(156402766,158608943)⟩,⟨(5135753540180,5147567981283),(5135753540180,5147567981283)⟩,⟨(287430318251236,287660437544854),(288657898209578,288889293699472)⟩⟩

private theorem minor310Cell14Weight18 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(9043/300000:ℚ), (89843/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(9043/300000:ℚ), (89843/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(9043/300000 : ℝ)^p) : minorWeight p x y z≤(179089249/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(9043/300000:ℚ), (89843/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(9043/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight18First p hp y hy)
  have boundY : minorWeight p (89843/300000 : ℝ) y (9043/300000 : ℝ)≤minorWeight p (89843/300000 : ℝ) (47/25 : ℝ) (9043/300000 : ℝ) := by
    rw [minorWeight_swap p (89843/300000 : ℝ) y,minorWeight_swap p (89843/300000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(89843/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell14Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (89843/300000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (9043/300000:ℚ))
  have exactUpper : ((minor310Cell14Weight18Data.range (RatInterval.point (89843/300000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (9043/300000:ℚ))).hi:ℝ)≤
      (((179089249/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell14Weight19Corner0 : MinorBoxPowers := ⟨⟨(9086600941472,9087702720543),(9086600941472,9087702720543)⟩,⟨(9086600941472,9087702720543),(9086600941472,9087702720543)⟩,⟨(26358534974766,26390933675537),(26358534974766,26390933675537)⟩,⟨(9320931072334,9323191594049),(9320931072334,9323191594049)⟩,⟨(123538947271112,123612977511437),(123700559800156,123774725445897)⟩⟩
private theorem minor310Cell14Weight19Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (124908783/2000000000 : ℝ)≤minorWeight p (291043/300000 : ℝ) (291043/300000 : ℝ) (407843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (291043/300000:ℚ))
    (RatInterval.point_contains (291043/300000:ℚ)) (RatInterval.point_contains (407843/300000:ℚ))
  have h0 : (((124908783/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight19Corner0.range
    (RatInterval.point (291043/300000:ℚ)) (RatInterval.point (291043/300000:ℚ))
    (RatInterval.point (407843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight19Corner1 : MinorBoxPowers := ⟨⟨(9086600941472,9087702720543),(9086600941472,9087702720543)⟩,⟨(26358534974766,26390933675537),(26358534974766,26390933675537)⟩,⟨(26358534974766,26390933675537),(26358534974766,26390933675537)⟩,⟨(13770828092354,13786082955764),(13770828092354,13786082955764)⟩,⟨(214481731452972,214638473267549),(214866797519270,215023912646309)⟩⟩
private theorem minor310Cell14Weight19Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (124908783/2000000000 : ℝ)≤minorWeight p (291043/300000 : ℝ) (407843/300000 : ℝ) (407843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (291043/300000:ℚ))
    (RatInterval.point_contains (407843/300000:ℚ)) (RatInterval.point_contains (407843/300000:ℚ))
  have h0 : (((124908783/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight19Corner1.range
    (RatInterval.point (291043/300000:ℚ)) (RatInterval.point (407843/300000:ℚ))
    (RatInterval.point (407843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight19Corner2 : MinorBoxPowers := ⟨⟨(26358534974766,26390933675537),(26358534974766,26390933675537)⟩,⟨(9086600941472,9087702720543),(9086600941472,9087702720543)⟩,⟨(26358534974766,26390933675537),(26358534974766,26390933675537)⟩,⟨(13770828092354,13786082955764),(13770828092354,13786082955764)⟩,⟨(214481731452972,214638473267549),(214866797519270,215023912646309)⟩⟩
private theorem minor310Cell14Weight19Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (124908783/2000000000 : ℝ)≤minorWeight p (407843/300000 : ℝ) (291043/300000 : ℝ) (407843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (407843/300000:ℚ))
    (RatInterval.point_contains (291043/300000:ℚ)) (RatInterval.point_contains (407843/300000:ℚ))
  have h0 : (((124908783/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight19Corner2.range
    (RatInterval.point (407843/300000:ℚ)) (RatInterval.point (291043/300000:ℚ))
    (RatInterval.point (407843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight19Corner3 : MinorBoxPowers := ⟨⟨(26358534974766,26390933675537),(26358534974766,26390933675537)⟩,⟨(26358534974766,26390933675537),(26358534974766,26390933675537)⟩,⟨(26358534974766,26390933675537),(26358534974766,26390933675537)⟩,⟨(20340213373956,20390246616808),(20340213373956,20390246616808)⟩,⟨(324738801176437,325008241626461),(325410916590640,325681075164887)⟩⟩
private theorem minor310Cell14Weight19Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (124908783/2000000000 : ℝ)≤minorWeight p (407843/300000 : ℝ) (407843/300000 : ℝ) (407843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (407843/300000:ℚ))
    (RatInterval.point_contains (407843/300000:ℚ)) (RatInterval.point_contains (407843/300000:ℚ))
  have h0 : (((124908783/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight19Corner3.range
    (RatInterval.point (407843/300000:ℚ)) (RatInterval.point (407843/300000:ℚ))
    (RatInterval.point (407843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight19 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(291043/300000:ℚ), (407843/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(291043/300000:ℚ), (407843/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(291043/300000:ℚ), (407843/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (124908783/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(291043/300000:ℚ), (407843/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight19Corner0Sound p hp) (minor310Cell14Weight19Corner1Sound p hp) (minor310Cell14Weight19Corner2Sound p hp) (minor310Cell14Weight19Corner3Sound p hp)


private def minor310Cell14Weight20Corner0 : MinorBoxPowers := ⟨⟨(3925600140058,3930249339887),(3925600140058,3930249339887)⟩,⟨(7816419786819,7818857687469),(7816419786819,7818857687469)⟩,⟨(12563918576282,12567553625652),(12563918576282,12567553625652)⟩,⟨(6481148183269,6490847821712),(6481148183269,6490847821712)⟩,⟨(44587097494565,44602983026198),(44620207952111,44636113176165)⟩⟩
private theorem minor310Cell14Weight20Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1280111839/10000000000 : ℝ)≤minorWeight p (223157/300000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (223157/300000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1280111839/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight20Corner0.range
    (RatInterval.point (223157/300000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight20Corner1 : MinorBoxPowers := ⟨⟨(3925600140058,3930249339887),(3925600140058,3930249339887)⟩,⟨(12563918576282,12567553625652),(12563918576282,12567553625652)⟩,⟨(12563918576282,12567553625652),(12563918576282,12567553625652)⟩,⟨(7715451750903,7722355113243),(7715451750903,7722355113243)⟩,⟨(60204335380203,60230094943112),(60245913310548,60271700578834)⟩⟩
private theorem minor310Cell14Weight20Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1280111839/10000000000 : ℝ)≤minorWeight p (223157/300000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (223157/300000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1280111839/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight20Corner1.range
    (RatInterval.point (223157/300000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight20Corner2 : MinorBoxPowers := ⟨⟨(7857169110903,7859567989451),(7857169110903,7859567989451)⟩,⟨(7816419786819,7818857687469),(7816419786819,7818857687469)⟩,⟨(12563918576282,12567553625652),(12563918576282,12567553625652)⟩,⟨(8361376677076,8366538161712),(8361376677076,8366538161712)⟩,⟨(57385917417397,57409815147129),(57414898973688,57438815683248)⟩⟩
private theorem minor310Cell14Weight20Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1280111839/10000000000 : ℝ)≤minorWeight p (277957/300000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (277957/300000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1280111839/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight20Corner2.range
    (RatInterval.point (277957/300000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight20Corner3 : MinorBoxPowers := ⟨⟨(7857169110903,7859567989451),(7857169110903,7859567989451)⟩,⟨(12563918576282,12567553625652),(12563918576282,12567553625652)⟩,⟨(12563918576282,12567553625652),(12563918576282,12567553625652)⟩,⟨(9953760737897,9953919815700),(9953760737897,9953919815700)⟩,⟨(74541996704284,74577687124955),(74578778213338,74614495016061)⟩⟩
private theorem minor310Cell14Weight20Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1280111839/10000000000 : ℝ)≤minorWeight p (277957/300000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (277957/300000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1280111839/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight20Corner3.range
    (RatInterval.point (277957/300000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight20 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(223157/300000:ℚ), (277957/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1280111839/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight20Corner0Sound p hp) (minor310Cell14Weight20Corner1Sound p hp) (minor310Cell14Weight20Corner2Sound p hp) (minor310Cell14Weight20Corner3Sound p hp)


private def minor310Cell14Weight21Corner0 : MinorBoxPowers := ⟨⟨(7816419786819,7818857687469),(7816419786819,7818857687469)⟩,⟨(7816419786819,7818857687469),(7816419786819,7818857687469)⟩,⟨(7857169110903,7859567989451),(7857169110903,7859567989451)⟩,⟨(8345431945628,8350638551031),(8345431945628,8350638551031)⟩,⟨(42096840808918,42111262381591),(42118786396908,42133220720398)⟩⟩
private theorem minor310Cell14Weight21Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1584138559/10000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (277957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (277957/300000:ℚ))
  have h0 : (((1584138559/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (277957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight21Corner1 : MinorBoxPowers := ⟨⟨(7816419786819,7818857687469),(7816419786819,7818857687469)⟩,⟨(12563918576282,12567553625652),(12563918576282,12567553625652)⟩,⟨(7857169110903,7859567989451),(7857169110903,7859567989451)⟩,⟨(9934779408864,9935003574986),(9934779408864,9935003574986)⟩,⟨(57385917417397,57409815147129),(57414898973688,57438815683248)⟩⟩
private theorem minor310Cell14Weight21Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1584138559/10000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (277957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (277957/300000:ℚ))
  have h0 : (((1584138559/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (277957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight21Corner2 : MinorBoxPowers := ⟨⟨(12563918576282,12567553625652),(12563918576282,12567553625652)⟩,⟨(7816419786819,7818857687469),(7816419786819,7818857687469)⟩,⟨(7857169110903,7859567989451),(7857169110903,7859567989451)⟩,⟨(9934779408864,9935003574986),(9934779408864,9935003574986)⟩,⟨(57385917417397,57409815147129),(57414898973688,57438815683248)⟩⟩
private theorem minor310Cell14Weight21Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1584138559/10000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (277957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (277957/300000:ℚ))
  have h0 : (((1584138559/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (277957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight21Corner3 : MinorBoxPowers := ⟨⟨(12563918576282,12567553625652),(12563918576282,12567553625652)⟩,⟨(12563918576282,12567553625652),(12563918576282,12567553625652)⟩,⟨(7857169110903,7859567989451),(7857169110903,7859567989451)⟩,⟨(11819969865989,11826810468994),(11819969865989,11826810468994)⟩,⟨(74541996704284,74577687124955),(74578778213338,74614495016061)⟩⟩
private theorem minor310Cell14Weight21Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1584138559/10000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (277957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (277957/300000:ℚ))
  have h0 : (((1584138559/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (277957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight21 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(223157/300000:ℚ), (277957/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1584138559/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(223157/300000:ℚ), (277957/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight21Corner0Sound p hp) (minor310Cell14Weight21Corner1Sound p hp) (minor310Cell14Weight21Corner2Sound p hp) (minor310Cell14Weight21Corner3Sound p hp)


private theorem minor310Cell14Weight22First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (99343/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (99343/300000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (99343/300000 : ℝ)
  have h2 : (⟨(99343/300000:ℚ), (99343/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (99343/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (305612101273/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (99343/300000:ℚ) (304264028431,305612101273)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(17423443184071/2500000000000:ℚ), (34932741174351/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69693772736284,69865482348702)) (right:=powerIntervalFromScaled (37/20:ℚ) (69693772736284,69865482348702)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(17423443184071/2500000000000:ℚ), (2806843777999/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(10070750160393/1250000000000:ℚ), (81398469561971/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(304264028431/10000000000000:ℚ), (305612101273/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (99343/300000:ℚ) (304264028431,305612101273)) (right:=powerIntervalFromScaled (99343/300000:ℚ) (304264028431,305612101273)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1264521302159/10000000000000:ℚ), (79459146331/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(9911831867731/1250000000000:ℚ), (20033487064953/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9911831867731/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight22Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((99343/300000 : ℝ)^p+(37/20 : ℝ)^p) (99343/300000 : ℝ) := by
  let v0 : ℝ := (99343/300000 : ℝ)
  have h0 : (⟨(99343/300000:ℚ), (99343/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (99343/300000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(304264028431/10000000000000:ℚ), (305612101273/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (99343/300000:ℚ) (304264028431,305612101273)) (right:=powerIntervalFromScaled (99343/300000:ℚ) (304264028431,305612101273)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(17423443184071/2500000000000:ℚ), (34932741174351/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69693772736284,69865482348702)) (right:=powerIntervalFromScaled (37/20:ℚ) (69693772736284,69865482348702)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(13999607352943/2000000000000:ℚ), (2806843777999/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8091773050001/1000000000000:ℚ), (81398469561971/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1264521302159/10000000000000:ℚ), (79459146331/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(39823192079357/5000000000000:ℚ), (20033487064953/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (39823192079357/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell14Weight22Data : MinorBoxPowers := ⟨⟨(304264028431,305612101273),(304264028431,305612101273)⟩,⟨(304264028431,305612101273),(304264028431,305612101273)⟩,⟨(69693772736284,69865482348702),(69693772736284,69865482348702)⟩,⟨(769905030772,776742429863),(769905030772,776742429863)⟩,⟨(266422583657627,266631061687271),(267535983471174,267745598825380)⟩⟩

private theorem minor310Cell14Weight22 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (99343/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (99343/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(29154527/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (99343/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (99343/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight22First p hp y hy)
  have boundY : minorWeight p (99343/300000 : ℝ) y (37/20 : ℝ)≤minorWeight p (99343/300000 : ℝ) (99343/300000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (99343/300000 : ℝ) y,minorWeight_swap p (99343/300000 : ℝ) (99343/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(99343/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell14Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (99343/300000:ℚ)) (RatInterval.point_contains (99343/300000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell14Weight22Data.range (RatInterval.point (99343/300000:ℚ)) (RatInterval.point (99343/300000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((29154527/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell14Weight23First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (99343/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (99343/300000 : ℝ)
  have h2 : (⟨(99343/300000:ℚ), (99343/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (99343/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(17423443184071/2500000000000:ℚ), (56166264091889/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69693772736284,69865482348702)) (right:=powerIntervalFromScaled (43/20:ℚ) (111989106456848,112332528183778)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(17423443184071/2500000000000:ℚ), (5616626409189/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(10070750160393/1250000000000:ℚ), (26061146538637/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(304264028431/10000000000000:ℚ), (305612101273/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (99343/300000:ℚ) (304264028431,305612101273)) (right:=powerIntervalFromScaled (99343/300000:ℚ) (304264028431,305612101273)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1264521302159/10000000000000:ℚ), (79459146331/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(9911831867731/1250000000000:ℚ), (64520605695513/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9911831867731/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight23Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((99343/300000 : ℝ)^p+(0 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (99343/300000 : ℝ)
  have h0 : (⟨(99343/300000:ℚ), (99343/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (99343/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(304264028431/10000000000000:ℚ), (305612101273/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (99343/300000:ℚ) (304264028431,305612101273)) (right:=powerIntervalFromScaled (99343/300000:ℚ) (304264028431,305612101273)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(304264028431/10000000000000:ℚ), (12224484051/400000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(175864608433/5000000000000:ℚ), (354510037479/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(17423443184071/2500000000000:ℚ), (34932741174351/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69693772736284,69865482348702)) (right:=powerIntervalFromScaled (37/20:ℚ) (69693772736284,69865482348702)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(72411829872999/2500000000000:ℚ), (290640406570601/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-58057735470747/2000000000000:ℚ), (-289292809454517/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-289292809454517/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell14Weight23Data : MinorBoxPowers := ⟨⟨(304264028431,305612101273),(304264028431,305612101273)⟩,⟨(69693772736284,69865482348702),(69693772736284,69865482348702)⟩,⟨(0,2),(0,2)⟩,⟨(5664189618322,5675302732910),(5664189618322,5675302732910)⟩,⟨(264484687986118,264691189128421),(265586209889603,265793834303250)⟩⟩

private theorem minor310Cell14Weight23 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (99343/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (99343/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(107289817/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (99343/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight23First p hp y hy)
  have boundY : minorWeight p (99343/300000 : ℝ) y (0 : ℝ)≤minorWeight p (99343/300000 : ℝ) (37/20 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (99343/300000 : ℝ) y,minorWeight_swap p (99343/300000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(99343/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell14Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (99343/300000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell14Weight23Data.range (RatInterval.point (99343/300000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((107289817/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell14Weight24Corner0 : MinorBoxPowers := ⟨⟨(7775815158277,7778291675243),(7775815158277,7778291675243)⟩,⟨(7775815158277,7778291675243),(7775815158277,7778291675243)⟩,⟨(29321176545217,29361180387683),(29321176545217,29361180387683)⟩,⟨(8313581332213,8318877755401),(8313581332213,8318877755401)⟩,⟨(125135681456951,125211051706276),(125346769535631,125422317298998)⟩⟩
private theorem minor310Cell14Weight24Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (557045553/10000000000 : ℝ)≤minorWeight p (277043/300000 : ℝ) (277043/300000 : ℝ) (421843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (277043/300000:ℚ))
    (RatInterval.point_contains (277043/300000:ℚ)) (RatInterval.point_contains (421843/300000:ℚ))
  have h0 : (((557045553/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight24Corner0.range
    (RatInterval.point (277043/300000:ℚ)) (RatInterval.point (277043/300000:ℚ))
    (RatInterval.point (421843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight24Corner1 : MinorBoxPowers := ⟨⟨(7775815158277,7778291675243),(7775815158277,7778291675243)⟩,⟨(29321176545217,29361180387683),(29321176545217,29361180387683)⟩,⟨(29321176545217,29361180387683),(29321176545217,29361180387683)⟩,⟨(13525538961963,13539680049702),(13525538961963,13539680049702)⟩,⟨(242117739155657,242301675052754),(242624048248205,242808489655082)⟩⟩
private theorem minor310Cell14Weight24Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (557045553/10000000000 : ℝ)≤minorWeight p (277043/300000 : ℝ) (421843/300000 : ℝ) (421843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (277043/300000:ℚ))
    (RatInterval.point_contains (421843/300000:ℚ)) (RatInterval.point_contains (421843/300000:ℚ))
  have h0 : (((557045553/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight24Corner1.range
    (RatInterval.point (277043/300000:ℚ)) (RatInterval.point (421843/300000:ℚ))
    (RatInterval.point (421843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight24Corner2 : MinorBoxPowers := ⟨⟨(29321176545217,29361180387683),(29321176545217,29361180387683)⟩,⟨(7775815158277,7778291675243),(7775815158277,7778291675243)⟩,⟨(29321176545217,29361180387683),(29321176545217,29361180387683)⟩,⟨(13525538961963,13539680049702),(13525538961963,13539680049702)⟩,⟨(242117739155657,242301675052754),(242624048248205,242808489655082)⟩⟩
private theorem minor310Cell14Weight24Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (557045553/10000000000 : ℝ)≤minorWeight p (421843/300000 : ℝ) (277043/300000 : ℝ) (421843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (421843/300000:ℚ))
    (RatInterval.point_contains (277043/300000:ℚ)) (RatInterval.point_contains (421843/300000:ℚ))
  have h0 : (((557045553/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight24Corner2.range
    (RatInterval.point (421843/300000:ℚ)) (RatInterval.point (277043/300000:ℚ))
    (RatInterval.point (421843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight24Corner3 : MinorBoxPowers := ⟨⟨(29321176545217,29361180387683),(29321176545217,29361180387683)⟩,⟨(29321176545217,29361180387683),(29321176545217,29361180387683)⟩,⟨(29321176545217,29361180387683),(29321176545217,29361180387683)⟩,⟨(21990971569799,22051018510869),(21990971569799,22051018510869)⟩,⟨(388504987256148,388843947524488),(389397553170934,389737505303227)⟩⟩
private theorem minor310Cell14Weight24Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (557045553/10000000000 : ℝ)≤minorWeight p (421843/300000 : ℝ) (421843/300000 : ℝ) (421843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (421843/300000:ℚ))
    (RatInterval.point_contains (421843/300000:ℚ)) (RatInterval.point_contains (421843/300000:ℚ))
  have h0 : (((557045553/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight24Corner3.range
    (RatInterval.point (421843/300000:ℚ)) (RatInterval.point (421843/300000:ℚ))
    (RatInterval.point (421843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight24 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(277043/300000:ℚ), (421843/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(277043/300000:ℚ), (421843/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(277043/300000:ℚ), (421843/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (557045553/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(277043/300000:ℚ), (421843/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight24Corner0Sound p hp) (minor310Cell14Weight24Corner1Sound p hp) (minor310Cell14Weight24Corner2Sound p hp) (minor310Cell14Weight24Corner3Sound p hp)


private def minor310Cell14Weight25Corner0 : MinorBoxPowers := ⟨⟨(3654326588133,3658986154838),(3654326588133,3658986154838)⟩,⟨(7422851970001,7425652715102),(7422851970001,7425652715102)⟩,⟨(13125565619008,13130090922954),(13125565619008,13130090922954)⟩,⟨(6194404714647,6204643304762),(6194404714647,6204643304762)⟩,⟨(44268939275073,44284635881800),(44305844629437,44321563122982)⟩⟩
private theorem minor310Cell14Weight25Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1206824751/10000000000 : ℝ)≤minorWeight p (72719/100000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (72719/100000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1206824751/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight25Corner0.range
    (RatInterval.point (72719/100000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight25Corner1 : MinorBoxPowers := ⟨⟨(3654326588133,3658986154838),(3654326588133,3658986154838)⟩,⟨(13125565619008,13130090922954),(13125565619008,13130090922954)⟩,⟨(13125565619008,13130090922954),(13125565619008,13130090922954)⟩,⟨(7637061700523,7644164101766),(7637061700523,7644164101766)⟩,⟨(63205686566384,63233463377167),(63254466112413,63282275993710)⟩⟩
private theorem minor310Cell14Weight25Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1206824751/10000000000 : ℝ)≤minorWeight p (72719/100000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (72719/100000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1206824751/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight25Corner1.range
    (RatInterval.point (72719/100000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight25Corner2 : MinorBoxPowers := ⟨⟨(8312533963509,8314478909399),(8312533963509,8314478909399)⟩,⟨(7422851970001,7425652715102),(7422851970001,7425652715102)⟩,⟨(13125565619008,13130090922954),(13125565619008,13130090922954)⟩,⟨(8375737785847,8380858541589),(8375737785847,8380858541589)⟩,⟨(59534504339016,59559818508254),(59566696724538,59592032258651)⟩⟩
private theorem minor310Cell14Weight25Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1206824751/10000000000 : ℝ)≤minorWeight p (94319/100000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (94319/100000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1206824751/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight25Corner2.range
    (RatInterval.point (94319/100000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight25Corner3 : MinorBoxPowers := ⟨⟨(8312533963509,8314478909399),(8312533963509,8314478909399)⟩,⟨(13125565619008,13130090922954),(13125565619008,13130090922954)⟩,⟨(13125565619008,13130090922954),(13125565619008,13130090922954)⟩,⟨(10325276548357,10326420246110),(10325276548357,10326420246110)⟩,⟨(80644405896134,80684531000614),(80687591582200,80727748472784)⟩⟩
private theorem minor310Cell14Weight25Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1206824751/10000000000 : ℝ)≤minorWeight p (94319/100000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (94319/100000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1206824751/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight25Corner3.range
    (RatInterval.point (94319/100000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight25 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(72719/100000:ℚ), (94319/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1206824751/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight25Corner0Sound p hp) (minor310Cell14Weight25Corner1Sound p hp) (minor310Cell14Weight25Corner2Sound p hp) (minor310Cell14Weight25Corner3Sound p hp)


private def minor310Cell14Weight26Corner0 : MinorBoxPowers := ⟨⟨(7422851970001,7425652715102),(7422851970001,7425652715102)⟩,⟨(7422851970001,7425652715102),(7422851970001,7425652715102)⟩,⟨(8312533963509,8314478909399),(8312533963509,8314478909399)⟩,⟨(8034817747626,8040882188077),(8034817747626,8040882188077)⟩,⟨(41100926136700,41114771956592),(41123471508537,41137330299104)⟩⟩
private theorem minor310Cell14Weight26Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (377961211/2500000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (94319/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (94319/100000:ℚ))
  have h0 : (((377961211/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (94319/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight26Corner1 : MinorBoxPowers := ⟨⟨(7422851970001,7425652715102),(7422851970001,7425652715102)⟩,⟨(13125565619008,13130090922954),(13125565619008,13130090922954)⟩,⟨(8312533963509,8314478909399),(8312533963509,8314478909399)⟩,⟨(9906101024685,9906423294544),(9906101024685,9906423294544)⟩,⟨(59534504339016,59559818508254),(59566696724538,59592032258651)⟩⟩
private theorem minor310Cell14Weight26Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (377961211/2500000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (94319/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (94319/100000:ℚ))
  have h0 : (((377961211/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (94319/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight26Corner2 : MinorBoxPowers := ⟨⟨(13125565619008,13130090922954),(13125565619008,13130090922954)⟩,⟨(7422851970001,7425652715102),(7422851970001,7425652715102)⟩,⟨(8312533963509,8314478909399),(8312533963509,8314478909399)⟩,⟨(9906101024685,9906423294544),(9906101024685,9906423294544)⟩,⟨(59534504339016,59559818508254),(59566696724538,59592032258651)⟩⟩
private theorem minor310Cell14Weight26Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (377961211/2500000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (94319/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (94319/100000:ℚ))
  have h0 : (((377961211/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (94319/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight26Corner3 : MinorBoxPowers := ⟨⟨(13125565619008,13130090922954),(13125565619008,13130090922954)⟩,⟨(13125565619008,13130090922954),(13125565619008,13130090922954)⟩,⟨(8312533963509,8314478909399),(8312533963509,8314478909399)⟩,⟨(12204783031914,12213200173742),(12204783031914,12213200173742)⟩,⟨(80644405896134,80684531000614),(80687591582200,80727748472784)⟩⟩
private theorem minor310Cell14Weight26Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (377961211/2500000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (94319/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (94319/100000:ℚ))
  have h0 : (((377961211/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (94319/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight26 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(72719/100000:ℚ), (94319/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (377961211/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(72719/100000:ℚ), (94319/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight26Corner0Sound p hp) (minor310Cell14Weight26Corner1Sound p hp) (minor310Cell14Weight26Corner2Sound p hp) (minor310Cell14Weight26Corner3Sound p hp)


private theorem minor310Cell14Weight27First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (36281/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (36281/100000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (36281/100000 : ℝ)
  have h2 : (⟨(36281/100000:ℚ), (36281/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36281/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (407706569459/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (36281/100000:ℚ) (406056462107,407706569459)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(66188920866837/10000000000000:ℚ), (33173828135591/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66188920866837,66347656271182)) (right:=powerIntervalFromScaled (91/50:ℚ) (66188920866837,66347656271182)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(66188920866837/10000000000000:ℚ), (66755362840641/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(76514392522063/10000000000000:ℚ), (9679527611893/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(406056462107/10000000000000:ℚ), (407706569459/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36281/100000:ℚ) (406056462107,407706569459)) (right:=powerIntervalFromScaled (36281/100000:ℚ) (406056462107,407706569459)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(421892664129/2500000000000:ℚ), (33921186579/200000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(74818333193113/10000000000000:ℚ), (18937162559657/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (74818333193113/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight27Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((36281/100000 : ℝ)^p+(91/50 : ℝ)^p) (36281/100000 : ℝ) := by
  let v0 : ℝ := (36281/100000 : ℝ)
  have h0 : (⟨(36281/100000:ℚ), (36281/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36281/100000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(406056462107/10000000000000:ℚ), (407706569459/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36281/100000:ℚ) (406056462107,407706569459)) (right:=powerIntervalFromScaled (36281/100000:ℚ) (406056462107,407706569459)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(66188920866837/10000000000000:ℚ), (33173828135591/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66188920866837,66347656271182)) (right:=powerIntervalFromScaled (91/50:ℚ) (66188920866837,66347656271182)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4162186083059/625000000000:ℚ), (66755362840641/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(76983793792259/10000000000000:ℚ), (9679527611893/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(421892664129/2500000000000:ℚ), (33921186579/200000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(75287734463309/10000000000000:ℚ), (18937162559657/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (75287734463309/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell14Weight27Data : MinorBoxPowers := ⟨⟨(406056462107,407706569459),(406056462107,407706569459)⟩,⟨(406056462107,407706569459),(406056462107,407706569459)⟩,⟨(66188920866837,66347656271182),(66188920866837,66347656271182)⟩,⟨(951603120133,959352967689),(951603120133,959352967689)⟩,⟨(245704709882714,245892232500646),(246705682173375,246894207930931)⟩⟩

private theorem minor310Cell14Weight27 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (36281/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (36281/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(39044957/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (36281/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (36281/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight27First p hp y hy)
  have boundY : minorWeight p (36281/100000 : ℝ) y (91/50 : ℝ)≤minorWeight p (36281/100000 : ℝ) (36281/100000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (36281/100000 : ℝ) y,minorWeight_swap p (36281/100000 : ℝ) (36281/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(36281/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell14Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (36281/100000:ℚ)) (RatInterval.point_contains (36281/100000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell14Weight27Data.range (RatInterval.point (36281/100000:ℚ)) (RatInterval.point (36281/100000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((39044957/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell14Weight28First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (36281/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (36281/100000 : ℝ)
  have h2 : (⟨(36281/100000:ℚ), (36281/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36281/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(66188920866837/10000000000000:ℚ), (117360653679473/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66188920866837,66347656271182)) (right:=powerIntervalFromScaled (109/50:ℚ) (116995375008901,117360653679473)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(66188920866837/10000000000000:ℚ), (4694426147179/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(76514392522063/10000000000000:ℚ), (136138358268191/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(406056462107/10000000000000:ℚ), (407706569459/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36281/100000:ℚ) (406056462107,407706569459)) (right:=powerIntervalFromScaled (36281/100000:ℚ) (406056462107,407706569459)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(421892664129/2500000000000:ℚ), (33921186579/200000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(74818333193113/10000000000000:ℚ), (5378031504467/400000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (74818333193113/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight28Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((36281/100000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (36281/100000 : ℝ)
  have h0 : (⟨(36281/100000:ℚ), (36281/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36281/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(406056462107/10000000000000:ℚ), (407706569459/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36281/100000:ℚ) (406056462107,407706569459)) (right:=powerIntervalFromScaled (36281/100000:ℚ) (406056462107,407706569459)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(406056462107/10000000000000:ℚ), (407706569461/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(93880254039/2000000000000:ℚ), (18917584823/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(66188920866837/10000000000000:ℚ), (33173828135591/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66188920866837,66347656271182)) (right:=powerIntervalFromScaled (91/50:ℚ) (66188920866837,66347656271182)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(137540577561287/5000000000000:ℚ), (138003125044059/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-275536848817923/10000000000000:ℚ), (-274608215501999/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-274608215501999/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell14Weight28Data : MinorBoxPowers := ⟨⟨(406056462107,407706569459),(406056462107,407706569459)⟩,⟨(66188920866837,66347656271182),(66188920866837,66347656271182)⟩,⟨(0,2),(0,2)⟩,⟨(6178893912527,6189160372221),(6178893912527,6189160372221)⟩,⟨(243203564462499,243388584779997),(244190233938877,244376240652176)⟩⟩

private theorem minor310Cell14Weight28 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (36281/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (36281/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(254484773/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (36281/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight28First p hp y hy)
  have boundY : minorWeight p (36281/100000 : ℝ) y (0 : ℝ)≤minorWeight p (36281/100000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (36281/100000 : ℝ) y,minorWeight_swap p (36281/100000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(36281/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell14Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (36281/100000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell14Weight28Data.range (RatInterval.point (36281/100000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((254484773/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell14Weight29Corner0 : MinorBoxPowers := ⟨⟨(6600568795946,6604040682724),(6600568795946,6604040682724)⟩,⟨(6600568795946,6604040682724),(6600568795946,6604040682724)⟩,⟨(32503568027951,32552164600718),(32503568027951,32552164600718)⟩,⟨(7371243312034,7378999871709),(7371243312034,7378999871709)⟩,⟨(129065075800210,129143764236884),(129329169283941,129408081768124)⟩⟩
private theorem minor310Cell14Weight29Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (239934337/5000000000 : ℝ)≤minorWeight p (87681/100000 : ℝ) (87681/100000 : ℝ) (145281/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (87681/100000:ℚ))
    (RatInterval.point_contains (87681/100000:ℚ)) (RatInterval.point_contains (145281/100000:ℚ))
  have h0 : (((239934337/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight29Corner0.range
    (RatInterval.point (87681/100000:ℚ)) (RatInterval.point (87681/100000:ℚ))
    (RatInterval.point (145281/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight29Corner1 : MinorBoxPowers := ⟨⟨(6600568795946,6604040682724),(6600568795946,6604040682724)⟩,⟨(32503568027951,32552164600718),(32503568027951,32552164600718)⟩,⟨(32503568027951,32552164600718),(32503568027951,32552164600718)⟩,⟨(13228547099055,13241360367867),(13228547099055,13241360367867)⟩,⟨(274801888405864,275018952731833),(275452419597215,275670153098058)⟩⟩
private theorem minor310Cell14Weight29Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (239934337/5000000000 : ℝ)≤minorWeight p (87681/100000 : ℝ) (145281/100000 : ℝ) (145281/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (87681/100000:ℚ))
    (RatInterval.point_contains (145281/100000:ℚ)) (RatInterval.point_contains (145281/100000:ℚ))
  have h0 : (((239934337/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight29Corner1.range
    (RatInterval.point (87681/100000:ℚ)) (RatInterval.point (145281/100000:ℚ))
    (RatInterval.point (145281/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight29Corner2 : MinorBoxPowers := ⟨⟨(32503568027951,32552164600718),(32503568027951,32552164600718)⟩,⟨(6600568795946,6604040682724),(6600568795946,6604040682724)⟩,⟨(32503568027951,32552164600718),(32503568027951,32552164600718)⟩,⟨(13228547099055,13241360367867),(13228547099055,13241360367867)⟩,⟨(274801888405864,275018952731833),(275452419597215,275670153098058)⟩⟩
private theorem minor310Cell14Weight29Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (239934337/5000000000 : ℝ)≤minorWeight p (145281/100000 : ℝ) (87681/100000 : ℝ) (145281/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (145281/100000:ℚ))
    (RatInterval.point_contains (87681/100000:ℚ)) (RatInterval.point_contains (145281/100000:ℚ))
  have h0 : (((239934337/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight29Corner2.range
    (RatInterval.point (145281/100000:ℚ)) (RatInterval.point (87681/100000:ℚ))
    (RatInterval.point (145281/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight29Corner3 : MinorBoxPowers := ⟨⟨(32503568027951,32552164600718),(32503568027951,32552164600718)⟩,⟨(32503568027951,32552164600718),(32503568027951,32552164600718)⟩,⟨(32503568027951,32552164600718),(32503568027951,32552164600718)⟩,⟨(23715200080557,23786166996470),(23715200080557,23786166996470)⟩,⟨(462079454969338,462501720739461),(463242868293628,463666475073058)⟩⟩
private theorem minor310Cell14Weight29Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (239934337/5000000000 : ℝ)≤minorWeight p (145281/100000 : ℝ) (145281/100000 : ℝ) (145281/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (145281/100000:ℚ))
    (RatInterval.point_contains (145281/100000:ℚ)) (RatInterval.point_contains (145281/100000:ℚ))
  have h0 : (((239934337/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight29Corner3.range
    (RatInterval.point (145281/100000:ℚ)) (RatInterval.point (145281/100000:ℚ))
    (RatInterval.point (145281/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight29 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(87681/100000:ℚ), (145281/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(87681/100000:ℚ), (145281/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(87681/100000:ℚ), (145281/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (239934337/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(87681/100000:ℚ), (145281/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight29Corner0Sound p hp) (minor310Cell14Weight29Corner1Sound p hp) (minor310Cell14Weight29Corner2Sound p hp) (minor310Cell14Weight29Corner3Sound p hp)


private def minor310Cell14Weight30Corner0 : MinorBoxPowers := ⟨⟨(3396155513727,3400801280436),(3396155513727,3400801280436)⟩,⟨(7043050325201,7046176204929),(7043050325201,7046176204929)⟩,⟨(13704126202588,13709600467963),(13704126202588,13709600467963)⟩,⟨(5914875403490,5925595408854),(5914875403490,5925595408854)⟩,⟨(44086185504092,44101773836444),(44126903802560,44142516243279)⟩⟩
private theorem minor310Cell14Weight30Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1135428189/10000000000 : ℝ)≤minorWeight p (213157/300000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (213157/300000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1135428189/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight30Corner0.range
    (RatInterval.point (213157/300000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight30Corner1 : MinorBoxPowers := ⟨⟨(3396155513727,3400801280436),(3396155513727,3400801280436)⟩,⟨(13704126202588,13709600467963),(13704126202588,13709600467963)⟩,⟨(13704126202588,13709600467963),(13704126202588,13709600467963)⟩,⟨(7553202395647,7560514657934),(7553202395647,7560514657934)⟩,⟨(66436299136619,66466285232431),(66492917138417,66522942292450)⟩⟩
private theorem minor310Cell14Weight30Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1135428189/10000000000 : ℝ)≤minorWeight p (213157/300000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (213157/300000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1135428189/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight30Corner1.range
    (RatInterval.point (213157/300000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight30Corner2 : MinorBoxPowers := ⟨⟨(8785615216556,8787055167250),(8785615216556,8787055167250)⟩,⟨(7043050325201,7046176204929),(7043050325201,7046176204929)⟩,⟨(13704126202588,13709600467963),(13704126202588,13709600467963)⟩,⟨(8384441294869,8389537325767),(8384441294869,8389537325767)⟩,⟨(61885632650935,61912517951387),(61921048257720,61947957389402)⟩⟩
private theorem minor310Cell14Weight30Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1135428189/10000000000 : ℝ)≤minorWeight p (287957/300000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (287957/300000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1135428189/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight30Corner2.range
    (RatInterval.point (287957/300000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight30Corner3 : MinorBoxPowers := ⟨⟨(8785615216556,8787055167250),(8785615216556,8787055167250)⟩,⟨(13704126202588,13709600467963),(13704126202588,13709600467963)⟩,⟨(13704126202588,13709600467963),(13704126202588,13709600467963)⟩,⟨(10704277890785,10706799003276),(10704277890785,10706799003276)⟩,⟨(87149058889067,87194032160104),(87199272057323,87244283216034)⟩⟩
private theorem minor310Cell14Weight30Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1135428189/10000000000 : ℝ)≤minorWeight p (287957/300000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (287957/300000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1135428189/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight30Corner3.range
    (RatInterval.point (287957/300000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight30 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(213157/300000:ℚ), (287957/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1135428189/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight30Corner0Sound p hp) (minor310Cell14Weight30Corner1Sound p hp) (minor310Cell14Weight30Corner2Sound p hp) (minor310Cell14Weight30Corner3Sound p hp)


private def minor310Cell14Weight31Corner0 : MinorBoxPowers := ⟨⟨(7043050325201,7046176204929),(7043050325201,7046176204929)⟩,⟨(7043050325201,7046176204929),(7043050325201,7046176204929)⟩,⟨(8785615216556,8787055167250),(8785615216556,8787055167250)⟩,⟨(7730889074975,7737752916920),(7730889074975,7737752916920)⟩,⟨(40248643693999,40262001360997),(40271428554160,40284799215824)⟩⟩
private theorem minor310Cell14Weight31Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (180478977/1250000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (287957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (287957/300000:ℚ))
  have h0 : (((180478977/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (287957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight31Corner1 : MinorBoxPowers := ⟨⟨(7043050325201,7046176204929),(7043050325201,7046176204929)⟩,⟨(13704126202588,13709600467963),(13704126202588,13709600467963)⟩,⟨(8785615216556,8787055167250),(8785615216556,8787055167250)⟩,⟨(9872223148966,9872660941453),(9872223148966,9872660941453)⟩,⟨(61885632650935,61912517951387),(61921048257720,61947957389402)⟩⟩
private theorem minor310Cell14Weight31Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (180478977/1250000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (287957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (287957/300000:ℚ))
  have h0 : (((180478977/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (287957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight31Corner2 : MinorBoxPowers := ⟨⟨(13704126202588,13709600467963),(13704126202588,13709600467963)⟩,⟨(7043050325201,7046176204929),(7043050325201,7046176204929)⟩,⟨(8785615216556,8787055167250),(8785615216556,8787055167250)⟩,⟨(9872223148966,9872660941453),(9872223148966,9872660941453)⟩,⟨(61885632650935,61912517951387),(61921048257720,61947957389402)⟩⟩
private theorem minor310Cell14Weight31Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (180478977/1250000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (287957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (287957/300000:ℚ))
  have h0 : (((180478977/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (287957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight31Corner3 : MinorBoxPowers := ⟨⟨(13704126202588,13709600467963),(13704126202588,13709600467963)⟩,⟨(13704126202588,13709600467963),(13704126202588,13709600467963)⟩,⟨(8785615216556,8787055167250),(8785615216556,8787055167250)⟩,⟨(12596607194802,12606672914049),(12596607194802,12606672914049)⟩,⟨(87149058889067,87194032160104),(87199272057323,87244283216034)⟩⟩
private theorem minor310Cell14Weight31Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (180478977/1250000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (287957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (287957/300000:ℚ))
  have h0 : (((180478977/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (287957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight31 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(213157/300000:ℚ), (287957/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (180478977/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(213157/300000:ℚ), (287957/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight31Corner0Sound p hp) (minor310Cell14Weight31Corner1Sound p hp) (minor310Cell14Weight31Corner2Sound p hp) (minor310Cell14Weight31Corner3Sound p hp)


private theorem minor310Cell14Weight32First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (118343/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (118343/300000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (118343/300000 : ℝ)
  have h2 : (⟨(118343/300000:ℚ), (118343/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (118343/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (530937358877/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (118343/300000:ℚ) (528965527809,530937358877)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(62806438320671/10000000000000:ℚ), (62952876329151/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62806438320671,62952876329151)) (right:=powerIntervalFromScaled (179/100:ℚ) (62806438320671,62952876329151)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(62806438320671/10000000000000:ℚ), (15870953422007/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14520848539739/2000000000000:ℚ), (73641223878113/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(528965527809/10000000000000:ℚ), (530937358877/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (118343/300000:ℚ) (528965527809,530937358877)) (right:=powerIntervalFromScaled (118343/300000:ℚ) (528965527809,530937358877)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1099190366787/5000000000000:ℚ), (2208699412929/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(35197771642883/5000000000000:ℚ), (71442843144539/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (35197771642883/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight32Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((118343/300000 : ℝ)^p+(179/100 : ℝ)^p) (118343/300000 : ℝ) := by
  let v0 : ℝ := (118343/300000 : ℝ)
  have h0 : (⟨(118343/300000:ℚ), (118343/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (118343/300000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(528965527809/10000000000000:ℚ), (530937358877/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (118343/300000:ℚ) (528965527809,530937358877)) (right:=powerIntervalFromScaled (118343/300000:ℚ) (528965527809,530937358877)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(62806438320671/10000000000000:ℚ), (62952876329151/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62806438320671,62952876329151)) (right:=powerIntervalFromScaled (179/100:ℚ) (62806438320671,62952876329151)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(395846274053/62500000000:ℚ), (15870953422007/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(36607863424421/5000000000000:ℚ), (73641223878113/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1099190366787/5000000000000:ℚ), (2208699412929/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(71007027435913/10000000000000:ℚ), (71442843144539/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (71007027435913/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell14Weight32Data : MinorBoxPowers := ⟨⟨(528965527809,530937358877),(528965527809,530937358877)⟩,⟨(528965527809,530937358877),(528965527809,530937358877)⟩,⟨(62806438320671,62952876329151),(62806438320671,62952876329151)⟩,⟨(1155498701585,1164129490608),(1155498701585,1164129490608)⟩,⟨(226655154305910,226823776248341),(227554179835292,227723685432424)⟩⟩

private theorem minor310Cell14Weight32 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (118343/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (118343/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(51361263/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (118343/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (118343/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight32First p hp y hy)
  have boundY : minorWeight p (118343/300000 : ℝ) y (179/100 : ℝ)≤minorWeight p (118343/300000 : ℝ) (118343/300000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (118343/300000 : ℝ) y,minorWeight_swap p (118343/300000 : ℝ) (118343/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(118343/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell14Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (118343/300000:ℚ)) (RatInterval.point_contains (118343/300000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell14Weight32Data.range (RatInterval.point (118343/300000:ℚ)) (RatInterval.point (118343/300000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((51361263/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell14Weight33First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (118343/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (118343/300000 : ℝ)
  have h2 : (⟨(118343/300000:ℚ), (118343/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (118343/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(62806438320671/10000000000000:ℚ), (122540482167699/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62806438320671,62952876329151)) (right:=powerIntervalFromScaled (221/100:ℚ) (122152403239617,122540482167699)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(62806438320671/10000000000000:ℚ), (122540482167701/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14520848539739/2000000000000:ℚ), (71073479657267/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(528965527809/10000000000000:ℚ), (530937358877/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (118343/300000:ℚ) (528965527809,530937358877)) (right:=powerIntervalFromScaled (118343/300000:ℚ) (528965527809,530937358877)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1099190366787/5000000000000:ℚ), (2208699412929/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(35197771642883/5000000000000:ℚ), (874678616131/62500000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (35197771642883/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight33Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((118343/300000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (118343/300000 : ℝ)
  have h0 : (⟨(118343/300000:ℚ), (118343/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (118343/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(528965527809/10000000000000:ℚ), (530937358877/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (118343/300000:ℚ) (528965527809,530937358877)) (right:=powerIntervalFromScaled (118343/300000:ℚ) (528965527809,530937358877)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(528965527809/10000000000000:ℚ), (530937358879/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(611484150147/10000000000000:ℚ), (6158873363/100000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(62806438320671/10000000000000:ℚ), (62952876329151/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62806438320671,62952876329151)) (right:=powerIntervalFromScaled (179/100:ℚ) (62806438320671,62952876329151)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(65255889415177/2500000000000:ℚ), (261883965529269/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-130636240689561/5000000000000:ℚ), (-32550958790551/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-32550958790551/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell14Weight33Data : MinorBoxPowers := ⟨⟨(528965527809,530937358877),(528965527809,530937358877)⟩,⟨(62806438320671,62952876329151),(62806438320671,62952876329151)⟩,⟨(0,2),(0,2)⟩,⟨(6678735538929,6688038268431),(6678735538929,6688038268431)⟩,⟨(223504331916573,223669863643706),(224386539009704,224552934912804)⟩⟩

private theorem minor310Cell14Weight33 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (118343/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (118343/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(299235287/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (118343/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight33First p hp y hy)
  have boundY : minorWeight p (118343/300000 : ℝ) y (0 : ℝ)≤minorWeight p (118343/300000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (118343/300000 : ℝ) y,minorWeight_swap p (118343/300000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(118343/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell14Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (118343/300000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell14Weight33Data.range (RatInterval.point (118343/300000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((299235287/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell14Weight34Corner0 : MinorBoxPowers := ⟨⟨(5552949797480,5557086217071),(5552949797480,5557086217071)⟩,⟨(5552949797480,5557086217071),(5552949797480,5557086217071)⟩,⟨(35914161509429,35972406317075),(35914161509429,35972406317075)⟩,⟨(6492846806250,6502523516000),(6492846806250,6502523516000)⟩,⟨(135378248596128,135462327603137),(135700751347482,135785107640465)⟩⟩
private theorem minor310Cell14Weight34Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (51243709/1250000000 : ℝ)≤minorWeight p (249043/300000 : ℝ) (249043/300000 : ℝ) (449843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (249043/300000:ℚ))
    (RatInterval.point_contains (249043/300000:ℚ)) (RatInterval.point_contains (449843/300000:ℚ))
  have h0 : (((51243709/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight34Corner0.range
    (RatInterval.point (249043/300000:ℚ)) (RatInterval.point (249043/300000:ℚ))
    (RatInterval.point (449843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight34Corner1 : MinorBoxPowers := ⟨⟨(5552949797480,5557086217071),(5552949797480,5557086217071)⟩,⟨(35914161509429,35972406317075),(35914161509429,35972406317075)⟩,⟨(35914161509429,35972406317075),(35914161509429,35972406317075)⟩,⟨(12880338391157,12891624410040),(12880338391157,12891624410040)⟩,⟨(313113243704937,313370315896864),(313935219137209,314193162477850)⟩⟩
private theorem minor310Cell14Weight34Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (51243709/1250000000 : ℝ)≤minorWeight p (249043/300000 : ℝ) (449843/300000 : ℝ) (449843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (249043/300000:ℚ))
    (RatInterval.point_contains (449843/300000:ℚ)) (RatInterval.point_contains (449843/300000:ℚ))
  have h0 : (((51243709/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight34Corner1.range
    (RatInterval.point (249043/300000:ℚ)) (RatInterval.point (449843/300000:ℚ))
    (RatInterval.point (449843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight34Corner2 : MinorBoxPowers := ⟨⟨(35914161509429,35972406317075),(35914161509429,35972406317075)⟩,⟨(5552949797480,5557086217071),(5552949797480,5557086217071)⟩,⟨(35914161509429,35972406317075),(35914161509429,35972406317075)⟩,⟨(12880338391157,12891624410040),(12880338391157,12891624410040)⟩,⟨(313113243704937,313370315896864),(313935219137209,314193162477850)⟩⟩
private theorem minor310Cell14Weight34Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (51243709/1250000000 : ℝ)≤minorWeight p (449843/300000 : ℝ) (249043/300000 : ℝ) (449843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (449843/300000:ℚ))
    (RatInterval.point_contains (249043/300000:ℚ)) (RatInterval.point_contains (449843/300000:ℚ))
  have h0 : (((51243709/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight34Corner2.range
    (RatInterval.point (449843/300000:ℚ)) (RatInterval.point (249043/300000:ℚ))
    (RatInterval.point (449843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight34Corner3 : MinorBoxPowers := ⟨⟨(35914161509429,35972406317075),(35914161509429,35972406317075)⟩,⟨(35914161509429,35972406317075),(35914161509429,35972406317075)⟩,⟨(35914161509429,35972406317075),(35914161509429,35972406317075)⟩,⟨(25513651225182,25596473301894),(25513651225182,25596473301894)⟩,⟨(546581785893130,547103168252740),(548074608427669,548597771342546)⟩⟩
private theorem minor310Cell14Weight34Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (51243709/1250000000 : ℝ)≤minorWeight p (449843/300000 : ℝ) (449843/300000 : ℝ) (449843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (449843/300000:ℚ))
    (RatInterval.point_contains (449843/300000:ℚ)) (RatInterval.point_contains (449843/300000:ℚ))
  have h0 : (((51243709/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight34Corner3.range
    (RatInterval.point (449843/300000:ℚ)) (RatInterval.point (449843/300000:ℚ))
    (RatInterval.point (449843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight34 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(249043/300000:ℚ), (449843/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(249043/300000:ℚ), (449843/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(249043/300000:ℚ), (449843/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (51243709/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(249043/300000:ℚ), (449843/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight34Corner0Sound p hp) (minor310Cell14Weight34Corner1Sound p hp) (minor310Cell14Weight34Corner2Sound p hp) (minor310Cell14Weight34Corner3Sound p hp)


private def minor310Cell14Weight35Corner0 : MinorBoxPowers := ⟨⟨(3150739217460,3155348839275),(3150739217460,3155348839275)⟩,⟨(6676751981745,6680166901621),(6676751981745,6680166901621)⟩,⟨(14299869678359,14306353489577),(14299869678359,14306353489577)⟩,⟨(5642516367947,5653661698740),(5642516367947,5653661698740)⟩,⟨(44037109995681,44052669283471),(44081689718093,44097275389143)⟩⟩
private theorem minor310Cell14Weight35Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (106620903/1000000000 : ℝ)≤minorWeight p (208157/300000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (208157/300000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((106620903/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight35Corner0.range
    (RatInterval.point (208157/300000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight35Corner1 : MinorBoxPowers := ⟨⟨(3150739217460,3155348839275),(3150739217460,3155348839275)⟩,⟨(14299869678359,14306353489577),(14299869678359,14306353489577)⟩,⟨(14299869678359,14306353489577),(14299869678359,14306353489577)⟩,⟨(7463900377914,7471432599852),(7463900377914,7471432599852)⟩,⟨(69906502503006,69938903429080),(69971653530438,70004100192920)⟩⟩
private theorem minor310Cell14Weight35Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (106620903/1000000000 : ℝ)≤minorWeight p (208157/300000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (208157/300000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((106620903/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight35Corner1.range
    (RatInterval.point (208157/300000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight35Corner2 : MinorBoxPowers := ⟨⟨(9276776525363,9277658107194),(9276776525363,9277658107194)⟩,⟨(6676751981745,6680166901621),(6676751981745,6680166901621)⟩,⟨(14299869678359,14306353489577),(14299869678359,14306353489577)⟩,⟨(8387484770010,8392572147701),(8387484770010,8392572147701)⟩,⟨(64448345571617,64476967633485),(64487003885095,64515652334387)⟩⟩
private theorem minor310Cell14Weight35Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (106620903/1000000000 : ℝ)≤minorWeight p (292957/300000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (292957/300000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((106620903/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight35Corner2.range
    (RatInterval.point (292957/300000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight35Corner3 : MinorBoxPowers := ⟨⟨(9276776525363,9277658107194),(9276776525363,9277658107194)⟩,⟨(14299869678359,14306353489577),(14299869678359,14306353489577)⟩,⟨(14299869678359,14306353489577),(14299869678359,14306353489577)⟩,⟨(11090960245271,11094934717471),(11090960245271,11094934717471)⟩,⟨(94076160101425,94126423627702),(94134064250898,94184372524409)⟩⟩
private theorem minor310Cell14Weight35Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (106620903/1000000000 : ℝ)≤minorWeight p (292957/300000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (292957/300000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((106620903/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight35Corner3.range
    (RatInterval.point (292957/300000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight35 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(208157/300000:ℚ), (292957/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (106620903/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight35Corner0Sound p hp) (minor310Cell14Weight35Corner1Sound p hp) (minor310Cell14Weight35Corner2Sound p hp) (minor310Cell14Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell14Weight36Corner0 : MinorBoxPowers := ⟨⟨(6676751981745,6680166901621),(6676751981745,6680166901621)⟩,⟨(6676751981745,6680166901621),(6676751981745,6680166901621)⟩,⟨(9276776525363,9277658107194),(9276776525363,9277658107194)⟩,⟨(7433610462777,7441216459221),(7433610462777,7441216459221)⟩,⟨(39536112339593,39549065196394),(39558790618270,39571756312390)⟩⟩
private theorem minor310Cell14Weight36Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1379790719/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (292957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (292957/300000:ℚ))
  have h0 : (((1379790719/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (292957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight36Corner1 : MinorBoxPowers := ⟨⟨(6676751981745,6680166901621),(6676751981745,6680166901621)⟩,⟨(14299869678359,14306353489577),(14299869678359,14306353489577)⟩,⟨(9276776525363,9277658107194),(9276776525363,9277658107194)⟩,⟨(9833153211138,9833723734899),(9833153211138,9833723734899)⟩,⟨(64448345571617,64476967633485),(64487003885095,64515652334387)⟩⟩
private theorem minor310Cell14Weight36Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1379790719/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (292957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (292957/300000:ℚ))
  have h0 : (((1379790719/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (292957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight36Corner2 : MinorBoxPowers := ⟨⟨(14299869678359,14306353489577),(14299869678359,14306353489577)⟩,⟨(6676751981745,6680166901621),(6676751981745,6680166901621)⟩,⟨(9276776525363,9277658107194),(9276776525363,9277658107194)⟩,⟨(9833153211138,9833723734899),(9833153211138,9833723734899)⟩,⟨(64448345571617,64476967633485),(64487003885095,64515652334387)⟩⟩
private theorem minor310Cell14Weight36Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1379790719/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (292957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (292957/300000:ℚ))
  have h0 : (((1379790719/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (292957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight36Corner3 : MinorBoxPowers := ⟨⟨(14299869678359,14306353489577),(14299869678359,14306353489577)⟩,⟨(14299869678359,14306353489577),(14299869678359,14306353489577)⟩,⟨(9276776525363,9277658107194),(9276776525363,9277658107194)⟩,⟨(12995472316150,13007259737098),(12995472316150,13007259737098)⟩,⟨(94076160101425,94126423627702),(94134064250898,94184372524409)⟩⟩
private theorem minor310Cell14Weight36Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1379790719/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (292957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (292957/300000:ℚ))
  have h0 : (((1379790719/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (292957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight36 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(208157/300000:ℚ), (292957/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1379790719/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(208157/300000:ℚ), (292957/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight36Corner0Sound p hp) (minor310Cell14Weight36Corner1Sound p hp) (minor310Cell14Weight36Corner2Sound p hp) (minor310Cell14Weight36Corner3Sound p hp)


private theorem minor310Cell14Weight37First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (127843/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (127843/300000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (127843/300000 : ℝ)
  have h2 : (⟨(127843/300000:ℚ), (127843/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (127843/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (677450838939/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (127843/300000:ℚ) (675143370839,677450838939)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(3721499774099/625000000000:ℚ), (5967879290643/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59543996385584,59678792906430)) (right:=powerIntervalFromScaled (44/25:ℚ) (59543996385584,59678792906430)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3721499774099/625000000000:ℚ), (60356243745369/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(13766571964347/2000000000000:ℚ), (70013242744629/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(675143370839/10000000000000:ℚ), (677450838939/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (127843/300000:ℚ) (675143370839,677450838939)) (right:=powerIntervalFromScaled (127843/300000:ℚ) (675143370839,677450838939)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1402947924603/5000000000000:ℚ), (2818195489987/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(16503666082937/2500000000000:ℚ), (67207346895423/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (16503666082937/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight37Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((127843/300000 : ℝ)^p+(44/25 : ℝ)^p) (127843/300000 : ℝ) := by
  let v0 : ℝ := (127843/300000 : ℝ)
  have h0 : (⟨(127843/300000:ℚ), (127843/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (127843/300000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(675143370839/10000000000000:ℚ), (677450838939/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (127843/300000:ℚ) (675143370839,677450838939)) (right:=powerIntervalFromScaled (127843/300000:ℚ) (675143370839,677450838939)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(3721499774099/625000000000:ℚ), (5967879290643/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59543996385584,59678792906430)) (right:=powerIntervalFromScaled (44/25:ℚ) (59543996385584,59678792906430)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(60219139756423/10000000000000:ℚ), (60356243745369/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8701665694803/1250000000000:ℚ), (70013242744629/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1402947924603/5000000000000:ℚ), (2818195489987/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(66795130068437/10000000000000:ℚ), (67207346895423/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (66795130068437/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell14Weight37Data : MinorBoxPowers := ⟨⟨(675143370839,677450838939),(675143370839,677450838939)⟩,⟨(675143370839,677450838939),(675143370839,677450838939)⟩,⟨(59543996385584,59678792906430),(59543996385584,59678792906430)⟩,⟨(1382194692103,1391658816385),(1382194692103,1391658816385)⟩,⟨(209196615137240,209348249948289),(210003361600813,210155773930331)⟩⟩

private theorem minor310Cell14Weight37 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (127843/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (127843/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(13304793/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (127843/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (127843/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight37First p hp y hy)
  have boundY : minorWeight p (127843/300000 : ℝ) y (44/25 : ℝ)≤minorWeight p (127843/300000 : ℝ) (127843/300000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (127843/300000 : ℝ) y,minorWeight_swap p (127843/300000 : ℝ) (127843/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(127843/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell14Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (127843/300000:ℚ)) (RatInterval.point_contains (127843/300000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell14Weight37Data.range (RatInterval.point (127843/300000:ℚ)) (RatInterval.point (127843/300000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((13304793/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell14Weight38First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (127843/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (127843/300000 : ℝ)
  have h2 : (⟨(127843/300000:ℚ), (127843/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (127843/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(3721499774099/625000000000:ℚ), (127874437972941/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59543996385584,59678792906430)) (right:=powerIntervalFromScaled (56/25:ℚ) (127462592025381,127874437972941)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3721499774099/625000000000:ℚ), (127874437972943/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(13766571964347/2000000000000:ℚ), (74167174024307/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(675143370839/10000000000000:ℚ), (677450838939/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (127843/300000:ℚ) (675143370839,677450838939)) (right:=powerIntervalFromScaled (127843/300000:ℚ) (675143370839,677450838939)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1402947924603/5000000000000:ℚ), (2818195489987/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(16503666082937/2500000000000:ℚ), (9095528262463/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (16503666082937/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight38Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((127843/300000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (127843/300000 : ℝ)
  have h0 : (⟨(127843/300000:ℚ), (127843/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (127843/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(675143370839/10000000000000:ℚ), (677450838939/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (127843/300000:ℚ) (675143370839,677450838939)) (right:=powerIntervalFromScaled (127843/300000:ℚ) (675143370839,677450838939)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(675143370839/10000000000000:ℚ), (677450838941/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(780465736689/10000000000000:ℚ), (196460743293/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(3721499774099/625000000000:ℚ), (5967879290643/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59543996385584,59678792906430)) (right:=powerIntervalFromScaled (44/25:ℚ) (59543996385584,59678792906430)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(247464848978487/10000000000000:ℚ), (248263778490749/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-12374165637703/500000000000:ℚ), (-49335801201063/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-49335801201063/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell14Weight38Data : MinorBoxPowers := ⟨⟨(675143370839,677450838939),(675143370839,677450838939)⟩,⟨(59543996385584,59678792906430),(59543996385584,59678792906430)⟩,⟨(0,2),(0,2)⟩,⟨(7162741947594,7170988592434),(7162741947594,7170988592434)⟩,⟨(205307547893301,205455444998862),(206094918246015,206243570669642)⟩⟩

private theorem minor310Cell14Weight38 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (127843/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (127843/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(1091501/31250000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (127843/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight38First p hp y hy)
  have boundY : minorWeight p (127843/300000 : ℝ) y (0 : ℝ)≤minorWeight p (127843/300000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (127843/300000 : ℝ) y,minorWeight_swap p (127843/300000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(127843/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell14Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (127843/300000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell14Weight38Data.range (RatInterval.point (127843/300000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((1091501/31250000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell14Weight39Corner0 : MinorBoxPowers := ⟨⟨(4625113252297,4629629825669),(4625113252297,4629629825669)⟩,⟨(4625113252297,4629629825669),(4625113252297,4629629825669)⟩,⟨(39561451548569,39630469453496),(39561451548569,39630469453496)⟩,⟨(5677282109754,5688375624593),(5677282109754,5688375624593)⟩,⟨(144173041712654,144264746639217),(144561279007948,144653323581103)⟩⟩
private theorem minor310Cell14Weight39Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (173830051/5000000000 : ℝ)≤minorWeight p (235043/300000 : ℝ) (235043/300000 : ℝ) (463843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (235043/300000:ℚ))
    (RatInterval.point_contains (235043/300000:ℚ)) (RatInterval.point_contains (463843/300000:ℚ))
  have h0 : (((173830051/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight39Corner0.range
    (RatInterval.point (235043/300000:ℚ)) (RatInterval.point (235043/300000:ℚ))
    (RatInterval.point (463843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight39Corner1 : MinorBoxPowers := ⟨⟨(4625113252297,4629629825669),(4625113252297,4629629825669)⟩,⟨(39561451548569,39630469453496),(39561451548569,39630469453496)⟩,⟨(39561451548569,39630469453496),(39561451548569,39630469453496)⟩,⟨(12481501892193,12491078859449),(12481501892193,12491078859449)⟩,⟨(357683017184645,357988034678155),(358708366225030,359014502988515)⟩⟩
private theorem minor310Cell14Weight39Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (173830051/5000000000 : ℝ)≤minorWeight p (235043/300000 : ℝ) (463843/300000 : ℝ) (463843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (235043/300000:ℚ))
    (RatInterval.point_contains (463843/300000:ℚ)) (RatInterval.point_contains (463843/300000:ℚ))
  have h0 : (((173830051/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight39Corner1.range
    (RatInterval.point (235043/300000:ℚ)) (RatInterval.point (463843/300000:ℚ))
    (RatInterval.point (463843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight39Corner2 : MinorBoxPowers := ⟨⟨(39561451548569,39630469453496),(39561451548569,39630469453496)⟩,⟨(4625113252297,4629629825669),(4625113252297,4629629825669)⟩,⟨(39561451548569,39630469453496),(39561451548569,39630469453496)⟩,⟨(12481501892193,12491078859449),(12481501892193,12491078859449)⟩,⟨(357683017184645,357988034678155),(358708366225030,359014502988515)⟩⟩
private theorem minor310Cell14Weight39Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (173830051/5000000000 : ℝ)≤minorWeight p (463843/300000 : ℝ) (235043/300000 : ℝ) (463843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (463843/300000:ℚ))
    (RatInterval.point_contains (235043/300000:ℚ)) (RatInterval.point_contains (463843/300000:ℚ))
  have h0 : (((173830051/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight39Corner2.range
    (RatInterval.point (463843/300000:ℚ)) (RatInterval.point (235043/300000:ℚ))
    (RatInterval.point (463843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight39Corner3 : MinorBoxPowers := ⟨⟨(39561451548569,39630469453496),(39561451548569,39630469453496)⟩,⟨(39561451548569,39630469453496),(39561451548569,39630469453496)⟩,⟨(39561451548569,39630469453496),(39561451548569,39630469453496)⟩,⟨(27387060870481,27482701767600),(27387060870481,27482701767600)⟩,⟨(643217850329412,643856390952089),(645107700543837,645748568725058)⟩⟩
private theorem minor310Cell14Weight39Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (173830051/5000000000 : ℝ)≤minorWeight p (463843/300000 : ℝ) (463843/300000 : ℝ) (463843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (463843/300000:ℚ))
    (RatInterval.point_contains (463843/300000:ℚ)) (RatInterval.point_contains (463843/300000:ℚ))
  have h0 : (((173830051/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight39Corner3.range
    (RatInterval.point (463843/300000:ℚ)) (RatInterval.point (463843/300000:ℚ))
    (RatInterval.point (463843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight39 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(235043/300000:ℚ), (463843/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(235043/300000:ℚ), (463843/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(235043/300000:ℚ), (463843/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (173830051/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(235043/300000:ℚ), (463843/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight39Corner0Sound p hp) (minor310Cell14Weight39Corner1Sound p hp) (minor310Cell14Weight39Corner2Sound p hp) (minor310Cell14Weight39Corner3Sound p hp)


private def minor310Cell14Weight40Corner0 : MinorBoxPowers := ⟨⟨(2917731302665,2922284217504),(2917731302665,2922284217504)⟩,⟨(6323694772978,6327364232077),(6323694772978,6327364232077)⟩,⟨(14913065968681,14920621806463),(14913065968681,14920621806463)⟩,⟨(5377283164504,5388799189842),(5377283164504,5388799189842)⟩,⟨(44120490648613,44136099291657),(44169010354391,44184647734851)⟩⟩
private theorem minor310Cell14Weight40Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (199878651/2000000000 : ℝ)≤minorWeight p (67719/100000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (67719/100000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((199878651/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight40Corner0.range
    (RatInterval.point (67719/100000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight40Corner1 : MinorBoxPowers := ⟨⟨(2917731302665,2922284217504),(2917731302665,2922284217504)⟩,⟨(14913065968681,14920621806463),(14913065968681,14920621806463)⟩,⟨(14913065968681,14920621806463),(14913065968681,14920621806463)⟩,⟨(7369184356191,7376945855613),(7369184356191,7376945855613)⟩,⟨(73627054755217,73662090319287),(73701494103223,73736582845321)⟩⟩
private theorem minor310Cell14Weight40Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (199878651/2000000000 : ℝ)≤minorWeight p (67719/100000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (67719/100000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((199878651/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight40Corner1.range
    (RatInterval.point (67719/100000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight40Corner2 : MinorBoxPowers := ⟨⟨(9786382557048,9786650053619),(9786382557048,9786650053619)⟩,⟨(6323694772978,6327364232077),(6323694772978,6327364232077)⟩,⟨(14913065968681,14920621806463),(14913065968681,14920621806463)⟩,⟨(8384867360895,8389962180631),(8384867360895,8389962180631)⟩,⟨(67232245787723,67262782023049),(67274172754295,67304738031082)⟩⟩
private theorem minor310Cell14Weight40Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (199878651/2000000000 : ℝ)≤minorWeight p (99319/100000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (99319/100000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((199878651/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight40Corner2.range
    (RatInterval.point (99319/100000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight40Corner3 : MinorBoxPowers := ⟨⟨(9786382557048,9786650053619),(9786382557048,9786650053619)⟩,⟨(14913065968681,14920621806463),(14913065968681,14920621806463)⟩,⟨(14913065968681,14920621806463),(14913065968681,14920621806463)⟩,⟨(11485359642609,11490864716319),(11485359642609,11490864716319)⟩,⟨(101446617018049,101502642877112),(101512917513535,101568995801295)⟩⟩
private theorem minor310Cell14Weight40Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (199878651/2000000000 : ℝ)≤minorWeight p (99319/100000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (99319/100000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((199878651/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight40Corner3.range
    (RatInterval.point (99319/100000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight40 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(67719/100000:ℚ), (99319/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (199878651/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight40Corner0Sound p hp) (minor310Cell14Weight40Corner1Sound p hp) (minor310Cell14Weight40Corner2Sound p hp) (minor310Cell14Weight40Corner3Sound p hp)


private def minor310Cell14Weight41Corner0 : MinorBoxPowers := ⟨⟨(6323694772978,6327364232077),(6323694772978,6327364232077)⟩,⟨(6323694772978,6327364232077),(6323694772978,6327364232077)⟩,⟨(9786382557048,9786650053619),(9786382557048,9786650053619)⟩,⟨(7142946039585,7151238139043),(7142946039585,7151238139043)⟩,⟨(38959989675426,38972617456039),(38982226250496,38994866540562)⟩⟩
private theorem minor310Cell14Weight41Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1319438867/10000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (99319/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (99319/100000:ℚ))
  have h0 : (((1319438867/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (99319/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight41Corner1 : MinorBoxPowers := ⟨⟨(6323694772978,6327364232077),(6323694772978,6327364232077)⟩,⟨(14913065968681,14920621806463),(14913065968681,14920621806463)⟩,⟨(9786382557048,9786650053619),(9786382557048,9786650053619)⟩,⟨(9788899822030,9789620042207),(9788899822030,9789620042207)⟩,⟨(67232245787723,67262782023049),(67274172754295,67304738031082)⟩⟩
private theorem minor310Cell14Weight41Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1319438867/10000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (99319/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (99319/100000:ℚ))
  have h0 : (((1319438867/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (99319/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight41Corner2 : MinorBoxPowers := ⟨⟨(14913065968681,14920621806463),(14913065968681,14920621806463)⟩,⟨(6323694772978,6327364232077),(6323694772978,6327364232077)⟩,⟨(9786382557048,9786650053619),(9786382557048,9786650053619)⟩,⟨(9788899822030,9789620042207),(9788899822030,9789620042207)⟩,⟨(67232245787723,67262782023049),(67274172754295,67304738031082)⟩⟩
private theorem minor310Cell14Weight41Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1319438867/10000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (99319/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (99319/100000:ℚ))
  have h0 : (((1319438867/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (99319/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight41Corner3 : MinorBoxPowers := ⟨⟨(14913065968681,14920621806463),(14913065968681,14920621806463)⟩,⟨(14913065968681,14920621806463),(14913065968681,14920621806463)⟩,⟨(9786382557048,9786650053619),(9786382557048,9786650053619)⟩,⟨(13401408078909,13414991404771),(13401408078909,13414991404771)⟩,⟨(101446617018049,101502642877112),(101512917513535,101568995801295)⟩⟩
private theorem minor310Cell14Weight41Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1319438867/10000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (99319/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (99319/100000:ℚ))
  have h0 : (((1319438867/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (99319/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight41 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(67719/100000:ℚ), (99319/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1319438867/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(67719/100000:ℚ), (99319/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight41Corner0Sound p hp) (minor310Cell14Weight41Corner1Sound p hp) (minor310Cell14Weight41Corner2Sound p hp) (minor310Cell14Weight41Corner3Sound p hp)


private theorem minor310Cell14Weight42First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (45781/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (45781/100000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (45781/100000 : ℝ)
  have h2 : (⟨(45781/100000:ℚ), (45781/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45781/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (424710239389/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (45781/100000:ℚ) (846770010186,849420478778)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(35249545269/6250000000:ℚ), (1413076566989/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56399272430400,56523062679560)) (right:=powerIntervalFromScaled (173/100:ℚ) (56399272430400,56523062679560)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(35249545269/6250000000:ℚ), (28686241579169/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(32598779464771/5000000000000:ℚ), (66552080463673/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(423385005093/5000000000000:ℚ), (424710239389/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45781/100000:ℚ) (846770010186,849420478778)) (right:=powerIntervalFromScaled (45781/100000:ℚ) (846770010186,849420478778)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3519176162333/10000000000000:ℚ), (3533589191717/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(2466558789513/400000000000:ℚ), (3151645215067/500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (2466558789513/400000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight42Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((45781/100000 : ℝ)^p+(173/100 : ℝ)^p) (45781/100000 : ℝ) := by
  let v0 : ℝ := (45781/100000 : ℝ)
  have h0 : (⟨(45781/100000:ℚ), (45781/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45781/100000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(423385005093/5000000000000:ℚ), (424710239389/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45781/100000:ℚ) (846770010186,849420478778)) (right:=powerIntervalFromScaled (45781/100000:ℚ) (846770010186,849420478778)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(35249545269/6250000000:ℚ), (1413076566989/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56399272430400,56523062679560)) (right:=powerIntervalFromScaled (173/100:ℚ) (56399272430400,56523062679560)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(28623021220293/5000000000000:ℚ), (28686241579169/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(66176425061317/10000000000000:ℚ), (66552080463673/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(3519176162333/10000000000000:ℚ), (3533589191717/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(78303544837/12500000000:ℚ), (3151645215067/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (78303544837/12500000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell14Weight42Data : MinorBoxPowers := ⟨⟨(846770010186,849420478778),(846770010186,849420478778)⟩,⟨(846770010186,849420478778),(846770010186,849420478778)⟩,⟨(56399272430400,56523062679560),(56399272430400,56523062679560)⟩,⟨(1632261877455,1642496131335),(1632261877455,1642496131335)⟩,⟨(193253532188001,193389957584197),(193976888273943,194113997132414)⟩⟩

private theorem minor310Cell14Weight42 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (45781/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (45781/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(84991779/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (45781/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (45781/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight42First p hp y hy)
  have boundY : minorWeight p (45781/100000 : ℝ) y (173/100 : ℝ)≤minorWeight p (45781/100000 : ℝ) (45781/100000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (45781/100000 : ℝ) y,minorWeight_swap p (45781/100000 : ℝ) (45781/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(45781/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell14Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (45781/100000:ℚ)) (RatInterval.point_contains (45781/100000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell14Weight42Data.range (RatInterval.point (45781/100000:ℚ)) (RatInterval.point (45781/100000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((84991779/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell14Weight43First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (45781/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (45781/100000 : ℝ)
  have h2 : (⟨(45781/100000:ℚ), (45781/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45781/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(35249545269/6250000000:ℚ), (33341237672799/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56399272430400,56523062679560)) (right:=powerIntervalFromScaled (227/100:ℚ) (132928347332449,133364950691196)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(35249545269/6250000000:ℚ), (66682475345599/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(32598779464771/5000000000000:ℚ), (15470334280179/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(423385005093/5000000000000:ℚ), (424710239389/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45781/100000:ℚ) (846770010186,849420478778)) (right:=powerIntervalFromScaled (45781/100000:ℚ) (846770010186,849420478778)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3519176162333/10000000000000:ℚ), (3533589191717/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(2466558789513/400000000000:ℚ), (151184166639457/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (2466558789513/400000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight43Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((45781/100000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (45781/100000 : ℝ)
  have h0 : (⟨(45781/100000:ℚ), (45781/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45781/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(423385005093/5000000000000:ℚ), (424710239389/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45781/100000:ℚ) (846770010186,849420478778)) (right:=powerIntervalFromScaled (45781/100000:ℚ) (846770010186,849420478778)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(423385005093/5000000000000:ℚ), (42471023939/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(39154645271/400000000000:ℚ), (197065551077/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(35249545269/6250000000:ℚ), (1413076566989/250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56399272430400,56523062679560)) (right:=powerIntervalFromScaled (173/100:ℚ) (56399272430400,56523062679560)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(117197688110371/5000000000000:ℚ), (23513594074697/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-46831414923039/2000000000000:ℚ), (-233410048465357/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-233410048465357/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell14Weight43Data : MinorBoxPowers := ⟨⟨(846770010186,849420478778),(846770010186,849420478778)⟩,⟨(56399272430400,56523062679560),(56399272430400,56523062679560)⟩,⟨(0,2),(0,2)⟩,⟨(7630067823142,7637187848368),(7630067823142,7637187848368)⟩,⟨(188535938326825,188667922259939),(189237368027074,189370010568631)⟩⟩

private theorem minor310Cell14Weight43 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (45781/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (45781/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(3240629/80000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (45781/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight43First p hp y hy)
  have boundY : minorWeight p (45781/100000 : ℝ) y (0 : ℝ)≤minorWeight p (45781/100000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (45781/100000 : ℝ) y,minorWeight_swap p (45781/100000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(45781/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell14Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (45781/100000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell14Weight43Data.range (RatInterval.point (45781/100000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((3240629/80000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell14Weight44Corner0 : MinorBoxPowers := ⟨⟨(3809284558932,3813941209200),(3809284558932,3813941209200)⟩,⟨(3809284558932,3813941209200),(3809284558932,3813941209200)⟩,⟨(43453974057702,43534960689409),(43453974057702,43534960689409)⟩,⟨(4923396205899,4935440749770),(4923396205899,4935440749770)⟩,⟨(155589742509207,155691536664169),(156053044457495,156155252365567)⟩⟩
private theorem minor310Cell14Weight44Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (29289339/1000000000 : ℝ)≤minorWeight p (73681/100000 : ℝ) (73681/100000 : ℝ) (159281/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (73681/100000:ℚ))
    (RatInterval.point_contains (73681/100000:ℚ)) (RatInterval.point_contains (159281/100000:ℚ))
  have h0 : (((29289339/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight44Corner0.range
    (RatInterval.point (73681/100000:ℚ)) (RatInterval.point (73681/100000:ℚ))
    (RatInterval.point (159281/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight44Corner1 : MinorBoxPowers := ⟨⟨(3809284558932,3813941209200),(3809284558932,3813941209200)⟩,⟨(43453974057702,43534960689409),(43453974057702,43534960689409)⟩,⟨(43453974057702,43534960689409),(43453974057702,43534960689409)⟩,⟨(12032739780769,12040446788563),(12032739780769,12040446788563)⟩,⟨(409193835342721,409555909572609),(410459695317785,410823192022558)⟩⟩
private theorem minor310Cell14Weight44Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (29289339/1000000000 : ℝ)≤minorWeight p (73681/100000 : ℝ) (159281/100000 : ℝ) (159281/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (73681/100000:ℚ))
    (RatInterval.point_contains (159281/100000:ℚ)) (RatInterval.point_contains (159281/100000:ℚ))
  have h0 : (((29289339/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight44Corner1.range
    (RatInterval.point (73681/100000:ℚ)) (RatInterval.point (159281/100000:ℚ))
    (RatInterval.point (159281/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight44Corner2 : MinorBoxPowers := ⟨⟨(43453974057702,43534960689409),(43453974057702,43534960689409)⟩,⟨(3809284558932,3813941209200),(3809284558932,3813941209200)⟩,⟨(43453974057702,43534960689409),(43453974057702,43534960689409)⟩,⟨(12032739780769,12040446788563),(12032739780769,12040446788563)⟩,⟨(409193835342721,409555909572609),(410459695317785,410823192022558)⟩⟩
private theorem minor310Cell14Weight44Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (29289339/1000000000 : ℝ)≤minorWeight p (159281/100000 : ℝ) (73681/100000 : ℝ) (159281/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (159281/100000:ℚ))
    (RatInterval.point_contains (73681/100000:ℚ)) (RatInterval.point_contains (159281/100000:ℚ))
  have h0 : (((29289339/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight44Corner2.range
    (RatInterval.point (159281/100000:ℚ)) (RatInterval.point (73681/100000:ℚ))
    (RatInterval.point (159281/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight44Corner3 : MinorBoxPowers := ⟨⟨(43453974057702,43534960689409),(43453974057702,43534960689409)⟩,⟨(43453974057702,43534960689409),(43453974057702,43534960689409)⟩,⟨(43453974057702,43534960689409),(43453974057702,43534960689409)⟩,⟨(29336149286872,29445600720587),(29336149286872,29445600720587)⟩,⟨(753283461525720,754059650148035),(755647963435950,756427153371767)⟩⟩
private theorem minor310Cell14Weight44Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (29289339/1000000000 : ℝ)≤minorWeight p (159281/100000 : ℝ) (159281/100000 : ℝ) (159281/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (159281/100000:ℚ))
    (RatInterval.point_contains (159281/100000:ℚ)) (RatInterval.point_contains (159281/100000:ℚ))
  have h0 : (((29289339/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight44Corner3.range
    (RatInterval.point (159281/100000:ℚ)) (RatInterval.point (159281/100000:ℚ))
    (RatInterval.point (159281/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight44 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(73681/100000:ℚ), (159281/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(73681/100000:ℚ), (159281/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(73681/100000:ℚ), (159281/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (29289339/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(73681/100000:ℚ), (159281/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight44Corner0Sound p hp) (minor310Cell14Weight44Corner1Sound p hp) (minor310Cell14Weight44Corner2Sound p hp) (minor310Cell14Weight44Corner3Sound p hp)


private def minor310Cell14Weight45Corner0 : MinorBoxPowers := ⟨⟨(2696786701635,2701264090401),(2696786701635,2701264090401)⟩,⟨(5983617246332,5987508315220),(5983617246332,5987508315220)⟩,⟨(15543985560483,15552677820410),(15543985560483,15552677820410)⟩,⟨(5119130770674,5130964331260),(5119130770674,5130964331260)⟩,⟨(44335597301345,44351333445127),(44388165433098,44403932773612)⟩⟩
private theorem minor310Cell14Weight45Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (187030261/2000000000 : ℝ)≤minorWeight p (198157/300000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (198157/300000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((187030261/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight45Corner0.range
    (RatInterval.point (198157/300000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight45Corner1 : MinorBoxPowers := ⟨⟨(2696786701635,2701264090401),(2696786701635,2701264090401)⟩,⟨(15543985560483,15552677820410),(15543985560483,15552677820410)⟩,⟨(15543985560483,15552677820410),(15543985560483,15552677820410)⟩,⟨(7269085296081,7277084550790),(7269085296081,7277084550790)⟩,⟨(77609135622604,77647040656460),(77693682419216,77731648914418)⟩⟩
private theorem minor310Cell14Weight45Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (187030261/2000000000 : ℝ)≤minorWeight p (198157/300000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (198157/300000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((187030261/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight45Corner1.range
    (RatInterval.point (198157/300000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight45Corner2 : MinorBoxPowers := ⟨⟨(10314394296969,10314798976003),(10314394296969,10314798976003)⟩,⟨(5983617246332,5987508315220),(5983617246332,5987508315220)⟩,⟨(15543985560483,15552677820410),(15543985560483,15552677820410)⟩,⟨(8376589798827,8381708135552),(8376589798827,8381708135552)⟩,⟨(70245990677856,70278630085184),(70294223798130,70326897119706)⟩⟩
private theorem minor310Cell14Weight45Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (187030261/2000000000 : ℝ)≤minorWeight p (302957/300000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (302957/300000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((187030261/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight45Corner2.range
    (RatInterval.point (302957/300000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight45Corner3 : MinorBoxPowers := ⟨⟨(10314394296969,10314798976003),(10314394296969,10314798976003)⟩,⟨(15543985560483,15552677820410),(15543985560483,15552677820410)⟩,⟨(15543985560483,15552677820410),(15543985560483,15552677820410)⟩,⟨(11887511751124,11894625956187),(11887511751124,11894625956187)⟩,⟨(109280256144422,109342546372615),(109359298112071,109421652247388)⟩⟩
private theorem minor310Cell14Weight45Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (187030261/2000000000 : ℝ)≤minorWeight p (302957/300000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (302957/300000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((187030261/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight45Corner3.range
    (RatInterval.point (302957/300000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight45 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(198157/300000:ℚ), (302957/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (187030261/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight45Corner0Sound p hp) (minor310Cell14Weight45Corner1Sound p hp) (minor310Cell14Weight45Corner2Sound p hp) (minor310Cell14Weight45Corner3Sound p hp)


private def minor310Cell14Weight46Corner0 : MinorBoxPowers := ⟨⟨(5983617246332,5987508315220),(5983617246332,5987508315220)⟩,⟨(5983617246332,5987508315220),(5983617246332,5987508315220)⟩,⟨(10314394296969,10314798976003),(10314394296969,10314798976003)⟩,⟨(6858859515687,6867782871339),(6858859515687,6867782871339)⟩,⟨(38516296716242,38528675526934),(38540119265450,38552511412882)⟩⟩
private theorem minor310Cell14Weight46Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1262496371/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (302957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (302957/300000:ℚ))
  have h0 : (((1262496371/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (302957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight46Corner1 : MinorBoxPowers := ⟨⟨(5983617246332,5987508315220),(5983617246332,5987508315220)⟩,⟨(15543985560483,15552677820410),(15543985560483,15552677820410)⟩,⟨(10314394296969,10314798976003),(10314394296969,10314798976003)⟩,⟨(9739472790769,9740359395352),(9739472790769,9740359395352)⟩,⟨(70245990677856,70278630085184),(70294223798130,70326897119706)⟩⟩
private theorem minor310Cell14Weight46Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1262496371/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (302957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (302957/300000:ℚ))
  have h0 : (((1262496371/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (302957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight46Corner2 : MinorBoxPowers := ⟨⟨(15543985560483,15552677820410),(15543985560483,15552677820410)⟩,⟨(5983617246332,5987508315220),(5983617246332,5987508315220)⟩,⟨(10314394296969,10314798976003),(10314394296969,10314798976003)⟩,⟨(9739472790769,9740359395352),(9739472790769,9740359395352)⟩,⟨(70245990677856,70278630085184),(70294223798130,70326897119706)⟩⟩
private theorem minor310Cell14Weight46Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1262496371/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (302957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (302957/300000:ℚ))
  have h0 : (((1262496371/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (302957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight46Corner3 : MinorBoxPowers := ⟨⟨(15543985560483,15552677820410),(15543985560483,15552677820410)⟩,⟨(15543985560483,15552677820410),(15543985560483,15552677820410)⟩,⟨(10314394296969,10314798976003),(10314394296969,10314798976003)⟩,⟨(13814443893755,13829898400046),(13814443893755,13829898400046)⟩,⟨(109280256144422,109342546372615),(109359298112071,109421652247388)⟩⟩
private theorem minor310Cell14Weight46Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1262496371/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (302957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (302957/300000:ℚ))
  have h0 : (((1262496371/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (302957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight46 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(198157/300000:ℚ), (302957/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1262496371/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(198157/300000:ℚ), (302957/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight46Corner0Sound p hp) (minor310Cell14Weight46Corner1Sound p hp) (minor310Cell14Weight46Corner2Sound p hp) (minor310Cell14Weight46Corner3Sound p hp)


private theorem minor310Cell14Weight47First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (146843/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (146843/300000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (146843/300000 : ℝ)
  have h2 : (⟨(146843/300000:ℚ), (146843/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (146843/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (524522565673/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (146843/300000:ℚ) (1046051581737,1049045131346)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(53369949992353/10000000000000:ℚ), (53483348707803/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53369949992353,53483348707803)) (right:=powerIntervalFromScaled (17/10:ℚ) (53369949992353,53483348707803)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(53369949992353/10000000000000:ℚ), (54532393839149/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1542391554779/250000000000:ℚ), (63257576853413/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1046051581737/10000000000000:ℚ), (524522565673/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (146843/300000:ℚ) (1046051581737,1049045131346)) (right:=powerIntervalFromScaled (146843/300000:ℚ) (1046051581737,1049045131346)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2173695186849/5000000000000:ℚ), (5455034683/12500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(1433290861119/250000000000:ℚ), (11782037295943/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (1433290861119/250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight47Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((146843/300000 : ℝ)^p+(17/10 : ℝ)^p) (146843/300000 : ℝ) := by
  let v0 : ℝ := (146843/300000 : ℝ)
  have h0 : (⟨(146843/300000:ℚ), (146843/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (146843/300000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1046051581737/10000000000000:ℚ), (524522565673/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (146843/300000:ℚ) (1046051581737,1049045131346)) (right:=powerIntervalFromScaled (146843/300000:ℚ) (1046051581737,1049045131346)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(53369949992353/10000000000000:ℚ), (53483348707803/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53369949992353,53483348707803)) (right:=powerIntervalFromScaled (17/10:ℚ) (53369949992353,53483348707803)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(5441600157409/1000000000000:ℚ), (54532393839149/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(61430564277/9765625000:ℚ), (63257576853413/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2173695186849/5000000000000:ℚ), (5455034683/12500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(1829402189789/312500000000:ℚ), (11782037295943/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1829402189789/312500000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell14Weight47Data : MinorBoxPowers := ⟨⟨(1046051581737,1049045131346),(1046051581737,1049045131346)⟩,⟨(1046051581737,1049045131346),(1046051581737,1049045131346)⟩,⟨(53369949992353,53483348707803),(53369949992353,53483348707803)⟩,⟨(1906242841054,1917168875352),(1906242841054,1917168875352)⟩,⟨(178752336060498,178875199624028),(179400446042465,179523909905061)⟩⟩

private theorem minor310Cell14Weight47 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (146843/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (146843/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(53626401/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (146843/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (146843/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight47First p hp y hy)
  have boundY : minorWeight p (146843/300000 : ℝ) y (17/10 : ℝ)≤minorWeight p (146843/300000 : ℝ) (146843/300000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (146843/300000 : ℝ) y,minorWeight_swap p (146843/300000 : ℝ) (146843/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(146843/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell14Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (146843/300000:ℚ)) (RatInterval.point_contains (146843/300000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell14Weight47Data.range (RatInterval.point (146843/300000:ℚ)) (RatInterval.point (146843/300000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((53626401/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell14Weight48First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (146843/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (146843/300000 : ℝ)
  have h2 : (⟨(146843/300000:ℚ), (146843/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (146843/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(53369949992353/10000000000000:ℚ), (4344201722831/312500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53369949992353,53483348707803)) (right:=powerIntervalFromScaled (23/10:ℚ) (138552080159349,139014455130592)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(53369949992353/10000000000000:ℚ), (69507227565297/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1542391554779/250000000000:ℚ), (16125676795149/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1046051581737/10000000000000:ℚ), (524522565673/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (146843/300000:ℚ) (1046051581737,1049045131346)) (right:=powerIntervalFromScaled (146843/300000:ℚ) (1046051581737,1049045131346)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2173695186849/5000000000000:ℚ), (5455034683/12500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(1433290861119/250000000000:ℚ), (2451709024653/156250000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (1433290861119/250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight48Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((146843/300000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (146843/300000 : ℝ)
  have h0 : (⟨(146843/300000:ℚ), (146843/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (146843/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1046051581737/10000000000000:ℚ), (524522565673/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (146843/300000:ℚ) (1046051581737,1049045131346)) (right:=powerIntervalFromScaled (146843/300000:ℚ) (1046051581737,1049045131346)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1046051581737/10000000000000:ℚ), (262261282837/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1209235628487/10000000000000:ℚ), (304223088091/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(53369949992353/10000000000000:ℚ), (53483348707803/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53369949992353,53483348707803)) (right:=powerIntervalFromScaled (17/10:ℚ) (53369949992353,53483348707803)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(221805512168219/10000000000000:ℚ), (222490730624461/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-110640747497987/5000000000000:ℚ), (-44117723963171/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-44117723963171/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell14Weight48Data : MinorBoxPowers := ⟨⟨(1046051581737,1049045131346),(1046051581737,1049045131346)⟩,⟨(53369949992353,53483348707803),(53369949992353,53483348707803)⟩,⟨(0,2),(0,2)⟩,⟨(8079972108885,8085914372764),(8079972108885,8085914372764)⟩,⟨(173114435422987,173232100860344),(173738125674746,173856364023673)⟩⟩

private theorem minor310Cell14Weight48 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (146843/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (146843/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(467084929/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (146843/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight48First p hp y hy)
  have boundY : minorWeight p (146843/300000 : ℝ) y (0 : ℝ)≤minorWeight p (146843/300000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (146843/300000 : ℝ) y,minorWeight_swap p (146843/300000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(146843/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell14Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (146843/300000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell14Weight48Data.range (RatInterval.point (146843/300000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((467084929/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell14Weight49Corner0 : MinorBoxPowers := ⟨⟨(3097762933861,3102361639489),(3097762933861,3102361639489)⟩,⟨(3097762933861,3102361639489),(3097762933861,3102361639489)⟩,⟨(47600305246020,47694528379486),(47600305246020,47694528379486)⟩,⟨(4229988331253,4242556697775),(4229988331253,4242556697775)⟩,⟨(169806608199728,169921244127228),(170356426119664,170471564546942)⟩⟩
private theorem minor310Cell14Weight49Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (245235241/10000000000 : ℝ)≤minorWeight p (207043/300000 : ℝ) (207043/300000 : ℝ) (491843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (207043/300000:ℚ))
    (RatInterval.point_contains (207043/300000:ℚ)) (RatInterval.point_contains (491843/300000:ℚ))
  have h0 : (((245235241/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight49Corner0.range
    (RatInterval.point (207043/300000:ℚ)) (RatInterval.point (207043/300000:ℚ))
    (RatInterval.point (491843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight49Corner1 : MinorBoxPowers := ⟨⟨(3097762933861,3102361639489),(3097762933861,3102361639489)⟩,⟨(47600305246020,47694528379486),(47600305246020,47694528379486)⟩,⟨(47600305246020,47694528379486),(47600305246020,47694528379486)⟩,⟨(11534880111858,11540580724897),(11534880111858,11540580724897)⟩,⟨(468379229297465,468808764816026),(469928481174984,470359807590648)⟩⟩
private theorem minor310Cell14Weight49Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (245235241/10000000000 : ℝ)≤minorWeight p (207043/300000 : ℝ) (491843/300000 : ℝ) (491843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (207043/300000:ℚ))
    (RatInterval.point_contains (491843/300000:ℚ)) (RatInterval.point_contains (491843/300000:ℚ))
  have h0 : (((245235241/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight49Corner1.range
    (RatInterval.point (207043/300000:ℚ)) (RatInterval.point (491843/300000:ℚ))
    (RatInterval.point (491843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight49Corner2 : MinorBoxPowers := ⟨⟨(47600305246020,47694528379486),(47600305246020,47694528379486)⟩,⟨(3097762933861,3102361639489),(3097762933861,3102361639489)⟩,⟨(47600305246020,47694528379486),(47600305246020,47694528379486)⟩,⟨(11534880111858,11540580724897),(11534880111858,11540580724897)⟩,⟨(468379229297465,468808764816026),(469928481174984,470359807590648)⟩⟩
private theorem minor310Cell14Weight49Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (245235241/10000000000 : ℝ)≤minorWeight p (491843/300000 : ℝ) (207043/300000 : ℝ) (491843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (491843/300000:ℚ))
    (RatInterval.point_contains (207043/300000:ℚ)) (RatInterval.point_contains (491843/300000:ℚ))
  have h0 : (((245235241/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight49Corner2.range
    (RatInterval.point (491843/300000:ℚ)) (RatInterval.point (207043/300000:ℚ))
    (RatInterval.point (491843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight49Corner3 : MinorBoxPowers := ⟨⟨(47600305246020,47694528379486),(47600305246020,47694528379486)⟩,⟨(47600305246020,47694528379486),(47600305246020,47694528379486)⟩,⟨(47600305246020,47694528379486),(47600305246020,47694528379486)⟩,⟨(31361621935369,31485903278684),(31361621935369,31485903278684)⟩,⟨(878168065564623,879105070024615),(881095856053558,882036684048477)⟩⟩
private theorem minor310Cell14Weight49Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (245235241/10000000000 : ℝ)≤minorWeight p (491843/300000 : ℝ) (491843/300000 : ℝ) (491843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (491843/300000:ℚ))
    (RatInterval.point_contains (491843/300000:ℚ)) (RatInterval.point_contains (491843/300000:ℚ))
  have h0 : (((245235241/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight49Corner3.range
    (RatInterval.point (491843/300000:ℚ)) (RatInterval.point (491843/300000:ℚ))
    (RatInterval.point (491843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight49 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(207043/300000:ℚ), (491843/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(207043/300000:ℚ), (491843/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(207043/300000:ℚ), (491843/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (245235241/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(207043/300000:ℚ), (491843/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight49Corner0Sound p hp) (minor310Cell14Weight49Corner1Sound p hp) (minor310Cell14Weight49Corner2Sound p hp) (minor310Cell14Weight49Corner3Sound p hp)


private def minor310Cell14Weight50Corner0 : MinorBoxPowers := ⟨⟨(2487561703056,2491946449108),(2487561703056,2491946449108)⟩,⟨(5656258673712,5660339972115),(5656258673712,5660339972115)⟩,⟨(16192899498949,16202794509852),(16192899498949,16202794509852)⟩,⟨(4868013566886,4880112987977),(4868013566886,4880112987977)⟩,⟨(44682178476389,44698120573106),(44738933316253,44754909200264)⟩⟩
private theorem minor310Cell14Weight50Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (873603811/10000000000 : ℝ)≤minorWeight p (193157/300000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (193157/300000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((873603811/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight50Corner0.range
    (RatInterval.point (193157/300000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight50Corner1 : MinorBoxPowers := ⟨⟨(2487561703056,2491946449108),(2487561703056,2491946449108)⟩,⟨(16192899498949,16202794509852),(16192899498949,16202794509852)⟩,⟨(16192899498949,16202794509852),(16192899498949,16202794509852)⟩,⟨(7163636519385,7171881105694),(7163636519385,7171881105694)⟩,⟨(81864339838361,81905364966378),(81959880261456,82000976059672)⟩⟩
private theorem minor310Cell14Weight50Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (873603811/10000000000 : ℝ)≤minorWeight p (193157/300000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (193157/300000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((873603811/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight50Corner1.range
    (RatInterval.point (193157/300000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight50Corner2 : MinorBoxPowers := ⟨⟨(10861255080056,10862392429800),(10861255080056,10862392429800)⟩,⟨(5656258673712,5660339972115),(5656258673712,5660339972115)⟩,⟨(16192899498949,16202794509852),(16192899498949,16202794509852)⟩,⟨(8362654398577,8367812262959),(8362654398577,8367812262959)⟩,⟨(73500501606533,73535446804688),(73557670988427,73592657002239)⟩⟩
private theorem minor310Cell14Weight50Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (873603811/10000000000 : ℝ)≤minorWeight p (307957/300000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (307957/300000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((873603811/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight50Corner2.range
    (RatInterval.point (307957/300000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight50Corner3 : MinorBoxPowers := ⟨⟨(10861255080056,10862392429800),(10861255080056,10862392429800)⟩,⟨(16192899498949,16202794509852),(16192899498949,16202794509852)⟩,⟨(16192899498949,16202794509852),(16192899498949,16202794509852)⟩,⟨(12297451885346,12306255031038),(12297451885346,12306255031038)⟩,⟨(117599620462239,117668710033233),(117695418567918,117764587271051)⟩⟩
private theorem minor310Cell14Weight50Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (873603811/10000000000 : ℝ)≤minorWeight p (307957/300000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (307957/300000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((873603811/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight50Corner3.range
    (RatInterval.point (307957/300000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight50 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(193157/300000:ℚ), (307957/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (873603811/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight50Corner0Sound p hp) (minor310Cell14Weight50Corner1Sound p hp) (minor310Cell14Weight50Corner2Sound p hp) (minor310Cell14Weight50Corner3Sound p hp)


private def minor310Cell14Weight51Corner0 : MinorBoxPowers := ⟨⟨(5656258673712,5660339972115),(5656258673712,5660339972115)⟩,⟨(5656258673712,5660339972115),(5656258673712,5660339972115)⟩,⟨(10861255080056,10862392429800),(10861255080056,10862392429800)⟩,⟨(6581314170851,6590815149905),(6581314170851,6590815149905)⟩,⟨(38203007533776,38215211281379),(38229980064841,38242198860416)⟩⟩
private theorem minor310Cell14Weight51Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1208734241/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (307957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (307957/300000:ℚ))
  have h0 : (((1208734241/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (307957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight51Corner1 : MinorBoxPowers := ⟨⟨(5656258673712,5660339972115),(5656258673712,5660339972115)⟩,⟨(16192899498949,16202794509852),(16192899498949,16202794509852)⟩,⟨(10861255080056,10862392429800),(10861255080056,10862392429800)⟩,⟨(9684883144237,9685952509947),(9684883144237,9685952509947)⟩,⟨(73500501606533,73535446804688),(73557670988427,73592657002239)⟩⟩
private theorem minor310Cell14Weight51Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1208734241/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (307957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (307957/300000:ℚ))
  have h0 : (((1208734241/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (307957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight51Corner2 : MinorBoxPowers := ⟨⟨(16192899498949,16202794509852),(16192899498949,16202794509852)⟩,⟨(5656258673712,5660339972115),(5656258673712,5660339972115)⟩,⟨(10861255080056,10862392429800),(10861255080056,10862392429800)⟩,⟨(9684883144237,9685952509947),(9684883144237,9685952509947)⟩,⟨(73500501606533,73535446804688),(73557670988427,73592657002239)⟩⟩
private theorem minor310Cell14Weight51Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1208734241/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (307957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (307957/300000:ℚ))
  have h0 : (((1208734241/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (307957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight51Corner3 : MinorBoxPowers := ⟨⟨(16192899498949,16202794509852),(16192899498949,16202794509852)⟩,⟨(16192899498949,16202794509852),(16192899498949,16202794509852)⟩,⟨(10861255080056,10862392429800),(10861255080056,10862392429800)⟩,⟨(14234608905136,14252010933163),(14234608905136,14252010933163)⟩,⟨(117599620462239,117668710033233),(117695418567918,117764587271051)⟩⟩
private theorem minor310Cell14Weight51Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (1208734241/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (307957/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (307957/300000:ℚ))
  have h0 : (((1208734241/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (307957/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight51 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(193157/300000:ℚ), (307957/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1208734241/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(193157/300000:ℚ), (307957/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight51Corner0Sound p hp) (minor310Cell14Weight51Corner1Sound p hp) (minor310Cell14Weight51Corner2Sound p hp) (minor310Cell14Weight51Corner3Sound p hp)


private theorem minor310Cell14Weight52First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (156343/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (156343/300000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (156343/300000 : ℝ)
  have h2 : (⟨(156343/300000:ℚ), (156343/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (156343/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1278547538709/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (156343/300000:ℚ) (1275218807477,1278547538709)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(788339357301/156250000000:ℚ), (50557320526001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50453718867264,50557320526001)) (right:=powerIntervalFromScaled (167/100:ℚ) (50453718867264,50557320526001)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(788339357301/156250000000:ℚ), (5183586806471/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(58324499010557/10000000000000:ℚ), (7516200869383/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1275218807477/10000000000000:ℚ), (1278547538709/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (156343/300000:ℚ) (1275218807477,1278547538709)) (right:=powerIntervalFromScaled (156343/300000:ℚ) (1275218807477,1278547538709)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2649904681937/5000000000000:ℚ), (531875776103/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(53005741249527/10000000000000:ℚ), (5482979759119/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (53005741249527/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight52Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((156343/300000 : ℝ)^p+(167/100 : ℝ)^p) (156343/300000 : ℝ) := by
  let v0 : ℝ := (156343/300000 : ℝ)
  have h0 : (⟨(156343/300000:ℚ), (156343/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (156343/300000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1275218807477/10000000000000:ℚ), (1278547538709/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (156343/300000:ℚ) (1275218807477,1278547538709)) (right:=powerIntervalFromScaled (156343/300000:ℚ) (1275218807477,1278547538709)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(788339357301/156250000000:ℚ), (50557320526001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50453718867264,50557320526001)) (right:=powerIntervalFromScaled (167/100:ℚ) (50453718867264,50557320526001)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(51728937674741/10000000000000:ℚ), (5183586806471/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3737415747/625000000:ℚ), (7516200869383/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2649904681937/5000000000000:ℚ), (531875776103/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(5447989419097/1000000000000:ℚ), (5482979759119/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (5447989419097/1000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell14Weight52Data : MinorBoxPowers := ⟨⟨(1275218807477,1278547538709),(1275218807477,1278547538709)⟩,⟨(1275218807477,1278547538709),(1275218807477,1278547538709)⟩,⟨(50453718867264,50557320526001),(50453718867264,50557320526001)⟩,⟨(2204655177534,2216179917740),(2204655177534,2216179917740)⟩,⟨(165621740030292,165732565261626),(166202038491439,166313390644456)⟩⟩

private theorem minor310Cell14Weight52 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (156343/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (156343/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(33452431/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (156343/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (156343/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight52First p hp y hy)
  have boundY : minorWeight p (156343/300000 : ℝ) y (167/100 : ℝ)≤minorWeight p (156343/300000 : ℝ) (156343/300000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (156343/300000 : ℝ) y,minorWeight_swap p (156343/300000 : ℝ) (156343/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(156343/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell14Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (156343/300000:ℚ)) (RatInterval.point_contains (156343/300000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell14Weight52Data.range (RatInterval.point (156343/300000:ℚ)) (RatInterval.point (156343/300000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((33452431/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell14Weight53First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (156343/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (156343/300000 : ℝ)
  have h2 : (⟨(156343/300000:ℚ), (156343/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (156343/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(788339357301/156250000000:ℚ), (28965078250693/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50453718867264,50557320526001)) (right:=powerIntervalFromScaled (233/100:ℚ) (144336206480689,144825391253465)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(788339357301/156250000000:ℚ), (144825391253467/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(58324499010557/10000000000000:ℚ), (83998726927011/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1275218807477/10000000000000:ℚ), (1278547538709/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (156343/300000:ℚ) (1275218807477,1278547538709)) (right:=powerIntervalFromScaled (156343/300000:ℚ) (1275218807477,1278547538709)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2649904681937/5000000000000:ℚ), (531875776103/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(53005741249527/10000000000000:ℚ), (40674411122537/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (53005741249527/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight53Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((156343/300000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (156343/300000 : ℝ)
  have h0 : (⟨(156343/300000:ℚ), (156343/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (156343/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1275218807477/10000000000000:ℚ), (1278547538709/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (156343/300000:ℚ) (1275218807477,1278547538709)) (right:=powerIntervalFromScaled (156343/300000:ℚ) (1275218807477,1278547538709)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1275218807477/10000000000000:ℚ), (1278547538711/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1474152941443/10000000000000:ℚ), (296623028981/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(788339357301/156250000000:ℚ), (50557320526001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50453718867264,50557320526001)) (right:=powerIntervalFromScaled (167/100:ℚ) (50453718867264,50557320526001)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(209685655612349/10000000000000:ℚ), (42063690677633/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-104422150223361/5000000000000:ℚ), (-52050635116861/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-52050635116861/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell14Weight53Data : MinorBoxPowers := ⟨⟨(1275218807477,1278547538709),(1275218807477,1278547538709)⟩,⟨(50453718867264,50557320526001),(50453718867264,50557320526001)⟩,⟨(0,2),(0,2)⟩,⟨(8511800633034,8516531326151),(8511800633034,8516531326151)⟩,⟨(158970229535763,159075050141122),(159523721006119,159629038779301)⟩⟩

private theorem minor310Cell14Weight53 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (156343/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (156343/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(535731209/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (156343/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight53First p hp y hy)
  have boundY : minorWeight p (156343/300000 : ℝ) y (0 : ℝ)≤minorWeight p (156343/300000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (156343/300000 : ℝ) y,minorWeight_swap p (156343/300000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(156343/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell14Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (156343/300000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell14Weight53Data.range (RatInterval.point (156343/300000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((535731209/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell14Weight54Corner0 : MinorBoxPowers := ⟨⟨(2482925328687,2487307776048),(2482925328687,2487307776048)⟩,⟨(2482925328687,2487307776048),(2482925328687,2487307776048)⟩,⟨(52009060620282,52117861525002),(52009060620282,52117861525002)⟩,⟨(3595804767889,3608509404635),(3595804767889,3608509404635)⟩,⟨(187035404885116,187165981983164),(187685456984789,187816643192316)⟩⟩
private theorem minor310Cell14Weight54Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (38290587/2000000000 : ℝ)≤minorWeight p (193043/300000 : ℝ) (193043/300000 : ℝ) (505843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (193043/300000:ℚ))
    (RatInterval.point_contains (193043/300000:ℚ)) (RatInterval.point_contains (505843/300000:ℚ))
  have h0 : (((38290587/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight54Corner0.range
    (RatInterval.point (193043/300000:ℚ)) (RatInterval.point (193043/300000:ℚ))
    (RatInterval.point (505843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight54Corner1 : MinorBoxPowers := ⟨⟨(2482925328687,2487307776048),(2482925328687,2487307776048)⟩,⟨(52009060620282,52117861525002),(52009060620282,52117861525002)⟩,⟨(52009060620282,52117861525002),(52009060620282,52117861525002)⟩,⟨(10988893159011,10992479391653),(10988893159011,10992479391653)⟩,⟨(536023350940217,536532167714095),(537905188356488,538416241097832)⟩⟩
private theorem minor310Cell14Weight54Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (38290587/2000000000 : ℝ)≤minorWeight p (193043/300000 : ℝ) (505843/300000 : ℝ) (505843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (193043/300000:ℚ))
    (RatInterval.point_contains (505843/300000:ℚ)) (RatInterval.point_contains (505843/300000:ℚ))
  have h0 : (((38290587/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight54Corner1.range
    (RatInterval.point (193043/300000:ℚ)) (RatInterval.point (505843/300000:ℚ))
    (RatInterval.point (505843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight54Corner2 : MinorBoxPowers := ⟨⟨(52009060620282,52117861525002),(52009060620282,52117861525002)⟩,⟨(2482925328687,2487307776048),(2482925328687,2487307776048)⟩,⟨(52009060620282,52117861525002),(52009060620282,52117861525002)⟩,⟨(10988893159011,10992479391653),(10988893159011,10992479391653)⟩,⟨(536023350940217,536532167714095),(537905188356488,538416241097832)⟩⟩
private theorem minor310Cell14Weight54Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (38290587/2000000000 : ℝ)≤minorWeight p (505843/300000 : ℝ) (193043/300000 : ℝ) (505843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (505843/300000:ℚ))
    (RatInterval.point_contains (193043/300000:ℚ)) (RatInterval.point_contains (505843/300000:ℚ))
  have h0 : (((38290587/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight54Corner2.range
    (RatInterval.point (505843/300000:ℚ)) (RatInterval.point (193043/300000:ℚ))
    (RatInterval.point (505843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight54Corner3 : MinorBoxPowers := ⟨⟨(52009060620282,52117861525002),(52009060620282,52117861525002)⟩,⟨(52009060620282,52117861525002),(52009060620282,52117861525002)⟩,⟨(52009060620282,52117861525002),(52009060620282,52117861525002)⟩,⟨(33464170193142,33604328092260),(33464170193142,33604328092260)⟩,⟨(1019358466176551,1020482375275301),(1022950262080173,1024078989726545)⟩⟩
private theorem minor310Cell14Weight54Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (38290587/2000000000 : ℝ)≤minorWeight p (505843/300000 : ℝ) (505843/300000 : ℝ) (505843/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (505843/300000:ℚ))
    (RatInterval.point_contains (505843/300000:ℚ)) (RatInterval.point_contains (505843/300000:ℚ))
  have h0 : (((38290587/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight54Corner3.range
    (RatInterval.point (505843/300000:ℚ)) (RatInterval.point (505843/300000:ℚ))
    (RatInterval.point (505843/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight54 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(193043/300000:ℚ), (505843/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(193043/300000:ℚ), (505843/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(193043/300000:ℚ), (505843/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (38290587/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(193043/300000:ℚ), (505843/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight54Corner0Sound p hp) (minor310Cell14Weight54Corner1Sound p hp) (minor310Cell14Weight54Corner2Sound p hp) (minor310Cell14Weight54Corner3Sound p hp)


private def minor310Cell14Weight55Corner0 : MinorBoxPowers := ⟨⟨(2289713980704,2293990628615),(2289713980704,2293990628615)⟩,⟨(5341359062230,5345600736418),(5341359062230,5345600736418)⟩,⟨(16860079381374,16871245423538),(16860079381374,16871245423538)⟩,⟨(4623885317535,4636200422252),(4623885317535,4636200422252)⟩,⟨(45160447101161,45176674456533),(45221556875245,45237820766228)⟩⟩
private theorem minor310Cell14Weight55Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (814827447/10000000000 : ℝ)≤minorWeight p (62719/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (62719/100000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((814827447/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight55Corner0.range
    (RatInterval.point (62719/100000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight55Corner1 : MinorBoxPowers := ⟨⟨(2289713980704,2293990628615),(2289713980704,2293990628615)⟩,⟨(16860079381374,16871245423538),(16860079381374,16871245423538)⟩,⟨(16860079381374,16871245423538),(16860079381374,16871245423538)⟩,⟨(7052873814630,7061370343439),(7052873814630,7061370343439)⟩,⟨(86404670931969,86449083346482),(86512161530548,86556654839315)⟩⟩
private theorem minor310Cell14Weight55Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (814827447/10000000000 : ℝ)≤minorWeight p (62719/100000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (62719/100000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((814827447/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight55Corner1.range
    (RatInterval.point (62719/100000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight55Corner2 : MinorBoxPowers := ⟨⟨(11427597584754,11429530535564),(11427597584754,11429530535564)⟩,⟨(5341359062230,5345600736418),(5341359062230,5345600736418)⟩,⟨(16860079381374,16871245423538),(16860079381374,16871245423538)⟩,⟨(8343065064055,8348278358391),(8343065064055,8348278358391)⟩,⟨(77007992491952,77045461159127),(77074839925641,77112357061880)⟩⟩
private theorem minor310Cell14Weight55Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (814827447/10000000000 : ℝ)≤minorWeight p (104319/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (104319/100000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((814827447/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight55Corner2.range
    (RatInterval.point (104319/100000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight55Corner3 : MinorBoxPowers := ⟨⟨(11427597584754,11429530535564),(11427597584754,11429530535564)⟩,⟨(16860079381374,16871245423538),(16860079381374,16871245423538)⟩,⟨(16860079381374,16871245423538),(16860079381374,16871245423538)⟩,⟨(12715215014380,12725788180968),(12715215014380,12725788180968)⟩,⟨(126428922013628,126505381138994),(126543313044793,126619868636882)⟩⟩
private theorem minor310Cell14Weight55Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (814827447/10000000000 : ℝ)≤minorWeight p (104319/100000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (104319/100000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((814827447/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight55Corner3.range
    (RatInterval.point (104319/100000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight55 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(62719/100000:ℚ), (104319/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (814827447/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight55Corner0Sound p hp) (minor310Cell14Weight55Corner1Sound p hp) (minor310Cell14Weight55Corner2Sound p hp) (minor310Cell14Weight55Corner3Sound p hp)


private def minor310Cell14Weight56Corner0 : MinorBoxPowers := ⟨⟨(5341359062230,5345600736418),(5341359062230,5345600736418)⟩,⟨(5341359062230,5345600736418),(5341359062230,5345600736418)⟩,⟨(11427597584754,11429530535564),(11427597584754,11429530535564)⟩,⟨(6310272841473,6320299034752),(6310272841473,6320299034752)⟩,⟨(38019171015474,38031272321802),(38049322735561,38061440829165)⟩⟩
private theorem minor310Cell14Weight56Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (28948719/250000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (104319/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (104319/100000:ℚ))
  have h0 : (((28948719/250000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (104319/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight56Corner1 : MinorBoxPowers := ⟨⟨(5341359062230,5345600736418),(5341359062230,5345600736418)⟩,⟨(16860079381374,16871245423538),(16860079381374,16871245423538)⟩,⟨(11427597584754,11429530535564),(11427597584754,11429530535564)⟩,⟨(9625143149208,9626411306865),(9625143149208,9626411306865)⟩,⟨(77007992491952,77045461159127),(77074839925641,77112357061880)⟩⟩
private theorem minor310Cell14Weight56Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (28948719/250000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (104319/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (104319/100000:ℚ))
  have h0 : (((28948719/250000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (104319/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight56Corner2 : MinorBoxPowers := ⟨⟨(16860079381374,16871245423538),(16860079381374,16871245423538)⟩,⟨(5341359062230,5345600736418),(5341359062230,5345600736418)⟩,⟨(11427597584754,11429530535564),(11427597584754,11429530535564)⟩,⟨(9625143149208,9626411306865),(9625143149208,9626411306865)⟩,⟨(77007992491952,77045461159127),(77074839925641,77112357061880)⟩⟩
private theorem minor310Cell14Weight56Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (28948719/250000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (104319/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (104319/100000:ℚ))
  have h0 : (((28948719/250000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (104319/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight56Corner3 : MinorBoxPowers := ⟨⟨(16860079381374,16871245423538),(16860079381374,16871245423538)⟩,⟨(16860079381374,16871245423538),(16860079381374,16871245423538)⟩,⟨(11427597584754,11429530535564),(11427597584754,11429530535564)⟩,⟨(14661931997108,14681358947568),(14661931997108,14681358947568)⟩,⟨(126428922013628,126505381138994),(126543313044793,126619868636882)⟩⟩
private theorem minor310Cell14Weight56Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (28948719/250000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (104319/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (104319/100000:ℚ))
  have h0 : (((28948719/250000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (104319/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight56 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(62719/100000:ℚ), (104319/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (28948719/250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(62719/100000:ℚ), (104319/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight56Corner0Sound p hp) (minor310Cell14Weight56Corner1Sound p hp) (minor310Cell14Weight56Corner2Sound p hp) (minor310Cell14Weight56Corner3Sound p hp)


private theorem minor310Cell14Weight57First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (55281/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (55281/100000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (55281/100000 : ℝ)
  have h2 : (⟨(55281/100000:ℚ), (55281/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55281/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (770086508677/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (55281/100000:ℚ) (1536525648683,1540173017354)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(47648275202643/10000000000000:ℚ), (11935663560113/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47648275202643,47742654240452)) (right:=powerIntervalFromScaled (41/25:ℚ) (47648275202643,47742654240452)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(47648275202643/10000000000000:ℚ), (24641413628903/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(11016281226851/2000000000000:ℚ), (11433615923811/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1536525648683/10000000000000:ℚ), (770086508677/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (55281/100000:ℚ) (1536525648683,1540173017354)) (right:=powerIntervalFromScaled (55281/100000:ℚ) (1536525648683,1540173017354)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3192900297963/5000000000000:ℚ), (6407119752193/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(24337143191031/5000000000000:ℚ), (50782279023129/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (24337143191031/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight57Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((55281/100000 : ℝ)^p+(41/25 : ℝ)^p) (55281/100000 : ℝ) := by
  let v0 : ℝ := (55281/100000 : ℝ)
  have h0 : (⟨(55281/100000:ℚ), (55281/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55281/100000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1536525648683/10000000000000:ℚ), (770086508677/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (55281/100000:ℚ) (1536525648683,1540173017354)) (right:=powerIntervalFromScaled (55281/100000:ℚ) (1536525648683,1540173017354)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(47648275202643/10000000000000:ℚ), (11935663560113/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47648275202643,47742654240452)) (right:=powerIntervalFromScaled (41/25:ℚ) (47648275202643,47742654240452)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(24592400425663/5000000000000:ℚ), (24641413628903/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14214407446033/2500000000000:ℚ), (11433615923811/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(3192900297963/5000000000000:ℚ), (6407119752193/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(50450510031939/10000000000000:ℚ), (50782279023129/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (50450510031939/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell14Weight57Data : MinorBoxPowers := ⟨⟨(1536525648683,1540173017354),(1536525648683,1540173017354)⟩,⟨(1536525648683,1540173017354),(1536525648683,1540173017354)⟩,⟨(47648275202643,47742654240452),(47648275202643,47742654240452)⟩,⟨(2527994158670,2540010190338),(2527994158670,2540010190338)⟩,⟨(153793075441990,153893268199466),(154312321725100,154412976783152)⟩⟩

private theorem minor310Cell14Weight57 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (55281/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (55281/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(41289411/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (55281/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (55281/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight57First p hp y hy)
  have boundY : minorWeight p (55281/100000 : ℝ) y (41/25 : ℝ)≤minorWeight p (55281/100000 : ℝ) (55281/100000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (55281/100000 : ℝ) y,minorWeight_swap p (55281/100000 : ℝ) (55281/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(55281/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell14Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (55281/100000:ℚ)) (RatInterval.point_contains (55281/100000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell14Weight57Data.range (RatInterval.point (55281/100000:ℚ)) (RatInterval.point (55281/100000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((41289411/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell14Weight58First (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (55281/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (55281/100000 : ℝ)
  have h2 : (⟨(55281/100000:ℚ), (55281/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55281/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(47648275202643/10000000000000:ℚ), (30160040823963/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47648275202643,47742654240452)) (right:=powerIntervalFromScaled (59/25:ℚ) (150283147192307,150800204119815)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(47648275202643/10000000000000:ℚ), (150800204119817/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(11016281226851/2000000000000:ℚ), (43732059194747/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1536525648683/10000000000000:ℚ), (770086508677/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (55281/100000:ℚ) (1536525648683,1540173017354)) (right:=powerIntervalFromScaled (55281/100000:ℚ) (1536525648683,1540173017354)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3192900297963/5000000000000:ℚ), (6407119752193/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(24337143191031/5000000000000:ℚ), (84271218091531/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (24337143191031/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell14Weight58Second (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((55281/100000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (55281/100000 : ℝ)
  have h0 : (⟨(55281/100000:ℚ), (55281/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55281/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(289/250:ℚ), (29/25:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1039/250:ℚ), (104/25:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1536525648683/10000000000000:ℚ), (770086508677/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (55281/100000:ℚ) (1536525648683,1540173017354)) (right:=powerIntervalFromScaled (55281/100000:ℚ) (1536525648683,1540173017354)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1536525648683/10000000000000:ℚ), (385043254339/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1776223649877/10000000000000:ℚ), (1786600700133/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(47648275202643/10000000000000:ℚ), (11935663560113/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47648275202643,47742654240452)) (right:=powerIntervalFromScaled (41/25:ℚ) (47648275202643,47742654240452)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(24753278967773/1250000000000:ℚ), (198609441640281/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-49208304497601/2500000000000:ℚ), (-196239631042051/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-196239631042051/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell14Weight58Data : MinorBoxPowers := ⟨⟨(1536525648683,1540173017354),(1536525648683,1540173017354)⟩,⟨(47648275202643,47742654240452),(47648275202643,47742654240452)⟩,⟨(0,2),(0,2)⟩,⟨(8924972708963,8928473579604),(8924972708963,8928473579604)⟩,⟨(146032835285056,146126169490620),(146523041983755,146616806580386)⟩⟩

private theorem minor310Cell14Weight58 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (55281/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (55281/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(611401783/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (55281/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell14Weight58First p hp y hy)
  have boundY : minorWeight p (55281/100000 : ℝ) y (0 : ℝ)≤minorWeight p (55281/100000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (55281/100000 : ℝ) y,minorWeight_swap p (55281/100000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(55281/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell14Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell14Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (55281/100000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell14Weight58Data.range (RatInterval.point (55281/100000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((611401783/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell14Weight59Corner0 : MinorBoxPowers := ⟨⟨(1957230834140,1961275958006),(1957230834140,1961275958006)⟩,⟨(1957230834140,1961275958006),(1957230834140,1961275958006)⟩,⟨(56688894038135,56813688799245),(56688894038135,56813688799245)⟩,⟨(3019532665375,3032026854125),(3019532665375,3032026854125)⟩,⟨(207517137587398,207667156151274),(208283579827259,208434335577113)⟩⟩
private theorem minor310Cell14Weight59Corner0Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (72433667/5000000000 : ℝ)≤minorWeight p (59681/100000 : ℝ) (59681/100000 : ℝ) (173281/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (59681/100000:ℚ))
    (RatInterval.point_contains (59681/100000:ℚ)) (RatInterval.point_contains (173281/100000:ℚ))
  have h0 : (((72433667/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight59Corner0.range
    (RatInterval.point (59681/100000:ℚ)) (RatInterval.point (59681/100000:ℚ))
    (RatInterval.point (173281/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight59Corner1 : MinorBoxPowers := ⟨⟨(1957230834140,1961275958006),(1957230834140,1961275958006)⟩,⟨(56688894038135,56813688799245),(56688894038135,56813688799245)⟩,⟨(56688894038135,56813688799245),(56688894038135,56813688799245)⟩,⟨(10395912484144,10397309285204),(10395912484144,10397309285204)⟩,⟨(612960908084853,613562367063384),(615231438165452,615835667657446)⟩⟩
private theorem minor310Cell14Weight59Corner1Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (72433667/5000000000 : ℝ)≤minorWeight p (59681/100000 : ℝ) (173281/100000 : ℝ) (173281/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (59681/100000:ℚ))
    (RatInterval.point_contains (173281/100000:ℚ)) (RatInterval.point_contains (173281/100000:ℚ))
  have h0 : (((72433667/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight59Corner1.range
    (RatInterval.point (59681/100000:ℚ)) (RatInterval.point (173281/100000:ℚ))
    (RatInterval.point (173281/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight59Corner2 : MinorBoxPowers := ⟨⟨(56688894038135,56813688799245),(56688894038135,56813688799245)⟩,⟨(1957230834140,1961275958006),(1957230834140,1961275958006)⟩,⟨(56688894038135,56813688799245),(56688894038135,56813688799245)⟩,⟨(10395912484144,10397309285204),(10395912484144,10397309285204)⟩,⟨(612960908084853,613562367063384),(615231438165452,615835667657446)⟩⟩
private theorem minor310Cell14Weight59Corner2Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (72433667/5000000000 : ℝ)≤minorWeight p (173281/100000 : ℝ) (59681/100000 : ℝ) (173281/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (173281/100000:ℚ))
    (RatInterval.point_contains (59681/100000:ℚ)) (RatInterval.point_contains (173281/100000:ℚ))
  have h0 : (((72433667/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight59Corner2.range
    (RatInterval.point (173281/100000:ℚ)) (RatInterval.point (59681/100000:ℚ))
    (RatInterval.point (173281/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell14Weight59Corner3 : MinorBoxPowers := ⟨⟨(56688894038135,56813688799245),(56688894038135,56813688799245)⟩,⟨(56688894038135,56813688799245),(56688894038135,56813688799245)⟩,⟨(56688894038135,56813688799245),(56688894038135,56813688799245)⟩,⟨(35644472024060,35801580029834),(35644472024060,35801580029834)⟩,⟨(1178442583768571,1179782663212570),(1182812310030205,1184158402956988)⟩⟩
private theorem minor310Cell14Weight59Corner3Sound (p : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p) :
    (72433667/5000000000 : ℝ)≤minorWeight p (173281/100000 : ℝ) (173281/100000 : ℝ) (173281/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell14Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (173281/100000:ℚ))
    (RatInterval.point_contains (173281/100000:ℚ)) (RatInterval.point_contains (173281/100000:ℚ))
  have h0 : (((72433667/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell14Weight59Corner3.range
    (RatInterval.point (173281/100000:ℚ)) (RatInterval.point (173281/100000:ℚ))
    (RatInterval.point (173281/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell14Weight59 (p x y z : ℝ) (hp : (⟨(789/250:ℚ), (79/25:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(59681/100000:ℚ), (173281/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(59681/100000:ℚ), (173281/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(59681/100000:ℚ), (173281/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (72433667/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(789/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(59681/100000:ℚ), (173281/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell14Weight59Corner0Sound p hp) (minor310Cell14Weight59Corner1Sound p hp) (minor310Cell14Weight59Corner2Sound p hp) (minor310Cell14Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((243157/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((257957/300000 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (792034323/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((243157/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((257957/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1923375711/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((37543/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((61343/300000 : ℚ) : ℝ))) (hy : (((37543/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((61343/300000 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(1733021/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((37543/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((61343/300000 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((37543/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((61343/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37543/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(47597217/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((333043/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((365843/300000 : ℚ) : ℝ))) (hy : (((333043/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((365843/300000 : ℚ) : ℝ))) (hz : (((333043/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((365843/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (34641393/400000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((238157/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((262957/300000 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (753722047/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((238157/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((262957/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (228780509/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((28043/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((70843/300000 : ℚ) : ℝ))) (hy : (((28043/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((70843/300000 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(10473563/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((28043/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((70843/300000 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((28043/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((70843/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(28043/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(59877493/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((319043/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((379843/300000 : ℚ) : ℝ))) (hy : (((319043/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((379843/300000 : ℚ) : ℝ))) (hz : (((319043/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((379843/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (48345579/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((77719/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((89319/100000 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (71543937/500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((77719/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((89319/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1742950677/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((6181/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((26781/100000 : ℚ) : ℝ))) (hy : (((6181/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((26781/100000 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(15182439/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((6181/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((26781/100000 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((6181/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((26781/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(6181/100000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(73803153/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((101681/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((131281/100000 : ℚ) : ℝ))) (hy : (((101681/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((131281/100000 : ℚ) : ℝ))) (hz : (((101681/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((131281/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (346867803/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((228157/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((272957/300000 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (338734257/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((228157/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((272957/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (830525303/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((9043/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((89843/300000 : ℚ) : ℝ))) (hy : (((9043/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((89843/300000 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(5327977/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((9043/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((89843/300000 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((9043/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((89843/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(9043/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(179089249/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((291043/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((407843/300000 : ℚ) : ℝ))) (hy : (((291043/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((407843/300000 : ℚ) : ℝ))) (hz : (((291043/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((407843/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (124908783/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((223157/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((277957/300000 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1280111839/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((223157/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((277957/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1584138559/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((99343/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((99343/300000 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(29154527/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((99343/300000 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((99343/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(107289817/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((277043/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((421843/300000 : ℚ) : ℝ))) (hy : (((277043/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((421843/300000 : ℚ) : ℝ))) (hz : (((277043/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((421843/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (557045553/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((72719/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((94319/100000 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1206824751/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((72719/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((94319/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (377961211/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((36281/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((36281/100000 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(39044957/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((36281/100000 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((36281/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(254484773/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((87681/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((145281/100000 : ℚ) : ℝ))) (hy : (((87681/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((145281/100000 : ℚ) : ℝ))) (hz : (((87681/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((145281/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (239934337/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((213157/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((287957/300000 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1135428189/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((213157/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((287957/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (180478977/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((118343/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((118343/300000 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(51361263/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((118343/300000 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((118343/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(299235287/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((249043/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((449843/300000 : ℚ) : ℝ))) (hy : (((249043/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((449843/300000 : ℚ) : ℝ))) (hz : (((249043/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((449843/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (51243709/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((208157/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((292957/300000 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (106620903/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((208157/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((292957/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1379790719/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((127843/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((127843/300000 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(13304793/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((127843/300000 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((127843/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(1091501/31250000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((235043/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((463843/300000 : ℚ) : ℝ))) (hy : (((235043/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((463843/300000 : ℚ) : ℝ))) (hz : (((235043/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((463843/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (173830051/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((67719/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((99319/100000 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (199878651/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((67719/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((99319/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1319438867/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((45781/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((45781/100000 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(84991779/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((45781/100000 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((45781/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(3240629/80000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((73681/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((159281/100000 : ℚ) : ℝ))) (hy : (((73681/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((159281/100000 : ℚ) : ℝ))) (hz : (((73681/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((159281/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (29289339/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((198157/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((302957/300000 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (187030261/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((198157/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((302957/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1262496371/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((146843/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((146843/300000 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(53626401/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((146843/300000 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((146843/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(467084929/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((207043/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((491843/300000 : ℚ) : ℝ))) (hy : (((207043/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((491843/300000 : ℚ) : ℝ))) (hz : (((207043/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((491843/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (245235241/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((193157/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((307957/300000 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (873603811/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((193157/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((307957/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1208734241/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((156343/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((156343/300000 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(33452431/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((156343/300000 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((156343/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(535731209/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((193043/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((505843/300000 : ℚ) : ℝ))) (hy : (((193043/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((505843/300000 : ℚ) : ℝ))) (hz : (((193043/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((505843/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (38290587/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((62719/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((104319/100000 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (814827447/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((62719/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((104319/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (28948719/250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((55281/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((55281/100000 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(41289411/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((55281/100000 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((55281/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(611401783/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((789/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((79/25 : ℚ) : ℝ)))
    (hx : (((59681/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((173281/100000 : ℚ) : ℝ))) (hy : (((59681/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((173281/100000 : ℚ) : ℝ))) (hz : (((59681/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((173281/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (72433667/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell14Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell14Weight59⟩

#print axioms solution
