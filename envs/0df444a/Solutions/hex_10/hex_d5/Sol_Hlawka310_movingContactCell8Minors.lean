-- Prove2me | solution 1 for Hlawka310.movingContactCell8Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:28:44.054026+00:00
-- url     : https://prove2.me/submissions/762dfd16-a27f-403b-b807-9c7eefe8af3d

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

private def minor310Cell8Weight0Corner0 : MinorBoxPowers := ⟨⟨(5279569218619,5283872342652),(5279569218619,5283872342652)⟩,⟨(9537093026496,9537669604606),(9537093026496,9537669604606)⟩,⟨(10477354641488,10477978633164),(10477354641488,10477978633164)⟩,⟨(7799311667526,7806140415410),(7799311667526,7806140415410)⟩,⟨(47572738108679,47590720287865),(47590136972857,47608129946950)⟩⟩
private theorem minor310Cell8Weight0Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (398424879/2500000000 : ℝ)≤minorWeight p (244717/300000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (244717/300000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((398424879/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight0Corner0.range
    (RatInterval.point (244717/300000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight0Corner1 : MinorBoxPowers := ⟨⟨(5279569218619,5283872342652),(5279569218619,5283872342652)⟩,⟨(10477354641488,10477978633164),(10477354641488,10477978633164)⟩,⟨(10477354641488,10477978633164),(10477354641488,10477978633164)⟩,⟨(8069713972890,8075810245533),(8069713972890,8075810245533)⟩,⟨(50582431701807,50602303685446),(50600421886030,50620305299010)⟩⟩
private theorem minor310Cell8Weight0Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (398424879/2500000000 : ℝ)≤minorWeight p (244717/300000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (244717/300000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((398424879/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight0Corner1.range
    (RatInterval.point (244717/300000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight0Corner2 : MinorBoxPowers := ⟨⟨(6347047260090,6350728605864),(6347047260090,6350728605864)⟩,⟨(9537093026496,9537669604606),(9537093026496,9537669604606)⟩,⟨(10477354641488,10477978633164),(10477354641488,10477978633164)⟩,⟨(8337314323873,8342654379025),(8337314323873,8342654379025)⟩,⟨(50995368638675,51015503354976),(51011242130182,51031386962275)⟩⟩
private theorem minor310Cell8Weight0Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (398424879/2500000000 : ℝ)≤minorWeight p (259517/300000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (259517/300000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((398424879/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight0Corner2.range
    (RatInterval.point (259517/300000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight0Corner3 : MinorBoxPowers := ⟨⟨(6347047260090,6350728605864),(6347047260090,6350728605864)⟩,⟨(10477354641488,10477978633164),(10477354641488,10477978633164)⟩,⟨(10477354641488,10477978633164),(10477354641488,10477978633164)⟩,⟨(8626369193049,8630858545162),(8626369193049,8630858545162)⟩,⟨(54089398658665,54111527319901),(54105813254505,54127952610782)⟩⟩
private theorem minor310Cell8Weight0Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (398424879/2500000000 : ℝ)≤minorWeight p (259517/300000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (259517/300000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((398424879/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight0Corner3.range
    (RatInterval.point (259517/300000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight0 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(244717/300000:ℚ), (259517/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (398424879/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight0Corner0Sound p hp) (minor310Cell8Weight0Corner1Sound p hp) (minor310Cell8Weight0Corner2Sound p hp) (minor310Cell8Weight0Corner3Sound p hp)


private def minor310Cell8Weight1Corner0 : MinorBoxPowers := ⟨⟨(9537093026496,9537669604606),(9537093026496,9537669604606)⟩,⟨(9537093026496,9537669604606),(9537093026496,9537669604606)⟩,⟨(6347047260090,6350728605864),(6347047260090,6350728605864)⟩,⟨(9662446798189,9663615146592),(9662446798189,9663615146592)⟩,⟨(47975566498201,47993799001700),(47990901981783,48009144031257)⟩⟩
private theorem minor310Cell8Weight1Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1910810061/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (259517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (259517/300000:ℚ))
  have h0 : (((1910810061/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (259517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight1Corner1 : MinorBoxPowers := ⟨⟨(9537093026496,9537669604606),(9537093026496,9537669604606)⟩,⟨(10477354641488,10477978633164),(10477354641488,10477978633164)⟩,⟨(6347047260090,6350728605864),(6347047260090,6350728605864)⟩,⟨(9997444039108,9997453037827),(9997444039108,9997453037827)⟩,⟨(50995368638675,51015503354976),(51011242130182,51031386962275)⟩⟩
private theorem minor310Cell8Weight1Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1910810061/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (259517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (259517/300000:ℚ))
  have h0 : (((1910810061/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (259517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight1Corner2 : MinorBoxPowers := ⟨⟨(10477354641488,10477978633164),(10477354641488,10477978633164)⟩,⟨(9537093026496,9537669604606),(9537093026496,9537669604606)⟩,⟨(6347047260090,6350728605864),(6347047260090,6350728605864)⟩,⟨(9997444039108,9997453037827),(9997444039108,9997453037827)⟩,⟨(50995368638675,51015503354976),(51011242130182,51031386962275)⟩⟩
private theorem minor310Cell8Weight1Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1910810061/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (259517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (259517/300000:ℚ))
  have h0 : (((1910810061/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (259517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight1Corner3 : MinorBoxPowers := ⟨⟨(10477354641488,10477978633164),(10477354641488,10477978633164)⟩,⟨(10477354641488,10477978633164),(10477354641488,10477978633164)⟩,⟨(6347047260090,6350728605864),(6347047260090,6350728605864)⟩,⟨(10342823645949,10344055641668),(10342823645949,10344055641668)⟩,⟨(54089398658665,54111527319901),(54105813254505,54127952610782)⟩⟩
private theorem minor310Cell8Weight1Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1910810061/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (259517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (259517/300000:ℚ))
  have h0 : (((1910810061/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (259517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight1 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(244717/300000:ℚ), (259517/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1910810061/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(244717/300000:ℚ), (259517/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight1Corner0Sound p hp) (minor310Cell8Weight1Corner1Sound p hp) (minor310Cell8Weight1Corner2Sound p hp) (minor310Cell8Weight1Corner3Sound p hp)


private theorem minor310Cell8Weight2First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(35983/300000:ℚ), (59783/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (59783/300000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (59783/300000 : ℝ)
  have h2 : (⟨(59783/300000:ℚ), (59783/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (59783/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(6466050589/5000000000000:ℚ), (63958401599/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35983/300000:ℚ) (12932101178,13042270082)) (right:=powerIntervalFromScaled (59783/300000:ℚ) (63547054830,63958401599)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(41805962308863/5000000000000:ℚ), (83838999164717/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (83611924617726,83838999164717)) (right:=powerIntervalFromScaled (197/100:ℚ) (83611924617726,83838999164717)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10453107089863/1250000000000:ℚ), (20975739391579/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(94663337805799/10000000000000:ℚ), (19062751959067/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(6354705483/1000000000000:ℚ), (63958401599/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59783/300000:ℚ) (63547054830,63958401599)) (right:=powerIntervalFromScaled (59783/300000:ℚ) (63547054830,63958401599)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(262576430557/10000000000000:ℚ), (132265974507/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(18879761171357/2000000000000:ℚ), (47525591682389/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (18879761171357/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight2Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((59783/300000 : ℝ)^p+(197/100 : ℝ)^p) (59783/300000 : ℝ) := by
  let v0 : ℝ := (59783/300000 : ℝ)
  have h0 : (⟨(59783/300000:ℚ), (59783/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (59783/300000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(6354705483/1000000000000:ℚ), (63958401599/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59783/300000:ℚ) (63547054830,63958401599)) (right:=powerIntervalFromScaled (59783/300000:ℚ) (63547054830,63958401599)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(41805962308863/5000000000000:ℚ), (83838999164717/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (83611924617726,83838999164717)) (right:=powerIntervalFromScaled (197/100:ℚ) (83611924617726,83838999164717)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(20918867918139/2500000000000:ℚ), (20975739391579/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(94720633933333/10000000000000:ℚ), (19062751959067/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(262576430557/10000000000000:ℚ), (132265974507/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(94456101984319/10000000000000:ℚ), (47525591682389/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (94456101984319/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell8Weight2Data : MinorBoxPowers := ⟨⟨(63547054830,63958401599),(63547054830,63958401599)⟩,⟨(63547054830,63958401599),(63547054830,63958401599)⟩,⟨(83611924617726,83838999164717),(83611924617726,83838999164717)⟩,⟨(256073745955,259399660275),(256073745955,259399660275)⟩,⟨(355777839427001,356085883226010),(357406708582896,357716558641933)⟩⟩

private theorem minor310Cell8Weight2 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(35983/300000:ℚ), (59783/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(35983/300000:ℚ), (59783/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(3645529/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(35983/300000:ℚ), (59783/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(35983/300000:ℚ), (59783/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight2First p hp y hy)
  have boundY : minorWeight p (59783/300000 : ℝ) y (197/100 : ℝ)≤minorWeight p (59783/300000 : ℝ) (59783/300000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (59783/300000 : ℝ) y,minorWeight_swap p (59783/300000 : ℝ) (59783/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(59783/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell8Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (59783/300000:ℚ)) (RatInterval.point_contains (59783/300000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell8Weight2Data.range (RatInterval.point (59783/300000:ℚ)) (RatInterval.point (59783/300000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((3645529/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell8Weight3First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(35983/300000 : ℝ)^p) (59783/300000 : ℝ) := by
  let v0 : ℝ := (35983/300000 : ℝ)
  have h0 : (⟨(35983/300000:ℚ), (35983/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35983/300000:ℚ)
  let v2 : ℝ := (59783/300000 : ℝ)
  have h2 : (⟨(59783/300000:ℚ), (59783/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (59783/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(41805962308863/5000000000000:ℚ), (92110168101853/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (83611924617726,83838999164717)) (right:=powerIntervalFromScaled (203/100:ℚ) (91849667979114,92110168101853)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(6466050589/5000000000000:ℚ), (6521135041/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35983/300000:ℚ) (12932101178,13042270082)) (right:=powerIntervalFromScaled (35983/300000:ℚ) (12932101178,13042270082)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10453107089863/1250000000000:ℚ), (18424642074387/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(94663337805799/10000000000000:ℚ), (104651966982519/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(6354705483/1000000000000:ℚ), (63958401599/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59783/300000:ℚ) (63547054830,63958401599)) (right:=powerIntervalFromScaled (59783/300000:ℚ) (63547054830,63958401599)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(262576430557/10000000000000:ℚ), (132265974507/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(18879761171357/2000000000000:ℚ), (52194695275981/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (18879761171357/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight3Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((59783/300000 : ℝ)^p+(35983/300000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (59783/300000 : ℝ)
  have h0 : (⟨(59783/300000:ℚ), (59783/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (59783/300000:ℚ)
  let v2 : ℝ := (35983/300000 : ℝ)
  have h2 : (⟨(35983/300000:ℚ), (35983/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35983/300000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(6354705483/1000000000000:ℚ), (63958401599/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59783/300000:ℚ) (63547054830,63958401599)) (right:=powerIntervalFromScaled (59783/300000:ℚ) (63547054830,63958401599)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(6466050589/5000000000000:ℚ), (6521135041/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35983/300000:ℚ) (12932101178,13042270082)) (right:=powerIntervalFromScaled (35983/300000:ℚ) (12932101178,13042270082)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(9559894501/1250000000000:ℚ), (77000671681/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(86574404601/10000000000000:ℚ), (8747276303/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(41805962308863/5000000000000:ℚ), (83838999164717/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (83611924617726,83838999164717)) (right:=powerIntervalFromScaled (197/100:ℚ) (83611924617726,83838999164717)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(345484472520443/10000000000000:ℚ), (34675810054527/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-346671526140669/10000000000000:ℚ), (-345396999757413/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-345396999757413/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell8Weight3Data : MinorBoxPowers := ⟨⟨(63547054830,63958401599),(63547054830,63958401599)⟩,⟨(83611924617726,83838999164717),(83611924617726,83838999164717)⟩,⟨(12932101178,13042270082),(12932101178,13042270082)⟩,⟨(3456974374043,3469928048735),(3456974374043,3469928048735)⟩,⟨(355416483954138,355724127289391),(357042530020832,357351976084102)⟩⟩

private theorem minor310Cell8Weight3 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(35983/300000:ℚ), (59783/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(35983/300000:ℚ), (59783/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(35983/300000 : ℝ)^p) : minorWeight p x y z≤(48814957/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(35983/300000:ℚ), (59783/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(35983/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight3First p hp y hy)
  have boundY : minorWeight p (59783/300000 : ℝ) y (35983/300000 : ℝ)≤minorWeight p (59783/300000 : ℝ) (197/100 : ℝ) (35983/300000 : ℝ) := by
    rw [minorWeight_swap p (59783/300000 : ℝ) y,minorWeight_swap p (59783/300000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(59783/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell8Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (59783/300000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (35983/300000:ℚ))
  have exactUpper : ((minor310Cell8Weight3Data.range (RatInterval.point (59783/300000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (35983/300000:ℚ))).hi:ℝ)≤
      (((48814957/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell8Weight4Corner0 : MinorBoxPowers := ⟨⟨(13669130778038,13674588258986),(13669130778038,13674588258986)⟩,⟨(13669130778038,13674588258986),(13669130778038,13674588258986)⟩,⟨(18368888546460,18383159260315),(18368888546460,18383159260315)⟩,⟨(12534925971190,12544937255321),(12534925971190,12544937255321)⟩,⟨(128601306313778,128680920626557),(128720427883871,128800144837636)⟩⟩
private theorem minor310Cell8Weight4Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (87957577/1000000000 : ℝ)≤minorWeight p (331483/300000 : ℝ) (331483/300000 : ℝ) (364283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (331483/300000:ℚ))
    (RatInterval.point_contains (331483/300000:ℚ)) (RatInterval.point_contains (364283/300000:ℚ))
  have h0 : (((87957577/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight4Corner0.range
    (RatInterval.point (331483/300000:ℚ)) (RatInterval.point (331483/300000:ℚ))
    (RatInterval.point (364283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight4Corner1 : MinorBoxPowers := ⟨⟨(13669130778038,13674588258986),(13669130778038,13674588258986)⟩,⟨(18368888546460,18383159260315),(18368888546460,18383159260315)⟩,⟨(18368888546460,18383159260315),(18368888546460,18383159260315)⟩,⟨(13947888477839,13964297637908),(13947888477839,13964297637908)⟩,⟨(151595292562030,151695188268511),(151767184078696,151867234757138)⟩⟩
private theorem minor310Cell8Weight4Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (87957577/1000000000 : ℝ)≤minorWeight p (331483/300000 : ℝ) (364283/300000 : ℝ) (364283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (331483/300000:ℚ))
    (RatInterval.point_contains (364283/300000:ℚ)) (RatInterval.point_contains (364283/300000:ℚ))
  have h0 : (((87957577/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight4Corner1.range
    (RatInterval.point (331483/300000:ℚ)) (RatInterval.point (364283/300000:ℚ))
    (RatInterval.point (364283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight4Corner2 : MinorBoxPowers := ⟨⟨(18368888546460,18383159260315),(18368888546460,18383159260315)⟩,⟨(13669130778038,13674588258986),(13669130778038,13674588258986)⟩,⟨(18368888546460,18383159260315),(18368888546460,18383159260315)⟩,⟨(13947888477839,13964297637908),(13947888477839,13964297637908)⟩,⟨(151595292562030,151695188268511),(151767184078696,151867234757138)⟩⟩
private theorem minor310Cell8Weight4Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (87957577/1000000000 : ℝ)≤minorWeight p (364283/300000 : ℝ) (331483/300000 : ℝ) (364283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (364283/300000:ℚ))
    (RatInterval.point_contains (331483/300000:ℚ)) (RatInterval.point_contains (364283/300000:ℚ))
  have h0 : (((87957577/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight4Corner2.range
    (RatInterval.point (364283/300000:ℚ)) (RatInterval.point (331483/300000:ℚ))
    (RatInterval.point (364283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight4Corner3 : MinorBoxPowers := ⟨⟨(18368888546460,18383159260315),(18368888546460,18383159260315)⟩,⟨(18368888546460,18383159260315),(18368888546460,18383159260315)⟩,⟨(18368888546460,18383159260315),(18368888546460,18383159260315)⟩,⟨(15520123009691,15544247416413),(15520123009691,15544247416413)⟩,⟨(176097444037711,176219883015373),(176327442435804,176450097134948)⟩⟩
private theorem minor310Cell8Weight4Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (87957577/1000000000 : ℝ)≤minorWeight p (364283/300000 : ℝ) (364283/300000 : ℝ) (364283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (364283/300000:ℚ))
    (RatInterval.point_contains (364283/300000:ℚ)) (RatInterval.point_contains (364283/300000:ℚ))
  have h0 : (((87957577/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight4Corner3.range
    (RatInterval.point (364283/300000:ℚ)) (RatInterval.point (364283/300000:ℚ))
    (RatInterval.point (364283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight4 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(331483/300000:ℚ), (364283/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(331483/300000:ℚ), (364283/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(331483/300000:ℚ), (364283/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (87957577/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(331483/300000:ℚ), (364283/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight4Corner0Sound p hp) (minor310Cell8Weight4Corner1Sound p hp) (minor310Cell8Weight4Corner2Sound p hp) (minor310Cell8Weight4Corner3Sound p hp)


private def minor310Cell8Weight5Corner0 : MinorBoxPowers := ⟨⟨(4948610685006,4953053034726),(4948610685006,4953053034726)⟩,⟨(9089001155986,9090108598540),(9089001155986,9090108598540)⟩,⟨(10969988890986,10971286006599),(10969988890986,10971286006599)⟩,⟨(7486879101113,7494513097203),(7486879101113,7494513097203)⟩,⟨(46670849439452,46688274179121),(46692327880632,46709765846902)⟩⟩
private theorem minor310Cell8Weight5Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (30380419/200000000 : ℝ)≤minorWeight p (239717/300000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (239717/300000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((30380419/200000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight5Corner0.range
    (RatInterval.point (239717/300000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight5Corner1 : MinorBoxPowers := ⟨⟨(4948610685006,4953053034726),(4948610685006,4953053034726)⟩,⟨(10969988890986,10971286006599),(10969988890986,10971286006599)⟩,⟨(10969988890986,10971286006599),(10969988890986,10971286006599)⟩,⟨(8015141932997,8021388629974),(8015141932997,8021388629974)⟩,⟨(52720737067366,52741978252593),(52743927452641,52765183603994)⟩⟩
private theorem minor310Cell8Weight5Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (30380419/200000000 : ℝ)≤minorWeight p (239717/300000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (239717/300000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((30380419/200000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight5Corner1.range
    (RatInterval.point (239717/300000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight5Corner2 : MinorBoxPowers := ⟨⟨(6738483958989,6741877692627),(6738483958989,6741877692627)⟩,⟨(9089001155986,9090108598540),(9089001155986,9090108598540)⟩,⟨(10969988890986,10971286006599),(10969988890986,10971286006599)⟩,⟨(8372790436653,8378027953757),(8372790436653,8378027953757)⟩,⟨(52420825269398,52441873127030),(52439890241417,52460950376254)⟩⟩
private theorem minor310Cell8Weight5Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (30380419/200000000 : ℝ)≤minorWeight p (264517/300000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (264517/300000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((30380419/200000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight5Corner2.range
    (RatInterval.point (264517/300000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight5Corner3 : MinorBoxPowers := ⟨⟨(6738483958989,6741877692627),(6738483958989,6741877692627)⟩,⟨(10969988890986,10971286006599),(10969988890986,10971286006599)⟩,⟨(10969988890986,10971286006599),(10969988890986,10971286006599)⟩,⟨(8963561828458,8967015908605),(8963561828458,8967015908605)⟩,⟨(58751786344810,58777000024826),(58772405432950,58797632960966)⟩⟩
private theorem minor310Cell8Weight5Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (30380419/200000000 : ℝ)≤minorWeight p (264517/300000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (264517/300000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((30380419/200000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight5Corner3.range
    (RatInterval.point (264517/300000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight5 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(239717/300000:ℚ), (264517/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (30380419/200000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight5Corner0Sound p hp) (minor310Cell8Weight5Corner1Sound p hp) (minor310Cell8Weight5Corner2Sound p hp) (minor310Cell8Weight5Corner3Sound p hp)


private def minor310Cell8Weight6Corner0 : MinorBoxPowers := ⟨⟨(9089001155986,9090108598540),(9089001155986,9090108598540)⟩,⟨(9089001155986,9090108598540),(9089001155986,9090108598540)⟩,⟨(6738483958989,6741877692627),(6738483958989,6741877692627)⟩,⟨(9331369359425,9333643445408),(9331369359425,9333643445408)⟩,⟨(46385408664678,46402657855560),(46402958696420,46420218668478)⟩⟩
private theorem minor310Cell8Weight6Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1818459503/10000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (264517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (264517/300000:ℚ))
  have h0 : (((1818459503/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (264517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight6Corner1 : MinorBoxPowers := ⟨⟨(9089001155986,9090108598540),(9089001155986,9090108598540)⟩,⟨(10969988890986,10971286006599),(10969988890986,10971286006599)⟩,⟨(6738483958989,6741877692627),(6738483958989,6741877692627)⟩,⟨(9989776625870,9989812605326),(9989776625870,9989812605326)⟩,⟨(52420825269398,52441873127030),(52439890241417,52460950376254)⟩⟩
private theorem minor310Cell8Weight6Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1818459503/10000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (264517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (264517/300000:ℚ))
  have h0 : (((1818459503/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (264517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight6Corner2 : MinorBoxPowers := ⟨⟨(10969988890986,10971286006599),(10969988890986,10971286006599)⟩,⟨(9089001155986,9090108598540),(9089001155986,9090108598540)⟩,⟨(6738483958989,6741877692627),(6738483958989,6741877692627)⟩,⟨(9989776625870,9989812605326),(9989776625870,9989812605326)⟩,⟨(52420825269398,52441873127030),(52439890241417,52460950376254)⟩⟩
private theorem minor310Cell8Weight6Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1818459503/10000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (264517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (264517/300000:ℚ))
  have h0 : (((1818459503/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (264517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight6Corner3 : MinorBoxPowers := ⟨⟨(10969988890986,10971286006599),(10969988890986,10971286006599)⟩,⟨(10969988890986,10971286006599),(10969988890986,10971286006599)⟩,⟨(6738483958989,6741877692627),(6738483958989,6741877692627)⟩,⟨(10692111443212,10694640110242),(10692111443212,10694640110242)⟩,⟨(58751786344810,58777000024826),(58772405432950,58797632960966)⟩⟩
private theorem minor310Cell8Weight6Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1818459503/10000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (264517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (264517/300000:ℚ))
  have h0 : (((1818459503/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (264517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight6 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(239717/300000:ℚ), (264517/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1818459503/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(239717/300000:ℚ), (264517/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight6Corner0Sound p hp) (minor310Cell8Weight6Corner1Sound p hp) (minor310Cell8Weight6Corner2Sound p hp) (minor310Cell8Weight6Corner3Sound p hp)


private theorem minor310Cell8Weight7First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(26483/300000:ℚ), (69283/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (69283/300000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (69283/300000 : ℝ)
  have h2 : (⟨(69283/300000:ℚ), (69283/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (69283/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(2472537161/5000000000000:ℚ), (50753852231/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26483/300000:ℚ) (4945074322,4993320469)) (right:=powerIntervalFromScaled (69283/300000:ℚ) (100914373483,101507704462)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(79688383684523/10000000000000:ℚ), (79899898030549/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (79688383684523,79899898030549)) (right:=powerIntervalFromScaled (97/50:ℚ) (79688383684523,79899898030549)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15938665751769/2000000000000:ℚ), (80001405735011/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(22553212038753/2500000000000:ℚ), (90881596914973/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(100914373483/10000000000000:ℚ), (50753852231/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (69283/300000:ℚ) (100914373483,101507704462)) (right:=powerIntervalFromScaled (69283/300000:ℚ) (100914373483,101507704462)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(416978191231/10000000000000:ℚ), (83967173131/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(89793012289357/10000000000000:ℚ), (45232309361871/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (89793012289357/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight7Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((69283/300000 : ℝ)^p+(97/50 : ℝ)^p) (69283/300000 : ℝ) := by
  let v0 : ℝ := (69283/300000 : ℝ)
  have h0 : (⟨(69283/300000:ℚ), (69283/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (69283/300000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(100914373483/10000000000000:ℚ), (50753852231/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (69283/300000:ℚ) (100914373483,101507704462)) (right:=powerIntervalFromScaled (69283/300000:ℚ) (100914373483,101507704462)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(79688383684523/10000000000000:ℚ), (79899898030549/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (79688383684523,79899898030549)) (right:=powerIntervalFromScaled (97/50:ℚ) (79688383684523,79899898030549)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(39894649029003/5000000000000:ℚ), (80001405735011/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(45160742700831/5000000000000:ℚ), (90881596914973/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(416978191231/10000000000000:ℚ), (83967173131/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(89901649536007/10000000000000:ℚ), (45232309361871/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (89901649536007/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell8Weight7Data : MinorBoxPowers := ⟨⟨(100914373483,101507704462),(100914373483,101507704462)⟩,⟨(100914373483,101507704462),(100914373483,101507704462)⟩,⟨(79688383684523,79899898030549),(79688383684523,79899898030549)⟩,⟨(358001080009,362223225374),(358001080009,362223225374)⟩,⟨(328726464745294,329004782200468),(330198770552748,330478692393343)⟩⟩

private theorem minor310Cell8Weight7 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(26483/300000:ℚ), (69283/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(26483/300000:ℚ), (69283/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(5509493/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(26483/300000:ℚ), (69283/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(26483/300000:ℚ), (69283/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight7First p hp y hy)
  have boundY : minorWeight p (69283/300000 : ℝ) y (97/50 : ℝ)≤minorWeight p (69283/300000 : ℝ) (69283/300000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (69283/300000 : ℝ) y,minorWeight_swap p (69283/300000 : ℝ) (69283/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(69283/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell8Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (69283/300000:ℚ)) (RatInterval.point_contains (69283/300000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell8Weight7Data.range (RatInterval.point (69283/300000:ℚ)) (RatInterval.point (69283/300000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((5509493/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell8Weight8First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(26483/300000 : ℝ)^p) (69283/300000 : ℝ) := by
  let v0 : ℝ := (26483/300000 : ℝ)
  have h0 : (⟨(26483/300000:ℚ), (26483/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (26483/300000:ℚ)
  let v2 : ℝ := (69283/300000 : ℝ)
  have h2 : (⟨(69283/300000:ℚ), (69283/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (69283/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(79688383684523/10000000000000:ℚ), (48223375602367/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (79688383684523,79899898030549)) (right:=powerIntervalFromScaled (103/50:ℚ) (96168343236355,96446751204734)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(2472537161/5000000000000:ℚ), (4993320469/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26483/300000:ℚ) (4945074322,4993320469)) (right:=powerIntervalFromScaled (26483/300000:ℚ) (4945074322,4993320469)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15938665751769/2000000000000:ℚ), (96451744525203/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(22553212038753/2500000000000:ℚ), (109569181780631/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(100914373483/10000000000000:ℚ), (50753852231/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (69283/300000:ℚ) (100914373483,101507704462)) (right:=powerIntervalFromScaled (69283/300000:ℚ) (100914373483,101507704462)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(416978191231/10000000000000:ℚ), (83967173131/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(89793012289357/10000000000000:ℚ), (545761017947/50000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (89793012289357/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight8Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((69283/300000 : ℝ)^p+(26483/300000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (69283/300000 : ℝ)
  have h0 : (⟨(69283/300000:ℚ), (69283/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (69283/300000:ℚ)
  let v2 : ℝ := (26483/300000 : ℝ)
  have h2 : (⟨(26483/300000:ℚ), (26483/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (26483/300000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(100914373483/10000000000000:ℚ), (50753852231/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (69283/300000:ℚ) (100914373483,101507704462)) (right:=powerIntervalFromScaled (69283/300000:ℚ) (100914373483,101507704462)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(2472537161/5000000000000:ℚ), (4993320469/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26483/300000:ℚ) (4945074322,4993320469)) (right:=powerIntervalFromScaled (26483/300000:ℚ) (4945074322,4993320469)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(21171889561/2000000000000:ℚ), (106501024931/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(23966578983/2000000000000:ℚ), (60492582161/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(79688383684523/10000000000000:ℚ), (79899898030549/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (79688383684523,79899898030549)) (right:=powerIntervalFromScaled (97/50:ℚ) (79688383684523,79899898030549)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(329272401384449/10000000000000:ℚ), (330465978254351/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-82586536339859/2500000000000:ℚ), (-329151416220127/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-329151416220127/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell8Weight8Data : MinorBoxPowers := ⟨⟨(100914373483,101507704462),(100914373483,101507704462)⟩,⟨(79688383684523,79899898030549),(79688383684523,79899898030549)⟩,⟨(4945074322,4993320469),(4945074322,4993320469)⟩,⟨(4016843704118,4029764855540),(4016843704118,4029764855540)⟩,⟨(328063042668940,328340637709211),(329530372538704,329809565821930)⟩⟩

private theorem minor310Cell8Weight8 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(26483/300000:ℚ), (69283/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(26483/300000:ℚ), (69283/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(26483/300000 : ℝ)^p) : minorWeight p x y z≤(30708769/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(26483/300000:ℚ), (69283/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(26483/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight8First p hp y hy)
  have boundY : minorWeight p (69283/300000 : ℝ) y (26483/300000 : ℝ)≤minorWeight p (69283/300000 : ℝ) (97/50 : ℝ) (26483/300000 : ℝ) := by
    rw [minorWeight_swap p (69283/300000 : ℝ) y,minorWeight_swap p (69283/300000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(69283/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell8Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (69283/300000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (26483/300000:ℚ))
  have exactUpper : ((minor310Cell8Weight8Data.range (RatInterval.point (69283/300000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (26483/300000:ℚ))).hi:ℝ)≤
      (((30708769/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell8Weight9Corner0 : MinorBoxPowers := ⟨⟨(11941111657352,11943817428045),(11941111657352,11943817428045)⟩,⟨(11941111657352,11943817428045),(11941111657352,11943817428045)⟩,⟨(20671810960825,20690991728085),(20671810960825,20690991728085)⟩,⟨(11368224349582,11373376850307),(11368224349582,11373376850307)⟩,⟨(123195345778767,123270330608001),(123309655264491,123384737397870)⟩⟩
private theorem minor310Cell8Weight9Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (157050191/2000000000 : ℝ)≤minorWeight p (317483/300000 : ℝ) (317483/300000 : ℝ) (378283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (317483/300000:ℚ))
    (RatInterval.point_contains (317483/300000:ℚ)) (RatInterval.point_contains (378283/300000:ℚ))
  have h0 : (((157050191/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight9Corner0.range
    (RatInterval.point (317483/300000:ℚ)) (RatInterval.point (317483/300000:ℚ))
    (RatInterval.point (378283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight9Corner1 : MinorBoxPowers := ⟨⟨(11941111657352,11943817428045),(11941111657352,11943817428045)⟩,⟨(20671810960825,20690991728085),(20671810960825,20690991728085)⟩,⟨(20671810960825,20690991728085),(20671810960825,20690991728085)⟩,⟨(13862249235109,13878255610991),(13862249235109,13878255610991)⟩,⟨(166422624503058,166536056419298),(166638256795611,166751888003507)⟩⟩
private theorem minor310Cell8Weight9Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (157050191/2000000000 : ℝ)≤minorWeight p (317483/300000 : ℝ) (378283/300000 : ℝ) (378283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (317483/300000:ℚ))
    (RatInterval.point_contains (378283/300000:ℚ)) (RatInterval.point_contains (378283/300000:ℚ))
  have h0 : (((157050191/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight9Corner1.range
    (RatInterval.point (317483/300000:ℚ)) (RatInterval.point (378283/300000:ℚ))
    (RatInterval.point (378283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight9Corner2 : MinorBoxPowers := ⟨⟨(20671810960825,20690991728085),(20671810960825,20690991728085)⟩,⟨(11941111657352,11943817428045),(11941111657352,11943817428045)⟩,⟨(20671810960825,20690991728085),(20671810960825,20690991728085)⟩,⟨(13862249235109,13878255610991),(13862249235109,13878255610991)⟩,⟨(166422624503058,166536056419298),(166638256795611,166751888003507)⟩⟩
private theorem minor310Cell8Weight9Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (157050191/2000000000 : ℝ)≤minorWeight p (378283/300000 : ℝ) (317483/300000 : ℝ) (378283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (378283/300000:ℚ))
    (RatInterval.point_contains (317483/300000:ℚ)) (RatInterval.point_contains (378283/300000:ℚ))
  have h0 : (((157050191/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight9Corner2.range
    (RatInterval.point (378283/300000:ℚ)) (RatInterval.point (317483/300000:ℚ))
    (RatInterval.point (378283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight9Corner3 : MinorBoxPowers := ⟨⟨(20671810960825,20690991728085),(20671810960825,20690991728085)⟩,⟨(20671810960825,20690991728085),(20671810960825,20690991728085)⟩,⟨(20671810960825,20690991728085),(20671810960825,20690991728085)⟩,⟨(16903427302906,16934810244927),(16903427302906,16934810244927)⟩,⟨(214766442747977,214926105948148),(215101473845684,215261467421535)⟩⟩
private theorem minor310Cell8Weight9Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (157050191/2000000000 : ℝ)≤minorWeight p (378283/300000 : ℝ) (378283/300000 : ℝ) (378283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (378283/300000:ℚ))
    (RatInterval.point_contains (378283/300000:ℚ)) (RatInterval.point_contains (378283/300000:ℚ))
  have h0 : (((157050191/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight9Corner3.range
    (RatInterval.point (378283/300000:ℚ)) (RatInterval.point (378283/300000:ℚ))
    (RatInterval.point (378283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight9 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(317483/300000:ℚ), (378283/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(317483/300000:ℚ), (378283/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(317483/300000:ℚ), (378283/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (157050191/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(317483/300000:ℚ), (378283/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight9Corner0Sound p hp) (minor310Cell8Weight9Corner1Sound p hp) (minor310Cell8Weight9Corner2Sound p hp) (minor310Cell8Weight9Corner3Sound p hp)


private def minor310Cell8Weight10Corner0 : MinorBoxPowers := ⟨⟨(4632073483034,4636622594698),(4632073483034,4636622594698)⟩,⟨(8655468362637,8657062636861),(8655468362637,8657062636861)⟩,⟨(11478158609071,11480179718164),(11478158609071,11480179718164)⟩,⟨(7181459053999,7189835962500),(7181459053999,7189835962500)⟩,⟨(45914590532979,45931551098057),(45940033765054,45957009897793)⟩⟩
private theorem minor310Cell8Weight10Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (360946351/2500000000 : ℝ)≤minorWeight p (78239/100000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (78239/100000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((360946351/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight10Corner0.range
    (RatInterval.point (78239/100000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight10Corner1 : MinorBoxPowers := ⟨⟨(4632073483034,4636622594698),(4632073483034,4636622594698)⟩,⟨(11478158609071,11480179718164),(11478158609071,11480179718164)⟩,⟨(11478158609071,11480179718164),(11478158609071,11480179718164)⟩,⟨(7955087564828,7961498289556),(7955087564828,7961498289556)⟩,⟨(55047234365780,55069989120451),(55076048772675,55098822424975)⟩⟩
private theorem minor310Cell8Weight10Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (360946351/2500000000 : ℝ)≤minorWeight p (78239/100000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (78239/100000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((360946351/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight10Corner1.range
    (RatInterval.point (78239/100000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight10Corner2 : MinorBoxPowers := ⟨⟨(7146048428237,7149111909830),(7146048428237,7149111909830)⟩,⟨(8655468362637,8657062636861),(8655468362637,8657062636861)⟩,⟨(11478158609071,11480179718164),(11478158609071,11480179718164)⟩,⟨(8402721449405,8407872045139),(8402721449405,8407872045139)⟩,⟨(54015893525893,54037974309178),(54038122291162,54060217550712)⟩⟩
private theorem minor310Cell8Weight10Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (360946351/2500000000 : ℝ)≤minorWeight p (89839/100000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (89839/100000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((360946351/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight10Corner2.range
    (RatInterval.point (89839/100000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight10Corner3 : MinorBoxPowers := ⟨⟨(7146048428237,7149111909830),(7146048428237,7149111909830)⟩,⟨(11478158609071,11480179718164),(11478158609071,11480179718164)⟩,⟨(11478158609071,11480179718164),(11478158609071,11480179718164)⟩,⟨(9307911443937,9310262328002),(9307911443937,9310262328002)⟩,⟨(63736960229758,63765571684613),(63762248934834,63790877873389)⟩⟩
private theorem minor310Cell8Weight10Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (360946351/2500000000 : ℝ)≤minorWeight p (89839/100000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (89839/100000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((360946351/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight10Corner3.range
    (RatInterval.point (89839/100000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight10 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(78239/100000:ℚ), (89839/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (360946351/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight10Corner0Sound p hp) (minor310Cell8Weight10Corner1Sound p hp) (minor310Cell8Weight10Corner2Sound p hp) (minor310Cell8Weight10Corner3Sound p hp)


private def minor310Cell8Weight11Corner0 : MinorBoxPowers := ⟨⟨(8655468362637,8657062636861),(8655468362637,8657062636861)⟩,⟨(8655468362637,8657062636861),(8655468362637,8657062636861)⟩,⟨(7146048428237,7149111909830),(7146048428237,7149111909830)⟩,⟨(9006740709469,9010058967100),(9006740709469,9010058967100)⟩,⟨(44956727498158,44973104490293),(44976044723135,44992433435647)⟩⟩
private theorem minor310Cell8Weight11Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1731891587/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (89839/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (89839/100000:ℚ))
  have h0 : (((1731891587/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (89839/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight11Corner1 : MinorBoxPowers := ⟨⟨(8655468362637,8657062636861),(8655468362637,8657062636861)⟩,⟨(11478158609071,11480179718164),(11478158609071,11480179718164)⟩,⟨(7146048428237,7149111909830),(7146048428237,7149111909830)⟩,⟨(9976999169498,9977080065457),(9976999169498,9977080065457)⟩,⟨(54015893525893,54037974309178),(54038122291162,54060217550712)⟩⟩
private theorem minor310Cell8Weight11Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1731891587/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (89839/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (89839/100000:ℚ))
  have h0 : (((1731891587/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (89839/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight11Corner2 : MinorBoxPowers := ⟨⟨(11478158609071,11480179718164),(11478158609071,11480179718164)⟩,⟨(8655468362637,8657062636861),(8655468362637,8657062636861)⟩,⟨(7146048428237,7149111909830),(7146048428237,7149111909830)⟩,⟨(9976999169498,9977080065457),(9976999169498,9977080065457)⟩,⟨(54015893525893,54037974309178),(54038122291162,54060217550712)⟩⟩
private theorem minor310Cell8Weight11Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1731891587/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (89839/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (89839/100000:ℚ))
  have h0 : (((1731891587/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (89839/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight11Corner3 : MinorBoxPowers := ⟨⟨(11478158609071,11480179718164),(11478158609071,11480179718164)⟩,⟨(11478158609071,11480179718164),(11478158609071,11480179718164)⟩,⟨(7146048428237,7149111909830),(7146048428237,7149111909830)⟩,⟨(11047888476201,11051779510378),(11047888476201,11051779510378)⟩,⟨(63736960229758,63765571684613),(63762248934834,63790877873389)⟩⟩
private theorem minor310Cell8Weight11Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1731891587/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (89839/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (89839/100000:ℚ))
  have h0 : (((1731891587/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (89839/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight11 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(78239/100000:ℚ), (89839/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1731891587/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(78239/100000:ℚ), (89839/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight11Corner0Sound p hp) (minor310Cell8Weight11Corner1Sound p hp) (minor310Cell8Weight11Corner2Sound p hp) (minor310Cell8Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell8Weight12First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(5661/100000:ℚ), (26261/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (26261/100000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (26261/100000 : ℝ)
  have h2 : (⟨(26261/100000:ℚ), (26261/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (26261/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(613822689/5000000000000:ℚ), (15180387769/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5661/100000:ℚ) (1227645378,1241827753)) (right:=powerIntervalFromScaled (26261/100000:ℚ) (150994146082,151803877690)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1897302220069/250000000000:ℚ), (76088783323111/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (75892088802760,76088783323111)) (right:=powerIntervalFromScaled (191/100:ℚ) (75892088802760,76088783323111)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(37946658224069/5000000000000:ℚ), (76240587200801/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(21477808554823/2500000000000:ℚ), (8660930706011/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(75497073041/5000000000000:ℚ), (15180387769/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26261/100000:ℚ) (150994146082,151803877690)) (right:=powerIntervalFromScaled (26261/100000:ℚ) (150994146082,151803877690)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(62390781161/1000000000000:ℚ), (313930419063/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(42641686690583/5000000000000:ℚ), (171970798497/20000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (42641686690583/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight12Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((26261/100000 : ℝ)^p+(191/100 : ℝ)^p) (26261/100000 : ℝ) := by
  let v0 : ℝ := (26261/100000 : ℝ)
  have h0 : (⟨(26261/100000:ℚ), (26261/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (26261/100000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(75497073041/5000000000000:ℚ), (15180387769/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26261/100000:ℚ) (150994146082,151803877690)) (right:=powerIntervalFromScaled (26261/100000:ℚ) (150994146082,151803877690)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(1897302220069/250000000000:ℚ), (76088783323111/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (75892088802760,76088783323111)) (right:=powerIntervalFromScaled (191/100:ℚ) (75892088802760,76088783323111)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(38021541474421/5000000000000:ℚ), (76240587200801/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(86080769898089/10000000000000:ℚ), (8660930706011/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(62390781161/1000000000000:ℚ), (313930419063/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(85452909059963/10000000000000:ℚ), (171970798497/20000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (85452909059963/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell8Weight12Data : MinorBoxPowers := ⟨⟨(150994146082,151803877690),(150994146082,151803877690)⟩,⟨(150994146082,151803877690),(150994146082,151803877690)⟩,⟨(75892088802760,76088783323111),(75892088802760,76088783323111)⟩,⟨(479374780036,484530022409),(479374780036,484530022409)⟩,⟨(303569675297176,303820832502342),(304898810278529,305151390169911)⟩⟩

private theorem minor310Cell8Weight12 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5661/100000:ℚ), (26261/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(5661/100000:ℚ), (26261/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(7980541/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(5661/100000:ℚ), (26261/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(5661/100000:ℚ), (26261/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight12First p hp y hy)
  have boundY : minorWeight p (26261/100000 : ℝ) y (191/100 : ℝ)≤minorWeight p (26261/100000 : ℝ) (26261/100000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (26261/100000 : ℝ) y,minorWeight_swap p (26261/100000 : ℝ) (26261/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(26261/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell8Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (26261/100000:ℚ)) (RatInterval.point_contains (26261/100000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell8Weight12Data.range (RatInterval.point (26261/100000:ℚ)) (RatInterval.point (26261/100000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((7980541/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell8Weight13First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(5661/100000 : ℝ)^p) (26261/100000 : ℝ) := by
  let v0 : ℝ := (5661/100000 : ℝ)
  have h0 : (⟨(5661/100000:ℚ), (5661/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5661/100000:ℚ)
  let v2 : ℝ := (26261/100000 : ℝ)
  have h2 : (⟨(26261/100000:ℚ), (26261/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (26261/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1897302220069/250000000000:ℚ), (20184070242949/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (75892088802760,76088783323111)) (right:=powerIntervalFromScaled (209/100:ℚ) (100623210087793,100920351214745)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(613822689/5000000000000:ℚ), (1241827753/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5661/100000:ℚ) (1227645378,1241827753)) (right:=powerIntervalFromScaled (5661/100000:ℚ) (1227645378,1241827753)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(37946658224069/5000000000000:ℚ), (50460796521249/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(21477808554823/2500000000000:ℚ), (57323464848139/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(75497073041/5000000000000:ℚ), (15180387769/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26261/100000:ℚ) (150994146082,151803877690)) (right:=powerIntervalFromScaled (26261/100000:ℚ) (150994146082,151803877690)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(62390781161/1000000000000:ℚ), (313930419063/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(42641686690583/5000000000000:ℚ), (28505755471167/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (42641686690583/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight13Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((26261/100000 : ℝ)^p+(5661/100000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (26261/100000 : ℝ)
  have h0 : (⟨(26261/100000:ℚ), (26261/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (26261/100000:ℚ)
  let v2 : ℝ := (5661/100000 : ℝ)
  have h2 : (⟨(5661/100000:ℚ), (5661/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5661/100000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(75497073041/5000000000000:ℚ), (15180387769/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26261/100000:ℚ) (150994146082,151803877690)) (right:=powerIntervalFromScaled (26261/100000:ℚ) (150994146082,151803877690)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(613822689/5000000000000:ℚ), (1241827753/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5661/100000:ℚ) (1227645378,1241827753)) (right:=powerIntervalFromScaled (5661/100000:ℚ) (1227645378,1241827753)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(7611089573/500000000000:ℚ), (153045705443/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(43078766983/2500000000000:ℚ), (21732490173/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1897302220069/250000000000:ℚ), (76088783323111/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (75892088802760,76088783323111)) (right:=powerIntervalFromScaled (191/100:ℚ) (75892088802760,76088783323111)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(78396527733251/2500000000000:ℚ), (78675801956097/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-39316361594557/1250000000000:ℚ), (-15670612550581/500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-15670612550581/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell8Weight13Data : MinorBoxPowers := ⟨⟨(150994146082,151803877690),(150994146082,151803877690)⟩,⟨(75892088802760,76088783323111),(75892088802760,76088783323111)⟩,⟨(1227645378,1241827753),(1227645378,1241827753)⟩,⟨(4566584478605,4579205331195),(4566584478605,4579205331195)⟩,⟨(302567473262875,302817558659111),(303889502120593,304141001534875)⟩⟩

private theorem minor310Cell8Weight13 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5661/100000:ℚ), (26261/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(5661/100000:ℚ), (26261/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(5661/100000 : ℝ)^p) : minorWeight p x y z≤(151344931/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(5661/100000:ℚ), (26261/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(5661/100000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight13First p hp y hy)
  have boundY : minorWeight p (26261/100000 : ℝ) y (5661/100000 : ℝ)≤minorWeight p (26261/100000 : ℝ) (191/100 : ℝ) (5661/100000 : ℝ) := by
    rw [minorWeight_swap p (26261/100000 : ℝ) y,minorWeight_swap p (26261/100000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(26261/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell8Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (26261/100000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (5661/100000:ℚ))
  have exactUpper : ((minor310Cell8Weight13Data.range (RatInterval.point (26261/100000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (5661/100000:ℚ))).hi:ℝ)≤
      (((151344931/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell8Weight14Corner0 : MinorBoxPowers := ⟨⟨(10368145242737,10368623976816),(10368145242737,10368623976816)⟩,⟨(10368145242737,10368623976816),(10368145242737,10368623976816)⟩,⟨(23163801060921,23188664617861),(23163801060921,23188664617861)⟩,⟨(10264781036357,10265728981012),(10264781036357,10265728981012)⟩,⟨(120171478782091,120243899006830),(120290299046399,120362819699778)⟩⟩
private theorem minor310Cell8Weight14Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (140787539/2000000000 : ℝ)≤minorWeight p (101161/100000 : ℝ) (101161/100000 : ℝ) (130761/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (101161/100000:ℚ))
    (RatInterval.point_contains (101161/100000:ℚ)) (RatInterval.point_contains (130761/100000:ℚ))
  have h0 : (((140787539/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight14Corner0.range
    (RatInterval.point (101161/100000:ℚ)) (RatInterval.point (101161/100000:ℚ))
    (RatInterval.point (130761/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight14Corner1 : MinorBoxPowers := ⟨⟨(10368145242737,10368623976816),(10368145242737,10368623976816)⟩,⟨(23163801060921,23188664617861),(23163801060921,23188664617861)⟩,⟨(23163801060921,23188664617861),(23163801060921,23188664617861)⟩,⟨(13725500969569,13740868080894),(13725500969569,13740868080894)⟩,⟨(184715675216070,184846246426158),(184990675133951,185121507466531)⟩⟩
private theorem minor310Cell8Weight14Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (140787539/2000000000 : ℝ)≤minorWeight p (101161/100000 : ℝ) (130761/100000 : ℝ) (130761/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (101161/100000:ℚ))
    (RatInterval.point_contains (130761/100000:ℚ)) (RatInterval.point_contains (130761/100000:ℚ))
  have h0 : (((140787539/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight14Corner1.range
    (RatInterval.point (101161/100000:ℚ)) (RatInterval.point (130761/100000:ℚ))
    (RatInterval.point (130761/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight14Corner2 : MinorBoxPowers := ⟨⟨(23163801060921,23188664617861),(23163801060921,23188664617861)⟩,⟨(10368145242737,10368623976816),(10368145242737,10368623976816)⟩,⟨(23163801060921,23188664617861),(23163801060921,23188664617861)⟩,⟨(13725500969569,13740868080894),(13725500969569,13740868080894)⟩,⟨(184715675216070,184846246426158),(184990675133951,185121507466531)⟩⟩
private theorem minor310Cell8Weight14Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (140787539/2000000000 : ℝ)≤minorWeight p (130761/100000 : ℝ) (101161/100000 : ℝ) (130761/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (130761/100000:ℚ))
    (RatInterval.point_contains (101161/100000:ℚ)) (RatInterval.point_contains (130761/100000:ℚ))
  have h0 : (((140787539/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight14Corner2.range
    (RatInterval.point (130761/100000:ℚ)) (RatInterval.point (101161/100000:ℚ))
    (RatInterval.point (130761/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight14Corner3 : MinorBoxPowers := ⟨⟨(23163801060921,23188664617861),(23163801060921,23188664617861)⟩,⟨(23163801060921,23188664617861),(23163801060921,23188664617861)⟩,⟨(23163801060921,23188664617861),(23163801060921,23188664617861)⟩,⟨(18352985436161,18392406030373),(18352985436161,18392406030373)⟩,⟨(260043716138090,260249102796294),(260513018281472,260718889510177)⟩⟩
private theorem minor310Cell8Weight14Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (140787539/2000000000 : ℝ)≤minorWeight p (130761/100000 : ℝ) (130761/100000 : ℝ) (130761/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (130761/100000:ℚ))
    (RatInterval.point_contains (130761/100000:ℚ)) (RatInterval.point_contains (130761/100000:ℚ))
  have h0 : (((140787539/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight14Corner3.range
    (RatInterval.point (130761/100000:ℚ)) (RatInterval.point (130761/100000:ℚ))
    (RatInterval.point (130761/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight14 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(101161/100000:ℚ), (130761/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(101161/100000:ℚ), (130761/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(101161/100000:ℚ), (130761/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (140787539/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(101161/100000:ℚ), (130761/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight14Corner0Sound p hp) (minor310Cell8Weight14Corner1Sound p hp) (minor310Cell8Weight14Corner2Sound p hp) (minor310Cell8Weight14Corner3Sound p hp)


private def minor310Cell8Weight15Corner0 : MinorBoxPowers := ⟨⟨(4329616395918,4334241758312),(4329616395918,4334241758312)⟩,⟨(8236239158533,8238277893313),(8236239158533,8238277893313)⟩,⟨(12002120148673,12004917876450),(12002120148673,12004917876450)⟩,⟨(6883017896699,6892076666522),(6883017896699,6892076666522)⟩,⟨(45300160380094,45316746043294),(45329486616002,45346090127251)⟩⟩
private theorem minor310Cell8Weight15Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (684508033/5000000000 : ℝ)≤minorWeight p (229717/300000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (229717/300000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((684508033/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight15Corner0.range
    (RatInterval.point (229717/300000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight15Corner1 : MinorBoxPowers := ⟨⟨(4329616395918,4334241758312),(4329616395918,4334241758312)⟩,⟨(12002120148673,12004917876450),(12002120148673,12004917876450)⟩,⟨(12002120148673,12004917876450),(12002120148673,12004917876450)⟩,⟨(7889566116674,7896153985071),(7889566116674,7896153985071)⟩,⟨(57570109083171,57594532087327),(57605017042008,57629463319827)⟩⟩
private theorem minor310Cell8Weight15Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (684508033/5000000000 : ℝ)≤minorWeight p (229717/300000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (229717/300000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((684508033/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight15Corner1.range
    (RatInterval.point (229717/300000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight15Corner2 : MinorBoxPowers := ⟨⟨(7570087421008,7572775863271),(7570087421008,7572775863271)⟩,⟨(8236239158533,8238277893313),(8236239158533,8238277893313)⟩,⟨(12002120148673,12004917876450),(12002120148673,12004917876450)⟩,⟨(8427100197630,8432179719424),(8427100197630,8432179719424)⟩,⟨(55787202424478,55810443633087),(55812576661104,55835834593084)⟩⟩
private theorem minor310Cell8Weight15Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (684508033/5000000000 : ℝ)≤minorWeight p (274517/300000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (274517/300000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((684508033/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight15Corner2.range
    (RatInterval.point (274517/300000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight15Corner3 : MinorBoxPowers := ⟨⟨(7570087421008,7572775863271),(7570087421008,7572775863271)⟩,⟨(12002120148673,12004917876450),(12002120148673,12004917876450)⟩,⟨(12002120148673,12004917876450),(12002120148673,12004917876450)⟩,⟨(9659449558154,9660628097449),(9659449558154,9660628097449)⟩,⟨(69061885549792,69094230703655),(69092341486257,69124708288973)⟩⟩
private theorem minor310Cell8Weight15Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (684508033/5000000000 : ℝ)≤minorWeight p (274517/300000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (274517/300000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((684508033/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight15Corner3.range
    (RatInterval.point (274517/300000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight15 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(229717/300000:ℚ), (274517/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (684508033/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight15Corner0Sound p hp) (minor310Cell8Weight15Corner1Sound p hp) (minor310Cell8Weight15Corner2Sound p hp) (minor310Cell8Weight15Corner3Sound p hp)


private def minor310Cell8Weight16Corner0 : MinorBoxPowers := ⟨⟨(8236239158533,8238277893313),(8236239158533,8238277893313)⟩,⟨(8236239158533,8238277893313),(8236239158533,8238277893313)⟩,⟨(7570087421008,7572775863271),(7570087421008,7572775863271)⟩,⟨(8688533568660,8692835485485),(8688533568660,8692835485485)⟩,⟨(43683783009550,43699392143118),(43704446395324,43720067922235)⟩⟩
private theorem minor310Cell8Weight16Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1650665853/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (274517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (274517/300000:ℚ))
  have h0 : (((1650665853/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (274517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight16Corner1 : MinorBoxPowers := ⟨⟨(8236239158533,8238277893313),(8236239158533,8238277893313)⟩,⟨(12002120148673,12004917876450),(12002120148673,12004917876450)⟩,⟨(7570087421008,7572775863271),(7570087421008,7572775863271)⟩,⟨(9959114021737,9959257692779),(9959114021737,9959257692779)⟩,⟨(55787202424478,55810443633087),(55812576661104,55835834593084)⟩⟩
private theorem minor310Cell8Weight16Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1650665853/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (274517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (274517/300000:ℚ))
  have h0 : (((1650665853/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (274517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight16Corner2 : MinorBoxPowers := ⟨⟨(12002120148673,12004917876450),(12002120148673,12004917876450)⟩,⟨(8236239158533,8238277893313),(8236239158533,8238277893313)⟩,⟨(7570087421008,7572775863271),(7570087421008,7572775863271)⟩,⟨(9959114021737,9959257692779),(9959114021737,9959257692779)⟩,⟨(55787202424478,55810443633087),(55812576661104,55835834593084)⟩⟩
private theorem minor310Cell8Weight16Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1650665853/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (274517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (274517/300000:ℚ))
  have h0 : (((1650665853/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (274517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight16Corner3 : MinorBoxPowers := ⟨⟨(12002120148673,12004917876450),(12002120148673,12004917876450)⟩,⟨(12002120148673,12004917876450),(12002120148673,12004917876450)⟩,⟨(7570087421008,7572775863271),(7570087421008,7572775863271)⟩,⟨(11410179561868,11415499671399),(11410179561868,11415499671399)⟩,⟨(69061885549792,69094230703655),(69092341486257,69124708288973)⟩⟩
private theorem minor310Cell8Weight16Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1650665853/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (274517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (274517/300000:ℚ))
  have h0 : (((1650665853/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (274517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight16 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(229717/300000:ℚ), (274517/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1650665853/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(229717/300000:ℚ), (274517/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight16Corner0Sound p hp) (minor310Cell8Weight16Corner1Sound p hp) (minor310Cell8Weight16Corner2Sound p hp) (minor310Cell8Weight16Corner3Sound p hp)


private theorem minor310Cell8Weight17First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(7483/300000:ℚ), (88283/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (88283/300000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (88283/300000 : ℝ)
  have h2 : (⟨(88283/300000:ℚ), (88283/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (88283/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(93939723/10000000000000:ℚ), (216841924711/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7483/300000:ℚ) (93939723,95336998)) (right:=powerIntervalFromScaled (88283/300000:ℚ) (215783521721,216841924711)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(72220814806049/10000000000000:ℚ), (3620170454531/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72220814806049,72403409090620)) (right:=powerIntervalFromScaled (47/25:ℚ) (72220814806049,72403409090620)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(18055227186443/2500000000000:ℚ), (72620251015331/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(81754068700213/10000000000000:ℚ), (82496605153417/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(215783521721/10000000000000:ℚ), (216841924711/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (88283/300000:ℚ) (215783521721,216841924711)) (right:=powerIntervalFromScaled (88283/300000:ℚ) (215783521721,216841924711)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(891617511751/10000000000000:ℚ), (179371640121/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(10107151312451/1250000000000:ℚ), (40802493820833/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (10107151312451/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight17Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((88283/300000 : ℝ)^p+(47/25 : ℝ)^p) (88283/300000 : ℝ) := by
  let v0 : ℝ := (88283/300000 : ℝ)
  have h0 : (⟨(88283/300000:ℚ), (88283/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (88283/300000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(215783521721/10000000000000:ℚ), (216841924711/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (88283/300000:ℚ) (215783521721,216841924711)) (right:=powerIntervalFromScaled (88283/300000:ℚ) (215783521721,216841924711)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(72220814806049/10000000000000:ℚ), (3620170454531/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72220814806049,72403409090620)) (right:=powerIntervalFromScaled (47/25:ℚ) (72220814806049,72403409090620)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(7243659832777/1000000000000:ℚ), (72620251015331/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(16399645861407/2000000000000:ℚ), (82496605153417/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(891617511751/10000000000000:ℚ), (179371640121/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(8110137110643/1000000000000:ℚ), (40802493820833/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (8110137110643/1000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell8Weight17Data : MinorBoxPowers := ⟨⟨(215783521721,216841924711),(215783521721,216841924711)⟩,⟨(215783521721,216841924711),(215783521721,216841924711)⟩,⟨(72220814806049,72403409090620),(72220814806049,72403409090620)⟩,⟨(620887964385,626993725454),(620887964385,626993725454)⟩,⟨(280230707755937,280457119079369),(281429181454984,281656852335981)⟩⟩

private theorem minor310Cell8Weight17 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(7483/300000:ℚ), (88283/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(7483/300000:ℚ), (88283/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(11187099/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(7483/300000:ℚ), (88283/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(7483/300000:ℚ), (88283/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight17First p hp y hy)
  have boundY : minorWeight p (88283/300000 : ℝ) y (47/25 : ℝ)≤minorWeight p (88283/300000 : ℝ) (88283/300000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (88283/300000 : ℝ) y,minorWeight_swap p (88283/300000 : ℝ) (88283/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(88283/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell8Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (88283/300000:ℚ)) (RatInterval.point_contains (88283/300000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell8Weight17Data.range (RatInterval.point (88283/300000:ℚ)) (RatInterval.point (88283/300000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((11187099/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell8Weight18First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(7483/300000 : ℝ)^p) (88283/300000 : ℝ) := by
  let v0 : ℝ := (7483/300000 : ℝ)
  have h0 : (⟨(7483/300000:ℚ), (7483/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7483/300000:ℚ)
  let v2 : ℝ := (88283/300000 : ℝ)
  have h2 : (⟨(88283/300000:ℚ), (88283/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (88283/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(72220814806049/10000000000000:ℚ), (26383309280399/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72220814806049,72403409090620)) (right:=powerIntervalFromScaled (53/25:ℚ) (105216515849894,105533237121596)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(93939723/10000000000000:ℚ), (47668499/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7483/300000:ℚ) (93939723,95336998)) (right:=powerIntervalFromScaled (7483/300000:ℚ) (93939723,95336998)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(18055227186443/2500000000000:ℚ), (52766666229297/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(81754068700213/10000000000000:ℚ), (119885865672963/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(215783521721/10000000000000:ℚ), (216841924711/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (88283/300000:ℚ) (215783521721,216841924711)) (right:=powerIntervalFromScaled (88283/300000:ℚ) (215783521721,216841924711)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(891617511751/10000000000000:ℚ), (179371640121/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(10107151312451/1250000000000:ℚ), (29748562040303/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (10107151312451/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight18Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((88283/300000 : ℝ)^p+(7483/300000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (88283/300000 : ℝ)
  have h0 : (⟨(88283/300000:ℚ), (88283/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (88283/300000:ℚ)
  let v2 : ℝ := (7483/300000 : ℝ)
  have h2 : (⟨(7483/300000:ℚ), (7483/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7483/300000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(215783521721/10000000000000:ℚ), (216841924711/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (88283/300000:ℚ) (215783521721,216841924711)) (right:=powerIntervalFromScaled (88283/300000:ℚ) (215783521721,216841924711)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(93939723/10000000000000:ℚ), (47668499/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7483/300000:ℚ) (93939723,95336998)) (right:=powerIntervalFromScaled (7483/300000:ℚ) (93939723,95336998)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(53969365361/2500000000000:ℚ), (216937261709/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(122186643177/5000000000000:ℚ), (123220364651/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(72220814806049/10000000000000:ℚ), (3620170454531/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72220814806049,72403409090620)) (right:=powerIntervalFromScaled (47/25:ℚ) (72220814806049,72403409090620)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(149208203389297/5000000000000:ℚ), (59892099999761/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-299216126712451/10000000000000:ℚ), (-74542491512323/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-74542491512323/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell8Weight18Data : MinorBoxPowers := ⟨⟨(215783521721,216841924711),(215783521721,216841924711)⟩,⟨(72220814806049,72403409090620),(72220814806049,72403409090620)⟩,⟨(93939723,95336998),(93939723,95336998)⟩,⟨(5104461557602,5116562490812),(5104461557602,5116562490812)⟩,⟨(278833857122000,279058801969410),(280023060461757,280249253680733)⟩⟩

private theorem minor310Cell8Weight18 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(7483/300000:ℚ), (88283/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(7483/300000:ℚ), (88283/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(7483/300000 : ℝ)^p) : minorWeight p x y z≤(183498609/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(7483/300000:ℚ), (88283/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(7483/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight18First p hp y hy)
  have boundY : minorWeight p (88283/300000 : ℝ) y (7483/300000 : ℝ)≤minorWeight p (88283/300000 : ℝ) (47/25 : ℝ) (7483/300000 : ℝ) := by
    rw [minorWeight_swap p (88283/300000 : ℝ) y,minorWeight_swap p (88283/300000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(88283/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell8Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (88283/300000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (7483/300000:ℚ))
  have exactUpper : ((minor310Cell8Weight18Data.range (RatInterval.point (88283/300000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (7483/300000:ℚ))).hi:ℝ)≤
      (((183498609/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell8Weight19Corner0 : MinorBoxPowers := ⟨⟨(8941238430667,8942514826375),(8941238430667,8942514826375)⟩,⟨(8941238430667,8942514826375),(8941238430667,8942514826375)⟩,⟨(25852798662815,25884178945283),(25852798662815,25884178945283)⟩,⟨(9221214240246,9223847154793),(9221214240246,9223847154793)⟩,⟨(119414168229974,119485949035345),(119569928245789,119641840468979)⟩⟩
private theorem minor310Cell8Weight19Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (3959177/62500000 : ℝ)≤minorWeight p (289483/300000 : ℝ) (289483/300000 : ℝ) (406283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (289483/300000:ℚ))
    (RatInterval.point_contains (289483/300000:ℚ)) (RatInterval.point_contains (406283/300000:ℚ))
  have h0 : (((3959177/62500000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight19Corner0.range
    (RatInterval.point (289483/300000:ℚ)) (RatInterval.point (289483/300000:ℚ))
    (RatInterval.point (406283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight19Corner1 : MinorBoxPowers := ⟨⟨(8941238430667,8942514826375),(8941238430667,8942514826375)⟩,⟨(25852798662815,25884178945283),(25852798662815,25884178945283)⟩,⟨(25852798662815,25884178945283),(25852798662815,25884178945283)⟩,⟨(13537822671020,13552320316444),(13537822671020,13552320316444)⟩,⟨(206860489927892,207012394262837),(207227730177007,207379993317997)⟩⟩
private theorem minor310Cell8Weight19Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (3959177/62500000 : ℝ)≤minorWeight p (289483/300000 : ℝ) (406283/300000 : ℝ) (406283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (289483/300000:ℚ))
    (RatInterval.point_contains (406283/300000:ℚ)) (RatInterval.point_contains (406283/300000:ℚ))
  have h0 : (((3959177/62500000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight19Corner1.range
    (RatInterval.point (289483/300000:ℚ)) (RatInterval.point (406283/300000:ℚ))
    (RatInterval.point (406283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight19Corner2 : MinorBoxPowers := ⟨⟨(25852798662815,25884178945283),(25852798662815,25884178945283)⟩,⟨(8941238430667,8942514826375),(8941238430667,8942514826375)⟩,⟨(25852798662815,25884178945283),(25852798662815,25884178945283)⟩,⟨(13537822671020,13552320316444),(13537822671020,13552320316444)⟩,⟨(206860489927892,207012394262837),(207227730177007,207379993317997)⟩⟩
private theorem minor310Cell8Weight19Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (3959177/62500000 : ℝ)≤minorWeight p (406283/300000 : ℝ) (289483/300000 : ℝ) (406283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (406283/300000:ℚ))
    (RatInterval.point_contains (289483/300000:ℚ)) (RatInterval.point_contains (406283/300000:ℚ))
  have h0 : (((3959177/62500000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight19Corner2.range
    (RatInterval.point (406283/300000:ℚ)) (RatInterval.point (289483/300000:ℚ))
    (RatInterval.point (406283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight19Corner3 : MinorBoxPowers := ⟨⟨(25852798662815,25884178945283),(25852798662815,25884178945283)⟩,⟨(25852798662815,25884178945283),(25852798662815,25884178945283)⟩,⟨(25852798662815,25884178945283),(25852798662815,25884178945283)⟩,⟨(19869436212069,19917700768499),(19869436212069,19917700768499)⟩,⟨(312761059844892,313022083913952),(313399375428054,313661087178478)⟩⟩
private theorem minor310Cell8Weight19Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (3959177/62500000 : ℝ)≤minorWeight p (406283/300000 : ℝ) (406283/300000 : ℝ) (406283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (406283/300000:ℚ))
    (RatInterval.point_contains (406283/300000:ℚ)) (RatInterval.point_contains (406283/300000:ℚ))
  have h0 : (((3959177/62500000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight19Corner3.range
    (RatInterval.point (406283/300000:ℚ)) (RatInterval.point (406283/300000:ℚ))
    (RatInterval.point (406283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight19 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(289483/300000:ℚ), (406283/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(289483/300000:ℚ), (406283/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(289483/300000:ℚ), (406283/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (3959177/62500000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(289483/300000:ℚ), (406283/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight19Corner0Sound p hp) (minor310Cell8Weight19Corner1Sound p hp) (minor310Cell8Weight19Corner2Sound p hp) (minor310Cell8Weight19Corner3Sound p hp)


private def minor310Cell8Weight20Corner0 : MinorBoxPowers := ⟨⟨(4040899194115,4045572214076),(4040899194115,4045572214076)⟩,⟨(7831058600971,7833501067390),(7831058600971,7833501067390)⟩,⟨(12542130348937,12545759094439),(12542130348937,12545759094439)⟩,⟨(6591521570551,6601202447310),(6591521570551,6601202447310)⟩,⟨(44824277022031,44840573706477),(44857436472785,44873753253655)⟩⟩
private theorem minor310Cell8Weight20Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (161900353/1250000000 : ℝ)≤minorWeight p (224717/300000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (224717/300000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((161900353/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight20Corner0.range
    (RatInterval.point (224717/300000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight20Corner1 : MinorBoxPowers := ⟨⟨(4040899194115,4045572214076),(4040899194115,4045572214076)⟩,⟨(12542130348937,12545759094439),(12542130348937,12545759094439)⟩,⟨(12542130348937,12545759094439),(12542130348937,12545759094439)⟩,⟨(7818594409373,7825372000343),(7818594409373,7825372000343)⟩,⟨(60297987637024,60324244587178),(60339506764115,60365791862176)⟩⟩
private theorem minor310Cell8Weight20Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (161900353/1250000000 : ℝ)≤minorWeight p (224717/300000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (224717/300000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((161900353/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight20Corner1.range
    (RatInterval.point (224717/300000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight20Corner2 : MinorBoxPowers := ⟨⟨(8010948566543,8013215003747),(8010948566543,8013215003747)⟩,⟨(7831058600971,7833501067390),(7831058600971,7833501067390)⟩,⟨(12542130348937,12545759094439),(12542130348937,12545759094439)⟩,⟨(8445920872011,8450945354505),(8445920872011,8450945354505)⟩,⟨(57741919720213,57766457322588),(57770429684579,57794986315188)⟩⟩
private theorem minor310Cell8Weight20Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (161900353/1250000000 : ℝ)≤minorWeight p (279517/300000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (279517/300000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((161900353/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight20Corner2.range
    (RatInterval.point (279517/300000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight20Corner3 : MinorBoxPowers := ⟨⟨(8010948566543,8013215003747),(8010948566543,8013215003747)⟩,⟨(12542130348937,12545759094439),(12542130348937,12545759094439)⟩,⟨(12542130348937,12545759094439),(12542130348937,12545759094439)⟩,⟨(10018143161251,10018207329693),(10018143161251,10018207329693)⟩,⟨(74744141138963,74780580269998),(74780295841990,74816761366073)⟩⟩
private theorem minor310Cell8Weight20Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (161900353/1250000000 : ℝ)≤minorWeight p (279517/300000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (279517/300000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((161900353/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight20Corner3.range
    (RatInterval.point (279517/300000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight20 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(224717/300000:ℚ), (279517/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (161900353/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight20Corner0Sound p hp) (minor310Cell8Weight20Corner1Sound p hp) (minor310Cell8Weight20Corner2Sound p hp) (minor310Cell8Weight20Corner3Sound p hp)


private def minor310Cell8Weight21Corner0 : MinorBoxPowers := ⟨⟨(7831058600971,7833501067390),(7831058600971,7833501067390)⟩,⟨(7831058600971,7833501067390),(7831058600971,7833501067390)⟩,⟨(8010948566543,8013215003747),(8010948566543,8013215003747)⟩,⟨(8376720343575,8381946469399),(8376720343575,8381946469399)⟩,⟨(42561334224637,42576273734624),(42582945916010,42597898251804)⟩⟩
private theorem minor310Cell8Weight21Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (787190533/5000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (279517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (279517/300000:ℚ))
  have h0 : (((787190533/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (279517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight21Corner1 : MinorBoxPowers := ⟨⟨(7831058600971,7833501067390),(7831058600971,7833501067390)⟩,⟨(12542130348937,12545759094439),(12542130348937,12545759094439)⟩,⟨(8010948566543,8013215003747),(8010948566543,8013215003747)⟩,⟨(9936124481448,9936348677920),(9936124481448,9936348677920)⟩,⟨(57741919720213,57766457322588),(57770429684579,57794986315188)⟩⟩
private theorem minor310Cell8Weight21Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (787190533/5000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (279517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (279517/300000:ℚ))
  have h0 : (((787190533/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (279517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight21Corner2 : MinorBoxPowers := ⟨⟨(12542130348937,12545759094439),(12542130348937,12545759094439)⟩,⟨(7831058600971,7833501067390),(7831058600971,7833501067390)⟩,⟨(8010948566543,8013215003747),(8010948566543,8013215003747)⟩,⟨(9936124481448,9936348677920),(9936124481448,9936348677920)⟩,⟨(57741919720213,57766457322588),(57770429684579,57794986315188)⟩⟩
private theorem minor310Cell8Weight21Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (787190533/5000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (279517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (279517/300000:ℚ))
  have h0 : (((787190533/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (279517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight21Corner3 : MinorBoxPowers := ⟨⟨(12542130348937,12545759094439),(12542130348937,12545759094439)⟩,⟨(12542130348937,12545759094439),(12542130348937,12545759094439)⟩,⟨(8010948566543,8013215003747),(8010948566543,8013215003747)⟩,⟨(11779009256337,11785826154097),(11779009256337,11785826154097)⟩,⟨(74744141138963,74780580269998),(74780295841990,74816761366073)⟩⟩
private theorem minor310Cell8Weight21Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (787190533/5000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (279517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (279517/300000:ℚ))
  have h0 : (((787190533/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (279517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight21 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(224717/300000:ℚ), (279517/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (787190533/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(224717/300000:ℚ), (279517/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight21Corner0Sound p hp) (minor310Cell8Weight21Corner1Sound p hp) (minor310Cell8Weight21Corner2Sound p hp) (minor310Cell8Weight21Corner3Sound p hp)


private theorem minor310Cell8Weight22First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (97783/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (97783/300000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (97783/300000 : ℝ)
  have h2 : (⟨(97783/300000:ℚ), (97783/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97783/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (74662250103/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (97783/300000:ℚ) (297312818422,298649000412)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(68672341137001/10000000000000:ℚ), (34420767087081/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (68672341137001,68841534174162)) (right:=powerIntervalFromScaled (37/20:ℚ) (68672341137001,68841534174162)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(68672341137001/10000000000000:ℚ), (34570091587287/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15547418033417/2000000000000:ℚ), (78543248086317/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(148656409211/5000000000000:ℚ), (74662250103/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97783/300000:ℚ) (297312818422,298649000412)) (right:=powerIntervalFromScaled (97783/300000:ℚ) (297312818422,298649000412)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1228496565719/10000000000000:ℚ), (247042453141/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(3825093895069/500000000000:ℚ), (38657375760299/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (3825093895069/500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight22Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((97783/300000 : ℝ)^p+(37/20 : ℝ)^p) (97783/300000 : ℝ) := by
  let v0 : ℝ := (97783/300000 : ℝ)
  have h0 : (⟨(97783/300000:ℚ), (97783/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97783/300000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(148656409211/5000000000000:ℚ), (74662250103/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97783/300000:ℚ) (297312818422,298649000412)) (right:=powerIntervalFromScaled (97783/300000:ℚ) (297312818422,298649000412)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(68672341137001/10000000000000:ℚ), (34420767087081/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (68672341137001,68841534174162)) (right:=powerIntervalFromScaled (37/20:ℚ) (68672341137001,68841534174162)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(68969653955423/10000000000000:ℚ), (34570091587287/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(39036824138769/5000000000000:ℚ), (78543248086317/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1228496565719/10000000000000:ℚ), (247042453141/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(76838436011833/10000000000000:ℚ), (38657375760299/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (76838436011833/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell8Weight22Data : MinorBoxPowers := ⟨⟨(297312818422,298649000412),(297312818422,298649000412)⟩,⟨(297312818422,298649000412),(297312818422,298649000412)⟩,⟨(68672341137001,68841534174162),(68672341137001,68841534174162)⟩,⟨(783175074761,790230377263),(783175074761,790230377263)⟩,⟨(258633697366759,258837629369736),(259713161036021,259918206508072)⟩⟩

private theorem minor310Cell8Weight22 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (97783/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (97783/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(15277019/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (97783/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (97783/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight22First p hp y hy)
  have boundY : minorWeight p (97783/300000 : ℝ) y (37/20 : ℝ)≤minorWeight p (97783/300000 : ℝ) (97783/300000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (97783/300000 : ℝ) y,minorWeight_swap p (97783/300000 : ℝ) (97783/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(97783/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell8Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (97783/300000:ℚ)) (RatInterval.point_contains (97783/300000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell8Weight22Data.range (RatInterval.point (97783/300000:ℚ)) (RatInterval.point (97783/300000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((15277019/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell8Weight23First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (97783/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (97783/300000 : ℝ)
  have h2 : (⟨(97783/300000:ℚ), (97783/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97783/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(68672341137001/10000000000000:ℚ), (110287682349011/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (68672341137001,68841534174162)) (right:=powerIntervalFromScaled (43/20:ℚ) (109950512101498,110287682349011)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(68672341137001/10000000000000:ℚ), (110287682349013/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15547418033417/2000000000000:ℚ), (125286807148479/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(148656409211/5000000000000:ℚ), (74662250103/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97783/300000:ℚ) (297312818422,298649000412)) (right:=powerIntervalFromScaled (97783/300000:ℚ) (297312818422,298649000412)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1228496565719/10000000000000:ℚ), (247042453141/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(3825093895069/500000000000:ℚ), (3101457764569/250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (3825093895069/500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight23Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((97783/300000 : ℝ)^p+(0 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (97783/300000 : ℝ)
  have h0 : (⟨(97783/300000:ℚ), (97783/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97783/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(148656409211/5000000000000:ℚ), (74662250103/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97783/300000:ℚ) (297312818422,298649000412)) (right:=powerIntervalFromScaled (97783/300000:ℚ) (297312818422,298649000412)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(148656409211/5000000000000:ℚ), (149324500207/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(336558110453/10000000000000:ℚ), (339265264471/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(68672341137001/10000000000000:ℚ), (34420767087081/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (68672341137001,68841534174162)) (right:=powerIntervalFromScaled (37/20:ℚ) (68672341137001,68841534174162)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(35469264197261/1250000000000:ℚ), (56945717068867/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-142196013616941/5000000000000:ℚ), (-283414848313617/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-283414848313617/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell8Weight23Data : MinorBoxPowers := ⟨⟨(297312818422,298649000412),(297312818422,298649000412)⟩,⟨(68672341137001,68841534174162),(68672341137001,68841534174162)⟩,⟨(0,2),(0,2)⟩,⟨(5629068220801,5640469520294),(5629068220801,5640469520294)⟩,⟨(256770617466568,256972630271993),(257838553983072,258041666492667)⟩⟩

private theorem minor310Cell8Weight23 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (97783/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (97783/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(109834793/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (97783/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight23First p hp y hy)
  have boundY : minorWeight p (97783/300000 : ℝ) y (0 : ℝ)≤minorWeight p (97783/300000 : ℝ) (37/20 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (97783/300000 : ℝ) y,minorWeight_swap p (97783/300000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(97783/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell8Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (97783/300000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell8Weight23Data.range (RatInterval.point (97783/300000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((109834793/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell8Weight24Corner0 : MinorBoxPowers := ⟨⟨(7653939937641,7656550576940),(7653939937641,7656550576940)⟩,⟨(7653939937641,7656550576940),(7653939937641,7656550576940)⟩,⟨(28746781088766,28785574669319),(28746781088766,28785574669319)⟩,⟨(8239026571410,8244647936335),(8239026571410,8244647936335)⟩,⟨(120883468332972,120956490766948),(121086524476379,121159718844300)⟩⟩
private theorem minor310Cell8Weight24Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (113685247/2000000000 : ℝ)≤minorWeight p (275483/300000 : ℝ) (275483/300000 : ℝ) (420283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (275483/300000:ℚ))
    (RatInterval.point_contains (275483/300000:ℚ)) (RatInterval.point_contains (420283/300000:ℚ))
  have h0 : (((113685247/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight24Corner0.range
    (RatInterval.point (275483/300000:ℚ)) (RatInterval.point (275483/300000:ℚ))
    (RatInterval.point (420283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight24Corner1 : MinorBoxPowers := ⟨⟨(7653939937641,7656550576940),(7653939937641,7656550576940)⟩,⟨(28746781088766,28785574669319),(28746781088766,28785574669319)⟩,⟨(28746781088766,28785574669319),(28746781088766,28785574669319)⟩,⟨(13299464101453,13312870823305),(13299464101453,13312870823305)⟩,⟨(233308386038588,233486518808344),(233791301451318,233969920155583)⟩⟩
private theorem minor310Cell8Weight24Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (113685247/2000000000 : ℝ)≤minorWeight p (275483/300000 : ℝ) (420283/300000 : ℝ) (420283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (275483/300000:ℚ))
    (RatInterval.point_contains (420283/300000:ℚ)) (RatInterval.point_contains (420283/300000:ℚ))
  have h0 : (((113685247/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight24Corner1.range
    (RatInterval.point (275483/300000:ℚ)) (RatInterval.point (420283/300000:ℚ))
    (RatInterval.point (420283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight24Corner2 : MinorBoxPowers := ⟨⟨(28746781088766,28785574669319),(28746781088766,28785574669319)⟩,⟨(7653939937641,7656550576940),(7653939937641,7656550576940)⟩,⟨(28746781088766,28785574669319),(28746781088766,28785574669319)⟩,⟨(13299464101453,13312870823305),(13299464101453,13312870823305)⟩,⟨(233308386038588,233486518808344),(233791301451318,233969920155583)⟩⟩
private theorem minor310Cell8Weight24Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (113685247/2000000000 : ℝ)≤minorWeight p (420283/300000 : ℝ) (275483/300000 : ℝ) (420283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (420283/300000:ℚ))
    (RatInterval.point_contains (275483/300000:ℚ)) (RatInterval.point_contains (420283/300000:ℚ))
  have h0 : (((113685247/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight24Corner2.range
    (RatInterval.point (420283/300000:ℚ)) (RatInterval.point (275483/300000:ℚ))
    (RatInterval.point (420283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight24Corner3 : MinorBoxPowers := ⟨⟨(28746781088766,28785574669319),(28746781088766,28785574669319)⟩,⟨(28746781088766,28785574669319),(28746781088766,28785574669319)⟩,⟨(28746781088766,28785574669319),(28746781088766,28785574669319)⟩,⟨(21453401861636,21511343363422),(21453401861636,21511343363422)⟩,⟨(373820245804480,374148396048695),(374668501904432,374997602725528)⟩⟩
private theorem minor310Cell8Weight24Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (113685247/2000000000 : ℝ)≤minorWeight p (420283/300000 : ℝ) (420283/300000 : ℝ) (420283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (420283/300000:ℚ))
    (RatInterval.point_contains (420283/300000:ℚ)) (RatInterval.point_contains (420283/300000:ℚ))
  have h0 : (((113685247/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight24Corner3.range
    (RatInterval.point (420283/300000:ℚ)) (RatInterval.point (420283/300000:ℚ))
    (RatInterval.point (420283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight24 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(275483/300000:ℚ), (420283/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(275483/300000:ℚ), (420283/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(275483/300000:ℚ), (420283/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (113685247/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(275483/300000:ℚ), (420283/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight24Corner0Sound p hp) (minor310Cell8Weight24Corner1Sound p hp) (minor310Cell8Weight24Corner2Sound p hp) (minor310Cell8Weight24Corner3Sound p hp)


private def minor310Cell8Weight25Corner0 : MinorBoxPowers := ⟨⟨(3765582653872,3770276621246),(3765582653872,3770276621246)⟩,⟨(7439672299970,7442479391616),(7439672299970,7442479391616)⟩,⟨(13098446529238,13102962483330),(13098446529238,13102962483330)⟩,⟨(6306935574921,6317180113238),(6306935574921,6317180113238)⟩,⟨(44484170990198,44500261896083),(44521145022740,44537258269024)⟩⟩
private theorem minor310Cell8Weight25Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1222767897/10000000000 : ℝ)≤minorWeight p (73239/100000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (73239/100000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1222767897/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight25Corner0.range
    (RatInterval.point (73239/100000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight25Corner1 : MinorBoxPowers := ⟨⟨(3765582653872,3770276621246),(3765582653872,3770276621246)⟩,⟨(13098446529238,13102962483330),(13098446529238,13102962483330)⟩,⟨(13098446529238,13102962483330),(13098446529238,13102962483330)⟩,⟨(7742190884692,7749170189274),(7742190884692,7749170189274)⟩,⟨(63239929192526,63268197513059),(63288627690954,63316929589635)⟩⟩
private theorem minor310Cell8Weight25Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1222767897/10000000000 : ℝ)≤minorWeight p (73239/100000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (73239/100000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1222767897/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight25Corner1.range
    (RatInterval.point (73239/100000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight25Corner2 : MinorBoxPowers := ⟨⟨(8468980356339,8470775613680),(8468980356339,8470775613680)⟩,⟨(7439672299970,7442479391616),(7439672299970,7442479391616)⟩,⟨(13098446529238,13102962483330),(13098446529238,13102962483330)⟩,⟨(8459179003628,8464164625543),(8459179003628,8464164625543)⟩,⟨(59887751274500,59913730478165),(59919395051703,59945395655283)⟩⟩
private theorem minor310Cell8Weight25Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1222767897/10000000000 : ℝ)≤minorWeight p (94839/100000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (94839/100000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1222767897/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight25Corner2.range
    (RatInterval.point (94839/100000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight25Corner3 : MinorBoxPowers := ⟨⟨(8468980356339,8470775613680),(8468980356339,8470775613680)⟩,⟨(13098446529238,13102962483330),(13098446529238,13102962483330)⟩,⟨(13098446529238,13102962483330),(13098446529238,13102962483330)⟩,⟨(10382837123148,10384215566480),(10382837123148,10384215566480)⟩,⟨(80801931731712,80842850694160),(80844352122336,80885302853636)⟩⟩
private theorem minor310Cell8Weight25Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1222767897/10000000000 : ℝ)≤minorWeight p (94839/100000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (94839/100000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1222767897/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight25Corner3.range
    (RatInterval.point (94839/100000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight25 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(73239/100000:ℚ), (94839/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1222767897/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight25Corner0Sound p hp) (minor310Cell8Weight25Corner1Sound p hp) (minor310Cell8Weight25Corner2Sound p hp) (minor310Cell8Weight25Corner3Sound p hp)


private def minor310Cell8Weight26Corner0 : MinorBoxPowers := ⟨⟨(7439672299970,7442479391616),(7439672299970,7442479391616)⟩,⟨(7439672299970,7442479391616),(7439672299970,7442479391616)⟩,⟨(8468980356339,8470775613680),(8468980356339,8470775613680)⟩,⟨(8071273118326,8077365074202),(8071273118326,8077365074202)⟩,⟨(41584645216313,41599007892651),(41606827370799,41621203086709)⟩⟩
private theorem minor310Cell8Weight26Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1502671243/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (94839/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (94839/100000:ℚ))
  have h0 : (((1502671243/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (94839/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight26Corner1 : MinorBoxPowers := ⟨⟨(7439672299970,7442479391616),(7439672299970,7442479391616)⟩,⟨(13098446529238,13102962483330),(13098446529238,13102962483330)⟩,⟨(8468980356339,8470775613680),(8468980356339,8470775613680)⟩,⟨(9908034801092,9908357133861),(9908034801092,9908357133861)⟩,⟨(59887751274500,59913730478165),(59919395051703,59945395655283)⟩⟩
private theorem minor310Cell8Weight26Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1502671243/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (94839/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (94839/100000:ℚ))
  have h0 : (((1502671243/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (94839/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight26Corner2 : MinorBoxPowers := ⟨⟨(13098446529238,13102962483330),(13098446529238,13102962483330)⟩,⟨(7439672299970,7442479391616),(7439672299970,7442479391616)⟩,⟨(8468980356339,8470775613680),(8468980356339,8470775613680)⟩,⟨(9908034801092,9908357133861),(9908034801092,9908357133861)⟩,⟨(59887751274500,59913730478165),(59919395051703,59945395655283)⟩⟩
private theorem minor310Cell8Weight26Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1502671243/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (94839/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (94839/100000:ℚ))
  have h0 : (((1502671243/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (94839/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight26Corner3 : MinorBoxPowers := ⟨⟨(13098446529238,13102962483330),(13098446529238,13102962483330)⟩,⟨(13098446529238,13102962483330),(13098446529238,13102962483330)⟩,⟨(8468980356339,8470775613680),(8468980356339,8470775613680)⟩,⟨(12154401861279,12162784257265),(12154401861279,12162784257265)⟩,⟨(80801931731712,80842850694160),(80844352122336,80885302853636)⟩⟩
private theorem minor310Cell8Weight26Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1502671243/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (94839/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (94839/100000:ℚ))
  have h0 : (((1502671243/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (94839/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight26 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(73239/100000:ℚ), (94839/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1502671243/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(73239/100000:ℚ), (94839/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight26Corner0Sound p hp) (minor310Cell8Weight26Corner1Sound p hp) (minor310Cell8Weight26Corner2Sound p hp) (minor310Cell8Weight26Corner3Sound p hp)


private theorem minor310Cell8Weight27First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (35761/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (35761/100000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (35761/100000 : ℝ)
  have h2 : (⟨(35761/100000:ℚ), (35761/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35761/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (399281362077/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (35761/100000:ℚ) (397642391434,399281362077)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(65244451911003/10000000000000:ℚ), (4087557642107/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65244451911003,65400922273712)) (right:=powerIntervalFromScaled (91/50:ℚ) (65244451911003,65400922273712)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(65244451911003/10000000000000:ℚ), (65800203635789/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14771343912651/2000000000000:ℚ), (74749031330257/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(198821195717/5000000000000:ℚ), (399281362077/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35761/100000:ℚ) (397642391434,399281362077)) (right:=powerIntervalFromScaled (35761/100000:ℚ) (397642391434,399281362077)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(328611672281/2000000000000:ℚ), (1651427713551/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(9025661481213/1250000000000:ℚ), (18276493242213/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9025661481213/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight27Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((35761/100000 : ℝ)^p+(91/50 : ℝ)^p) (35761/100000 : ℝ) := by
  let v0 : ℝ := (35761/100000 : ℝ)
  have h0 : (⟨(35761/100000:ℚ), (35761/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35761/100000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(198821195717/5000000000000:ℚ), (399281362077/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35761/100000:ℚ) (397642391434,399281362077)) (right:=powerIntervalFromScaled (35761/100000:ℚ) (397642391434,399281362077)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(65244451911003/10000000000000:ℚ), (4087557642107/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65244451911003,65400922273712)) (right:=powerIntervalFromScaled (91/50:ℚ) (65244451911003,65400922273712)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(65642094302437/10000000000000:ℚ), (65800203635789/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(37153425375179/5000000000000:ℚ), (74749031330257/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(328611672281/2000000000000:ℚ), (1651427713551/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(72655423036807/10000000000000:ℚ), (18276493242213/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (72655423036807/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell8Weight27Data : MinorBoxPowers := ⟨⟨(397642391434,399281362077),(397642391434,399281362077)⟩,⟨(397642391434,399281362077),(397642391434,399281362077)⟩,⟨(65244451911003,65400922273712),(65244451911003,65400922273712)⟩,⟨(966822470106,974808838276),(966822470106,974808838276)⟩,⟨(238703772435597,238887347985733),(239675046194051,239859604711160)⟩⟩

private theorem minor310Cell8Weight27 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (35761/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (35761/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(40837597/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (35761/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (35761/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight27First p hp y hy)
  have boundY : minorWeight p (35761/100000 : ℝ) y (91/50 : ℝ)≤minorWeight p (35761/100000 : ℝ) (35761/100000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (35761/100000 : ℝ) y,minorWeight_swap p (35761/100000 : ℝ) (35761/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(35761/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell8Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (35761/100000:ℚ)) (RatInterval.point_contains (35761/100000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell8Weight27Data.range (RatInterval.point (35761/100000:ℚ)) (RatInterval.point (35761/100000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((40837597/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell8Weight28First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (35761/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (35761/100000 : ℝ)
  have h2 : (⟨(35761/100000:ℚ), (35761/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35761/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(65244451911003/10000000000000:ℚ), (57592982350229/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65244451911003,65400922273712)) (right:=powerIntervalFromScaled (109/50:ℚ) (114827454631408,115185964700458)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(65244451911003/10000000000000:ℚ), (5759298235023/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14771343912651/2000000000000:ℚ), (130851255899723/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(198821195717/5000000000000:ℚ), (399281362077/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35761/100000:ℚ) (397642391434,399281362077)) (right:=powerIntervalFromScaled (35761/100000:ℚ) (397642391434,399281362077)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(328611672281/2000000000000:ℚ), (1651427713551/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(9025661481213/1250000000000:ℚ), (64604098769159/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9025661481213/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight28Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((35761/100000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (35761/100000 : ℝ)
  have h0 : (⟨(35761/100000:ℚ), (35761/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35761/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(198821195717/5000000000000:ℚ), (399281362077/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35761/100000:ℚ) (397642391434,399281362077)) (right:=powerIntervalFromScaled (35761/100000:ℚ) (397642391434,399281362077)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(198821195717/5000000000000:ℚ), (399281362079/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(450131187103/10000000000000:ℚ), (226791813661/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(65244451911003/10000000000000:ℚ), (4087557642107/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65244451911003,65400922273712)) (right:=powerIntervalFromScaled (91/50:ℚ) (65244451911003,65400922273712)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(33698759412033/1250000000000:ℚ), (270498214524073/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-27004808333697/1000000000000:ℚ), (-134568245834471/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-134568245834471/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell8Weight28Data : MinorBoxPowers := ⟨⟨(397642391434,399281362077),(397642391434,399281362077)⟩,⟨(65244451911003,65400922273712),(65244451911003,65400922273712)⟩,⟨(0,2),(0,2)⟩,⟨(6139237921207,6149793601184),(6139237921207,6149793601184)⟩,⟨(236293038770003,236474178714205),(237250400214406,237432506686681)⟩⟩

private theorem minor310Cell8Weight28 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (35761/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (35761/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(260261311/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (35761/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight28First p hp y hy)
  have boundY : minorWeight p (35761/100000 : ℝ) y (0 : ℝ)≤minorWeight p (35761/100000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (35761/100000 : ℝ) y,minorWeight_swap p (35761/100000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(35761/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell8Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (35761/100000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell8Weight28Data.range (RatInterval.point (35761/100000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((260261311/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell8Weight29Corner0 : MinorBoxPowers := ⟨⟨(6499058296444,6502631504032),(6499058296444,6502631504032)⟩,⟨(6499058296444,6502631504032),(6499058296444,6502631504032)⟩,⟨(31853762041966,31900929529203),(31853762041966,31900929529203)⟩,⟨(7318330997546,7326380503585),(7318330997546,7326380503585)⟩,⟨(124582667221993,124658834717982),(124836332520685,124912716668199)⟩⟩
private theorem minor310Cell8Weight29Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (490252787/10000000000 : ℝ)≤minorWeight p (87161/100000 : ℝ) (87161/100000 : ℝ) (144761/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (87161/100000:ℚ))
    (RatInterval.point_contains (87161/100000:ℚ)) (RatInterval.point_contains (144761/100000:ℚ))
  have h0 : (((490252787/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight29Corner0.range
    (RatInterval.point (87161/100000:ℚ)) (RatInterval.point (87161/100000:ℚ))
    (RatInterval.point (144761/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight29Corner1 : MinorBoxPowers := ⟨⟨(6499058296444,6502631504032),(6499058296444,6502631504032)⟩,⟨(31853762041966,31900929529203),(31853762041966,31900929529203)⟩,⟨(31853762041966,31900929529203),(31853762041966,31900929529203)⟩,⟨(13010749567627,13022855230365),(13010749567627,13022855230365)⟩,⟨(264557504898862,264767560658538),(265177890097236,265388589056018)⟩⟩
private theorem minor310Cell8Weight29Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (490252787/10000000000 : ℝ)≤minorWeight p (87161/100000 : ℝ) (144761/100000 : ℝ) (144761/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (87161/100000:ℚ))
    (RatInterval.point_contains (144761/100000:ℚ)) (RatInterval.point_contains (144761/100000:ℚ))
  have h0 : (((490252787/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight29Corner1.range
    (RatInterval.point (87161/100000:ℚ)) (RatInterval.point (144761/100000:ℚ))
    (RatInterval.point (144761/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight29Corner2 : MinorBoxPowers := ⟨⟨(31853762041966,31900929529203),(31853762041966,31900929529203)⟩,⟨(6499058296444,6502631504032),(6499058296444,6502631504032)⟩,⟨(31853762041966,31900929529203),(31853762041966,31900929529203)⟩,⟨(13010749567627,13022855230365),(13010749567627,13022855230365)⟩,⟨(264557504898862,264767560658538),(265177890097236,265388589056018)⟩⟩
private theorem minor310Cell8Weight29Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (490252787/10000000000 : ℝ)≤minorWeight p (144761/100000 : ℝ) (87161/100000 : ℝ) (144761/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (144761/100000:ℚ))
    (RatInterval.point_contains (87161/100000:ℚ)) (RatInterval.point_contains (144761/100000:ℚ))
  have h0 : (((490252787/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight29Corner2.range
    (RatInterval.point (144761/100000:ℚ)) (RatInterval.point (87161/100000:ℚ))
    (RatInterval.point (144761/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight29Corner3 : MinorBoxPowers := ⟨⟨(31853762041966,31900929529203),(31853762041966,31900929529203)⟩,⟨(31853762041966,31900929529203),(31853762041966,31900929529203)⟩,⟨(31853762041966,31900929529203),(31853762041966,31900929529203)⟩,⟨(23105489024045,23173966633629),(23105489024045,23173966633629)⟩,⟨(444196193294620,444604703915969),(445302230553005,445712026937548)⟩⟩
private theorem minor310Cell8Weight29Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (490252787/10000000000 : ℝ)≤minorWeight p (144761/100000 : ℝ) (144761/100000 : ℝ) (144761/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (144761/100000:ℚ))
    (RatInterval.point_contains (144761/100000:ℚ)) (RatInterval.point_contains (144761/100000:ℚ))
  have h0 : (((490252787/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight29Corner3.range
    (RatInterval.point (144761/100000:ℚ)) (RatInterval.point (144761/100000:ℚ))
    (RatInterval.point (144761/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight29 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(87161/100000:ℚ), (144761/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(87161/100000:ℚ), (144761/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(87161/100000:ℚ), (144761/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (490252787/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(87161/100000:ℚ), (144761/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight29Corner0Sound p hp) (minor310Cell8Weight29Corner1Sound p hp) (minor310Cell8Weight29Corner2Sound p hp) (minor310Cell8Weight29Corner3Sound p hp)


private def minor310Cell8Weight30Corner0 : MinorBoxPowers := ⟨⟨(3503328576539,3508018628549),(3503328576539,3508018628549)⟩,⟨(7061826426009,7064960639035),(7061826426009,7064960639035)⟩,⟨(13671326483363,13676787646526),(13671326483363,13676787646526)⟩,⟨(6029224953828,6039976029957),(6029224953828,6039976029957)⟩,⟨(44277577539204,44293543754786),(44318377991581,44334368813954)⟩⟩
private theorem minor310Cell8Weight30Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1152067401/10000000000 : ℝ)≤minorWeight p (214717/300000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (214717/300000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1152067401/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight30Corner0.range
    (RatInterval.point (214717/300000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight30Corner1 : MinorBoxPowers := ⟨⟨(3503328576539,3508018628549),(3503328576539,3508018628549)⟩,⟨(13671326483363,13676787646526),(13671326483363,13676787646526)⟩,⟨(13671326483363,13676787646526),(13671326483363,13676787646526)⟩,⟨(7660375659528,7667568028576),(7660375659528,7667568028576)⟩,⟨(66405417637318,66435887198717),(66461916917793,66492426105752)⟩⟩
private theorem minor310Cell8Weight30Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1152067401/10000000000 : ℝ)≤minorWeight p (214717/300000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (214717/300000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1152067401/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight30Corner1.range
    (RatInterval.point (214717/300000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight30Corner2 : MinorBoxPowers := ⟨⟨(8944532130807,8945804794182),(8944532130807,8945804794182)⟩,⟨(7061826426009,7064960639035),(7061826426009,7064960639035)⟩,⟨(13671326483363,13676787646526),(13671326483363,13676787646526)⟩,⟨(8466871452666,8471834493984),(8466871452666,8471834493984)⟩,⟨(62232939819308,62260515858017),(62267722612134,62295322497693)⟩⟩
private theorem minor310Cell8Weight30Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1152067401/10000000000 : ℝ)≤minorWeight p (289517/300000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (289517/300000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1152067401/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight30Corner2.range
    (RatInterval.point (289517/300000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight30Corner3 : MinorBoxPowers := ⟨⟨(8944532130807,8945804794182),(8944532130807,8945804794182)⟩,⟨(13671326483363,13676787646526),(13671326483363,13676787646526)⟩,⟨(13671326483363,13676787646526),(13671326483363,13676787646526)⟩,⟨(10754739255133,10757504734866),(10754739255133,10757504734866)⟩,⟨(87254100317181,87299911800049),(87303390201790,87349239516576)⟩⟩
private theorem minor310Cell8Weight30Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1152067401/10000000000 : ℝ)≤minorWeight p (289517/300000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (289517/300000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1152067401/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight30Corner3.range
    (RatInterval.point (289517/300000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight30 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(214717/300000:ℚ), (289517/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1152067401/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight30Corner0Sound p hp) (minor310Cell8Weight30Corner1Sound p hp) (minor310Cell8Weight30Corner2Sound p hp) (minor310Cell8Weight30Corner3Sound p hp)


private def minor310Cell8Weight31Corner0 : MinorBoxPowers := ⟨⟨(7061826426009,7064960639035),(7061826426009,7064960639035)⟩,⟨(7061826426009,7064960639035),(7061826426009,7064960639035)⟩,⟨(8944532130807,8945804794182),(8944532130807,8945804794182)⟩,⟨(7772163645471,7779064132894),(7772163645471,7779064132894)⟩,⟨(40749490312939,40763364152294),(40771881921376,40785768813334)⟩⟩
private theorem minor310Cell8Weight31Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (717601063/5000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (289517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (289517/300000:ℚ))
  have h0 : (((717601063/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (289517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight31Corner1 : MinorBoxPowers := ⟨⟨(7061826426009,7064960639035),(7061826426009,7064960639035)⟩,⟨(13671326483363,13676787646526),(13671326483363,13676787646526)⟩,⟨(8944532130807,8945804794182),(8944532130807,8945804794182)⟩,⟨(9874850195104,9875288104090),(9874850195104,9875288104090)⟩,⟨(62232939819308,62260515858017),(62267722612134,62295322497693)⟩⟩
private theorem minor310Cell8Weight31Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (717601063/5000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (289517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (289517/300000:ℚ))
  have h0 : (((717601063/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (289517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight31Corner2 : MinorBoxPowers := ⟨⟨(13671326483363,13676787646526),(13671326483363,13676787646526)⟩,⟨(7061826426009,7064960639035),(7061826426009,7064960639035)⟩,⟨(8944532130807,8945804794182),(8944532130807,8945804794182)⟩,⟨(9874850195104,9875288104090),(9874850195104,9875288104090)⟩,⟨(62232939819308,62260515858017),(62267722612134,62295322497693)⟩⟩
private theorem minor310Cell8Weight31Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (717601063/5000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (289517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (289517/300000:ℚ))
  have h0 : (((717601063/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (289517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight31Corner3 : MinorBoxPowers := ⟨⟨(13671326483363,13676787646526),(13671326483363,13676787646526)⟩,⟨(13671326483363,13676787646526),(13671326483363,13676787646526)⟩,⟨(8944532130807,8945804794182),(8944532130807,8945804794182)⟩,⟨(12536381430045,12546399023981),(12536381430045,12546399023981)⟩,⟨(87254100317181,87299911800049),(87303390201790,87349239516576)⟩⟩
private theorem minor310Cell8Weight31Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (717601063/5000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (289517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (289517/300000:ℚ))
  have h0 : (((717601063/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (289517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight31 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(214717/300000:ℚ), (289517/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (717601063/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(214717/300000:ℚ), (289517/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight31Corner0Sound p hp) (minor310Cell8Weight31Corner1Sound p hp) (minor310Cell8Weight31Corner2Sound p hp) (minor310Cell8Weight31Corner3Sound p hp)


private theorem minor310Cell8Weight32First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (116783/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (116783/300000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (116783/300000 : ℝ)
  have h2 : (⟨(116783/300000:ℚ), (116783/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (116783/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (520821883223/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (116783/300000:ℚ) (518860078541,520821883223)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(3870933498871/625000000000:ℚ), (62079342016143/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61934935981936,62079342016143)) (right:=powerIntervalFromScaled (179/100:ℚ) (61934935981936,62079342016143)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3870933498871/625000000000:ℚ), (31300081949683/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(70110347531551/10000000000000:ℚ), (888922327371/125000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(518860078541/10000000000000:ℚ), (520821883223/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (116783/300000:ℚ) (518860078541,520821883223)) (right:=powerIntervalFromScaled (116783/300000:ℚ) (518860078541,520821883223)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2143929844531/10000000000000:ℚ), (2154119309011/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(3397811411127/500000000000:ℚ), (68969856345149/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (3397811411127/500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight32Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((116783/300000 : ℝ)^p+(179/100 : ℝ)^p) (116783/300000 : ℝ) := by
  let v0 : ℝ := (116783/300000 : ℝ)
  have h0 : (⟨(116783/300000:ℚ), (116783/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (116783/300000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(518860078541/10000000000000:ℚ), (520821883223/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (116783/300000:ℚ) (518860078541,520821883223)) (right:=powerIntervalFromScaled (116783/300000:ℚ) (518860078541,520821883223)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(3870933498871/625000000000:ℚ), (62079342016143/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61934935981936,62079342016143)) (right:=powerIntervalFromScaled (179/100:ℚ) (61934935981936,62079342016143)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(62453796060477/10000000000000:ℚ), (31300081949683/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(70697697140459/10000000000000:ℚ), (888922327371/125000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2143929844531/10000000000000:ℚ), (2154119309011/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(8567947228931/1250000000000:ℚ), (68969856345149/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (8567947228931/1250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell8Weight32Data : MinorBoxPowers := ⟨⟨(518860078541,520821883223),(518860078541,520821883223)⟩,⟨(518860078541,520821883223),(518860078541,520821883223)⟩,⟨(61934935981936,62079342016143),(61934935981936,62079342016143)⟩,⟨(1172376279839,1181258525572),(1172376279839,1181258525572)⟩,⟨(220367189017863,220532391641254),(221240290945772,221406360244594)⟩⟩

private theorem minor310Cell8Weight32 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (116783/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (116783/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(26802051/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (116783/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (116783/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight32First p hp y hy)
  have boundY : minorWeight p (116783/300000 : ℝ) y (179/100 : ℝ)≤minorWeight p (116783/300000 : ℝ) (116783/300000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (116783/300000 : ℝ) y,minorWeight_swap p (116783/300000 : ℝ) (116783/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(116783/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell8Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (116783/300000:ℚ)) (RatInterval.point_contains (116783/300000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell8Weight32Data.range (RatInterval.point (116783/300000:ℚ)) (RatInterval.point (116783/300000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((26802051/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell8Weight33First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (116783/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (116783/300000 : ℝ)
  have h2 : (⟨(116783/300000:ℚ), (116783/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (116783/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(3870933498871/625000000000:ℚ), (30057591576573/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61934935981936,62079342016143)) (right:=powerIntervalFromScaled (221/100:ℚ) (119849603387348,120230366306292)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3870933498871/625000000000:ℚ), (60115183153147/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(70110347531551/10000000000000:ℚ), (2731633922479/200000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(518860078541/10000000000000:ℚ), (520821883223/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (116783/300000:ℚ) (518860078541,520821883223)) (right:=powerIntervalFromScaled (116783/300000:ℚ) (518860078541,520821883223)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2143929844531/10000000000000:ℚ), (2154119309011/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(3397811411127/500000000000:ℚ), (134437766279419/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (3397811411127/500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight33Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((116783/300000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (116783/300000 : ℝ)
  have h0 : (⟨(116783/300000:ℚ), (116783/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (116783/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(518860078541/10000000000000:ℚ), (520821883223/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (116783/300000:ℚ) (518860078541,520821883223)) (right:=powerIntervalFromScaled (116783/300000:ℚ) (518860078541,520821883223)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(518860078541/10000000000000:ℚ), (20832875329/400000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(146837402227/2500000000000:ℚ), (36978353709/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(3870933498871/625000000000:ℚ), (62079342016143/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61934935981936,62079342016143)) (right:=powerIntervalFromScaled (179/100:ℚ) (61934935981936,62079342016143)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(255915155477359/10000000000000:ℚ), (16047509911173/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-12808640448493/500000000000:ℚ), (-51064700363603/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-51064700363603/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell8Weight33Data : MinorBoxPowers := ⟨⟨(518860078541,520821883223),(518860078541,520821883223)⟩,⟨(61934935981936,62079342016143),(61934935981936,62079342016143)⟩,⟨(0,2),(0,2)⟩,⟨(6633986061187,6643579082889),(6633986061187,6643579082889)⟩,⟨(217324072358966,217486260844895),(218180784615319,218343820616090)⟩⟩

private theorem minor310Cell8Weight33 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (116783/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (116783/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(305699181/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (116783/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight33First p hp y hy)
  have boundY : minorWeight p (116783/300000 : ℝ) y (0 : ℝ)≤minorWeight p (116783/300000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (116783/300000 : ℝ) y,minorWeight_swap p (116783/300000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(116783/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell8Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (116783/300000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell8Weight33Data.range (RatInterval.point (116783/300000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((305699181/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell8Weight34Corner0 : MinorBoxPowers := ⟨⟨(5468976176369,5473187608896),(5468976176369,5473187608896)⟩,⟨(5468976176369,5473187608896),(5468976176369,5473187608896)⟩,⟨(35181790551549,35238357953836),(35181790551549,35238357953836)⟩,⟨(6458261028835,6468211338328),(6458261028835,6468211338328)⟩,⟨(130558383717849,130639687718010),(130867746847793,130949318597634)⟩⟩
private theorem minor310Cell8Weight34Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (52418421/1250000000 : ℝ)≤minorWeight p (247483/300000 : ℝ) (247483/300000 : ℝ) (448283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (247483/300000:ℚ))
    (RatInterval.point_contains (247483/300000:ℚ)) (RatInterval.point_contains (448283/300000:ℚ))
  have h0 : (((52418421/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight34Corner0.range
    (RatInterval.point (247483/300000:ℚ)) (RatInterval.point (247483/300000:ℚ))
    (RatInterval.point (448283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight34Corner1 : MinorBoxPowers := ⟨⟨(5468976176369,5473187608896),(5468976176369,5473187608896)⟩,⟨(35181790551549,35238357953836),(35181790551549,35238357953836)⟩,⟨(35181790551549,35238357953836),(35181790551549,35238357953836)⟩,⟨(12672083022368,12682691544262),(12672083022368,12682691544262)⟩,⟨(301152761608441,301401335406922),(301936413309645,302185824229298)⟩⟩
private theorem minor310Cell8Weight34Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (52418421/1250000000 : ℝ)≤minorWeight p (247483/300000 : ℝ) (448283/300000 : ℝ) (448283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (247483/300000:ℚ))
    (RatInterval.point_contains (448283/300000:ℚ)) (RatInterval.point_contains (448283/300000:ℚ))
  have h0 : (((52418421/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight34Corner1.range
    (RatInterval.point (247483/300000:ℚ)) (RatInterval.point (448283/300000:ℚ))
    (RatInterval.point (448283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight34Corner2 : MinorBoxPowers := ⟨⟨(35181790551549,35238357953836),(35181790551549,35238357953836)⟩,⟨(5468976176369,5473187608896),(5468976176369,5473187608896)⟩,⟨(35181790551549,35238357953836),(35181790551549,35238357953836)⟩,⟨(12672083022368,12682691544262),(12672083022368,12682691544262)⟩,⟨(301152761608441,301401335406922),(301936413309645,302185824229298)⟩⟩
private theorem minor310Cell8Weight34Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (52418421/1250000000 : ℝ)≤minorWeight p (448283/300000 : ℝ) (247483/300000 : ℝ) (448283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (448283/300000:ℚ))
    (RatInterval.point_contains (247483/300000:ℚ)) (RatInterval.point_contains (448283/300000:ℚ))
  have h0 : (((52418421/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight34Corner2.range
    (RatInterval.point (448283/300000:ℚ)) (RatInterval.point (247483/300000:ℚ))
    (RatInterval.point (448283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight34Corner3 : MinorBoxPowers := ⟨⟨(35181790551549,35238357953836),(35181790551549,35238357953836)⟩,⟨(35181790551549,35238357953836),(35181790551549,35238357953836)⟩,⟨(35181790551549,35238357953836),(35181790551549,35238357953836)⟩,⟨(24826289638112,24906188227551),(24826289638112,24906188227551)⟩,⟨(524940168969900,525444201003737),(526359519915364,526865259483669)⟩⟩
private theorem minor310Cell8Weight34Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (52418421/1250000000 : ℝ)≤minorWeight p (448283/300000 : ℝ) (448283/300000 : ℝ) (448283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (448283/300000:ℚ))
    (RatInterval.point_contains (448283/300000:ℚ)) (RatInterval.point_contains (448283/300000:ℚ))
  have h0 : (((52418421/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight34Corner3.range
    (RatInterval.point (448283/300000:ℚ)) (RatInterval.point (448283/300000:ℚ))
    (RatInterval.point (448283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight34 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(247483/300000:ℚ), (448283/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(247483/300000:ℚ), (448283/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(247483/300000:ℚ), (448283/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (52418421/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(247483/300000:ℚ), (448283/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight34Corner0Sound p hp) (minor310Cell8Weight34Corner1Sound p hp) (minor310Cell8Weight34Corner2Sound p hp) (minor310Cell8Weight34Corner3Sound p hp)


private def minor310Cell8Weight35Corner0 : MinorBoxPowers := ⟨⟨(3253799808695,3258462893706),(3253799808695,3258462893706)⟩,⟨(6697267717999,6700693130941),(6697267717999,6700693130941)⟩,⟨(14261028473838,14267494673775),(14261028473838,14267494673775)⟩,⟨(5758354281963,5769556106744),(5758354281963,5769556106744)⟩,⟨(44202727669855,44218648767119),(44247396321892,44263344341019)⟩⟩
private theorem minor310Cell8Weight35Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1083394373/10000000000 : ℝ)≤minorWeight p (209717/300000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (209717/300000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1083394373/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight35Corner0.range
    (RatInterval.point (209717/300000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight35Corner1 : MinorBoxPowers := ⟨⟨(3253799808695,3258462893706),(3253799808695,3258462893706)⟩,⟨(14261028473838,14267494673775),(14261028473838,14267494673775)⟩,⟨(14261028473838,14267494673775),(14261028473838,14267494673775)⟩,⟨(7573170586465,7580586676673),(7573170586465,7580586676673)⟩,⟨(69804353781821,69837227625573),(69869331199377,69902251403068)⟩⟩
private theorem minor310Cell8Weight35Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1083394373/10000000000 : ℝ)≤minorWeight p (209717/300000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (209717/300000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1083394373/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight35Corner1.range
    (RatInterval.point (209717/300000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight35Corner2 : MinorBoxPowers := ⟨⟨(9437954066361,9438650452554),(9437954066361,9438650452554)⟩,⟨(6697267717999,6700693130941),(6697267717999,6700693130941)⟩,⟨(14261028473838,14267494673775),(14261028473838,14267494673775)⟩,⟨(8468996400515,8473953199885),(8468996400515,8473953199885)⟩,⟨(64786263220144,64815602157787),(64824196677340,64853561991870)⟩⟩
private theorem minor310Cell8Weight35Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1083394373/10000000000 : ℝ)≤minorWeight p (294517/300000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (294517/300000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1083394373/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight35Corner2.range
    (RatInterval.point (294517/300000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight35Corner3 : MinorBoxPowers := ⟨⟨(9437954066361,9438650452554),(9437954066361,9438650452554)⟩,⟨(14261028473838,14267494673775),(14261028473838,14267494673775)⟩,⟨(14261028473838,14267494673775),(14261028473838,14267494673775)⟩,⟨(11133878505954,11138104968318),(11133878505954,11138104968318)⟩,⟨(94120140544455,94171285367200),(94176942148980,94228131612808)⟩⟩
private theorem minor310Cell8Weight35Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1083394373/10000000000 : ℝ)≤minorWeight p (294517/300000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (294517/300000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1083394373/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight35Corner3.range
    (RatInterval.point (294517/300000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight35 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(209717/300000:ℚ), (294517/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1083394373/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight35Corner0Sound p hp) (minor310Cell8Weight35Corner1Sound p hp) (minor310Cell8Weight35Corner2Sound p hp) (minor310Cell8Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell8Weight36Corner0 : MinorBoxPowers := ⟨⟨(6697267717999,6700693130941),(6697267717999,6700693130941)⟩,⟨(6697267717999,6700693130941),(6697267717999,6700693130941)⟩,⟨(9437954066361,9438650452554),(9437954066361,9438650452554)⟩,⟨(7479363336505,7487016146836),(7479363336505,7487016146836)⟩,⟨(40052158350630,40065627199922),(40074412048856,40087893777247)⟩⟩
private theorem minor310Cell8Weight36Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (342917013/2500000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (294517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (294517/300000:ℚ))
  have h0 : (((342917013/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (294517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight36Corner1 : MinorBoxPowers := ⟨⟨(6697267717999,6700693130941),(6697267717999,6700693130941)⟩,⟨(14261028473838,14267494673775),(14261028473838,14267494673775)⟩,⟨(9437954066361,9438650452554),(9437954066361,9438650452554)⟩,⟨(9836576850251,9837147572652),(9836576850251,9837147572652)⟩,⟨(64786263220144,64815602157787),(64824196677340,64853561991870)⟩⟩
private theorem minor310Cell8Weight36Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (342917013/2500000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (294517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (294517/300000:ℚ))
  have h0 : (((342917013/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (294517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight36Corner2 : MinorBoxPowers := ⟨⟨(14261028473838,14267494673775),(14261028473838,14267494673775)⟩,⟨(6697267717999,6700693130941),(6697267717999,6700693130941)⟩,⟨(9437954066361,9438650452554),(9437954066361,9438650452554)⟩,⟨(9836576850251,9837147572652),(9836576850251,9837147572652)⟩,⟨(64786263220144,64815602157787),(64824196677340,64853561991870)⟩⟩
private theorem minor310Cell8Weight36Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (342917013/2500000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (294517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (294517/300000:ℚ))
  have h0 : (((342917013/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (294517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight36Corner3 : MinorBoxPowers := ⟨⟨(14261028473838,14267494673775),(14261028473838,14267494673775)⟩,⟨(14261028473838,14267494673775),(14261028473838,14267494673775)⟩,⟨(9437954066361,9438650452554),(9437954066361,9438650452554)⟩,⟨(12924971773569,12936695247663),(12924971773569,12936695247663)⟩,⟨(94120140544455,94171285367200),(94176942148980,94228131612808)⟩⟩
private theorem minor310Cell8Weight36Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (342917013/2500000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (294517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (294517/300000:ℚ))
  have h0 : (((342917013/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (294517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight36 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(209717/300000:ℚ), (294517/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (342917013/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(209717/300000:ℚ), (294517/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight36Corner0Sound p hp) (minor310Cell8Weight36Corner1Sound p hp) (minor310Cell8Weight36Corner2Sound p hp) (minor310Cell8Weight36Corner3Sound p hp)


private theorem minor310Cell8Weight37First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (126283/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (126283/300000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (126283/300000 : ℝ)
  have h2 : (⟨(126283/300000:ℚ), (126283/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (126283/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (10396531011/156250000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (126283/300000:ℚ) (663079073313,665377984704)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(29370793504953/5000000000000:ℚ), (58874567025333/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58741587009906,58874567025333)) (right:=powerIntervalFromScaled (44/25:ℚ) (58741587009906,58874567025333)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(29370793504953/5000000000000:ℚ), (59539945010037/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(66495476495213/10000000000000:ℚ), (67637377531403/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(663079073313/10000000000000:ℚ), (10396531011/156250000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (126283/300000:ℚ) (663079073313,665377984704)) (right:=powerIntervalFromScaled (126283/300000:ℚ) (663079073313,665377984704)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2739842730929/10000000000000:ℚ), (86000104523/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(63743473150477/10000000000000:ℚ), (32448767400237/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (63743473150477/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight37Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((126283/300000 : ℝ)^p+(44/25 : ℝ)^p) (126283/300000 : ℝ) := by
  let v0 : ℝ := (126283/300000 : ℝ)
  have h0 : (⟨(126283/300000:ℚ), (126283/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (126283/300000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(663079073313/10000000000000:ℚ), (10396531011/156250000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (126283/300000:ℚ) (663079073313,665377984704)) (right:=powerIntervalFromScaled (126283/300000:ℚ) (663079073313,665377984704)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(29370793504953/5000000000000:ℚ), (58874567025333/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58741587009906,58874567025333)) (right:=powerIntervalFromScaled (44/25:ℚ) (58741587009906,58874567025333)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(59404666083219/10000000000000:ℚ), (59539945010037/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(67246082006203/10000000000000:ℚ), (67637377531403/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2739842730929/10000000000000:ℚ), (86000104523/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(64494078661467/10000000000000:ℚ), (32448767400237/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (64494078661467/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell8Weight37Data : MinorBoxPowers := ⟨⟨(663079073313,665377984704),(663079073313,665377984704)⟩,⟨(663079073313,665377984704),(663079073313,665377984704)⟩,⟨(58741587009906,58874567025333),(58741587009906,58874567025333)⟩,⟨(1400348403256,1410075320232),(1400348403256,1410075320232)⟩,⟨(203551504331758,203700182842341),(204335681031423,204485122839078)⟩⟩

private theorem minor310Cell8Weight37 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (126283/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (126283/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(34636819/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (126283/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (126283/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight37First p hp y hy)
  have boundY : minorWeight p (126283/300000 : ℝ) y (44/25 : ℝ)≤minorWeight p (126283/300000 : ℝ) (126283/300000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (126283/300000 : ℝ) y,minorWeight_swap p (126283/300000 : ℝ) (126283/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(126283/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell8Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (126283/300000:ℚ)) (RatInterval.point_contains (126283/300000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell8Weight37Data.range (RatInterval.point (126283/300000:ℚ)) (RatInterval.point (126283/300000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((34636819/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell8Weight38First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (126283/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (126283/300000 : ℝ)
  have h2 : (⟨(126283/300000:ℚ), (126283/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (126283/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(29370793504953/5000000000000:ℚ), (31355793393063/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58741587009906,58874567025333)) (right:=powerIntervalFromScaled (56/25:ℚ) (125019222426232,125423173572252)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(29370793504953/5000000000000:ℚ), (62711586786127/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(66495476495213/10000000000000:ℚ), (142480725178081/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(663079073313/10000000000000:ℚ), (10396531011/156250000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (126283/300000:ℚ) (663079073313,665377984704)) (right:=powerIntervalFromScaled (126283/300000:ℚ) (663079073313,665377984704)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2739842730929/10000000000000:ℚ), (86000104523/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(63743473150477/10000000000000:ℚ), (8733805152947/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (63743473150477/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight38Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((126283/300000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (126283/300000 : ℝ)
  have h0 : (⟨(126283/300000:ℚ), (126283/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (126283/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(663079073313/10000000000000:ℚ), (10396531011/156250000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (126283/300000:ℚ) (663079073313,665377984704)) (right:=powerIntervalFromScaled (126283/300000:ℚ) (663079073313,665377984704)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(663079073313/10000000000000:ℚ), (332688992353/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(75060551099/1000000000000:ℚ), (755869390627/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(29370793504953/5000000000000:ℚ), (58874567025333/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58741587009906,58874567025333)) (right:=powerIntervalFromScaled (44/25:ℚ) (58741587009906,58874567025333)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(242720237524931/10000000000000:ℚ), (121752604608389/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-60688650926447/2500000000000:ℚ), (-7561386504197/312500000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-7561386504197/312500000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell8Weight38Data : MinorBoxPowers := ⟨⟨(663079073313,665377984704),(663079073313,665377984704)⟩,⟨(58741587009906,58874567025333),(58741587009906,58874567025333)⟩,⟨(0,2),(0,2)⟩,⟨(7112469890649,7121008360950),(7112469890649,7121008360950)⟩,⟨(199789184440772,199934211048885),(200554449864625,200700217897218)⟩⟩

private theorem minor310Cell8Weight38 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (126283/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (126283/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(356426119/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (126283/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight38First p hp y hy)
  have boundY : minorWeight p (126283/300000 : ℝ) y (0 : ℝ)≤minorWeight p (126283/300000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (126283/300000 : ℝ) y,minorWeight_swap p (126283/300000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(126283/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell8Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (126283/300000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell8Weight38Data.range (RatInterval.point (126283/300000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((356426119/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell8Weight39Corner0 : MinorBoxPowers := ⟨⟨(4556131558552,4560702250078),(4556131558552,4560702250078)⟩,⟨(4556131558552,4560702250078),(4556131558552,4560702250078)⟩,⟨(38738949981322,38806010036928),(38738949981322,38806010036928)⟩,⟨(5657915682787,5669273370133),(5657915682787,5669273370133)⟩,⟨(138901334365262,138989919995789),(139273302769006,139362215935022)⟩⟩
private theorem minor310Cell8Weight39Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (44512193/1250000000 : ℝ)≤minorWeight p (233483/300000 : ℝ) (233483/300000 : ℝ) (462283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (233483/300000:ℚ))
    (RatInterval.point_contains (233483/300000:ℚ)) (RatInterval.point_contains (462283/300000:ℚ))
  have h0 : (((44512193/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight39Corner0.range
    (RatInterval.point (233483/300000:ℚ)) (RatInterval.point (233483/300000:ℚ))
    (RatInterval.point (462283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight39Corner1 : MinorBoxPowers := ⟨⟨(4556131558552,4560702250078),(4556131558552,4560702250078)⟩,⟨(38738949981322,38806010036928),(38738949981322,38806010036928)⟩,⟨(38738949981322,38806010036928),(38738949981322,38806010036928)⟩,⟨(12283954749929,12292887034465),(12283954749929,12292887034465)⟩,⟨(343687470315832,343982164163375),(344664620280436,344960389293524)⟩⟩
private theorem minor310Cell8Weight39Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (44512193/1250000000 : ℝ)≤minorWeight p (233483/300000 : ℝ) (462283/300000 : ℝ) (462283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (233483/300000:ℚ))
    (RatInterval.point_contains (462283/300000:ℚ)) (RatInterval.point_contains (462283/300000:ℚ))
  have h0 : (((44512193/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight39Corner1.range
    (RatInterval.point (233483/300000:ℚ)) (RatInterval.point (462283/300000:ℚ))
    (RatInterval.point (462283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight39Corner2 : MinorBoxPowers := ⟨⟨(38738949981322,38806010036928),(38738949981322,38806010036928)⟩,⟨(4556131558552,4560702250078),(4556131558552,4560702250078)⟩,⟨(38738949981322,38806010036928),(38738949981322,38806010036928)⟩,⟨(12283954749929,12292887034465),(12283954749929,12292887034465)⟩,⟨(343687470315832,343982164163375),(344664620280436,344960389293524)⟩⟩
private theorem minor310Cell8Weight39Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (44512193/1250000000 : ℝ)≤minorWeight p (462283/300000 : ℝ) (233483/300000 : ℝ) (462283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (462283/300000:ℚ))
    (RatInterval.point_contains (233483/300000:ℚ)) (RatInterval.point_contains (462283/300000:ℚ))
  have h0 : (((44512193/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight39Corner2.range
    (RatInterval.point (462283/300000:ℚ)) (RatInterval.point (233483/300000:ℚ))
    (RatInterval.point (462283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight39Corner3 : MinorBoxPowers := ⟨⟨(38738949981322,38806010036928),(38738949981322,38806010036928)⟩,⟨(38738949981322,38806010036928),(38738949981322,38806010036928)⟩,⟨(38738949981322,38806010036928),(38738949981322,38806010036928)⟩,⟨(26616381755960,26708611459476),(26616381755960,26708611459476)⟩,⟨(617183015174390,617799848887463),(618979733156988,619598798999601)⟩⟩
private theorem minor310Cell8Weight39Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (44512193/1250000000 : ℝ)≤minorWeight p (462283/300000 : ℝ) (462283/300000 : ℝ) (462283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (462283/300000:ℚ))
    (RatInterval.point_contains (462283/300000:ℚ)) (RatInterval.point_contains (462283/300000:ℚ))
  have h0 : (((44512193/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight39Corner3.range
    (RatInterval.point (462283/300000:ℚ)) (RatInterval.point (462283/300000:ℚ))
    (RatInterval.point (462283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight39 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(233483/300000:ℚ), (462283/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(233483/300000:ℚ), (462283/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(233483/300000:ℚ), (462283/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (44512193/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(233483/300000:ℚ), (462283/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight39Corner0Sound p hp) (minor310Cell8Weight39Corner1Sound p hp) (minor310Cell8Weight39Corner2Sound p hp) (minor310Cell8Weight39Corner3Sound p hp)


private def minor310Cell8Weight40Corner0 : MinorBoxPowers := ⟨⟨(3016660263154,3021275103803),(3016660263154,3021275103803)⟩,⟨(6345743491508,6349425744847),(6345743491508,6349425744847)⟩,⟨(14867811226399,14875344135462),(14867811226399,14875344135462)⟩,⟨(5494287650052,5505885782218),(5494287650052,5505885782218)⟩,⟨(44258337960118,44274292575454),(44306946157083,44322930083986)⟩⟩
private theorem minor310Cell8Weight40Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1016982861/10000000000 : ℝ)≤minorWeight p (68239/100000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (68239/100000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1016982861/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight40Corner0.range
    (RatInterval.point (68239/100000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight40Corner1 : MinorBoxPowers := ⟨⟨(3016660263154,3021275103803),(3016660263154,3021275103803)⟩,⟨(14867811226399,14875344135462),(14867811226399,14875344135462)⟩,⟨(14867811226399,14875344135462),(14867811226399,14875344135462)⟩,⟨(7480599321249,7488249039356),(7480599321249,7488249039356)⟩,⟨(73447047841240,73482542911151),(73521239543489,73556788463369)⟩⟩
private theorem minor310Cell8Weight40Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1016982861/10000000000 : ℝ)≤minorWeight p (68239/100000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (68239/100000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1016982861/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight40Corner1.range
    (RatInterval.point (68239/100000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight40Corner2 : MinorBoxPowers := ⟨⟨(9949597162931,9949661290183),(9949597162931,9949661290183)⟩,⟨(6345743491508,6349425744847),(6345743491508,6349425744847)⟩,⟨(14867811226399,14875344135462),(14867811226399,14875344135462)⟩,⟨(8465553345208,8470520257473),(8465553345208,8470520257473)⟩,⟨(67557032337387,67588311888543),(67598133921394,67629442469868)⟩⟩
private theorem minor310Cell8Weight40Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1016982861/10000000000 : ℝ)≤minorWeight p (99839/100000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (99839/100000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1016982861/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight40Corner2.range
    (RatInterval.point (99839/100000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight40Corner3 : MinorBoxPowers := ⟨⟨(9949597162931,9949661290183),(9949597162931,9949661290183)⟩,⟨(14867811226399,14875344135462),(14867811226399,14875344135462)⟩,⟨(14867811226399,14875344135462),(14867811226399,14875344135462)⟩,⟨(11520283509278,11526046075796),(11520283509278,11526046075796)⟩,⟨(101420209178246,101477157623847),(101485204717270,101542205421349)⟩⟩
private theorem minor310Cell8Weight40Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1016982861/10000000000 : ℝ)≤minorWeight p (99839/100000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (99839/100000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1016982861/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight40Corner3.range
    (RatInterval.point (99839/100000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight40 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(68239/100000:ℚ), (99839/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1016982861/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight40Corner0Sound p hp) (minor310Cell8Weight40Corner1Sound p hp) (minor310Cell8Weight40Corner2Sound p hp) (minor310Cell8Weight40Corner3Sound p hp)


private def minor310Cell8Weight41Corner0 : MinorBoxPowers := ⟨⟨(6345743491508,6349425744847),(6345743491508,6349425744847)⟩,⟨(6345743491508,6349425744847),(6345743491508,6349425744847)⟩,⟨(9949597162931,9949661290183),(9949597162931,9949661290183)⟩,⟨(7192843251927,7201193276035),(7192843251927,7201193276035)⟩,⟨(39489455845312,39502600037063),(39511234723699,39524391445032)⟩⟩
private theorem minor310Cell8Weight41Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1311789163/10000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (99839/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (99839/100000:ℚ))
  have h0 : (((1311789163/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (99839/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight41Corner1 : MinorBoxPowers := ⟨⟨(6345743491508,6349425744847),(6345743491508,6349425744847)⟩,⟨(14867811226399,14875344135462),(14867811226399,14875344135462)⟩,⟨(9949597162931,9949661290183),(9949597162931,9949661290183)⟩,⟨(9793221938007,9793942476185),(9793221938007,9793942476185)⟩,⟨(67557032337387,67588311888543),(67598133921394,67629442469868)⟩⟩
private theorem minor310Cell8Weight41Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1311789163/10000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (99839/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (99839/100000:ℚ))
  have h0 : (((1311789163/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (99839/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight41Corner2 : MinorBoxPowers := ⟨⟨(14867811226399,14875344135462),(14867811226399,14875344135462)⟩,⟨(6345743491508,6349425744847),(6345743491508,6349425744847)⟩,⟨(9949597162931,9949661290183),(9949597162931,9949661290183)⟩,⟨(9793221938007,9793942476185),(9793221938007,9793942476185)⟩,⟨(67557032337387,67588311888543),(67598133921394,67629442469868)⟩⟩
private theorem minor310Cell8Weight41Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1311789163/10000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (99839/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (99839/100000:ℚ))
  have h0 : (((1311789163/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (99839/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight41Corner3 : MinorBoxPowers := ⟨⟨(14867811226399,14875344135462),(14867811226399,14875344135462)⟩,⟨(14867811226399,14875344135462),(14867811226399,14875344135462)⟩,⟨(9949597162931,9949661290183),(9949597162931,9949661290183)⟩,⟨(13320196466052,13333697477892),(13320196466052,13333697477892)⟩,⟨(101420209178246,101477157623847),(101485204717270,101542205421349)⟩⟩
private theorem minor310Cell8Weight41Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (1311789163/10000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (99839/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (99839/100000:ℚ))
  have h0 : (((1311789163/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (99839/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight41 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(68239/100000:ℚ), (99839/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1311789163/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(68239/100000:ℚ), (99839/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight41Corner0Sound p hp) (minor310Cell8Weight41Corner1Sound p hp) (minor310Cell8Weight41Corner2Sound p hp) (minor310Cell8Weight41Corner3Sound p hp)


private theorem minor310Cell8Weight42First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (45261/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (45261/100000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (45261/100000 : ℝ)
  have h2 : (⟨(45261/100000:ℚ), (45261/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45261/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (41753994211/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (45261/100000:ℚ) (832436125004,835079884220)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(55662203531101/10000000000000:ℚ), (1115687519889/200000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55662203531101,55784375994450)) (right:=powerIntervalFromScaled (173/100:ℚ) (55662203531101,55784375994450)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(55662203531101/10000000000000:ℚ), (5661945587867/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(31504807198603/5000000000000:ℚ), (6431970187817/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(208109031251/2500000000000:ℚ), (41753994211/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45261/100000:ℚ) (832436125004,835079884220)) (right:=powerIntervalFromScaled (45261/100000:ℚ) (832436125004,835079884220)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(859906517129/2500000000000:ℚ), (1726945200567/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7444465499509/1250000000000:ℚ), (30440037904827/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7444465499509/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight42Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((45261/100000 : ℝ)^p+(173/100 : ℝ)^p) (45261/100000 : ℝ) := by
  let v0 : ℝ := (45261/100000 : ℝ)
  have h0 : (⟨(45261/100000:ℚ), (45261/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45261/100000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(208109031251/2500000000000:ℚ), (41753994211/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45261/100000:ℚ) (832436125004,835079884220)) (right:=powerIntervalFromScaled (45261/100000:ℚ) (832436125004,835079884220)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(55662203531101/10000000000000:ℚ), (1115687519889/200000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55662203531101,55784375994450)) (right:=powerIntervalFromScaled (173/100:ℚ) (55662203531101,55784375994450)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(11298927931221/2000000000000:ℚ), (5661945587867/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(6395193209071/1000000000000:ℚ), (6431970187817/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(859906517129/2500000000000:ℚ), (1726945200567/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(7562255211197/1250000000000:ℚ), (30440037904827/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (7562255211197/1250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell8Weight42Data : MinorBoxPowers := ⟨⟨(832436125004,835079884220),(832436125004,835079884220)⟩,⟨(832436125004,835079884220),(832436125004,835079884220)⟩,⟨(55662203531101,55784375994450),(55662203531101,55784375994450)⟩,⟨(1651221206442,1661726188864),(1651221206442,1661726188864)⟩,⟨(188185788596270,188319662036447),(188889546785534,189024091838505)⟩⟩

private theorem minor310Cell8Weight42 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (45261/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (45261/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(22075607/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (45261/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (45261/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight42First p hp y hy)
  have boundY : minorWeight p (45261/100000 : ℝ) y (173/100 : ℝ)≤minorWeight p (45261/100000 : ℝ) (45261/100000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (45261/100000 : ℝ) y,minorWeight_swap p (45261/100000 : ℝ) (45261/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(45261/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell8Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (45261/100000:ℚ)) (RatInterval.point_contains (45261/100000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell8Weight42Data.range (RatInterval.point (45261/100000:ℚ)) (RatInterval.point (45261/100000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((22075607/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell8Weight43First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (45261/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (45261/100000 : ℝ)
  have h2 : (⟨(45261/100000:ℚ), (45261/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45261/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(55662203531101/10000000000000:ℚ), (130766677129267/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55662203531101,55784375994450)) (right:=powerIntervalFromScaled (227/100:ℚ) (130338579865698,130766677129267)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(55662203531101/10000000000000:ℚ), (130766677129269/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(31504807198603/5000000000000:ℚ), (2971018904377/200000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(208109031251/2500000000000:ℚ), (41753994211/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45261/100000:ℚ) (832436125004,835079884220)) (right:=powerIntervalFromScaled (45261/100000:ℚ) (832436125004,835079884220)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(859906517129/2500000000000:ℚ), (1726945200567/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7444465499509/1250000000000:ℚ), (72555659575167/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7444465499509/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight43Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((45261/100000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (45261/100000 : ℝ)
  have h0 : (⟨(45261/100000:ℚ), (45261/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45261/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(208109031251/2500000000000:ℚ), (41753994211/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45261/100000:ℚ) (832436125004,835079884220)) (right:=powerIntervalFromScaled (45261/100000:ℚ) (832436125004,835079884220)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(208109031251/2500000000000:ℚ), (417539942111/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(14723713961/156250000000:ℚ), (948650748477/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(55662203531101/10000000000000:ℚ), (1115687519889/200000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55662203531101,55784375994450)) (right:=powerIntervalFromScaled (173/100:ℚ) (55662203531101,55784375994450)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(229996224990509/10000000000000:ℚ), (115362089556523/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-114890930709771/5000000000000:ℚ), (-14315473390127/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-14315473390127/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell8Weight43Data : MinorBoxPowers := ⟨⟨(832436125004,835079884220),(832436125004,835079884220)⟩,⟨(55662203531101,55784375994450),(55662203531101,55784375994450)⟩,⟨(0,2),(0,2)⟩,⟨(7573959908806,7581373989795),(7573959908806,7581373989795)⟩,⟨(183615780096862,183745307910549),(184298109831572,184428284737943)⟩⟩

private theorem minor310Cell8Weight43 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (45261/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (45261/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(20644669/500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (45261/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight43First p hp y hy)
  have boundY : minorWeight p (45261/100000 : ℝ) y (0 : ℝ)≤minorWeight p (45261/100000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (45261/100000 : ℝ) y,minorWeight_swap p (45261/100000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(45261/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell8Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (45261/100000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell8Weight43Data.range (RatInterval.point (45261/100000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((20644669/500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell8Weight44Corner0 : MinorBoxPowers := ⟨⟨(3753020434427,3757714758888),(3753020434427,3757714758888)⟩,⟨(3753020434427,3757714758888),(3753020434427,3757714758888)⟩,⟨(42533357096505,42612070571995),(42533357096505,42612070571995)⟩,⟨(4916356033435,4928662603310),(4916356033435,4928662603310)⟩,⟨(149742277485267,149840505584488),(150185654312707,150284280922073)⟩⟩
private theorem minor310Cell8Weight44Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (300410121/10000000000 : ℝ)≤minorWeight p (73161/100000 : ℝ) (73161/100000 : ℝ) (158761/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (73161/100000:ℚ))
    (RatInterval.point_contains (73161/100000:ℚ)) (RatInterval.point_contains (158761/100000:ℚ))
  have h0 : (((300410121/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight44Corner0.range
    (RatInterval.point (73161/100000:ℚ)) (RatInterval.point (73161/100000:ℚ))
    (RatInterval.point (158761/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight44Corner1 : MinorBoxPowers := ⟨⟨(3753020434427,3757714758888),(3753020434427,3757714758888)⟩,⟨(42533357096505,42612070571995),(42533357096505,42612070571995)⟩,⟨(42533357096505,42612070571995),(42533357096505,42612070571995)⟩,⟨(11846949994379,11854047117769),(11846949994379,11854047117769)⟩,⟨(392802536692115,393152068725365),(394008318203900,394359216070868)⟩⟩
private theorem minor310Cell8Weight44Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (300410121/10000000000 : ℝ)≤minorWeight p (73161/100000 : ℝ) (158761/100000 : ℝ) (158761/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (73161/100000:ℚ))
    (RatInterval.point_contains (158761/100000:ℚ)) (RatInterval.point_contains (158761/100000:ℚ))
  have h0 : (((300410121/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight44Corner1.range
    (RatInterval.point (73161/100000:ℚ)) (RatInterval.point (158761/100000:ℚ))
    (RatInterval.point (158761/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight44Corner2 : MinorBoxPowers := ⟨⟨(42533357096505,42612070571995),(42533357096505,42612070571995)⟩,⟨(3753020434427,3757714758888),(3753020434427,3757714758888)⟩,⟨(42533357096505,42612070571995),(42533357096505,42612070571995)⟩,⟨(11846949994379,11854047117769),(11846949994379,11854047117769)⟩,⟨(392802536692115,393152068725365),(394008318203900,394359216070868)⟩⟩
private theorem minor310Cell8Weight44Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (300410121/10000000000 : ℝ)≤minorWeight p (158761/100000 : ℝ) (73161/100000 : ℝ) (158761/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (158761/100000:ℚ))
    (RatInterval.point_contains (73161/100000:ℚ)) (RatInterval.point_contains (158761/100000:ℚ))
  have h0 : (((300410121/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight44Corner2.range
    (RatInterval.point (158761/100000:ℚ)) (RatInterval.point (73161/100000:ℚ))
    (RatInterval.point (158761/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight44Corner3 : MinorBoxPowers := ⟨⟨(42533357096505,42612070571995),(42533357096505,42612070571995)⟩,⟨(42533357096505,42612070571995),(42533357096505,42612070571995)⟩,⟨(42533357096505,42612070571995),(42533357096505,42612070571995)⟩,⟨(28476330287883,28581826074961),(28476330287883,28581826074961)⟩,⟨(722138405857652,722887644376903),(724385945745174,725138062159068)⟩⟩
private theorem minor310Cell8Weight44Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (300410121/10000000000 : ℝ)≤minorWeight p (158761/100000 : ℝ) (158761/100000 : ℝ) (158761/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (158761/100000:ℚ))
    (RatInterval.point_contains (158761/100000:ℚ)) (RatInterval.point_contains (158761/100000:ℚ))
  have h0 : (((300410121/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight44Corner3.range
    (RatInterval.point (158761/100000:ℚ)) (RatInterval.point (158761/100000:ℚ))
    (RatInterval.point (158761/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight44 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(73161/100000:ℚ), (158761/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(73161/100000:ℚ), (158761/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(73161/100000:ℚ), (158761/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (300410121/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(73161/100000:ℚ), (158761/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight44Corner0Sound p hp) (minor310Cell8Weight44Corner1Sound p hp) (minor310Cell8Weight44Corner2Sound p hp) (minor310Cell8Weight44Corner3Sound p hp)


private def minor310Cell8Weight45Corner0 : MinorBoxPowers := ⟨⟨(2791574940902,2796121996567),(2791574940902,2796121996567)⟩,⟨(6007001647244,6010907922706),(6007001647244,6010907922706)⟩,⟨(15491933924599,15500597077040),(15491933924599,15500597077040)⟩,⟨(5236988649539,5248930009381),(5236988649539,5248930009381)⟩,⟨(44443599243030,44459665643285),(44496247669289,44512345871310)⟩⟩
private theorem minor310Cell8Weight45Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (953012761/10000000000 : ℝ)≤minorWeight p (199717/300000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (199717/300000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((953012761/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight45Corner0.range
    (RatInterval.point (199717/300000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight45Corner1 : MinorBoxPowers := ⟨⟨(2791574940902,2796121996567),(2791574940902,2796121996567)⟩,⟨(15491933924599,15500597077040),(15491933924599,15500597077040)⟩,⟨(15491933924599,15500597077040),(15491933924599,15500597077040)⟩,⟨(7382687397894,7390579842848),(7382687397894,7390579842848)⟩,⟨(77344212244565,77382560124308),(77428416127332,77466826180549)⟩⟩
private theorem minor310Cell8Weight45Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (953012761/10000000000 : ℝ)≤minorWeight p (199717/300000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (199717/300000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((953012761/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight45Corner1.range
    (RatInterval.point (199717/300000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight45Corner2 : MinorBoxPowers := ⟨⟨(10479186790820,10479813231866),(10479186790820,10479813231866)⟩,⟨(6007001647244,6010907922706),(6007001647244,6010907922706)⟩,⟨(15491933924599,15500597077040),(15491933924599,15500597077040)⟩,⟨(8456543100170,8461536453929),(8456543100170,8461536453929)⟩,⟨(70552765639171,70586174343053),(70601704538007,70635148283849)⟩⟩
private theorem minor310Cell8Weight45Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (953012761/10000000000 : ℝ)≤minorWeight p (304517/300000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (304517/300000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((953012761/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight45Corner2.range
    (RatInterval.point (304517/300000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight45Corner3 : MinorBoxPowers := ⟨⟨(10479186790820,10479813231866),(10479186790820,10479813231866)⟩,⟨(15491933924599,15500597077040),(15491933924599,15500597077040)⟩,⟨(15491933924599,15500597077040),(15491933924599,15500597077040)⟩,⟨(11913982591530,11921357549797),(11913982591530,11921357549797)⟩,⟨(109172366382453,109235617289998),(109251824895874,109315141110702)⟩⟩
private theorem minor310Cell8Weight45Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (953012761/10000000000 : ℝ)≤minorWeight p (304517/300000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (304517/300000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((953012761/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight45Corner3.range
    (RatInterval.point (304517/300000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight45 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(199717/300000:ℚ), (304517/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (953012761/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight45Corner0Sound p hp) (minor310Cell8Weight45Corner1Sound p hp) (minor310Cell8Weight45Corner2Sound p hp) (minor310Cell8Weight45Corner3Sound p hp)


private def minor310Cell8Weight46Corner0 : MinorBoxPowers := ⟨⟨(6007001647244,6010907922706),(6007001647244,6010907922706)⟩,⟨(6007001647244,6010907922706),(6007001647244,6010907922706)⟩,⟨(10479186790820,10479813231866),(10479186790820,10479813231866)⟩,⟨(6912574090829,6921567328981),(6912574090829,6921567328981)⟩,⟨(39056880766859,39069776699776),(39081512028359,39094422066318)⟩⟩
private theorem minor310Cell8Weight46Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (251055411/2000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (304517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (304517/300000:ℚ))
  have h0 : (((251055411/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (304517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight46Corner1 : MinorBoxPowers := ⟨⟨(6007001647244,6010907922706),(6007001647244,6010907922706)⟩,⟨(15491933924599,15500597077040),(15491933924599,15500597077040)⟩,⟨(10479186790820,10479813231866),(10479186790820,10479813231866)⟩,⟨(9744793629037,9745680717987),(9744793629037,9745680717987)⟩,⟨(70552765639171,70586174343053),(70601704538007,70635148283849)⟩⟩
private theorem minor310Cell8Weight46Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (251055411/2000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (304517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (304517/300000:ℚ))
  have h0 : (((251055411/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (304517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight46Corner2 : MinorBoxPowers := ⟨⟨(15491933924599,15500597077040),(15491933924599,15500597077040)⟩,⟨(6007001647244,6010907922706),(6007001647244,6010907922706)⟩,⟨(10479186790820,10479813231866),(10479186790820,10479813231866)⟩,⟨(9744793629037,9745680717987),(9744793629037,9745680717987)⟩,⟨(70552765639171,70586174343053),(70601704538007,70635148283849)⟩⟩
private theorem minor310Cell8Weight46Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (251055411/2000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (304517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (304517/300000:ℚ))
  have h0 : (((251055411/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (304517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight46Corner3 : MinorBoxPowers := ⟨⟨(15491933924599,15500597077040),(15491933924599,15500597077040)⟩,⟨(15491933924599,15500597077040),(15491933924599,15500597077040)⟩,⟨(10479186790820,10479813231866),(10479186790820,10479813231866)⟩,⟨(13722078850442,13737430026035),(13722078850442,13737430026035)⟩,⟨(109172366382453,109235617289998),(109251824895874,109315141110702)⟩⟩
private theorem minor310Cell8Weight46Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (251055411/2000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (304517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (304517/300000:ℚ))
  have h0 : (((251055411/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (304517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight46 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(199717/300000:ℚ), (304517/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (251055411/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(199717/300000:ℚ), (304517/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight46Corner0Sound p hp) (minor310Cell8Weight46Corner1Sound p hp) (minor310Cell8Weight46Corner2Sound p hp) (minor310Cell8Weight46Corner3Sound p hp)


private theorem minor310Cell8Weight47First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (145283/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (145283/300000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (145283/300000 : ℝ)
  have h2 : (⟨(145283/300000:ℚ), (145283/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (145283/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (258019773639/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (145283/300000:ℚ) (1029089993729,1032079094556)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(6586823628733/1250000000000:ℚ), (2640327638027/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52694589029864,52806552760540)) (right:=powerIntervalFromScaled (17/10:ℚ) (52694589029864,52806552760540)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(6586823628733/1250000000000:ℚ), (6729828981887/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(29825137390903/5000000000000:ℚ), (6116068578739/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1029089993729/10000000000000:ℚ), (258019773639/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (145283/300000:ℚ) (1029089993729,1032079094556)) (right:=powerIntervalFromScaled (145283/300000:ℚ) (1029089993729,1032079094556)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(531524981761/1250000000000:ℚ), (1067169783771/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(27690797823361/5000000000000:ℚ), (28454242966651/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (27690797823361/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight47Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((145283/300000 : ℝ)^p+(17/10 : ℝ)^p) (145283/300000 : ℝ) := by
  let v0 : ℝ := (145283/300000 : ℝ)
  have h0 : (⟨(145283/300000:ℚ), (145283/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (145283/300000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1029089993729/10000000000000:ℚ), (258019773639/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (145283/300000:ℚ) (1029089993729,1032079094556)) (right:=powerIntervalFromScaled (145283/300000:ℚ) (1029089993729,1032079094556)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(6586823628733/1250000000000:ℚ), (2640327638027/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52694589029864,52806552760540)) (right:=powerIntervalFromScaled (17/10:ℚ) (52694589029864,52806552760540)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(53723679023593/10000000000000:ℚ), (6729828981887/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(60815204654707/10000000000000:ℚ), (6116068578739/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(531524981761/1250000000000:ℚ), (1067169783771/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(56546525519623/10000000000000:ℚ), (28454242966651/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (56546525519623/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell8Weight47Data : MinorBoxPowers := ⟨⟨(1029089993729,1032079094556),(1029089993729,1032079094556)⟩,⟨(1029089993729,1032079094556),(1029089993729,1032079094556)⟩,⟨(52694589029864,52806552760540),(52694589029864,52806552760540)⟩,⟨(1925451275190,1936652873821),(1925451275190,1936652873821)⟩,⟨(174200875692765,174321538615850),(174832014419255,174953267823273)⟩⟩

private theorem minor310Cell8Weight47 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (145283/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (145283/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(22234709/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (145283/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (145283/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight47First p hp y hy)
  have boundY : minorWeight p (145283/300000 : ℝ) y (17/10 : ℝ)≤minorWeight p (145283/300000 : ℝ) (145283/300000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (145283/300000 : ℝ) y,minorWeight_swap p (145283/300000 : ℝ) (145283/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(145283/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell8Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (145283/300000:ℚ)) (RatInterval.point_contains (145283/300000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell8Weight47Data.range (RatInterval.point (145283/300000:ℚ)) (RatInterval.point (145283/300000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((22234709/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell8Weight48First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (145283/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (145283/300000 : ℝ)
  have h2 : (⟨(145283/300000:ℚ), (145283/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (145283/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(6586823628733/1250000000000:ℚ), (136263171784511/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52694589029864,52806552760540)) (right:=powerIntervalFromScaled (23/10:ℚ) (135809947836856,136263171784511)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(6586823628733/1250000000000:ℚ), (136263171784513/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(29825137390903/5000000000000:ℚ), (154794963147207/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1029089993729/10000000000000:ℚ), (258019773639/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (145283/300000:ℚ) (1029089993729,1032079094556)) (right:=powerIntervalFromScaled (145283/300000:ℚ) (1029089993729,1032079094556)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(531524981761/1250000000000:ℚ), (1067169783771/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(27690797823361/5000000000000:ℚ), (150542763293119/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (27690797823361/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight48Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((145283/300000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (145283/300000 : ℝ)
  have h0 : (⟨(145283/300000:ℚ), (145283/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (145283/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1029089993729/10000000000000:ℚ), (258019773639/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (145283/300000:ℚ) (1029089993729,1032079094556)) (right:=powerIntervalFromScaled (145283/300000:ℚ) (1029089993729,1032079094556)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1029089993729/10000000000000:ℚ), (516039547279/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1164929872901/10000000000000:ℚ), (586220925709/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(6586823628733/1250000000000:ℚ), (2640327638027/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52694589029864,52806552760540)) (right:=powerIntervalFromScaled (17/10:ℚ) (52694589029864,52806552760540)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(108867020935699/5000000000000:ℚ), (109203951108797/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-217242972344693/10000000000000:ℚ), (-10828080000999/500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-10828080000999/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell8Weight48Data : MinorBoxPowers := ⟨⟨(1029089993729,1032079094556),(1029089993729,1032079094556)⟩,⟨(52694589029864,52806552760540),(52694589029864,52806552760540)⟩,⟨(0,2),(0,2)⟩,⟨(8017818875035,8024058223551),(8017818875035,8024058223551)⟩,⟨(168733247758289,168848818708062),(169340493971152,169456628350021)⟩⟩

private theorem minor310Cell8Weight48 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (145283/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (145283/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(118886739/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (145283/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight48First p hp y hy)
  have boundY : minorWeight p (145283/300000 : ℝ) y (0 : ℝ)≤minorWeight p (145283/300000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (145283/300000 : ℝ) y,minorWeight_swap p (145283/300000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(145283/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell8Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (145283/300000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell8Weight48Data.range (RatInterval.point (145283/300000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((118886739/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell8Weight49Corner0 : MinorBoxPowers := ⟨⟨(3052199805573,3056823347626),(3052199805573,3056823347626)⟩,⟨(3052199805573,3056823347626),(3052199805573,3056823347626)⟩,⟨(46573161183428,46664758141992),(46573161183428,46664758141992)⟩,⟨(4232601181408,4245434175996),(4232601181408,4245434175996)⟩,⟨(163247751771325,163358257297586),(163773343775296,163884332731270)⟩⟩
private theorem minor310Cell8Weight49Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (62970203/2500000000 : ℝ)≤minorWeight p (205483/300000 : ℝ) (205483/300000 : ℝ) (490283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (205483/300000:ℚ))
    (RatInterval.point_contains (205483/300000:ℚ)) (RatInterval.point_contains (490283/300000:ℚ))
  have h0 : (((62970203/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight49Corner0.range
    (RatInterval.point (205483/300000:ℚ)) (RatInterval.point (205483/300000:ℚ))
    (RatInterval.point (490283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight49Corner1 : MinorBoxPowers := ⟨⟨(3052199805573,3056823347626),(3052199805573,3056823347626)⟩,⟨(46573161183428,46664758141992),(46573161183428,46664758141992)⟩,⟨(46573161183428,46664758141992),(46573161183428,46664758141992)⟩,⟨(11361760034494,11366886759418),(11361760034494,11366886759418)⟩,⟨(449185855893789,449600172242225),(450660802160038,451076837265241)⟩⟩
private theorem minor310Cell8Weight49Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (62970203/2500000000 : ℝ)≤minorWeight p (205483/300000 : ℝ) (490283/300000 : ℝ) (490283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (205483/300000:ℚ))
    (RatInterval.point_contains (490283/300000:ℚ)) (RatInterval.point_contains (490283/300000:ℚ))
  have h0 : (((62970203/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight49Corner1.range
    (RatInterval.point (205483/300000:ℚ)) (RatInterval.point (490283/300000:ℚ))
    (RatInterval.point (490283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight49Corner2 : MinorBoxPowers := ⟨⟨(46573161183428,46664758141992),(46573161183428,46664758141992)⟩,⟨(3052199805573,3056823347626),(3052199805573,3056823347626)⟩,⟨(46573161183428,46664758141992),(46573161183428,46664758141992)⟩,⟨(11361760034494,11366886759418),(11361760034494,11366886759418)⟩,⟨(449185855893789,449600172242225),(450660802160038,451076837265241)⟩⟩
private theorem minor310Cell8Weight49Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (62970203/2500000000 : ℝ)≤minorWeight p (490283/300000 : ℝ) (205483/300000 : ℝ) (490283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (490283/300000:ℚ))
    (RatInterval.point_contains (205483/300000:ℚ)) (RatInterval.point_contains (490283/300000:ℚ))
  have h0 : (((62970203/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight49Corner2.range
    (RatInterval.point (490283/300000:ℚ)) (RatInterval.point (205483/300000:ℚ))
    (RatInterval.point (490283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight49Corner3 : MinorBoxPowers := ⟨⟨(46573161183428,46664758141992),(46573161183428,46664758141992)⟩,⟨(46573161183428,46664758141992),(46573161183428,46664758141992)⟩,⟨(46573161183428,46664758141992),(46573161183428,46664758141992)⟩,⟨(30406687686123,30526408953647),(30406687686123,30526408953647)⟩,⟨(841106129456545,842009913852956),(843888281221731,844795731070325)⟩⟩
private theorem minor310Cell8Weight49Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (62970203/2500000000 : ℝ)≤minorWeight p (490283/300000 : ℝ) (490283/300000 : ℝ) (490283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (490283/300000:ℚ))
    (RatInterval.point_contains (490283/300000:ℚ)) (RatInterval.point_contains (490283/300000:ℚ))
  have h0 : (((62970203/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight49Corner3.range
    (RatInterval.point (490283/300000:ℚ)) (RatInterval.point (490283/300000:ℚ))
    (RatInterval.point (490283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight49 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(205483/300000:ℚ), (490283/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(205483/300000:ℚ), (490283/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(205483/300000:ℚ), (490283/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (62970203/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(205483/300000:ℚ), (490283/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight49Corner0Sound p hp) (minor310Cell8Weight49Corner1Sound p hp) (minor310Cell8Weight49Corner2Sound p hp) (minor310Cell8Weight49Corner3Sound p hp)


private def minor310Cell8Weight50Corner0 : MinorBoxPowers := ⟨⟨(2578209954029,2582671382613),(2578209954029,2582671382613)⟩,⟨(5680790679816,5684889679397),(5680790679816,5684889679397)⟩,⟨(16133656204555,16143515013600),(16133656204555,16143515013600)⟩,⟨(4986420356548,4998653239959),(4986420356548,4998653239959)⟩,⟨(44758164191013,44774420825256),(44814982790073,44831273842778)⟩⟩
private theorem minor310Cell8Weight50Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (222903771/2500000000 : ℝ)≤minorWeight p (194717/300000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (194717/300000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((222903771/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight50Corner0.range
    (RatInterval.point (194717/300000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight50Corner1 : MinorBoxPowers := ⟨⟨(2578209954029,2582671382613),(2578209954029,2582671382613)⟩,⟨(16133656204555,16143515013600),(16133656204555,16143515013600)⟩,⟨(16133656204555,16143515013600),(16133656204555,16143515013600)⟩,⟨(7279462312175,7287605715049),(7279462312175,7287605715049)⟩,⟨(81506954806303,81548402463024),(81602033572523,81643552641914)⟩⟩
private theorem minor310Cell8Weight50Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (222903771/2500000000 : ℝ)≤minorWeight p (194717/300000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (194717/300000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((222903771/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight50Corner1.range
    (RatInterval.point (194717/300000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight50Corner2 : MinorBoxPowers := ⟨⟨(11027577209244,11028954884204),(11027577209244,11028954884204)⟩,⟨(5680790679816,5684889679397),(5680790679816,5684889679397)⟩,⟨(16133656204555,16143515013600),(16133656204555,16143515013600)⟩,⟨(8441967796247,8447003851368),(8441967796247,8447003851368)⟩,⟨(73785599025935,73821339971204),(73843515525809,73879298571153)⟩⟩
private theorem minor310Cell8Weight50Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (222903771/2500000000 : ℝ)≤minorWeight p (309517/300000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (309517/300000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((222903771/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight50Corner2.range
    (RatInterval.point (309517/300000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight50Corner3 : MinorBoxPowers := ⟨⟨(11027577209244,11028954884204),(11027577209244,11028954884204)⟩,⟨(16133656204555,16143515013600),(16133656204555,16143515013600)⟩,⟨(16133656204555,16143515013600),(16133656204555,16143515013600)⟩,⟨(12315003779451,12324068574101),(12315003779451,12324068574101)⟩,⟨(117400170569693,117470256585741),(117496328209302,117566494953154)⟩⟩
private theorem minor310Cell8Weight50Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (222903771/2500000000 : ℝ)≤minorWeight p (309517/300000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (309517/300000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((222903771/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight50Corner3.range
    (RatInterval.point (309517/300000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight50 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(194717/300000:ℚ), (309517/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (222903771/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight50Corner0Sound p hp) (minor310Cell8Weight50Corner1Sound p hp) (minor310Cell8Weight50Corner2Sound p hp) (minor310Cell8Weight50Corner3Sound p hp)


private def minor310Cell8Weight51Corner0 : MinorBoxPowers := ⟨⟨(5680790679816,5684889679397),(5680790679816,5684889679397)⟩,⟨(5680790679816,5684889679397),(5680790679816,5684889679397)⟩,⟨(11027577209244,11028954884204),(11027577209244,11028954884204)⟩,⟨(6638526179997,6648109751993),(6638526179997,6648109751993)⟩,⟨(38753756271530,38766478929911),(38781617658256,38794356219073)⟩⟩
private theorem minor310Cell8Weight51Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (240385529/2000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (309517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (309517/300000:ℚ))
  have h0 : (((240385529/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (309517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight51Corner1 : MinorBoxPowers := ⟨⟨(5680790679816,5684889679397),(5680790679816,5684889679397)⟩,⟨(16133656204555,16143515013600),(16133656204555,16143515013600)⟩,⟨(11027577209244,11028954884204),(11027577209244,11028954884204)⟩,⟨(9691301109866,9692371184222),(9691301109866,9692371184222)⟩,⟨(73785599025935,73821339971204),(73843515525809,73879298571153)⟩⟩
private theorem minor310Cell8Weight51Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (240385529/2000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (309517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (309517/300000:ℚ))
  have h0 : (((240385529/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (309517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight51Corner2 : MinorBoxPowers := ⟨⟨(16133656204555,16143515013600),(16133656204555,16143515013600)⟩,⟨(5680790679816,5684889679397),(5680790679816,5684889679397)⟩,⟨(11027577209244,11028954884204),(11027577209244,11028954884204)⟩,⟨(9691301109866,9692371184222),(9691301109866,9692371184222)⟩,⟨(73785599025935,73821339971204),(73843515525809,73879298571153)⟩⟩
private theorem minor310Cell8Weight51Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (240385529/2000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (309517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (309517/300000:ℚ))
  have h0 : (((240385529/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (309517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight51Corner3 : MinorBoxPowers := ⟨⟨(16133656204555,16143515013600),(16133656204555,16143515013600)⟩,⟨(16133656204555,16143515013600),(16133656204555,16143515013600)⟩,⟨(11027577209244,11028954884204),(11027577209244,11028954884204)⟩,⟨(14130642043713,14147916970655),(14130642043713,14147916970655)⟩,⟨(117400170569693,117470256585741),(117496328209302,117566494953154)⟩⟩
private theorem minor310Cell8Weight51Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (240385529/2000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (309517/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (309517/300000:ℚ))
  have h0 : (((240385529/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (309517/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight51 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(194717/300000:ℚ), (309517/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (240385529/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(194717/300000:ℚ), (309517/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight51Corner0Sound p hp) (minor310Cell8Weight51Corner1Sound p hp) (minor310Cell8Weight51Corner2Sound p hp) (minor310Cell8Weight51Corner3Sound p hp)


private theorem minor310Cell8Weight52First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (154783/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (154783/300000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (154783/300000 : ℝ)
  have h2 : (⟨(154783/300000:ℚ), (154783/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (154783/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (157318390007/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (154783/300000:ℚ) (1255220109145,1258547120056)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(9967310402621/2000000000000:ℚ), (12484721595379/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49836552013105,49938886381516)) (right:=powerIntervalFromScaled (167/100:ℚ) (49836552013105,49938886381516)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9967310402621/2000000000000:ℚ), (12799358375393/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(28207488439417/5000000000000:ℚ), (29080142228893/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(251044021829/2000000000000:ℚ), (157318390007/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (154783/300000:ℚ) (1255220109145,1258547120056)) (right:=powerIntervalFromScaled (154783/300000:ℚ) (1255220109145,1258547120056)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5186569490987/10000000000000:ℚ), (650668861069/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(25604812995141/5000000000000:ℚ), (52973714966799/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (25604812995141/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight52Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((154783/300000 : ℝ)^p+(167/100 : ℝ)^p) (154783/300000 : ℝ) := by
  let v0 : ℝ := (154783/300000 : ℝ)
  have h0 : (⟨(154783/300000:ℚ), (154783/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (154783/300000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(251044021829/2000000000000:ℚ), (157318390007/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (154783/300000:ℚ) (1255220109145,1258547120056)) (right:=powerIntervalFromScaled (154783/300000:ℚ) (1255220109145,1258547120056)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(9967310402621/2000000000000:ℚ), (12484721595379/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49836552013105,49938886381516)) (right:=powerIntervalFromScaled (167/100:ℚ) (49836552013105,49938886381516)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(204367088489/40000000000:ℚ), (12799358375393/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(57835886042387/10000000000000:ℚ), (29080142228893/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(5186569490987/10000000000000:ℚ), (650668861069/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(10526107030767/2000000000000:ℚ), (52973714966799/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (10526107030767/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell8Weight52Data : MinorBoxPowers := ⟨⟨(1255220109145,1258547120056),(1255220109145,1258547120056)⟩,⟨(1255220109145,1258547120056),(1255220109145,1258547120056)⟩,⟨(49836552013105,49938886381516),(49836552013105,49938886381516)⟩,⟨(2223472465694,2235274891105),(2223472465694,2235274891105)⟩,⟨(161529653400514,161638581522505),(162095296474407,162204743432190)⟩⟩

private theorem minor310Cell8Weight52 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (154783/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (154783/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(69190853/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (154783/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (154783/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight52First p hp y hy)
  have boundY : minorWeight p (154783/300000 : ℝ) y (167/100 : ℝ)≤minorWeight p (154783/300000 : ℝ) (154783/300000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (154783/300000 : ℝ) y,minorWeight_swap p (154783/300000 : ℝ) (154783/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(154783/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell8Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (154783/300000:ℚ)) (RatInterval.point_contains (154783/300000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell8Weight52Data.range (RatInterval.point (154783/300000:ℚ)) (RatInterval.point (154783/300000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((69190853/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell8Weight53First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (154783/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (154783/300000 : ℝ)
  have h2 : (⟨(154783/300000:ℚ), (154783/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (154783/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(9967310402621/2000000000000:ℚ), (17739369559209/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49836552013105,49938886381516)) (right:=powerIntervalFromScaled (233/100:ℚ) (141435602438200,141914956473672)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9967310402621/2000000000000:ℚ), (70957478236837/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(28207488439417/5000000000000:ℚ), (80607695277047/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(251044021829/2000000000000:ℚ), (157318390007/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (154783/300000:ℚ) (1255220109145,1258547120056)) (right:=powerIntervalFromScaled (154783/300000:ℚ) (1255220109145,1258547120056)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5186569490987/10000000000000:ℚ), (650668861069/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(25604812995141/5000000000000:ℚ), (156028821063107/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (25604812995141/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight53Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((154783/300000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (154783/300000 : ℝ)
  have h0 : (⟨(154783/300000:ℚ), (154783/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (154783/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(251044021829/2000000000000:ℚ), (157318390007/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (154783/300000:ℚ) (1255220109145,1258547120056)) (right:=powerIntervalFromScaled (154783/300000:ℚ) (1255220109145,1258547120056)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(251044021829/2000000000000:ℚ), (629273560029/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(44403411361/312500000000:ℚ), (714854764193/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(9967310402621/2000000000000:ℚ), (12484721595379/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49836552013105,49938886381516)) (right:=powerIntervalFromScaled (167/100:ℚ) (49836552013105,49938886381516)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(205924632918149/10000000000000:ℚ), (206547234073951/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-205126324910399/10000000000000:ℚ), (-204494923389763/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-204494923389763/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell8Weight53Data : MinorBoxPowers := ⟨⟨(1255220109145,1258547120056),(1255220109145,1258547120056)⟩,⟨(49836552013105,49938886381516),(49836552013105,49938886381516)⟩,⟨(0,2),(0,2)⟩,⟨(8443486028699,8448517639964),(8443486028699,8448517639964)⟩,⟨(155073016476392,155176056712367),(155612404363415,155715934014706)⟩⟩

private theorem minor310Cell8Weight53 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (154783/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (154783/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(544809009/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (154783/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight53First p hp y hy)
  have boundY : minorWeight p (154783/300000 : ℝ) y (0 : ℝ)≤minorWeight p (154783/300000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (154783/300000 : ℝ) y,minorWeight_swap p (154783/300000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(154783/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell8Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (154783/300000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell8Weight53Data.range (RatInterval.point (154783/300000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((544809009/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell8Weight54Corner0 : MinorBoxPowers := ⟨⟨(2446291040042,2450688364208),(2446291040042,2450688364208)⟩,⟨(2446291040042,2450688364208),(2446291040042,2450688364208)⟩,⟨(50866543217690,50972324258968),(50866543217690,50972324258968)⟩,⟨(3605623503208,3618597712114),(3605623503208,3618597712114)⟩,⟨(179615810978465,179741557835406),(180236563913715,180362896130950)⟩⟩
private theorem minor310Cell8Weight54Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (199909381/10000000000 : ℝ)≤minorWeight p (191483/300000 : ℝ) (191483/300000 : ℝ) (504283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191483/300000:ℚ))
    (RatInterval.point_contains (191483/300000:ℚ)) (RatInterval.point_contains (504283/300000:ℚ))
  have h0 : (((199909381/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight54Corner0.range
    (RatInterval.point (191483/300000:ℚ)) (RatInterval.point (191483/300000:ℚ))
    (RatInterval.point (504283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight54Corner1 : MinorBoxPowers := ⟨⟨(2446291040042,2450688364208),(2446291040042,2450688364208)⟩,⟨(50866543217690,50972324258968),(50866543217690,50972324258968)⟩,⟨(50866543217690,50972324258968),(50866543217690,50972324258968)⟩,⟨(10829196416182,10832245121137),(10829196416182,10832245121137)⟩,⟨(513571918293690,514062307685511),(515362491177536,515855025357261)⟩⟩
private theorem minor310Cell8Weight54Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (199909381/10000000000 : ℝ)≤minorWeight p (191483/300000 : ℝ) (504283/300000 : ℝ) (504283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191483/300000:ℚ))
    (RatInterval.point_contains (504283/300000:ℚ)) (RatInterval.point_contains (504283/300000:ℚ))
  have h0 : (((199909381/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight54Corner1.range
    (RatInterval.point (191483/300000:ℚ)) (RatInterval.point (504283/300000:ℚ))
    (RatInterval.point (504283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight54Corner2 : MinorBoxPowers := ⟨⟨(50866543217690,50972324258968),(50866543217690,50972324258968)⟩,⟨(2446291040042,2450688364208),(2446291040042,2450688364208)⟩,⟨(50866543217690,50972324258968),(50866543217690,50972324258968)⟩,⟨(10829196416182,10832245121137),(10829196416182,10832245121137)⟩,⟨(513571918293690,514062307685511),(515362491177536,515855025357261)⟩⟩
private theorem minor310Cell8Weight54Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (199909381/10000000000 : ℝ)≤minorWeight p (504283/300000 : ℝ) (191483/300000 : ℝ) (504283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (504283/300000:ℚ))
    (RatInterval.point_contains (191483/300000:ℚ)) (RatInterval.point_contains (504283/300000:ℚ))
  have h0 : (((199909381/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight54Corner2.range
    (RatInterval.point (504283/300000:ℚ)) (RatInterval.point (191483/300000:ℚ))
    (RatInterval.point (504283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight54Corner3 : MinorBoxPowers := ⟨⟨(50866543217690,50972324258968),(50866543217690,50972324258968)⟩,⟨(50866543217690,50972324258968),(50866543217690,50972324258968)⟩,⟨(50866543217690,50972324258968),(50866543217690,50972324258968)⟩,⟨(32407994574180,32542924756265),(32407994574180,32542924756265)⟩,⟨(975475398138370,976558634186171),(978887274446838,979975128370141)⟩⟩
private theorem minor310Cell8Weight54Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (199909381/10000000000 : ℝ)≤minorWeight p (504283/300000 : ℝ) (504283/300000 : ℝ) (504283/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (504283/300000:ℚ))
    (RatInterval.point_contains (504283/300000:ℚ)) (RatInterval.point_contains (504283/300000:ℚ))
  have h0 : (((199909381/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight54Corner3.range
    (RatInterval.point (504283/300000:ℚ)) (RatInterval.point (504283/300000:ℚ))
    (RatInterval.point (504283/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight54 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191483/300000:ℚ), (504283/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191483/300000:ℚ), (504283/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191483/300000:ℚ), (504283/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (199909381/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191483/300000:ℚ), (504283/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight54Corner0Sound p hp) (minor310Cell8Weight54Corner1Sound p hp) (minor310Cell8Weight54Corner2Sound p hp) (minor310Cell8Weight54Corner3Sound p hp)


private def minor310Cell8Weight55Corner0 : MinorBoxPowers := ⟨⟨(2376232549731,2380592168727),(2376232549731,2380592168727)⟩,⟨(5366859686778,5371121611494),(5366859686778,5371121611494)⟩,⟨(16793238149819,16804359924574),(16793238149819,16804359924574)⟩,⟨(4742545315075,4755019407994),(4742545315075,4755019407994)⟩,⟨(45202133884787,45218659922145),(45263281921653,45279845147028)⟩⟩
private theorem minor310Cell8Weight55Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (832877407/10000000000 : ℝ)≤minorWeight p (63239/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (63239/100000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((832877407/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight55Corner0.range
    (RatInterval.point (63239/100000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight55Corner1 : MinorBoxPowers := ⟨⟨(2376232549731,2380592168727),(2376232549731,2380592168727)⟩,⟨(16793238149819,16804359924574),(16793238149819,16804359924574)⟩,⟨(16793238149819,16804359924574),(16793238149819,16804359924574)⟩,⟨(7170953614427,7179355275846),(7170953614427,7179355275846)⟩,⟨(85946772287798,85991582821618),(86053656605703,86098548794935)⟩⟩
private theorem minor310Cell8Weight55Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (832877407/10000000000 : ℝ)≤minorWeight p (63239/100000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (63239/100000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((832877407/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight55Corner1.range
    (RatInterval.point (63239/100000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight55Corner2 : MinorBoxPowers := ⟨⟨(11595183560241,11597375519335),(11595183560241,11597375519335)⟩,⟨(5366859686778,5371121611494),(5366859686778,5371121611494)⟩,⟨(16793238149819,16804359924574),(16793238149819,16804359924574)⟩,⟨(8421830887061,8426925792033),(8421830887061,8426925792033)⟩,⟨(77266631634904,77304922251261),(77334260630091,77372601163346)⟩⟩
private theorem minor310Cell8Weight55Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (832877407/10000000000 : ℝ)≤minorWeight p (104839/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (104839/100000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((832877407/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight55Corner2.range
    (RatInterval.point (104839/100000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight55Corner3 : MinorBoxPowers := ⟨⟨(11595183560241,11597375519335),(11595183560241,11597375519335)⟩,⟨(16793238149819,16804359924574),(16793238149819,16804359924574)⟩,⟨(16793238149819,16804359924574),(16793238149819,16804359924574)⟩,⟨(12723374807361,12734208031223),(12723374807361,12734208031223)⟩,⟨(126126078519913,126203566147335),(126240745441177,126318331330543)⟩⟩
private theorem minor310Cell8Weight55Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (832877407/10000000000 : ℝ)≤minorWeight p (104839/100000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (104839/100000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((832877407/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight55Corner3.range
    (RatInterval.point (104839/100000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight55 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(63239/100000:ℚ), (104839/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (832877407/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight55Corner0Sound p hp) (minor310Cell8Weight55Corner1Sound p hp) (minor310Cell8Weight55Corner2Sound p hp) (minor310Cell8Weight55Corner3Sound p hp)


private def minor310Cell8Weight56Corner0 : MinorBoxPowers := ⟨⟨(5366859686778,5371121611494),(5366859686778,5371121611494)⟩,⟨(5366859686778,5371121611494),(5366859686778,5371121611494)⟩,⟨(11595183560241,11597375519335),(11595183560241,11597375519335)⟩,⟨(6370669462484,6380791618047),(6370669462484,6380791618047)⟩,⟨(38578622574071,38591245382792),(38609744705470,38622385243916)⟩⟩
private theorem minor310Cell8Weight56Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (71970497/625000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (104839/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (104839/100000:ℚ))
  have h0 : (((71970497/625000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (104839/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight56Corner1 : MinorBoxPowers := ⟨⟨(5366859686778,5371121611494),(5366859686778,5371121611494)⟩,⟨(16793238149819,16804359924574),(16793238149819,16804359924574)⟩,⟨(11595183560241,11597375519335),(11595183560241,11597375519335)⟩,⟨(9632754601860,9634023762362),(9632754601860,9634023762362)⟩,⟨(77266631634904,77304922251261),(77334260630091,77372601163346)⟩⟩
private theorem minor310Cell8Weight56Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (71970497/625000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (104839/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (104839/100000:ℚ))
  have h0 : (((71970497/625000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (104839/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight56Corner2 : MinorBoxPowers := ⟨⟨(16793238149819,16804359924574),(16793238149819,16804359924574)⟩,⟨(5366859686778,5371121611494),(5366859686778,5371121611494)⟩,⟨(11595183560241,11597375519335),(11595183560241,11597375519335)⟩,⟨(9632754601860,9634023762362),(9632754601860,9634023762362)⟩,⟨(77266631634904,77304922251261),(77334260630091,77372601163346)⟩⟩
private theorem minor310Cell8Weight56Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (71970497/625000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (104839/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (104839/100000:ℚ))
  have h0 : (((71970497/625000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (104839/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight56Corner3 : MinorBoxPowers := ⟨⟨(16793238149819,16804359924574),(16793238149819,16804359924574)⟩,⟨(16793238149819,16804359924574),(16793238149819,16804359924574)⟩,⟨(11595183560241,11597375519335),(11595183560241,11597375519335)⟩,⟨(14545908941959,14565182162736),(14545908941959,14565182162736)⟩,⟨(126126078519913,126203566147335),(126240745441177,126318331330543)⟩⟩
private theorem minor310Cell8Weight56Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (71970497/625000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (104839/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (104839/100000:ℚ))
  have h0 : (((71970497/625000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (104839/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight56 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(63239/100000:ℚ), (104839/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (71970497/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(63239/100000:ℚ), (104839/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight56Corner0Sound p hp) (minor310Cell8Weight56Corner1Sound p hp) (minor310Cell8Weight56Corner2Sound p hp) (minor310Cell8Weight56Corner3Sound p hp)


private theorem minor310Cell8Weight57First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (54761/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (54761/100000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (54761/100000 : ℝ)
  have h2 : (⟨(54761/100000:ℚ), (54761/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (54761/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (758337156869/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (54761/100000:ℚ) (1513025394106,1516674313738)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(23542953043579/5000000000000:ℚ), (9435834243137/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47085906087158,47179171215685)) (right:=powerIntervalFromScaled (41/25:ℚ) (47085906087158,47179171215685)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(23542953043579/5000000000000:ℚ), (48695845529423/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(26650622845331/5000000000000:ℚ), (2212739220857/400000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(756512697053/5000000000000:ℚ), (758337156869/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (54761/100000:ℚ) (1513025394106,1516674313738)) (right:=powerIntervalFromScaled (54761/100000:ℚ) (1513025394106,1516674313738)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1250364185689/2000000000000:ℚ), (6272964961621/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(47028280729041/10000000000000:ℚ), (2453332979649/500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (47028280729041/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight57Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((54761/100000 : ℝ)^p+(41/25 : ℝ)^p) (54761/100000 : ℝ) := by
  let v0 : ℝ := (54761/100000 : ℝ)
  have h0 : (⟨(54761/100000:ℚ), (54761/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (54761/100000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(756512697053/5000000000000:ℚ), (758337156869/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (54761/100000:ℚ) (1513025394106,1516674313738)) (right:=powerIntervalFromScaled (54761/100000:ℚ) (1513025394106,1516674313738)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(23542953043579/5000000000000:ℚ), (9435834243137/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47085906087158,47179171215685)) (right:=powerIntervalFromScaled (41/25:ℚ) (47085906087158,47179171215685)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3037433217579/625000000000:ℚ), (48695845529423/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(5501399043679/1000000000000:ℚ), (2212739220857/400000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1250364185689/2000000000000:ℚ), (6272964961621/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(48741025475169/10000000000000:ℚ), (2453332979649/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (48741025475169/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell8Weight57Data : MinorBoxPowers := ⟨⟨(1513025394106,1516674313738),(1513025394106,1516674313738)⟩,⟨(1513025394106,1516674313738),(1513025394106,1516674313738)⟩,⟨(47085906087158,47179171215685),(47085906087158,47179171215685)⟩,⟨(2545698421269,2557992002123),(2545698421269,2557992002123)⟩,⟨(150107394008484,150205950253852),(150614022253329,150713034184274)⟩⟩

private theorem minor310Cell8Weight57 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (54761/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (54761/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(170410793/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (54761/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (54761/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight57First p hp y hy)
  have boundY : minorWeight p (54761/100000 : ℝ) y (41/25 : ℝ)≤minorWeight p (54761/100000 : ℝ) (54761/100000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (54761/100000 : ℝ) y,minorWeight_swap p (54761/100000 : ℝ) (54761/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(54761/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell8Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (54761/100000:ℚ)) (RatInterval.point_contains (54761/100000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell8Weight57Data.range (RatInterval.point (54761/100000:ℚ)) (RatInterval.point (54761/100000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((170410793/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell8Weight58First (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (54761/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (54761/100000 : ℝ)
  have h2 : (⟨(54761/100000:ℚ), (54761/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (54761/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(23542953043579/5000000000000:ℚ), (18465541776797/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47085906087158,47179171215685)) (right:=powerIntervalFromScaled (59/25:ℚ) (147217823690648,147724334214376)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(23542953043579/5000000000000:ℚ), (73862167107189/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(26650622845331/5000000000000:ℚ), (83907421833767/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(756512697053/5000000000000:ℚ), (758337156869/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (54761/100000:ℚ) (1513025394106,1516674313738)) (right:=powerIntervalFromScaled (54761/100000:ℚ) (1513025394106,1516674313738)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1250364185689/2000000000000:ℚ), (6272964961621/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(47028280729041/10000000000000:ℚ), (161563022739089/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (47028280729041/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell8Weight58Second (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((54761/100000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (54761/100000 : ℝ)
  have h0 : (⟨(54761/100000:ℚ), (54761/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (54761/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(283/250:ℚ), (142/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1033/250:ℚ), (517/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(756512697053/5000000000000:ℚ), (758337156869/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (54761/100000:ℚ) (1513025394106,1516674313738)) (right:=powerIntervalFromScaled (54761/100000:ℚ) (1513025394106,1516674313738)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(756512697053/5000000000000:ℚ), (75833715687/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1712744746127/10000000000000:ℚ), (1722942020409/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(23542953043579/5000000000000:ℚ), (9435834243137/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47085906087158,47179171215685)) (right:=powerIntervalFromScaled (41/25:ℚ) (47085906087158,47179171215685)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(24319870494017/1250000000000:ℚ), (97566526074037/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-193420307401947/10000000000000:ℚ), (-192836021931727/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-192836021931727/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell8Weight58Data : MinorBoxPowers := ⟨⟨(1513025394106,1516674313738),(1513025394106,1516674313738)⟩,⟨(47085906087158,47179171215685),(47085906087158,47179171215685)⟩,⟨(0,2),(0,2)⟩,⟨(8850464980371,8854271345742),(8850464980371,8854271345742)⟩,⟨(142568626259181,142660451560092),(143046785673892,143139035077519)⟩⟩

private theorem minor310Cell8Weight58 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (54761/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (54761/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(155263321/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (54761/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell8Weight58First p hp y hy)
  have boundY : minorWeight p (54761/100000 : ℝ) y (0 : ℝ)≤minorWeight p (54761/100000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (54761/100000 : ℝ) y,minorWeight_swap p (54761/100000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(54761/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell8Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell8Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (54761/100000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell8Weight58Data.range (RatInterval.point (54761/100000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((155263321/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell8Weight59Corner0 : MinorBoxPowers := ⟨⟨(1927983654798,1932035960925),(1927983654798,1932035960925)⟩,⟨(1927983654798,1932035960925),(1927983654798,1932035960925)⟩,⟨(55421715076818,55543052549642),(55421715076818,55543052549642)⟩,⟨(3034342990887,3047111780535),(3034342990887,3047111780535)⟩,⟨(199071923220733,199216255558461),(199803080835281,199948120900533)⟩⟩
private theorem minor310Cell8Weight59Corner0Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (75878257/5000000000 : ℝ)≤minorWeight p (59161/100000 : ℝ) (59161/100000 : ℝ) (172761/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (59161/100000:ℚ))
    (RatInterval.point_contains (59161/100000:ℚ)) (RatInterval.point_contains (172761/100000:ℚ))
  have h0 : (((75878257/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight59Corner0.range
    (RatInterval.point (59161/100000:ℚ)) (RatInterval.point (59161/100000:ℚ))
    (RatInterval.point (172761/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight59Corner1 : MinorBoxPowers := ⟨⟨(1927983654798,1932035960925),(1927983654798,1932035960925)⟩,⟨(55421715076818,55543052549642),(55421715076818,55543052549642)⟩,⟨(55421715076818,55543052549642),(55421715076818,55543052549642)⟩,⟨(10250209360678,10251104501572),(10250209360678,10251104501572)⟩,⟨(586741616364086,587320827539772),(588900763900570,589482631170739)⟩⟩
private theorem minor310Cell8Weight59Corner1Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (75878257/5000000000 : ℝ)≤minorWeight p (59161/100000 : ℝ) (172761/100000 : ℝ) (172761/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (59161/100000:ℚ))
    (RatInterval.point_contains (172761/100000:ℚ)) (RatInterval.point_contains (172761/100000:ℚ))
  have h0 : (((75878257/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight59Corner1.range
    (RatInterval.point (59161/100000:ℚ)) (RatInterval.point (172761/100000:ℚ))
    (RatInterval.point (172761/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight59Corner2 : MinorBoxPowers := ⟨⟨(55421715076818,55543052549642),(55421715076818,55543052549642)⟩,⟨(1927983654798,1932035960925),(1927983654798,1932035960925)⟩,⟨(55421715076818,55543052549642),(55421715076818,55543052549642)⟩,⟨(10250209360678,10251104501572),(10250209360678,10251104501572)⟩,⟨(586741616364086,587320827539772),(588900763900570,589482631170739)⟩⟩
private theorem minor310Cell8Weight59Corner2Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (75878257/5000000000 : ℝ)≤minorWeight p (172761/100000 : ℝ) (59161/100000 : ℝ) (172761/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (172761/100000:ℚ))
    (RatInterval.point_contains (59161/100000:ℚ)) (RatInterval.point_contains (172761/100000:ℚ))
  have h0 : (((75878257/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight59Corner2.range
    (RatInterval.point (172761/100000:ℚ)) (RatInterval.point (59161/100000:ℚ))
    (RatInterval.point (172761/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell8Weight59Corner3 : MinorBoxPowers := ⟨⟨(55421715076818,55543052549642),(55421715076818,55543052549642)⟩,⟨(55421715076818,55543052549642),(55421715076818,55543052549642)⟩,⟨(55421715076818,55543052549642),(55421715076818,55543052549642)⟩,⟨(34480780327446,34631926521709),(34480780327446,34631926521709)⟩,⟨(1126728182832914,1128018779660625),(1130877261722432,1132173619419766)⟩⟩
private theorem minor310Cell8Weight59Corner3Sound (p : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p) :
    (75878257/5000000000 : ℝ)≤minorWeight p (172761/100000 : ℝ) (172761/100000 : ℝ) (172761/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell8Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (172761/100000:ℚ))
    (RatInterval.point_contains (172761/100000:ℚ)) (RatInterval.point_contains (172761/100000:ℚ))
  have h0 : (((75878257/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell8Weight59Corner3.range
    (RatInterval.point (172761/100000:ℚ)) (RatInterval.point (172761/100000:ℚ))
    (RatInterval.point (172761/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell8Weight59 (p x y z : ℝ) (hp : (⟨(783/250:ℚ), (392/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(59161/100000:ℚ), (172761/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(59161/100000:ℚ), (172761/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(59161/100000:ℚ), (172761/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (75878257/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(783/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(59161/100000:ℚ), (172761/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell8Weight59Corner0Sound p hp) (minor310Cell8Weight59Corner1Sound p hp) (minor310Cell8Weight59Corner2Sound p hp) (minor310Cell8Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((244717/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((259517/300000 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (398424879/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((244717/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((259517/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1910810061/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((35983/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59783/300000 : ℚ) : ℝ))) (hy : (((35983/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59783/300000 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(3645529/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((35983/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59783/300000 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((35983/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59783/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(35983/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(48814957/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((331483/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((364283/300000 : ℚ) : ℝ))) (hy : (((331483/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((364283/300000 : ℚ) : ℝ))) (hz : (((331483/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((364283/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (87957577/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((239717/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((264517/300000 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (30380419/200000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((239717/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((264517/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1818459503/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((26483/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((69283/300000 : ℚ) : ℝ))) (hy : (((26483/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((69283/300000 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(5509493/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((26483/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((69283/300000 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((26483/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((69283/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(26483/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(30708769/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((317483/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((378283/300000 : ℚ) : ℝ))) (hy : (((317483/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((378283/300000 : ℚ) : ℝ))) (hz : (((317483/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((378283/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (157050191/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((78239/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((89839/100000 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (360946351/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((78239/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((89839/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1731891587/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((5661/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((26261/100000 : ℚ) : ℝ))) (hy : (((5661/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((26261/100000 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(7980541/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((5661/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((26261/100000 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((5661/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((26261/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(5661/100000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(151344931/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((101161/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((130761/100000 : ℚ) : ℝ))) (hy : (((101161/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((130761/100000 : ℚ) : ℝ))) (hz : (((101161/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((130761/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (140787539/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((229717/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((274517/300000 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (684508033/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((229717/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((274517/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1650665853/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((7483/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((88283/300000 : ℚ) : ℝ))) (hy : (((7483/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((88283/300000 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(11187099/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((7483/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((88283/300000 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((7483/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((88283/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(7483/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(183498609/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((289483/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((406283/300000 : ℚ) : ℝ))) (hy : (((289483/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((406283/300000 : ℚ) : ℝ))) (hz : (((289483/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((406283/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (3959177/62500000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((224717/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((279517/300000 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (161900353/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((224717/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((279517/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (787190533/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((97783/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((97783/300000 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(15277019/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((97783/300000 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((97783/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(109834793/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((275483/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((420283/300000 : ℚ) : ℝ))) (hy : (((275483/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((420283/300000 : ℚ) : ℝ))) (hz : (((275483/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((420283/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (113685247/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((73239/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((94839/100000 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1222767897/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((73239/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((94839/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1502671243/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((35761/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((35761/100000 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(40837597/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((35761/100000 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((35761/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(260261311/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((87161/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((144761/100000 : ℚ) : ℝ))) (hy : (((87161/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((144761/100000 : ℚ) : ℝ))) (hz : (((87161/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((144761/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (490252787/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((214717/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((289517/300000 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1152067401/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((214717/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((289517/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (717601063/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((116783/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((116783/300000 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(26802051/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((116783/300000 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((116783/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(305699181/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((247483/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((448283/300000 : ℚ) : ℝ))) (hy : (((247483/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((448283/300000 : ℚ) : ℝ))) (hz : (((247483/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((448283/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (52418421/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((209717/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((294517/300000 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1083394373/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((209717/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((294517/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (342917013/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((126283/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((126283/300000 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(34636819/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((126283/300000 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((126283/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(356426119/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((233483/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((462283/300000 : ℚ) : ℝ))) (hy : (((233483/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((462283/300000 : ℚ) : ℝ))) (hz : (((233483/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((462283/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (44512193/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((68239/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((99839/100000 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1016982861/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((68239/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((99839/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1311789163/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((45261/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((45261/100000 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(22075607/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((45261/100000 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((45261/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(20644669/500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((73161/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((158761/100000 : ℚ) : ℝ))) (hy : (((73161/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((158761/100000 : ℚ) : ℝ))) (hz : (((73161/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((158761/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (300410121/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((199717/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((304517/300000 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (953012761/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((199717/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((304517/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (251055411/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((145283/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((145283/300000 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(22234709/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((145283/300000 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((145283/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(118886739/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((205483/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((490283/300000 : ℚ) : ℝ))) (hy : (((205483/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((490283/300000 : ℚ) : ℝ))) (hz : (((205483/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((490283/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (62970203/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((194717/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((309517/300000 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (222903771/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((194717/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((309517/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (240385529/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((154783/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((154783/300000 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(69190853/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((154783/300000 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((154783/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(544809009/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((191483/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((504283/300000 : ℚ) : ℝ))) (hy : (((191483/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((504283/300000 : ℚ) : ℝ))) (hz : (((191483/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((504283/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (199909381/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((63239/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((104839/100000 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (832877407/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((63239/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((104839/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (71970497/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((54761/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((54761/100000 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(170410793/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((54761/100000 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((54761/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(155263321/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((783/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((392/125 : ℚ) : ℝ)))
    (hx : (((59161/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((172761/100000 : ℚ) : ℝ))) (hy : (((59161/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((172761/100000 : ℚ) : ℝ))) (hz : (((59161/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((172761/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (75878257/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell8Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell8Weight59⟩

#print axioms solution
