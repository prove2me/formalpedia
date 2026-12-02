-- Prove2me | solution 1 for Hlawka310.movingContactCell11Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:44:26.179162+00:00
-- url     : https://prove2.me/submissions/caa6a147-b63f-4f2f-b338-de47a4ea51d4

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

private def minor310Cell11Weight0Corner0 : MinorBoxPowers := ⟨⟨(5213209350564,5217526040770),(5213209350564,5217526040770)⟩,⟨(9535363501300,9535939974849),(9535363501300,9535939974849)⟩,⟨(10479226727998,10479850831169),(10479226727998,10479850831169)⟩,⟨(7749966768524,7756852891141),(7749966768524,7756852891141)⟩,⟨(47417048377454,47434784956670),(47434491347379,47452238644915)⟩⟩
private theorem minor310Cell11Weight0Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1589165867/10000000000 : ℝ)≤minorWeight p (9757/12000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (9757/12000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1589165867/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight0Corner0.range
    (RatInterval.point (9757/12000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight0Corner1 : MinorBoxPowers := ⟨⟨(5213209350564,5217526040770),(5213209350564,5217526040770)⟩,⟨(10479226727998,10479850831169),(10479226727998,10479850831169)⟩,⟨(10479226727998,10479850831169),(10479226727998,10479850831169)⟩,⟨(8021545738431,8027709713438),(8021545738431,8027709713438)⟩,⟨(50438786703695,50458402614281),(50456826465700,50476453729262)⟩⟩
private theorem minor310Cell11Weight0Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1589165867/10000000000 : ℝ)≤minorWeight p (9757/12000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (9757/12000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1589165867/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight0Corner1.range
    (RatInterval.point (9757/12000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight0Corner2 : MinorBoxPowers := ⟨⟨(6275344313745,6279060838215),(6275344313745,6279060838215)⟩,⟨(9535363501300,9535939974849),(9535363501300,9535939974849)⟩,⟨(10479226727998,10479850831169),(10479226727998,10479850831169)⟩,⟨(8292167580139,8297580164019),(8292167580139,8297580164019)⟩,⟨(50822751623380,50842609508872),(50838740369972,50858608346744)⟩⟩
private theorem minor310Cell11Weight0Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1589165867/10000000000 : ℝ)≤minorWeight p (10349/12000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (10349/12000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1589165867/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight0Corner2.range
    (RatInterval.point (10349/12000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight0Corner3 : MinorBoxPowers := ⟨⟨(6275344313745,6279060838215),(6275344313745,6279060838215)⟩,⟨(10479226727998,10479850831169),(10479226727998,10479850831169)⟩,⟨(10479226727998,10479850831169),(10479226727998,10479850831169)⟩,⟨(8582746675116,8587318312663),(8582746675116,8587318312663)⟩,⟨(53929105936410,53950946650975),(53945642551622,53967493939126)⟩⟩
private theorem minor310Cell11Weight0Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1589165867/10000000000 : ℝ)≤minorWeight p (10349/12000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (10349/12000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1589165867/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight0Corner3.range
    (RatInterval.point (10349/12000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight0 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(9757/12000:ℚ), (10349/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1589165867/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight0Corner0Sound p hp) (minor310Cell11Weight0Corner1Sound p hp) (minor310Cell11Weight0Corner2Sound p hp) (minor310Cell11Weight0Corner3Sound p hp)


private def minor310Cell11Weight1Corner0 : MinorBoxPowers := ⟨⟨(9535363501300,9535939974849),(9535363501300,9535939974849)⟩,⟨(9535363501300,9535939974849),(9535363501300,9535939974849)⟩,⟨(6275344313745,6279060838215),(6275344313745,6279060838215)⟩,⟨(9658942600451,9660110525140),(9658942600451,9660110525140)⟩,⟨(47791536760543,47809503792685),(47806980751343,47824957302606)⟩⟩
private theorem minor310Cell11Weight1Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1917176307/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (10349/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (10349/12000:ℚ))
  have h0 : (((1917176307/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (10349/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight1Corner1 : MinorBoxPowers := ⟨⟨(9535363501300,9535939974849),(9535363501300,9535939974849)⟩,⟨(10479226727998,10479850831169),(10479226727998,10479850831169)⟩,⟨(6275344313745,6279060838215),(6275344313745,6279060838215)⟩,⟨(9997417043008,9997426041703),(9997417043008,9997426041703)⟩,⟨(50822751623380,50842609508872),(50838740369972,50858608346744)⟩⟩
private theorem minor310Cell11Weight1Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1917176307/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (10349/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (10349/12000:ℚ))
  have h0 : (((1917176307/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (10349/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight1Corner2 : MinorBoxPowers := ⟨⟨(10479226727998,10479850831169),(10479226727998,10479850831169)⟩,⟨(9535363501300,9535939974849),(9535363501300,9535939974849)⟩,⟨(6275344313745,6279060838215),(6275344313745,6279060838215)⟩,⟨(9997417043008,9997426041703),(9997417043008,9997426041703)⟩,⟨(50822751623380,50842609508872),(50838740369972,50858608346744)⟩⟩
private theorem minor310Cell11Weight1Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1917176307/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (10349/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (10349/12000:ℚ))
  have h0 : (((1917176307/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (10349/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight1Corner3 : MinorBoxPowers := ⟨⟨(10479226727998,10479850831169),(10479226727998,10479850831169)⟩,⟨(10479226727998,10479850831169),(10479226727998,10479850831169)⟩,⟨(6275344313745,6279060838215),(6275344313745,6279060838215)⟩,⟨(10346520073366,10347752509389),(10346520073366,10347752509389)⟩,⟨(53929105936410,53950946650975),(53945642551622,53967493939126)⟩⟩
private theorem minor310Cell11Weight1Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1917176307/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (10349/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (10349/12000:ℚ))
  have h0 : (((1917176307/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (10349/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight1 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(9757/12000:ℚ), (10349/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1917176307/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(9757/12000:ℚ), (10349/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight1Corner0Sound p hp) (minor310Cell11Weight1Corner1Sound p hp) (minor310Cell11Weight1Corner2Sound p hp) (minor310Cell11Weight1Corner3Sound p hp)


private theorem minor310Cell11Weight2First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(1471/12000:ℚ), (2423/12000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (2423/12000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (2423/12000 : ℝ)
  have h2 : (⟨(2423/12000:ℚ), (2423/12000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2423/12000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1687687929/1250000000000:ℚ), (65382465977/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1471/12000:ℚ) (13501503432,13615337322)) (right:=powerIntervalFromScaled (2423/12000:ℚ) (64965380305,65382465977)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(42147500005561/5000000000000:ℚ), (4226196483237/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (84295000011122,84523929664740)) (right:=powerIntervalFromScaled (197/100:ℚ) (84295000011122,84523929664740)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(42154250757277/5000000000000:ℚ), (84589312130717/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(96448925732649/10000000000000:ℚ), (6069283145379/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(12993076061/2000000000000:ℚ), (65382465977/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2423/12000:ℚ) (64965380305,65382465977)) (right:=powerIntervalFromScaled (2423/12000:ℚ) (64965380305,65382465977)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(269216535983/10000000000000:ℚ), (271206468873/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(3005553726993/312500000000:ℚ), (96839313790081/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (3005553726993/312500000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight2Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((2423/12000 : ℝ)^p+(197/100 : ℝ)^p) (2423/12000 : ℝ) := by
  let v0 : ℝ := (2423/12000 : ℝ)
  have h0 : (⟨(2423/12000:ℚ), (2423/12000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2423/12000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(12993076061/2000000000000:ℚ), (65382465977/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2423/12000:ℚ) (64965380305,65382465977)) (right:=powerIntervalFromScaled (2423/12000:ℚ) (64965380305,65382465977)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(42147500005561/5000000000000:ℚ), (4226196483237/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (84295000011122,84523929664740)) (right:=powerIntervalFromScaled (197/100:ℚ) (84295000011122,84523929664740)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(84359965391427/10000000000000:ℚ), (84589312130717/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(6031737525487/625000000000:ℚ), (6069283145379/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(269216535983/10000000000000:ℚ), (271206468873/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(96236593938919/10000000000000:ℚ), (96839313790081/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (96236593938919/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell11Weight2Data : MinorBoxPowers := ⟨⟨(64965380305,65382465977),(64965380305,65382465977)⟩,⟨(64965380305,65382465977),(64965380305,65382465977)⟩,⟨(84295000011122,84523929664740),(84295000011122,84523929664740)⟩,⟨(253907364679,257178062758),(253907364679,257178062758)⟩,⟨(361628330452111,361940247987579),(363285187326757,363598933340767)⟩⟩

private theorem minor310Cell11Weight2 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1471/12000:ℚ), (2423/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(1471/12000:ℚ), (2423/12000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(7111669/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(1471/12000:ℚ), (2423/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(1471/12000:ℚ), (2423/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight2First p hp y hy)
  have boundY : minorWeight p (2423/12000 : ℝ) y (197/100 : ℝ)≤minorWeight p (2423/12000 : ℝ) (2423/12000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (2423/12000 : ℝ) y,minorWeight_swap p (2423/12000 : ℝ) (2423/12000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(2423/12000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell11Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (2423/12000:ℚ)) (RatInterval.point_contains (2423/12000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell11Weight2Data.range (RatInterval.point (2423/12000:ℚ)) (RatInterval.point (2423/12000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((7111669/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell11Weight3First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(1471/12000 : ℝ)^p) (2423/12000 : ℝ) := by
  let v0 : ℝ := (1471/12000 : ℝ)
  have h0 : (⟨(1471/12000:ℚ), (1471/12000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1471/12000:ℚ)
  let v2 : ℝ := (2423/12000 : ℝ)
  have h2 : (⟨(2423/12000:ℚ), (2423/12000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2423/12000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(42147500005561/5000000000000:ℚ), (92896109773863/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (84295000011122,84523929664740)) (right:=powerIntervalFromScaled (203/100:ℚ) (92633386900843,92896109773863)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1687687929/1250000000000:ℚ), (6807668661/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1471/12000:ℚ) (13501503432,13615337322)) (right:=powerIntervalFromScaled (1471/12000:ℚ) (13501503432,13615337322)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(42154250757277/5000000000000:ℚ), (18581945022237/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(96448925732649/10000000000000:ℚ), (106660364427641/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(12993076061/2000000000000:ℚ), (65382465977/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2423/12000:ℚ) (64965380305,65382465977)) (right:=powerIntervalFromScaled (2423/12000:ℚ) (64965380305,65382465977)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(269216535983/10000000000000:ℚ), (271206468873/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(3005553726993/312500000000:ℚ), (53195573945829/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (3005553726993/312500000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight3Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((2423/12000 : ℝ)^p+(1471/12000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (2423/12000 : ℝ)
  have h0 : (⟨(2423/12000:ℚ), (2423/12000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2423/12000:ℚ)
  let v2 : ℝ := (1471/12000 : ℝ)
  have h2 : (⟨(1471/12000:ℚ), (1471/12000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1471/12000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(12993076061/2000000000000:ℚ), (65382465977/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2423/12000:ℚ) (64965380305,65382465977)) (right:=powerIntervalFromScaled (2423/12000:ℚ) (64965380305,65382465977)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(1687687929/1250000000000:ℚ), (6807668661/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1471/12000:ℚ) (13501503432,13615337322)) (right:=powerIntervalFromScaled (1471/12000:ℚ) (13501503432,13615337322)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(78466883737/10000000000000:ℚ), (78997803299/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(17953222999/2000000000000:ℚ), (22672369547/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(42147500005561/5000000000000:ℚ), (4226196483237/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (84295000011122,84523929664740)) (right:=powerIntervalFromScaled (197/100:ℚ) (84295000011122,84523929664740)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(349318480046089/10000000000000:ℚ), (175302630124671/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-350515494134347/10000000000000:ℚ), (-349227790567901/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-349227790567901/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell11Weight3Data : MinorBoxPowers := ⟨⟨(64965380305,65382465977),(64965380305,65382465977)⟩,⟨(84295000011122,84523929664740),(84295000011122,84523929664740)⟩,⟨(13501503432,13615337322),(13501503432,13615337322)⟩,⟨(3470442687048,3483263452302),(3470442687048,3483263452302)⟩,⟨(361257638754239,361569147450456),(362911619848081,363224953440478)⟩⟩

private theorem minor310Cell11Weight3 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1471/12000:ℚ), (2423/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1471/12000:ℚ), (2423/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(1471/12000 : ℝ)^p) : minorWeight p x y z≤(96420479/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(1471/12000:ℚ), (2423/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(1471/12000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight3First p hp y hy)
  have boundY : minorWeight p (2423/12000 : ℝ) y (1471/12000 : ℝ)≤minorWeight p (2423/12000 : ℝ) (197/100 : ℝ) (1471/12000 : ℝ) := by
    rw [minorWeight_swap p (2423/12000 : ℝ) y,minorWeight_swap p (2423/12000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(2423/12000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell11Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (2423/12000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (1471/12000:ℚ))
  have exactUpper : ((minor310Cell11Weight3Data.range (RatInterval.point (2423/12000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (1471/12000:ℚ))).hi:ℝ)≤
      (((96420479/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell11Weight4Corner0 : MinorBoxPowers := ⟨⟨(13788576697955,13794213542525),(13788576697955,13794213542525)⟩,⟨(13788576697955,13794213542525),(13788576697955,13794213542525)⟩,⟨(18537880502922,18552443672079),(18537880502922,18552443672079)⟩,⟨(12633777689536,12644109313921),(12633777689536,12644109313921)⟩,⟨(130779363960300,130860179870181),(130902625688640,130983547419563)⟩⟩
private theorem minor310Cell11Weight4Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (872682329/10000000000 : ℝ)≤minorWeight p (13291/12000 : ℝ) (13291/12000 : ℝ) (14603/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (13291/12000:ℚ))
    (RatInterval.point_contains (13291/12000:ℚ)) (RatInterval.point_contains (14603/12000:ℚ))
  have h0 : (((872682329/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight4Corner0.range
    (RatInterval.point (13291/12000:ℚ)) (RatInterval.point (13291/12000:ℚ))
    (RatInterval.point (14603/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight4Corner1 : MinorBoxPowers := ⟨⟨(13788576697955,13794213542525),(13788576697955,13794213542525)⟩,⟨(18537880502922,18552443672079),(18537880502922,18552443672079)⟩,⟨(18537880502922,18552443672079),(18537880502922,18552443672079)⟩,⟨(14070353713917,14087163795036),(14070353713917,14087163795036)⟩,⟨(154219962777784,154321377427377),(154397282412645,154498856327650)⟩⟩
private theorem minor310Cell11Weight4Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (872682329/10000000000 : ℝ)≤minorWeight p (13291/12000 : ℝ) (14603/12000 : ℝ) (14603/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (13291/12000:ℚ))
    (RatInterval.point_contains (14603/12000:ℚ)) (RatInterval.point_contains (14603/12000:ℚ))
  have h0 : (((872682329/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight4Corner1.range
    (RatInterval.point (13291/12000:ℚ)) (RatInterval.point (14603/12000:ℚ))
    (RatInterval.point (14603/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight4Corner2 : MinorBoxPowers := ⟨⟨(18537880502922,18552443672079),(18537880502922,18552443672079)⟩,⟨(13788576697955,13794213542525),(13788576697955,13794213542525)⟩,⟨(18537880502922,18552443672079),(18537880502922,18552443672079)⟩,⟨(14070353713917,14087163795036),(14070353713917,14087163795036)⟩,⟨(154219962777784,154321377427377),(154397282412645,154498856327650)⟩⟩
private theorem minor310Cell11Weight4Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (872682329/10000000000 : ℝ)≤minorWeight p (14603/12000 : ℝ) (13291/12000 : ℝ) (14603/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (14603/12000:ℚ))
    (RatInterval.point_contains (13291/12000:ℚ)) (RatInterval.point_contains (14603/12000:ℚ))
  have h0 : (((872682329/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight4Corner2.range
    (RatInterval.point (14603/12000:ℚ)) (RatInterval.point (13291/12000:ℚ))
    (RatInterval.point (14603/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight4Corner3 : MinorBoxPowers := ⟨⟨(18537880502922,18552443672079),(18537880502922,18552443672079)⟩,⟨(18537880502922,18552443672079),(18537880502922,18552443672079)⟩,⟨(18537880502922,18552443672079),(18537880502922,18552443672079)⟩,⟨(15670281565799,15694912062306),(15670281565799,15694912062306)⟩,⟨(179203176124032,179327489162058),(179440022493730,179564556820487)⟩⟩
private theorem minor310Cell11Weight4Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (872682329/10000000000 : ℝ)≤minorWeight p (14603/12000 : ℝ) (14603/12000 : ℝ) (14603/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (14603/12000:ℚ))
    (RatInterval.point_contains (14603/12000:ℚ)) (RatInterval.point_contains (14603/12000:ℚ))
  have h0 : (((872682329/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight4Corner3.range
    (RatInterval.point (14603/12000:ℚ)) (RatInterval.point (14603/12000:ℚ))
    (RatInterval.point (14603/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight4 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(13291/12000:ℚ), (14603/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(13291/12000:ℚ), (14603/12000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(13291/12000:ℚ), (14603/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (872682329/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(13291/12000:ℚ), (14603/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight4Corner0Sound p hp) (minor310Cell11Weight4Corner1Sound p hp) (minor310Cell11Weight4Corner2Sound p hp) (minor310Cell11Weight4Corner3Sound p hp)


private def minor310Cell11Weight5Corner0 : MinorBoxPowers := ⟨⟨(4884158961484,4888608165469),(4884158961484,4888608165469)⟩,⟨(9085679637784,9086786675629),(9085679637784,9086786675629)⟩,⟨(10973880697955,10975178273743),(10973880697955,10975178273743)⟩,⟨(7435720575775,7443400939169),(7435720575775,7443400939169)⟩,⟨(46522441034262,46539629978509),(46543943260215,46561145318878)⟩⟩
private theorem minor310Cell11Weight5Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (756636559/5000000000 : ℝ)≤minorWeight p (9557/12000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (9557/12000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((756636559/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight5Corner0.range
    (RatInterval.point (9557/12000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight5Corner1 : MinorBoxPowers := ⟨⟨(4884158961484,4888608165469),(4884158961484,4888608165469)⟩,⟨(10973880697955,10975178273743),(10973880697955,10975178273743)⟩,⟨(10973880697955,10975178273743),(10973880697955,10975178273743)⟩,⟨(7966108994243,7972423010768),(7966108994243,7972423010768)⟩,⟨(52597353817717,52618339038580),(52620581249350,52641581322217)⟩⟩
private theorem minor310Cell11Weight5Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (756636559/5000000000 : ℝ)≤minorWeight p (9557/12000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (9557/12000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((756636559/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight5Corner1.range
    (RatInterval.point (9557/12000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight5Corner2 : MinorBoxPowers := ⟨⟨(6665098710028,6668535469661),(6665098710028,6668535469661)⟩,⟨(9085679637784,9086786675629),(9085679637784,9086786675629)⟩,⟨(10973880697955,10975178273743),(10973880697955,10975178273743)⟩,⟨(8328378302990,8333687996435),(8328378302990,8333687996435)⟩,⟨(52244193789969,52264953498925),(52263401787498,52284173747081)⟩⟩
private theorem minor310Cell11Weight5Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (756636559/5000000000 : ℝ)≤minorWeight p (10549/12000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (10549/12000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((756636559/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight5Corner2.range
    (RatInterval.point (10549/12000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight5Corner3 : MinorBoxPowers := ⟨⟨(6665098710028,6668535469661),(6665098710028,6668535469661)⟩,⟨(10973880697955,10975178273743),(10973880697955,10975178273743)⟩,⟨(10973880697955,10975178273743),(10973880697955,10975178273743)⟩,⟨(8922439813440,8925985109538),(8922439813440,8925985109538)⟩,⟨(58601111521254,58626014746951),(58621891239103,58646808291528)⟩⟩
private theorem minor310Cell11Weight5Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (756636559/5000000000 : ℝ)≤minorWeight p (10549/12000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (10549/12000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((756636559/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight5Corner3.range
    (RatInterval.point (10549/12000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight5 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(9557/12000:ℚ), (10549/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (756636559/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight5Corner0Sound p hp) (minor310Cell11Weight5Corner1Sound p hp) (minor310Cell11Weight5Corner2Sound p hp) (minor310Cell11Weight5Corner3Sound p hp)


private def minor310Cell11Weight6Corner0 : MinorBoxPowers := ⟨⟨(9085679637784,9086786675629),(9085679637784,9086786675629)⟩,⟨(9085679637784,9086786675629),(9085679637784,9086786675629)⟩,⟨(6665098710028,6668535469661),(6665098710028,6668535469661)⟩,⟨(9324550425350,9326822849536),(9324550425350,9326822849536)⟩,⟨(46186459217864,46203443554612),(46204135065907,46221130152353)⟩⟩
private theorem minor310Cell11Weight6Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (182442993/1000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (10549/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (10549/12000:ℚ))
  have h0 : (((182442993/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (10549/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight6Corner1 : MinorBoxPowers := ⟨⟨(9085679637784,9086786675629),(9085679637784,9086786675629)⟩,⟨(10973880697955,10975178273743),(10973880697955,10975178273743)⟩,⟨(6665098710028,6668535469661),(6665098710028,6668535469661)⟩,⟨(9989668688286,9989704667354),(9989668688286,9989704667354)⟩,⟨(52244193789969,52264953498925),(52263401787498,52284173747081)⟩⟩
private theorem minor310Cell11Weight6Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (182442993/1000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (10549/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (10549/12000:ℚ))
  have h0 : (((182442993/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (10549/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight6Corner2 : MinorBoxPowers := ⟨⟨(10973880697955,10975178273743),(10973880697955,10975178273743)⟩,⟨(9085679637784,9086786675629),(9085679637784,9086786675629)⟩,⟨(6665098710028,6668535469661),(6665098710028,6668535469661)⟩,⟨(9989668688286,9989704667354),(9989668688286,9989704667354)⟩,⟨(52244193789969,52264953498925),(52263401787498,52284173747081)⟩⟩
private theorem minor310Cell11Weight6Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (182442993/1000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (10549/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (10549/12000:ℚ))
  have h0 : (((182442993/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (10549/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight6Corner3 : MinorBoxPowers := ⟨⟨(10973880697955,10975178273743),(10973880697955,10975178273743)⟩,⟨(10973880697955,10975178273743),(10973880697955,10975178273743)⟩,⟨(6665098710028,6668535469661),(6665098710028,6668535469661)⟩,⟨(10699699238512,10702229700044),(10699699238512,10702229700044)⟩,⟨(58601111521254,58626014746951),(58621891239103,58646808291528)⟩⟩
private theorem minor310Cell11Weight6Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (182442993/1000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (10549/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (10549/12000:ℚ))
  have h0 : (((182442993/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (10549/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight6 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(9557/12000:ℚ), (10549/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (182442993/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(9557/12000:ℚ), (10549/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight6Corner0Sound p hp) (minor310Cell11Weight6Corner1Sound p hp) (minor310Cell11Weight6Corner2Sound p hp) (minor310Cell11Weight6Corner3Sound p hp)


private theorem minor310Cell11Weight7First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(1091/12000:ℚ), (2803/12000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (2803/12000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (2803/12000 : ℝ)
  have h2 : (⟨(2803/12000:ℚ), (2803/12000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2803/12000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(5269989527/10000000000000:ℚ), (103366826199/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1091/12000:ℚ) (5269989527,5320778481)) (right:=powerIntervalFromScaled (2803/12000:ℚ) (102767300640,103366826199)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(80324612460173/10000000000000:ℚ), (80537815528031/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (80324612460173,80537815528031)) (right:=powerIntervalFromScaled (97/50:ℚ) (80324612460173,80537815528031)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(803298824497/100000000000:ℚ), (8064118235423/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(11487173190307/1250000000000:ℚ), (92576077342657/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(642295629/62500000000:ℚ), (103366826199/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2803/12000:ℚ) (102767300640,103366826199)) (right:=powerIntervalFromScaled (2803/12000:ℚ) (102767300640,103366826199)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(106466923463/2500000000000:ℚ), (214382797537/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(45734309963691/5000000000000:ℚ), (18430041929761/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (45734309963691/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight7Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((2803/12000 : ℝ)^p+(97/50 : ℝ)^p) (2803/12000 : ℝ) := by
  let v0 : ℝ := (2803/12000 : ℝ)
  have h0 : (⟨(2803/12000:ℚ), (2803/12000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2803/12000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(642295629/62500000000:ℚ), (103366826199/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2803/12000:ℚ) (102767300640,103366826199)) (right:=powerIntervalFromScaled (2803/12000:ℚ) (102767300640,103366826199)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(80324612460173/10000000000000:ℚ), (80537815528031/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (80324612460173,80537815528031)) (right:=powerIntervalFromScaled (97/50:ℚ) (80324612460173,80537815528031)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(80427379760813/10000000000000:ℚ), (8064118235423/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(9200892244637/1000000000000:ℚ), (92576077342657/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(106466923463/2500000000000:ℚ), (214382797537/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(2861879901603/312500000000:ℚ), (18430041929761/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (2861879901603/312500000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell11Weight7Data : MinorBoxPowers := ⟨⟨(102767300640,103366826199),(102767300640,103366826199)⟩,⟨(102767300640,103366826199),(102767300640,103366826199)⟩,⟨(80324612460173,80537815528031),(80324612460173,80537815528031)⟩,⟨(354766408613,358917766659),(354766408613,358917766659)⟩,⟨(334012136704228,334293853053271),(335509184595280,335792524434935)⟩⟩

private theorem minor310Cell11Weight7 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1091/12000:ℚ), (2803/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(1091/12000:ℚ), (2803/12000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(10745651/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(1091/12000:ℚ), (2803/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(1091/12000:ℚ), (2803/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight7First p hp y hy)
  have boundY : minorWeight p (2803/12000 : ℝ) y (97/50 : ℝ)≤minorWeight p (2803/12000 : ℝ) (2803/12000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (2803/12000 : ℝ) y,minorWeight_swap p (2803/12000 : ℝ) (2803/12000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(2803/12000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell11Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (2803/12000:ℚ)) (RatInterval.point_contains (2803/12000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell11Weight7Data.range (RatInterval.point (2803/12000:ℚ)) (RatInterval.point (2803/12000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((10745651/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell11Weight8First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(1091/12000 : ℝ)^p) (2803/12000 : ℝ) := by
  let v0 : ℝ := (1091/12000 : ℝ)
  have h0 : (⟨(1091/12000:ℚ), (1091/12000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1091/12000:ℚ)
  let v2 : ℝ := (2803/12000 : ℝ)
  have h2 : (⟨(2803/12000:ℚ), (2803/12000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2803/12000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(80324612460173/10000000000000:ℚ), (97286820407123/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (80324612460173,80537815528031)) (right:=powerIntervalFromScaled (103/50:ℚ) (97005987453382,97286820407123)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(5269989527/10000000000000:ℚ), (5320778481/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1091/12000:ℚ) (5269989527,5320778481)) (right:=powerIntervalFromScaled (1091/12000:ℚ) (5269989527,5320778481)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(803298824497/100000000000:ℚ), (24323035296401/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(11487173190307/1250000000000:ℚ), (55845689040537/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(642295629/62500000000:ℚ), (103366826199/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2803/12000:ℚ) (102767300640,103366826199)) (right:=powerIntervalFromScaled (2803/12000:ℚ) (102767300640,103366826199)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(106466923463/2500000000000:ℚ), (214382797537/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(45734309963691/5000000000000:ℚ), (55632755193611/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (45734309963691/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight8Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((2803/12000 : ℝ)^p+(1091/12000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (2803/12000 : ℝ)
  have h0 : (⟨(2803/12000:ℚ), (2803/12000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2803/12000:ℚ)
  let v2 : ℝ := (1091/12000 : ℝ)
  have h2 : (⟨(1091/12000:ℚ), (1091/12000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1091/12000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(642295629/62500000000:ℚ), (103366826199/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2803/12000:ℚ) (102767300640,103366826199)) (right:=powerIntervalFromScaled (2803/12000:ℚ) (102767300640,103366826199)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(5269989527/10000000000000:ℚ), (5320778481/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1091/12000:ℚ) (5269989527,5320778481)) (right:=powerIntervalFromScaled (1091/12000:ℚ) (5269989527,5320778481)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(108037290167/10000000000000:ℚ), (2717190117/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(123594659951/10000000000000:ℚ), (124773370173/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(80324612460173/10000000000000:ℚ), (80537815528031/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (80324612460173,80537815528031)) (right:=powerIntervalFromScaled (97/50:ℚ) (80324612460173,80537815528031)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(83216298508739/2500000000000:ℚ), (334070858810273/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-166973632075161/5000000000000:ℚ), (-332740420664783/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-332740420664783/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell11Weight8Data : MinorBoxPowers := ⟨⟨(102767300640,103366826199),(102767300640,103366826199)⟩,⟨(80324612460173,80537815528031),(80324612460173,80537815528031)⟩,⟨(5269989527,5320778481),(5269989527,5320778481)⟩,⟨(4030580799645,4043362299570),(4030580799645,4043362299570)⟩,⟨(333332266570293,333613246158946),(334824248063991,335106844916596)⟩⟩

private theorem minor310Cell11Weight8 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(1091/12000:ℚ), (2803/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(1091/12000:ℚ), (2803/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(1091/12000 : ℝ)^p) : minorWeight p x y z≤(60650629/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(1091/12000:ℚ), (2803/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(1091/12000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight8First p hp y hy)
  have boundY : minorWeight p (2803/12000 : ℝ) y (1091/12000 : ℝ)≤minorWeight p (2803/12000 : ℝ) (97/50 : ℝ) (1091/12000 : ℝ) := by
    rw [minorWeight_swap p (2803/12000 : ℝ) y,minorWeight_swap p (2803/12000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(2803/12000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell11Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (2803/12000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (1091/12000:ℚ))
  have exactUpper : ((minor310Cell11Weight8Data.range (RatInterval.point (2803/12000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (1091/12000:ℚ))).hi:ℝ)≤
      (((60650629/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell11Weight9Corner0 : MinorBoxPowers := ⟨⟨(12043200576006,12046049530391),(12043200576006,12046049530391)⟩,⟨(12043200576006,12046049530391),(12043200576006,12046049530391)⟩,⟨(20866164496613,20885700326349),(20866164496613,20885700326349)⟩,⟨(11448767887058,11454185197052),(11448767887058,11454185197052)⟩,⟨(125282340221729,125358465703141),(125400646826570,125476872653263)⟩⟩
private theorem minor310Cell11Weight9Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (194821237/2500000000 : ℝ)≤minorWeight p (12731/12000 : ℝ) (12731/12000 : ℝ) (15163/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (12731/12000:ℚ))
    (RatInterval.point_contains (12731/12000:ℚ)) (RatInterval.point_contains (15163/12000:ℚ))
  have h0 : (((194821237/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight9Corner0.range
    (RatInterval.point (12731/12000:ℚ)) (RatInterval.point (12731/12000:ℚ))
    (RatInterval.point (15163/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight9Corner1 : MinorBoxPowers := ⟨⟨(12043200576006,12046049530391),(12043200576006,12046049530391)⟩,⟨(20866164496613,20885700326349),(20866164496613,20885700326349)⟩,⟨(20866164496613,20885700326349),(20866164496613,20885700326349)⟩,⟨(13983446469215,13999849431102),(13983446469215,13999849431102)⟩,⟨(169353869719239,169469048308661),(169575976788756,169691359875725)⟩⟩
private theorem minor310Cell11Weight9Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (194821237/2500000000 : ℝ)≤minorWeight p (12731/12000 : ℝ) (15163/12000 : ℝ) (15163/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (12731/12000:ℚ))
    (RatInterval.point_contains (15163/12000:ℚ)) (RatInterval.point_contains (15163/12000:ℚ))
  have h0 : (((194821237/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight9Corner1.range
    (RatInterval.point (12731/12000:ℚ)) (RatInterval.point (15163/12000:ℚ))
    (RatInterval.point (15163/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight9Corner2 : MinorBoxPowers := ⟨⟨(20866164496613,20885700326349),(20866164496613,20885700326349)⟩,⟨(12043200576006,12046049530391),(12043200576006,12046049530391)⟩,⟨(20866164496613,20885700326349),(20866164496613,20885700326349)⟩,⟨(13983446469215,13999849431102),(13983446469215,13999849431102)⟩,⟨(169353869719239,169469048308661),(169575976788756,169691359875725)⟩⟩
private theorem minor310Cell11Weight9Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (194821237/2500000000 : ℝ)≤minorWeight p (15163/12000 : ℝ) (12731/12000 : ℝ) (15163/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (15163/12000:ℚ))
    (RatInterval.point_contains (12731/12000:ℚ)) (RatInterval.point_contains (15163/12000:ℚ))
  have h0 : (((194821237/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight9Corner2.range
    (RatInterval.point (15163/12000:ℚ)) (RatInterval.point (12731/12000:ℚ))
    (RatInterval.point (15163/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight9Corner3 : MinorBoxPowers := ⟨⟨(20866164496613,20885700326349),(20866164496613,20885700326349)⟩,⟨(20866164496613,20885700326349),(20866164496613,20885700326349)⟩,⟨(20866164496613,20885700326349),(20866164496613,20885700326349)⟩,⟨(17079285481754,17111281223564),(17079285481754,17111281223564)⟩,⟨(218659197467064,218821344032815),(219003630262876,219166115132497)⟩⟩
private theorem minor310Cell11Weight9Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (194821237/2500000000 : ℝ)≤minorWeight p (15163/12000 : ℝ) (15163/12000 : ℝ) (15163/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (15163/12000:ℚ))
    (RatInterval.point_contains (15163/12000:ℚ)) (RatInterval.point_contains (15163/12000:ℚ))
  have h0 : (((194821237/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight9Corner3.range
    (RatInterval.point (15163/12000:ℚ)) (RatInterval.point (15163/12000:ℚ))
    (RatInterval.point (15163/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight9 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(12731/12000:ℚ), (15163/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(12731/12000:ℚ), (15163/12000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(12731/12000:ℚ), (15163/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (194821237/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(12731/12000:ℚ), (15163/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight9Corner0Sound p hp) (minor310Cell11Weight9Corner1Sound p hp) (minor310Cell11Weight9Corner2Sound p hp) (minor310Cell11Weight9Corner3Sound p hp)


private def minor310Cell11Weight10Corner0 : MinorBoxPowers := ⟨⟨(4569572235701,4574121806912),(4569572235701,4574121806912)⟩,⟨(8650687301356,8652280694943),(8650687301356,8652280694943)⟩,⟨(11484223004052,11486245180982),(11484223004052,11486245180982)⟩,⟨(7128672296580,7137084123475),(7128672296580,7137084123475)⟩,⟨(45774419549562,45791153763501),(45799868428672,45816618065234)⟩⟩
private theorem minor310Cell11Weight10Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (179670531/1250000000 : ℝ)≤minorWeight p (3119/4000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (3119/4000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((179670531/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight10Corner0.range
    (RatInterval.point (3119/4000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight10Corner1 : MinorBoxPowers := ⟨⟨(4569572235701,4574121806912),(4569572235701,4574121806912)⟩,⟨(11484223004052,11486245180982),(11484223004052,11486245180982)⟩,⟨(11484223004052,11486245180982),(11484223004052,11486245180982)⟩,⟨(7905153031368,7911630479565),(7905153031368,7911630479565)⟩,⟨(54946200728506,54968700143049),(54975044474678,54997562635674)⟩⟩
private theorem minor310Cell11Weight10Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (179670531/1250000000 : ℝ)≤minorWeight p (3119/4000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (3119/4000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((179670531/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight10Corner1.range
    (RatInterval.point (3119/4000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight10Corner2 : MinorBoxPowers := ⟨⟨(7071053113355,7074167719008),(7071053113355,7074167719008)⟩,⟨(8650687301356,8652280694943),(8650687301356,8652280694943)⟩,⟨(11484223004052,11486245180982),(11484223004052,11486245180982)⟩,⟨(8359000213206,8364222469487),(8359000213206,8364222469487)⟩,⟨(53836432848910,53858213773678),(53858834711935,53880630086177)⟩⟩
private theorem minor310Cell11Weight10Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (179670531/1250000000 : ℝ)≤minorWeight p (3583/4000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (3583/4000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((179670531/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight10Corner2.range
    (RatInterval.point (3583/4000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight10Corner3 : MinorBoxPowers := ⟨⟨(7071053113355,7074167719008),(7071053113355,7074167719008)⟩,⟨(11484223004052,11486245180982),(11484223004052,11486245180982)⟩,⟨(11484223004052,11486245180982),(11484223004052,11486245180982)⟩,⟨(9269492708529,9271943034803),(9269492708529,9271943034803)⟩,⟨(63598591330487,63626869483588),(63624085972181,63652381591122)⟩⟩
private theorem minor310Cell11Weight10Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (179670531/1250000000 : ℝ)≤minorWeight p (3583/4000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (3583/4000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((179670531/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight10Corner3.range
    (RatInterval.point (3583/4000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight10 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3119/4000:ℚ), (3583/4000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (179670531/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight10Corner0Sound p hp) (minor310Cell11Weight10Corner1Sound p hp) (minor310Cell11Weight10Corner2Sound p hp) (minor310Cell11Weight10Corner3Sound p hp)


private def minor310Cell11Weight11Corner0 : MinorBoxPowers := ⟨⟨(8650687301356,8652280694943),(8650687301356,8652280694943)⟩,⟨(8650687301356,8652280694943),(8650687301356,8652280694943)⟩,⟨(7071053113355,7074167719008),(7071053113355,7074167719008)⟩,⟨(8996793267147,9000107859947),(8996793267147,9000107859947)⟩,⟨(44744346566747,44760459408685),(44763805683565,44779930211418)⟩⟩
private theorem minor310Cell11Weight11Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (347498881/2000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (3583/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (3583/4000:ℚ))
  have h0 : (((347498881/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (3583/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight11Corner1 : MinorBoxPowers := ⟨⟨(8650687301356,8652280694943),(8650687301356,8652280694943)⟩,⟨(11484223004052,11486245180982),(11484223004052,11486245180982)⟩,⟨(7071053113355,7074167719008),(7071053113355,7074167719008)⟩,⟨(9976756485567,9976837379558),(9976756485567,9976837379558)⟩,⟨(53836432848910,53858213773678),(53858834711935,53880630086177)⟩⟩
private theorem minor310Cell11Weight11Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (347498881/2000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (3583/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (3583/4000:ℚ))
  have h0 : (((347498881/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (3583/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight11Corner2 : MinorBoxPowers := ⟨⟨(11484223004052,11486245180982),(11484223004052,11486245180982)⟩,⟨(8650687301356,8652280694943),(8650687301356,8652280694943)⟩,⟨(7071053113355,7074167719008),(7071053113355,7074167719008)⟩,⟨(9976756485567,9976837379558),(9976756485567,9976837379558)⟩,⟨(53836432848910,53858213773678),(53858834711935,53880630086177)⟩⟩
private theorem minor310Cell11Weight11Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (347498881/2000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (3583/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (3583/4000:ℚ))
  have h0 : (((347498881/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (3583/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight11Corner3 : MinorBoxPowers := ⟨⟨(11484223004052,11486245180982),(11484223004052,11486245180982)⟩,⟨(11484223004052,11486245180982),(11484223004052,11486245180982)⟩,⟨(7071053113355,7074167719008),(7071053113355,7074167719008)⟩,⟨(11059565690438,11063460837296),(11059565690438,11063460837296)⟩,⟨(63598591330487,63626869483588),(63624085972181,63652381591122)⟩⟩
private theorem minor310Cell11Weight11Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (347498881/2000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (3583/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (3583/4000:ℚ))
  have h0 : (((347498881/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (3583/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight11 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(3119/4000:ℚ), (3583/4000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (347498881/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(3119/4000:ℚ), (3583/4000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight11Corner0Sound p hp) (minor310Cell11Weight11Corner1Sound p hp) (minor310Cell11Weight11Corner2Sound p hp) (minor310Cell11Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell11Weight12First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(237/4000:ℚ), (1061/4000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (1061/4000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (1061/4000 : ℝ)
  have h2 : (⟨(1061/4000:ℚ), (1061/4000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1061/4000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(273812289/2000000000000:ℚ), (154160302647/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (237/4000:ℚ) (1369061445,1384625060)) (right:=powerIntervalFromScaled (1061/4000:ℚ) (153344137039,154160302647)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(76483703043443/10000000000000:ℚ), (76681930889351/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (76483703043443,76681930889351)) (right:=powerIntervalFromScaled (191/100:ℚ) (76483703043443,76681930889351)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9560634013111/1250000000000:ℚ), (38418045595999/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(87498922487991/10000000000000:ℚ), (44103916344207/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(153344137039/10000000000000:ℚ), (154160302647/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1061/4000:ℚ) (153344137039,154160302647)) (right:=powerIntervalFromScaled (1061/4000:ℚ) (153344137039,154160302647)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(635458103889/10000000000000:ℚ), (31972846769/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(86859465552611/10000000000000:ℚ), (3502894983381/400000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (86859465552611/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight12Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((1061/4000 : ℝ)^p+(191/100 : ℝ)^p) (1061/4000 : ℝ) := by
  let v0 : ℝ := (1061/4000 : ℝ)
  have h0 : (⟨(1061/4000:ℚ), (1061/4000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1061/4000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(153344137039/10000000000000:ℚ), (154160302647/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1061/4000:ℚ) (153344137039,154160302647)) (right:=powerIntervalFromScaled (1061/4000:ℚ) (153344137039,154160302647)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(76483703043443/10000000000000:ℚ), (76681930889351/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (76483703043443,76681930889351)) (right:=powerIntervalFromScaled (191/100:ℚ) (76483703043443,76681930889351)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(38318523590241/5000000000000:ℚ), (38418045595999/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(87672781974471/10000000000000:ℚ), (44103916344207/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(635458103889/10000000000000:ℚ), (31972846769/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(87033325039091/10000000000000:ℚ), (3502894983381/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (87033325039091/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell11Weight12Data : MinorBoxPowers := ⟨⟨(153344137039,154160302647),(153344137039,154160302647)⟩,⟨(153344137039,154160302647),(153344137039,154160302647)⟩,⟨(76483703043443,76681930889351),(76483703043443,76681930889351)⟩,⟨(475020969111,480090970862),(475020969111,480090970862)⟩,⟨(308338392176593,308592523836295),(309689347622921,309944918334505)⟩⟩

private theorem minor310Cell11Weight12 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(237/4000:ℚ), (1061/4000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(237/4000:ℚ), (1061/4000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(15570263/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(237/4000:ℚ), (1061/4000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(237/4000:ℚ), (1061/4000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight12First p hp y hy)
  have boundY : minorWeight p (1061/4000 : ℝ) y (191/100 : ℝ)≤minorWeight p (1061/4000 : ℝ) (1061/4000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (1061/4000 : ℝ) y,minorWeight_swap p (1061/4000 : ℝ) (1061/4000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(1061/4000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell11Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (1061/4000:ℚ)) (RatInterval.point_contains (1061/4000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell11Weight12Data.range (RatInterval.point (1061/4000:ℚ)) (RatInterval.point (1061/4000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((15570263/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell11Weight13First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(237/4000 : ℝ)^p) (1061/4000 : ℝ) := by
  let v0 : ℝ := (237/4000 : ℝ)
  have h0 : (⟨(237/4000:ℚ), (237/4000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (237/4000:ℚ)
  let v2 : ℝ := (1061/4000 : ℝ)
  have h2 : (⟨(1061/4000:ℚ), (1061/4000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1061/4000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(76483703043443/10000000000000:ℚ), (6363565608017/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (76483703043443,76681930889351)) (right:=powerIntervalFromScaled (209/100:ℚ) (101517268440008,101817049728272)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(273812289/2000000000000:ℚ), (69231253/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (237/4000:ℚ) (1369061445,1384625060)) (right:=powerIntervalFromScaled (237/4000:ℚ) (1369061445,1384625060)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9560634013111/1250000000000:ℚ), (25454608588333/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(87498922487991/10000000000000:ℚ), (58443781318813/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(153344137039/10000000000000:ℚ), (154160302647/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1061/4000:ℚ) (153344137039,154160302647)) (right:=powerIntervalFromScaled (1061/4000:ℚ) (153344137039,154160302647)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(635458103889/10000000000000:ℚ), (31972846769/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(86859465552611/10000000000000:ℚ), (116252104533737/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (86859465552611/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight13Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((1061/4000 : ℝ)^p+(237/4000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (1061/4000 : ℝ)
  have h0 : (⟨(1061/4000:ℚ), (1061/4000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1061/4000:ℚ)
  let v2 : ℝ := (237/4000 : ℝ)
  have h2 : (⟨(237/4000:ℚ), (237/4000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (237/4000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(153344137039/10000000000000:ℚ), (154160302647/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1061/4000:ℚ) (153344137039,154160302647)) (right:=powerIntervalFromScaled (1061/4000:ℚ) (153344137039,154160302647)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(273812289/2000000000000:ℚ), (69231253/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (237/4000:ℚ) (1369061445,1384625060)) (right:=powerIntervalFromScaled (237/4000:ℚ) (1369061445,1384625060)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(38678299621/2500000000000:ℚ), (155544927707/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(35398379813/2000000000000:ℚ), (11160348563/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(76483703043443/10000000000000:ℚ), (76681930889351/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (76483703043443,76681930889351)) (right:=powerIntervalFromScaled (191/100:ℚ) (76483703043443,76681930889351)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(316948465412027/10000000000000:ℚ), (79519162332257/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-317899657429963/10000000000000:ℚ), (-316769899835019/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-316769899835019/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell11Weight13Data : MinorBoxPowers := ⟨⟨(153344137039,154160302647),(153344137039,154160302647)⟩,⟨(76483703043443,76681930889351),(76483703043443,76681930889351)⟩,⟨(1369061445,1384625060),(1369061445,1384625060)⟩,⟨(4581236331933,4593713875939),(4581236331933,4593713875939)⟩,⟨(307312719524969,307565759577936),(308656444352653,308910914676949)⟩⟩

private theorem minor310Cell11Weight13 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(237/4000:ℚ), (1061/4000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(237/4000:ℚ), (1061/4000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(237/4000 : ℝ)^p) : minorWeight p x y z≤(149480109/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(237/4000:ℚ), (1061/4000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(237/4000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight13First p hp y hy)
  have boundY : minorWeight p (1061/4000 : ℝ) y (237/4000 : ℝ)≤minorWeight p (1061/4000 : ℝ) (191/100 : ℝ) (237/4000 : ℝ) := by
    rw [minorWeight_swap p (1061/4000 : ℝ) y,minorWeight_swap p (1061/4000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(1061/4000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell11Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (1061/4000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (237/4000:ℚ))
  have exactUpper : ((minor310Cell11Weight13Data.range (RatInterval.point (1061/4000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (237/4000:ℚ))).hi:ℝ)≤
      (((149480109/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell11Weight14Corner0 : MinorBoxPowers := ⟨⟨(10454901162594,10455492902623),(10454901162594,10455492902623)⟩,⟨(10454901162594,10455492902623),(10454901162594,10455492902623)⟩,⟨(23386299399523,23411590657709),(23386299399523,23411590657709)⟩,⟨(10329036151897,10330205417299),(10329036151897,10330205417299)⟩,⟨(122220490441965,122294028343885),(122343377907593,122417019309843)⟩⟩
private theorem minor310Cell11Weight14Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (698746181/10000000000 : ℝ)≤minorWeight p (4057/4000 : ℝ) (4057/4000 : ℝ) (5241/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (4057/4000:ℚ))
    (RatInterval.point_contains (4057/4000:ℚ)) (RatInterval.point_contains (5241/4000:ℚ))
  have h0 : (((698746181/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight14Corner0.range
    (RatInterval.point (4057/4000:ℚ)) (RatInterval.point (4057/4000:ℚ))
    (RatInterval.point (5241/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight14Corner1 : MinorBoxPowers := ⟨⟨(10454901162594,10455492902623),(10454901162594,10455492902623)⟩,⟨(23386299399523,23411590657709),(23386299399523,23411590657709)⟩,⟨(23386299399523,23411590657709),(23386299399523,23411590657709)⟩,⟨(13844684630489,13860441497152),(13844684630489,13860441497152)⟩,⟨(188036045001908,188168660820862),(188318942540160,188451825953971)⟩⟩
private theorem minor310Cell11Weight14Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (698746181/10000000000 : ℝ)≤minorWeight p (4057/4000 : ℝ) (5241/4000 : ℝ) (5241/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (4057/4000:ℚ))
    (RatInterval.point_contains (5241/4000:ℚ)) (RatInterval.point_contains (5241/4000:ℚ))
  have h0 : (((698746181/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight14Corner1.range
    (RatInterval.point (4057/4000:ℚ)) (RatInterval.point (5241/4000:ℚ))
    (RatInterval.point (5241/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight14Corner2 : MinorBoxPowers := ⟨⟨(23386299399523,23411590657709),(23386299399523,23411590657709)⟩,⟨(10454901162594,10455492902623),(10454901162594,10455492902623)⟩,⟨(23386299399523,23411590657709),(23386299399523,23411590657709)⟩,⟨(13844684630489,13860441497152),(13844684630489,13860441497152)⟩,⟨(188036045001908,188168660820862),(188318942540160,188451825953971)⟩⟩
private theorem minor310Cell11Weight14Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (698746181/10000000000 : ℝ)≤minorWeight p (5241/4000 : ℝ) (4057/4000 : ℝ) (5241/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (5241/4000:ℚ))
    (RatInterval.point_contains (4057/4000:ℚ)) (RatInterval.point_contains (5241/4000:ℚ))
  have h0 : (((698746181/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight14Corner2.range
    (RatInterval.point (5241/4000:ℚ)) (RatInterval.point (4057/4000:ℚ))
    (RatInterval.point (5241/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight14Corner3 : MinorBoxPowers := ⟨⟨(23386299399523,23411590657709),(23386299399523,23411590657709)⟩,⟨(23386299399523,23411590657709),(23386299399523,23411590657709)⟩,⟨(23386299399523,23411590657709),(23386299399523,23411590657709)⟩,⟨(18556938875898,18597097611850),(18556938875898,18597097611850)⟩,⟨(264883695941984,265092335894806),(265365680540183,265574816148232)⟩⟩
private theorem minor310Cell11Weight14Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (698746181/10000000000 : ℝ)≤minorWeight p (5241/4000 : ℝ) (5241/4000 : ℝ) (5241/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (5241/4000:ℚ))
    (RatInterval.point_contains (5241/4000:ℚ)) (RatInterval.point_contains (5241/4000:ℚ))
  have h0 : (((698746181/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight14Corner3.range
    (RatInterval.point (5241/4000:ℚ)) (RatInterval.point (5241/4000:ℚ))
    (RatInterval.point (5241/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight14 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4057/4000:ℚ), (5241/4000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(4057/4000:ℚ), (5241/4000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(4057/4000:ℚ), (5241/4000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (698746181/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(4057/4000:ℚ), (5241/4000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight14Corner0Sound p hp) (minor310Cell11Weight14Corner1Sound p hp) (minor310Cell11Weight14Corner2Sound p hp) (minor310Cell11Weight14Corner3Sound p hp)


private def minor310Cell11Weight15Corner0 : MinorBoxPowers := ⟨⟨(4269102239303,4273721993782),(4269102239303,4273721993782)⟩,⟨(8230125980869,8232163202440),(8230125980869,8232163202440)⟩,⟨(12010515288620,12013314973327),(12010515288620,12013314973327)⟩,⟨(6828784306751,6837866161997),(6828784306751,6837866161997)⟩,⟨(45169163453789,45185531875028),(45198479616790,45214865710823)⟩⟩
private theorem minor310Cell11Weight15Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (170250029/1250000000 : ℝ)≤minorWeight p (9157/12000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (9157/12000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((170250029/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight15Corner0.range
    (RatInterval.point (9157/12000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight15Corner1 : MinorBoxPowers := ⟨⟨(4269102239303,4273721993782),(4269102239303,4273721993782)⟩,⟨(12010515288620,12013314973327),(12010515288620,12013314973327)⟩,⟨(12010515288620,12013314973327),(12010515288620,12013314973327)⟩,⟨(7838694750369,7845348521123),(7838694750369,7845348521123)⟩,⟨(57493688010198,57517856940649),(57528623049813,57552815066679)⟩⟩
private theorem minor310Cell11Weight15Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (170250029/1250000000 : ℝ)≤minorWeight p (9157/12000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (9157/12000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((170250029/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight15Corner1.range
    (RatInterval.point (9157/12000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight15Corner2 : MinorBoxPowers := ⟨⟨(7493560607374,7496308505839),(7493560607374,7496308505839)⟩,⟨(8230125980869,8232163202440),(8230125980869,8232163202440)⟩,⟨(12010515288620,12013314973327),(12010515288620,12013314973327)⟩,⟨(8384025309736,8389175820407),(8384025309736,8389175820407)⟩,⟨(55606178839847,55629108102391),(55631758878012,55654704839060)⟩⟩
private theorem minor310Cell11Weight15Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (170250029/1250000000 : ℝ)≤minorWeight p (10949/12000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (10949/12000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((170250029/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight15Corner2.range
    (RatInterval.point (10949/12000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight15Corner3 : MinorBoxPowers := ⟨⟨(7493560607374,7496308505839),(7493560607374,7496308505839)⟩,⟨(12010515288620,12013314973327),(12010515288620,12013314973327)⟩,⟨(12010515288620,12013314973327),(12010515288620,12013314973327)⟩,⟨(9623940694308,9625226138801),(9623940694308,9625226138801)⟩,⟨(68938790796543,68970779611918),(68969505368196,69001515821117)⟩⟩
private theorem minor310Cell11Weight15Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (170250029/1250000000 : ℝ)≤minorWeight p (10949/12000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (10949/12000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((170250029/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight15Corner3.range
    (RatInterval.point (10949/12000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight15 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(9157/12000:ℚ), (10949/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (170250029/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight15Corner0Sound p hp) (minor310Cell11Weight15Corner1Sound p hp) (minor310Cell11Weight15Corner2Sound p hp) (minor310Cell11Weight15Corner3Sound p hp)


private def minor310Cell11Weight16Corner0 : MinorBoxPowers := ⟨⟨(8230125980869,8232163202440),(8230125980869,8232163202440)⟩,⟨(8230125980869,8232163202440),(8230125980869,8232163202440)⟩,⟨(7493560607374,7496308505839),(7493560607374,7496308505839)⟩,⟨(8675640587595,8679936120773),(8675640587595,8679936120773)⟩,⟨(43459333108529,43474678799405),(43480153694739,43495511743382)⟩⟩
private theorem minor310Cell11Weight16Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1655927003/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (10949/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (10949/12000:ℚ))
  have h0 : (((1655927003/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (10949/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight16Corner1 : MinorBoxPowers := ⟨⟨(8230125980869,8232163202440),(8230125980869,8232163202440)⟩,⟨(12010515288620,12013314973327),(12010515288620,12013314973327)⟩,⟨(7493560607374,7496308505839),(7493560607374,7496308505839)⟩,⟨(9958683021053,9958826685878),(9958683021053,9958826685878)⟩,⟨(55606178839847,55629108102391),(55631758878012,55654704839060)⟩⟩
private theorem minor310Cell11Weight16Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1655927003/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (10949/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (10949/12000:ℚ))
  have h0 : (((1655927003/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (10949/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight16Corner2 : MinorBoxPowers := ⟨⟨(12010515288620,12013314973327),(12010515288620,12013314973327)⟩,⟨(8230125980869,8232163202440),(8230125980869,8232163202440)⟩,⟨(7493560607374,7496308505839),(7493560607374,7496308505839)⟩,⟨(9958683021053,9958826685878),(9958683021053,9958826685878)⟩,⟨(55606178839847,55629108102391),(55631758878012,55654704839060)⟩⟩
private theorem minor310Cell11Weight16Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1655927003/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (10949/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (10949/12000:ℚ))
  have h0 : (((1655927003/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (10949/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight16Corner3 : MinorBoxPowers := ⟨⟨(12010515288620,12013314973327),(12010515288620,12013314973327)⟩,⟨(12010515288620,12013314973327),(12010515288620,12013314973327)⟩,⟨(7493560607374,7496308505839),(7493560607374,7496308505839)⟩,⟨(11426147333270,11431474887933),(11426147333270,11431474887933)⟩,⟨(68938790796543,68970779611918),(68969505368196,69001515821117)⟩⟩
private theorem minor310Cell11Weight16Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1655927003/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (10949/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (10949/12000:ℚ))
  have h0 : (((1655927003/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (10949/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight16 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(9157/12000:ℚ), (10949/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1655927003/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(9157/12000:ℚ), (10949/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight16Corner0Sound p hp) (minor310Cell11Weight16Corner1Sound p hp) (minor310Cell11Weight16Corner2Sound p hp) (minor310Cell11Weight16Corner3Sound p hp)


private theorem minor310Cell11Weight17First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(331/12000:ℚ), (3563/12000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (3563/12000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (3563/12000 : ℝ)
  have h2 : (⟨(3563/12000:ℚ), (3563/12000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3563/12000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(30838693/2500000000000:ℚ), (54941829467/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (331/12000:ℚ) (123354772,125139202)) (right:=powerIntervalFromScaled (3563/12000:ℚ) (218702448982,219767317868)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(18192495943543/2500000000000:ℚ), (72953966510467/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72769983774172,72953966510467)) (right:=powerIntervalFromScaled (47/25:ℚ) (72769983774172,72953966510467)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4548131695559/625000000000:ℚ), (14634746765667/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(83249002555511/10000000000000:ℚ), (84003446434929/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(109351224491/5000000000000:ℚ), (54941829467/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3563/12000:ℚ) (218702448982,219767317868)) (right:=powerIntervalFromScaled (3563/12000:ℚ) (218702448982,219767317868)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(906302948581/10000000000000:ℚ), (911594834517/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(41168703860497/5000000000000:ℚ), (20774285871587/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (41168703860497/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight17Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((3563/12000 : ℝ)^p+(47/25 : ℝ)^p) (3563/12000 : ℝ) := by
  let v0 : ℝ := (3563/12000 : ℝ)
  have h0 : (⟨(3563/12000:ℚ), (3563/12000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3563/12000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(109351224491/5000000000000:ℚ), (54941829467/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3563/12000:ℚ) (218702448982,219767317868)) (right:=powerIntervalFromScaled (3563/12000:ℚ) (218702448982,219767317868)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(18192495943543/2500000000000:ℚ), (72953966510467/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72769983774172,72953966510467)) (right:=powerIntervalFromScaled (47/25:ℚ) (72769983774172,72953966510467)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(36494343111577/5000000000000:ℚ), (14634746765667/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(10437382129911/1250000000000:ℚ), (84003446434929/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(906302948581/10000000000000:ℚ), (911594834517/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(82587462204771/10000000000000:ℚ), (20774285871587/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (82587462204771/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell11Weight17Data : MinorBoxPowers := ⟨⟨(218702448982,219767317868),(218702448982,219767317868)⟩,⟨(218702448982,219767317868),(218702448982,219767317868)⟩,⟨(72769983774172,72953966510467),(72769983774172,72953966510467)⟩,⟨(615416289152,621423840406),(615416289152,621423840406)⟩,⟨(284527449733160,284756457331061),(285745120391540,285975401510152)⟩⟩

private theorem minor310Cell11Weight17 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(331/12000:ℚ), (3563/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(331/12000:ℚ), (3563/12000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(21840559/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(331/12000:ℚ), (3563/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(331/12000:ℚ), (3563/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight17First p hp y hy)
  have boundY : minorWeight p (3563/12000 : ℝ) y (47/25 : ℝ)≤minorWeight p (3563/12000 : ℝ) (3563/12000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (3563/12000 : ℝ) y,minorWeight_swap p (3563/12000 : ℝ) (3563/12000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(3563/12000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell11Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (3563/12000:ℚ)) (RatInterval.point_contains (3563/12000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell11Weight17Data.range (RatInterval.point (3563/12000:ℚ)) (RatInterval.point (3563/12000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((21840559/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell11Weight18First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(331/12000 : ℝ)^p) (3563/12000 : ℝ) := by
  let v0 : ℝ := (331/12000 : ℝ)
  have h0 : (⟨(331/12000:ℚ), (331/12000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (331/12000:ℚ)
  let v2 : ℝ := (3563/12000 : ℝ)
  have h2 : (⟨(3563/12000:ℚ), (3563/12000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3563/12000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(18192495943543/2500000000000:ℚ), (106489132764279/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72769983774172,72953966510467)) (right:=powerIntervalFromScaled (53/25:ℚ) (106169542704584,106489132764279)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(30838693/2500000000000:ℚ), (62569601/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (331/12000:ℚ) (123354772,125139202)) (right:=powerIntervalFromScaled (331/12000:ℚ) (123354772,125139202)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4548131695559/625000000000:ℚ), (106489257903481/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(83249002555511/10000000000000:ℚ), (122249668073197/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(109351224491/5000000000000:ℚ), (54941829467/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3563/12000:ℚ) (218702448982,219767317868)) (right:=powerIntervalFromScaled (3563/12000:ℚ) (218702448982,219767317868)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(906302948581/10000000000000:ℚ), (911594834517/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(41168703860497/5000000000000:ℚ), (15167920640577/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (41168703860497/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight18Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((3563/12000 : ℝ)^p+(331/12000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (3563/12000 : ℝ)
  have h0 : (⟨(3563/12000:ℚ), (3563/12000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3563/12000:ℚ)
  let v2 : ℝ := (331/12000 : ℝ)
  have h2 : (⟨(331/12000:ℚ), (331/12000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (331/12000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(109351224491/5000000000000:ℚ), (54941829467/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3563/12000:ℚ) (218702448982,219767317868)) (right:=powerIntervalFromScaled (3563/12000:ℚ) (218702448982,219767317868)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(30838693/2500000000000:ℚ), (62569601/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (331/12000:ℚ) (123354772,125139202)) (right:=powerIntervalFromScaled (331/12000:ℚ) (123354772,125139202)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(109412901877/5000000000000:ℚ), (21989245707/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(125168359747/5000000000000:ℚ), (252436540717/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(18192495943543/2500000000000:ℚ), (72953966510467/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72769983774172,72953966510467)) (right:=powerIntervalFromScaled (47/25:ℚ) (72769983774172,72953966510467)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(37694851595021/1250000000000:ℚ), (151306526542709/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-75590679091481/2500000000000:ℚ), (-301306376219451/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-301306376219451/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell11Weight18Data : MinorBoxPowers := ⟨⟨(218702448982,219767317868),(218702448982,219767317868)⟩,⟨(72769983774172,72953966510467),(72769983774172,72953966510467)⟩,⟨(123354772,125139202),(123354772,125139202)⟩,⟨(5120562891198,5132518634758),(5120562891198,5132518634758)⟩,⟨(283100054339869,283327570669354),(284308300446594,284537078976584)⟩⟩

private theorem minor310Cell11Weight18 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(331/12000:ℚ), (3563/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(331/12000:ℚ), (3563/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(331/12000 : ℝ)^p) : minorWeight p x y z≤(90648493/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(331/12000:ℚ), (3563/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(331/12000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight18First p hp y hy)
  have boundY : minorWeight p (3563/12000 : ℝ) y (331/12000 : ℝ)≤minorWeight p (3563/12000 : ℝ) (47/25 : ℝ) (331/12000 : ℝ) := by
    rw [minorWeight_swap p (3563/12000 : ℝ) y,minorWeight_swap p (3563/12000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(3563/12000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell11Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (3563/12000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (331/12000:ℚ))
  have exactUpper : ((minor310Cell11Weight18Data.range (RatInterval.point (3563/12000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (331/12000:ℚ))).hi:ℝ)≤
      (((90648493/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell11Weight19Corner0 : MinorBoxPowers := ⟨⟨(9014611548305,9015799886752),(9014611548305,9015799886752)⟩,⟨(9014611548305,9015799886752),(9014611548305,9015799886752)⟩,⟨(26106412022366,26138303757021),(26106412022366,26138303757021)⟩,⟨(9271297524518,9273742037053),(9271297524518,9273742037053)⟩,⟨(121476726502456,121549638614359),(121635406261561,121708451792174)⟩⟩
private theorem minor310Cell11Weight19Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (125785571/2000000000 : ℝ)≤minorWeight p (11611/12000 : ℝ) (11611/12000 : ℝ) (16283/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (11611/12000:ℚ))
    (RatInterval.point_contains (11611/12000:ℚ)) (RatInterval.point_contains (16283/12000:ℚ))
  have h0 : (((125785571/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight19Corner0.range
    (RatInterval.point (11611/12000:ℚ)) (RatInterval.point (11611/12000:ℚ))
    (RatInterval.point (16283/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight19Corner1 : MinorBoxPowers := ⟨⟨(9014611548305,9015799886752),(9014611548305,9015799886752)⟩,⟨(26106412022366,26138303757021),(26106412022366,26138303757021)⟩,⟨(26106412022366,26138303757021),(26106412022366,26138303757021)⟩,⟨(13654265394877,13669143604050),(13654265394877,13669143604050)⟩,⟨(210664437167223,210818768337413),(211040565550104,211195262795522)⟩⟩
private theorem minor310Cell11Weight19Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (125785571/2000000000 : ℝ)≤minorWeight p (11611/12000 : ℝ) (16283/12000 : ℝ) (16283/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (11611/12000:ℚ))
    (RatInterval.point_contains (16283/12000:ℚ)) (RatInterval.point_contains (16283/12000:ℚ))
  have h0 : (((125785571/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight19Corner1.range
    (RatInterval.point (11611/12000:ℚ)) (RatInterval.point (16283/12000:ℚ))
    (RatInterval.point (16283/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight19Corner2 : MinorBoxPowers := ⟨⟨(26106412022366,26138303757021),(26106412022366,26138303757021)⟩,⟨(9014611548305,9015799886752),(9014611548305,9015799886752)⟩,⟨(26106412022366,26138303757021),(26106412022366,26138303757021)⟩,⟨(13654265394877,13669143604050),(13654265394877,13669143604050)⟩,⟨(210664437167223,210818768337413),(211040565550104,211195262795522)⟩⟩
private theorem minor310Cell11Weight19Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (125785571/2000000000 : ℝ)≤minorWeight p (16283/12000 : ℝ) (11611/12000 : ℝ) (16283/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (16283/12000:ℚ))
    (RatInterval.point_contains (11611/12000:ℚ)) (RatInterval.point_contains (16283/12000:ℚ))
  have h0 : (((125785571/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight19Corner2.range
    (RatInterval.point (16283/12000:ℚ)) (RatInterval.point (11611/12000:ℚ))
    (RatInterval.point (16283/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight19Corner3 : MinorBoxPowers := ⟨⟨(26106412022366,26138303757021),(26106412022366,26138303757021)⟩,⟨(26106412022366,26138303757021),(26106412022366,26138303757021)⟩,⟨(26106412022366,26138303757021),(26106412022366,26138303757021)⟩,⟨(20103962643006,20153110864360),(20103962643006,20153110864360)⟩,⟨(318733406425757,318998647177049),(319388567794788,319654511473395)⟩⟩
private theorem minor310Cell11Weight19Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (125785571/2000000000 : ℝ)≤minorWeight p (16283/12000 : ℝ) (16283/12000 : ℝ) (16283/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (16283/12000:ℚ))
    (RatInterval.point_contains (16283/12000:ℚ)) (RatInterval.point_contains (16283/12000:ℚ))
  have h0 : (((125785571/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight19Corner3.range
    (RatInterval.point (16283/12000:ℚ)) (RatInterval.point (16283/12000:ℚ))
    (RatInterval.point (16283/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight19 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(11611/12000:ℚ), (16283/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(11611/12000:ℚ), (16283/12000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(11611/12000:ℚ), (16283/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (125785571/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(11611/12000:ℚ), (16283/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight19Corner0Sound p hp) (minor310Cell11Weight19Corner1Sound p hp) (minor310Cell11Weight19Corner2Sound p hp) (minor310Cell11Weight19Corner3Sound p hp)


private def minor310Cell11Weight20Corner0 : MinorBoxPowers := ⟨⟨(3982403134285,3987064815064),(3982403134285,3987064815064)⟩,⟨(7823735770102,7826175952568),(7823735770102,7826175952568)⟩,⟨(12553019735393,12556651631461),(12553019735393,12556651631461)⟩,⟨(6536018517104,6545710319310),(6536018517104,6545710319310)⟩,⟨(44703382001711,44719470249573),(44736518308432,44752626449787)⟩⟩
private theorem minor310Cell11Weight20Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (643836279/5000000000 : ℝ)≤minorWeight p (8957/12000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (8957/12000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((643836279/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight20Corner0.range
    (RatInterval.point (8957/12000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight20Corner1 : MinorBoxPowers := ⟨⟨(3982403134285,3987064815064),(3982403134285,3987064815064)⟩,⟨(12553019735393,12556651631461),(12553019735393,12556651631461)⟩,⟨(12553019735393,12556651631461),(12553019735393,12556651631461)⟩,⟨(7766752782741,7773595217378),(7766752782741,7773595217378)⟩,⟨(60248626603409,60274631524918),(60290176687118,60316209534536)⟩⟩
private theorem minor310Cell11Weight20Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (643836279/5000000000 : ℝ)≤minorWeight p (8957/12000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (8957/12000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((643836279/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight20Corner1.range
    (RatInterval.point (8957/12000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight20Corner2 : MinorBoxPowers := ⟨⟨(7932975249475,7935309691317),(7932975249475,7935309691317)⟩,⟨(7823735770102,7826175952568),(7823735770102,7826175952568)⟩,⟨(12553019735393,12556651631461),(12553019735393,12556651631461)⟩,⟨(8403447083606,8408541734190),(8403447083606,8408541734190)⟩,⟨(57560692984054,57584906198454),(57589444412236,57613676634363)⟩⟩
private theorem minor310Cell11Weight20Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (643836279/5000000000 : ℝ)≤minorWeight p (11149/12000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (11149/12000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((643836279/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight20Corner2.range
    (RatInterval.point (11149/12000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight20Corner3 : MinorBoxPowers := ⟨⟨(7932975249475,7935309691317),(7932975249475,7935309691317)⟩,⟨(12553019735393,12556651631461),(12553019735393,12556651631461)⟩,⟨(12553019735393,12556651631461),(12553019735393,12556651631461)⟩,⟨(9985818713704,9985868090923),(9985818713704,9985868090923)⟩,⟨(74639586264667,74675646001497),(74676060432595,74712146561474)⟩⟩
private theorem minor310Cell11Weight20Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (643836279/5000000000 : ℝ)≤minorWeight p (11149/12000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (11149/12000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((643836279/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight20Corner3.range
    (RatInterval.point (11149/12000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight20 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(8957/12000:ℚ), (11149/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (643836279/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight20Corner0Sound p hp) (minor310Cell11Weight20Corner1Sound p hp) (minor310Cell11Weight20Corner2Sound p hp) (minor310Cell11Weight20Corner3Sound p hp)


private def minor310Cell11Weight21Corner0 : MinorBoxPowers := ⟨⟨(7823735770102,7826175952568),(7823735770102,7826175952568)⟩,⟨(7823735770102,7826175952568),(7823735770102,7826175952568)⟩,⟨(7932975249475,7935309691317),(7932975249475,7935309691317)⟩,⟨(8361061508855,8366277865338),(8361061508855,8366277865338)⟩,⟨(42326062276696,42340738979668),(42347846132524,42362535626703)⟩⟩
private theorem minor310Cell11Weight21Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (197415553/1250000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (11149/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (11149/12000:ℚ))
  have h0 : (((197415553/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (11149/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight21Corner1 : MinorBoxPowers := ⟨⟨(7823735770102,7826175952568),(7823735770102,7826175952568)⟩,⟨(12553019735393,12556651631461),(12553019735393,12556651631461)⟩,⟨(7932975249475,7935309691317),(7932975249475,7935309691317)⟩,⟨(9935451922394,9935676103690),(9935451922394,9935676103690)⟩,⟨(57560692984054,57584906198454),(57589444412236,57613676634363)⟩⟩
private theorem minor310Cell11Weight21Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (197415553/1250000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (11149/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (11149/12000:ℚ))
  have h0 : (((197415553/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (11149/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight21Corner2 : MinorBoxPowers := ⟨⟨(12553019735393,12556651631461),(12553019735393,12556651631461)⟩,⟨(7823735770102,7826175952568),(7823735770102,7826175952568)⟩,⟨(7932975249475,7935309691317),(7932975249475,7935309691317)⟩,⟨(9935451922394,9935676103690),(9935451922394,9935676103690)⟩,⟨(57560692984054,57584906198454),(57589444412236,57613676634363)⟩⟩
private theorem minor310Cell11Weight21Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (197415553/1250000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (11149/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (11149/12000:ℚ))
  have h0 : (((197415553/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (11149/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight21Corner3 : MinorBoxPowers := ⟨⟨(12553019735393,12556651631461),(12553019735393,12556651631461)⟩,⟨(12553019735393,12556651631461),(12553019735393,12556651631461)⟩,⟨(7932975249475,7935309691317),(7932975249475,7935309691317)⟩,⟨(11799471787377,11806300527473),(11799471787377,11806300527473)⟩,⟨(74639586264667,74675646001497),(74676060432595,74712146561474)⟩⟩
private theorem minor310Cell11Weight21Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (197415553/1250000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (11149/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (11149/12000:ℚ))
  have h0 : (((197415553/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (11149/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight21 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(8957/12000:ℚ), (11149/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (197415553/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(8957/12000:ℚ), (11149/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight21Corner0Sound p hp) (minor310Cell11Weight21Corner1Sound p hp) (minor310Cell11Weight21Corner2Sound p hp) (minor310Cell11Weight21Corner3Sound p hp)


private theorem minor310Cell11Weight22First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (3943/12000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (3943/12000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (3943/12000 : ℝ)
  have h2 : (⟨(3943/12000:ℚ), (3943/12000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3943/12000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (15111360067/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (3943/12000:ℚ) (300884718885,302227201340)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1383623436701/200000000000:ℚ), (34675809257689/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69181171835050,69351618515378)) (right:=powerIntervalFromScaled (37/20:ℚ) (69181171835050,69351618515378)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1383623436701/200000000000:ℚ), (34826922858359/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(79143260579297/10000000000000:ℚ), (79962614882793/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(60176943777/2000000000000:ℚ), (15111360067/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3943/12000:ℚ) (300884718885,302227201340)) (right:=powerIntervalFromScaled (3943/12000:ℚ) (300884718885,302227201340)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1246866275059/10000000000000:ℚ), (1253638431159/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(38944811074069/5000000000000:ℚ), (39357874303867/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (38944811074069/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight22Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((3943/12000 : ℝ)^p+(37/20 : ℝ)^p) (3943/12000 : ℝ) := by
  let v0 : ℝ := (3943/12000 : ℝ)
  have h0 : (⟨(3943/12000:ℚ), (3943/12000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3943/12000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(60176943777/2000000000000:ℚ), (15111360067/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3943/12000:ℚ) (300884718885,302227201340)) (right:=powerIntervalFromScaled (3943/12000:ℚ) (300884718885,302227201340)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(1383623436701/200000000000:ℚ), (34675809257689/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69181171835050,69351618515378)) (right:=powerIntervalFromScaled (37/20:ℚ) (69181171835050,69351618515378)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(13896411310787/2000000000000:ℚ), (34826922858359/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(79487472697701/10000000000000:ℚ), (79962614882793/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1246866275059/10000000000000:ℚ), (1253638431159/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(39116917133271/5000000000000:ℚ), (39357874303867/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (39116917133271/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell11Weight22Data : MinorBoxPowers := ⟨⟨(300884718885,302227201340),(300884718885,302227201340)⟩,⟨(300884718885,302227201340),(300884718885,302227201340)⟩,⟨(69181171835050,69351618515378),(69181171835050,69351618515378)⟩,⟨(776637111186,783582945283),(776637111186,783582945283)⟩,⟨(262500691900454,262706884366909),(263597002674795,263804320473933)⟩⟩

private theorem minor310Cell11Weight22 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (3943/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (3943/12000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(29850701/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (3943/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (3943/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight22First p hp y hy)
  have boundY : minorWeight p (3943/12000 : ℝ) y (37/20 : ℝ)≤minorWeight p (3943/12000 : ℝ) (3943/12000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (3943/12000 : ℝ) y,minorWeight_swap p (3943/12000 : ℝ) (3943/12000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(3943/12000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell11Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (3943/12000:ℚ)) (RatInterval.point_contains (3943/12000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell11Weight22Data.range (RatInterval.point (3943/12000:ℚ)) (RatInterval.point (3943/12000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((29850701/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell11Weight23First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (3943/12000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (3943/12000 : ℝ)
  have h2 : (⟨(3943/12000:ℚ), (3943/12000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3943/12000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1383623436701/200000000000:ℚ), (4452216380329/400000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69181171835050,69351618515378)) (right:=powerIntervalFromScaled (43/20:ℚ) (110965127876822,111305409508225)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1383623436701/200000000000:ℚ), (111305409508227/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(79143260579297/10000000000000:ℚ), (25555722023089/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(60176943777/2000000000000:ℚ), (15111360067/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3943/12000:ℚ) (300884718885,302227201340)) (right:=powerIntervalFromScaled (3943/12000:ℚ) (300884718885,302227201340)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1246866275059/10000000000000:ℚ), (1253638431159/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(38944811074069/5000000000000:ℚ), (63265871920193/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (38944811074069/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight23Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((3943/12000 : ℝ)^p+(0 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (3943/12000 : ℝ)
  have h0 : (⟨(3943/12000:ℚ), (3943/12000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3943/12000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(60176943777/2000000000000:ℚ), (15111360067/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3943/12000:ℚ) (300884718885,302227201340)) (right:=powerIntervalFromScaled (3943/12000:ℚ) (300884718885,302227201340)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(60176943777/2000000000000:ℚ), (151113600671/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(86053029601/2500000000000:ℚ), (346956827141/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1383623436701/200000000000:ℚ), (34675809257689/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69181171835050,69351618515378)) (right:=powerIntervalFromScaled (37/20:ℚ) (69181171835050,69351618515378)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(286686776084447/10000000000000:ℚ), (71917628400447/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-35915787685423/1250000000000:ℚ), (-143169909628653/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-143169909628653/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell11Weight23Data : MinorBoxPowers := ⟨⟨(300884718885,302227201340),(300884718885,302227201340)⟩,⟨(69181171835050,69351618515378),(69181171835050,69351618515378)⟩,⟨(0,2),(0,2)⟩,⟨(5647057551367,5658312702974),(5647057551367,5658312702974)⟩,⟨(260599828188215,260804072083584),(261684434180969,261889789496461)⟩⟩

private theorem minor310Cell11Weight23 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (3943/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (3943/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(108563247/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (3943/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight23First p hp y hy)
  have boundY : minorWeight p (3943/12000 : ℝ) y (0 : ℝ)≤minorWeight p (3943/12000 : ℝ) (37/20 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (3943/12000 : ℝ) y,minorWeight_swap p (3943/12000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(3943/12000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell11Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (3943/12000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell11Weight23Data.range (RatInterval.point (3943/12000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((108563247/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell11Weight24Corner0 : MinorBoxPowers := ⟨⟨(7715527221488,7718070237798),(7715527221488,7718070237798)⟩,⟨(7715527221488,7718070237798),(7715527221488,7718070237798)⟩,⟨(29034670979462,29074072012261),(29034670979462,29074072012261)⟩,⟨(8276560314149,8282017075778),(8276560314149,8282017075778)⟩,⟨(123008697637767,123082899911349),(123215760024820,123290137030911)⟩⟩
private theorem minor310Cell11Weight24Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (562653723/10000000000 : ℝ)≤minorWeight p (11051/12000 : ℝ) (11051/12000 : ℝ) (16843/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (11051/12000:ℚ))
    (RatInterval.point_contains (11051/12000:ℚ)) (RatInterval.point_contains (16843/12000:ℚ))
  have h0 : (((562653723/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight24Corner0.range
    (RatInterval.point (11051/12000:ℚ)) (RatInterval.point (11051/12000:ℚ))
    (RatInterval.point (16843/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight24Corner1 : MinorBoxPowers := ⟨⟨(7715527221488,7718070237798),(7715527221488,7718070237798)⟩,⟨(29034670979462,29074072012261),(29034670979462,29074072012261)⟩,⟨(29034670979462,29074072012261),(29034670979462,29074072012261)⟩,⟨(13412463853999,13426239770859),(13412463853999,13426239770859)⟩,⟨(237702545495758,237883586849224),(238197119254994,238378656345395)⟩⟩
private theorem minor310Cell11Weight24Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (562653723/10000000000 : ℝ)≤minorWeight p (11051/12000 : ℝ) (16843/12000 : ℝ) (16843/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (11051/12000:ℚ))
    (RatInterval.point_contains (16843/12000:ℚ)) (RatInterval.point_contains (16843/12000:ℚ))
  have h0 : (((562653723/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight24Corner1.range
    (RatInterval.point (11051/12000:ℚ)) (RatInterval.point (16843/12000:ℚ))
    (RatInterval.point (16843/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight24Corner2 : MinorBoxPowers := ⟨⟨(29034670979462,29074072012261),(29034670979462,29074072012261)⟩,⟨(7715527221488,7718070237798),(7715527221488,7718070237798)⟩,⟨(29034670979462,29074072012261),(29034670979462,29074072012261)⟩,⟨(13412463853999,13426239770859),(13412463853999,13426239770859)⟩,⟨(237702545495758,237883586849224),(238197119254994,238378656345395)⟩⟩
private theorem minor310Cell11Weight24Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (562653723/10000000000 : ℝ)≤minorWeight p (16843/12000 : ℝ) (11051/12000 : ℝ) (16843/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (16843/12000:ℚ))
    (RatInterval.point_contains (11051/12000:ℚ)) (RatInterval.point_contains (16843/12000:ℚ))
  have h0 : (((562653723/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight24Corner2.range
    (RatInterval.point (16843/12000:ℚ)) (RatInterval.point (11051/12000:ℚ))
    (RatInterval.point (16843/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight24Corner3 : MinorBoxPowers := ⟨⟨(29034670979462,29074072012261),(29034670979462,29074072012261)⟩,⟨(29034670979462,29074072012261),(29034670979462,29074072012261)⟩,⟨(29034670979462,29074072012261),(29034670979462,29074072012261)⟩,⟨(21721059614936,21780052043646),(21721059614936,21780052043646)⟩,⟨(381137780433489,381471341901938),(382008107481749,382342640188738)⟩⟩
private theorem minor310Cell11Weight24Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (562653723/10000000000 : ℝ)≤minorWeight p (16843/12000 : ℝ) (16843/12000 : ℝ) (16843/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (16843/12000:ℚ))
    (RatInterval.point_contains (16843/12000:ℚ)) (RatInterval.point_contains (16843/12000:ℚ))
  have h0 : (((562653723/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight24Corner3.range
    (RatInterval.point (16843/12000:ℚ)) (RatInterval.point (16843/12000:ℚ))
    (RatInterval.point (16843/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight24 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(11051/12000:ℚ), (16843/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(11051/12000:ℚ), (16843/12000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(11051/12000:ℚ), (16843/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (562653723/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(11051/12000:ℚ), (16843/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight24Corner0Sound p hp) (minor310Cell11Weight24Corner1Sound p hp) (minor310Cell11Weight24Corner2Sound p hp) (minor310Cell11Weight24Corner3Sound p hp)


private def minor310Cell11Weight25Corner0 : MinorBoxPowers := ⟨⟨(3709130198918,3713807439843),(3709130198918,3713807439843)⟩,⟨(7431257375976,7434061292554),(7431257375976,7434061292554)⟩,⟨(13111999062941,13116519689543),(13111999062941,13116519689543)⟩,⟨(6250336359775,6260579393239),(6250336359775,6260579393239)⟩,⟨(44374307271883,44390198279874),(44411247969500,44427161089744)⟩⟩
private theorem minor310Cell11Weight25Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1214803223/10000000000 : ℝ)≤minorWeight p (2919/4000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (2919/4000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1214803223/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight25Corner0.range
    (RatInterval.point (2919/4000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight25Corner1 : MinorBoxPowers := ⟨⟨(3709130198918,3713807439843),(3709130198918,3713807439843)⟩,⟨(13111999062941,13116519689543),(13111999062941,13116519689543)⟩,⟨(13111999062941,13116519689543),(13111999062941,13116519689543)⟩,⟨(7689347543980,7696390382659),(7689347543980,7696390382659)⟩,⟨(63220269623764,63248288885987),(63269009839170,63297062424530)⟩⟩
private theorem minor310Cell11Weight25Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1214803223/10000000000 : ℝ)≤minorWeight p (2919/4000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (2919/4000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1214803223/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight25Corner1.range
    (RatInterval.point (2919/4000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight25Corner2 : MinorBoxPowers := ⟨⟨(8389652055611,8391524063446),(8389652055611,8391524063446)⟩,⟨(7431257375976,7434061292554),(7431257375976,7434061292554)⟩,⟨(13111999062941,13116519689543),(13111999062941,13116519689543)⟩,⟨(8417260501537,8422315327628),(8417260501537,8422315327628)⟩,⟨(59707787240314,59733429292689),(59739711426925,59765374865807)⟩⟩
private theorem minor310Cell11Weight25Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1214803223/10000000000 : ℝ)≤minorWeight p (3783/4000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (3783/4000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1214803223/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight25Corner2.range
    (RatInterval.point (3783/4000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight25Corner3 : MinorBoxPowers := ⟨⟨(8389652055611,8391524063446),(8389652055611,8391524063446)⟩,⟨(13111999062941,13116519689543),(13111999062941,13116519689543)⟩,⟨(13111999062941,13116519689543),(13111999062941,13116519689543)⟩,⟨(10353902189511,10355161328770),(10353902189511,10355161328770)⟩,⟨(80719497896136,80760014581024),(80762307497899,80802855965387)⟩⟩
private theorem minor310Cell11Weight25Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1214803223/10000000000 : ℝ)≤minorWeight p (3783/4000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (3783/4000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1214803223/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight25Corner3.range
    (RatInterval.point (3783/4000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight25 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2919/4000:ℚ), (3783/4000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1214803223/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight25Corner0Sound p hp) (minor310Cell11Weight25Corner1Sound p hp) (minor310Cell11Weight25Corner2Sound p hp) (minor310Cell11Weight25Corner3Sound p hp)


private def minor310Cell11Weight26Corner0 : MinorBoxPowers := ⟨⟨(7431257375976,7434061292554),(7431257375976,7434061292554)⟩,⟨(7431257375976,7434061292554),(7431257375976,7434061292554)⟩,⟨(8389652055611,8391524063446),(8389652055611,8391524063446)⟩,⟨(8053024804200,8059102986794),(8053024804200,8059102986794)⟩,⟨(41339692763060,41353793128256),(41362062079860,41376175453291)⟩⟩
private theorem minor310Cell11Weight26Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (3768297/25000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (3783/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (3783/4000:ℚ))
  have h0 : (((3768297/25000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (3783/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight26Corner1 : MinorBoxPowers := ⟨⟨(7431257375976,7434061292554),(7431257375976,7434061292554)⟩,⟨(13111999062941,13116519689543),(13111999062941,13116519689543)⟩,⟨(8389652055611,8391524063446),(8389652055611,8391524063446)⟩,⟨(9907067865706,9907390167019),(9907067865706,9907390167019)⟩,⟨(59707787240314,59733429292689),(59739711426925,59765374865807)⟩⟩
private theorem minor310Cell11Weight26Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (3768297/25000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (3783/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (3783/4000:ℚ))
  have h0 : (((3768297/25000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (3783/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight26Corner2 : MinorBoxPowers := ⟨⟨(13111999062941,13116519689543),(13111999062941,13116519689543)⟩,⟨(7431257375976,7434061292554),(7431257375976,7434061292554)⟩,⟨(8389652055611,8391524063446),(8389652055611,8391524063446)⟩,⟨(9907067865706,9907390167019),(9907067865706,9907390167019)⟩,⟨(59707787240314,59733429292689),(59739711426925,59765374865807)⟩⟩
private theorem minor310Cell11Weight26Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (3768297/25000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (3783/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (3783/4000:ℚ))
  have h0 : (((3768297/25000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (3783/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight26Corner3 : MinorBoxPowers := ⟨⟨(13111999062941,13116519689543),(13111999062941,13116519689543)⟩,⟨(13111999062941,13116519689543),(13111999062941,13116519689543)⟩,⟨(8389652055611,8391524063446),(8389652055611,8391524063446)⟩,⟨(12179566396207,12187966147148),(12179566396207,12187966147148)⟩,⟨(80719497896136,80760014581024),(80762307497899,80802855965387)⟩⟩
private theorem minor310Cell11Weight26Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (3768297/25000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (3783/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (3783/4000:ℚ))
  have h0 : (((3768297/25000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (3783/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight26 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(2919/4000:ℚ), (3783/4000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (3768297/25000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(2919/4000:ℚ), (3783/4000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight26Corner0Sound p hp) (minor310Cell11Weight26Corner1Sound p hp) (minor310Cell11Weight26Corner2Sound p hp) (minor310Cell11Weight26Corner3Sound p hp)


private theorem minor310Cell11Weight27First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (1441/4000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (1441/4000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (1441/4000 : ℝ)
  have h2 : (⟨(1441/4000:ℚ), (1441/4000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1441/4000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (201805476289/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (1441/4000:ℚ) (401966035859,403610952578)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(65714989648767/10000000000000:ℚ), (32936294231571/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65714989648767,65872588463142)) (right:=powerIntervalFromScaled (91/50:ℚ) (65714989648767,65872588463142)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(65714989648767/10000000000000:ℚ), (1656904985393/250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(75177948158189/10000000000000:ℚ), (76085076929247/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(401966035859/10000000000000:ℚ), (201805476289/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1441/4000:ℚ) (401966035859,403610952578)) (right:=powerIntervalFromScaled (1441/4000:ℚ) (401966035859,403610952578)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1665747252599/10000000000000:ℚ), (837089115647/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14700753985379/2000000000000:ℚ), (9302416209581/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14700753985379/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight27Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((1441/4000 : ℝ)^p+(91/50 : ℝ)^p) (1441/4000 : ℝ) := by
  let v0 : ℝ := (1441/4000 : ℝ)
  have h0 : (⟨(1441/4000:ℚ), (1441/4000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1441/4000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(401966035859/10000000000000:ℚ), (201805476289/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1441/4000:ℚ) (401966035859,403610952578)) (right:=powerIntervalFromScaled (1441/4000:ℚ) (401966035859,403610952578)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(65714989648767/10000000000000:ℚ), (32936294231571/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65714989648767,65872588463142)) (right:=powerIntervalFromScaled (91/50:ℚ) (65714989648767,65872588463142)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(33058477842313/5000000000000:ℚ), (1656904985393/250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(18909449325803/2500000000000:ℚ), (76085076929247/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1665747252599/10000000000000:ℚ), (837089115647/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(36981809535959/5000000000000:ℚ), (9302416209581/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (36981809535959/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell11Weight27Data : MinorBoxPowers := ⟨⟨(401966035859,403610952578),(401966035859,403610952578)⟩,⟨(401966035859,403610952578),(401966035859,403610952578)⟩,⟨(65714989648767,65872588463142),(65714989648767,65872588463142)⟩,⟨(959318367789,967185836205),(959318367789,967185836205)⟩,⟨(242180618092479,242366157013366),(243166639658539,243353171582024)⟩⟩

private theorem minor310Cell11Weight27 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (1441/4000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (1441/4000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(798731/200000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (1441/4000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (1441/4000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight27First p hp y hy)
  have boundY : minorWeight p (1441/4000 : ℝ) y (91/50 : ℝ)≤minorWeight p (1441/4000 : ℝ) (1441/4000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (1441/4000 : ℝ) y,minorWeight_swap p (1441/4000 : ℝ) (1441/4000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(1441/4000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell11Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (1441/4000:ℚ)) (RatInterval.point_contains (1441/4000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell11Weight27Data.range (RatInterval.point (1441/4000:ℚ)) (RatInterval.point (1441/4000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((798731/200000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell11Weight28First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (1441/4000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (1441/4000 : ℝ)
  have h2 : (⟨(1441/4000:ℚ), (1441/4000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1441/4000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(65714989648767/10000000000000:ℚ), (116268224859359/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65714989648767,65872588463142)) (right:=powerIntervalFromScaled (109/50:ℚ) (115906346314251,116268224859359)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(65714989648767/10000000000000:ℚ), (116268224859361/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(75177948158189/10000000000000:ℚ), (133475922138547/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(401966035859/10000000000000:ℚ), (201805476289/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1441/4000:ℚ) (401966035859,403610952578)) (right:=powerIntervalFromScaled (1441/4000:ℚ) (401966035859,403610952578)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1665747252599/10000000000000:ℚ), (837089115647/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14700753985379/2000000000000:ℚ), (32952543721487/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14700753985379/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight28Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((1441/4000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (1441/4000 : ℝ)
  have h0 : (⟨(1441/4000:ℚ), (1441/4000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1441/4000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(401966035859/10000000000000:ℚ), (201805476289/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1441/4000:ℚ) (401966035859,403610952578)) (right:=powerIntervalFromScaled (1441/4000:ℚ) (401966035859,403610952578)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(401966035859/10000000000000:ℚ), (20180547629/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(229924572511/5000000000000:ℚ), (231672686781/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(65714989648767/10000000000000:ℚ), (32936294231571/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65714989648767,65872588463142)) (right:=powerIntervalFromScaled (91/50:ℚ) (65714989648767,65872588463142)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(27232291710449/1000000000000:ℚ), (136619748472557/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-68194911950023/2500000000000:ℚ), (-16991223233183/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-16991223233183/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell11Weight28Data : MinorBoxPowers := ⟨⟨(401966035859,403610952578),(401966035859,403610952578)⟩,⟨(65714989648767,65872588463142),(65714989648767,65872588463142)⟩,⟨(0,2),(0,2)⟩,⟨(6159469844357,6169878784564),(6159469844357,6169878784564)⟩,⟨(239724234875184,239907304229342),(240696146467631,240880192229288)⟩⟩

private theorem minor310Cell11Weight28 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (1441/4000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (1441/4000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(257374011/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (1441/4000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight28First p hp y hy)
  have boundY : minorWeight p (1441/4000 : ℝ) y (0 : ℝ)≤minorWeight p (1441/4000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (1441/4000 : ℝ) y,minorWeight_swap p (1441/4000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(1441/4000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell11Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (1441/4000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell11Weight28Data.range (RatInterval.point (1441/4000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((257374011/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell11Weight29Corner0 : MinorBoxPowers := ⟨⟨(6550417749927,6553939910347),(6550417749927,6553939910347)⟩,⟨(6550417749927,6553939910347),(6550417749927,6553939910347)⟩,⟨(32179285454068,32227169835625),(32179285454068,32227169835625)⟩,⟨(7345061419083,7352962423529),(7345061419083,7352962423529)⟩,⟨(126821578183432,126899011305526),(127080443220436,127158096700969)⟩⟩
private theorem minor310Cell11Weight29Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (48498953/1000000000 : ℝ)≤minorWeight p (3497/4000 : ℝ) (3497/4000 : ℝ) (5801/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (3497/4000:ℚ))
    (RatInterval.point_contains (3497/4000:ℚ)) (RatInterval.point_contains (5801/4000:ℚ))
  have h0 : (((48498953/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight29Corner0.range
    (RatInterval.point (3497/4000:ℚ)) (RatInterval.point (3497/4000:ℚ))
    (RatInterval.point (5801/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight29Corner1 : MinorBoxPowers := ⟨⟨(6550417749927,6553939910347),(6550417749927,6553939910347)⟩,⟨(32179285454068,32227169835625),(32179285454068,32227169835625)⟩,⟨(32179285454068,32227169835625),(32179285454068,32227169835625)⟩,⟨(13119637070897,13132098614131),(13119637070897,13132098614131)⟩,⟨(269664198197015,269877763511372),(270299598956531,270513820468346)⟩⟩
private theorem minor310Cell11Weight29Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (48498953/1000000000 : ℝ)≤minorWeight p (3497/4000 : ℝ) (5801/4000 : ℝ) (5801/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (3497/4000:ℚ))
    (RatInterval.point_contains (5801/4000:ℚ)) (RatInterval.point_contains (5801/4000:ℚ))
  have h0 : (((48498953/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight29Corner1.range
    (RatInterval.point (3497/4000:ℚ)) (RatInterval.point (5801/4000:ℚ))
    (RatInterval.point (5801/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight29Corner2 : MinorBoxPowers := ⟨⟨(32179285454068,32227169835625),(32179285454068,32227169835625)⟩,⟨(6550417749927,6553939910347),(6550417749927,6553939910347)⟩,⟨(32179285454068,32227169835625),(32179285454068,32227169835625)⟩,⟨(13119637070897,13132098614131),(13119637070897,13132098614131)⟩,⟨(269664198197015,269877763511372),(270299598956531,270513820468346)⟩⟩
private theorem minor310Cell11Weight29Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (48498953/1000000000 : ℝ)≤minorWeight p (5801/4000 : ℝ) (3497/4000 : ℝ) (5801/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (5801/4000:ℚ))
    (RatInterval.point_contains (3497/4000:ℚ)) (RatInterval.point_contains (5801/4000:ℚ))
  have h0 : (((48498953/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight29Corner2.range
    (RatInterval.point (5801/4000:ℚ)) (RatInterval.point (3497/4000:ℚ))
    (RatInterval.point (5801/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight29Corner3 : MinorBoxPowers := ⟨⟨(32179285454068,32227169835625),(32179285454068,32227169835625)⟩,⟨(32179285454068,32227169835625),(32179285454068,32227169835625)⟩,⟨(32179285454068,32227169835625),(32179285454068,32227169835625)⟩,⟨(23408915612209,23478634714090),(23408915612209,23478634714090)⟩,⟨(453102338498930,453517729058776),(454236938968727,454653642919433)⟩⟩
private theorem minor310Cell11Weight29Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (48498953/1000000000 : ℝ)≤minorWeight p (5801/4000 : ℝ) (5801/4000 : ℝ) (5801/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (5801/4000:ℚ))
    (RatInterval.point_contains (5801/4000:ℚ)) (RatInterval.point_contains (5801/4000:ℚ))
  have h0 : (((48498953/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight29Corner3.range
    (RatInterval.point (5801/4000:ℚ)) (RatInterval.point (5801/4000:ℚ))
    (RatInterval.point (5801/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight29 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3497/4000:ℚ), (5801/4000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(3497/4000:ℚ), (5801/4000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(3497/4000:ℚ), (5801/4000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (48498953/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(3497/4000:ℚ), (5801/4000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight29Corner0Sound p hp) (minor310Cell11Weight29Corner1Sound p hp) (minor310Cell11Weight29Corner2Sound p hp) (minor310Cell11Weight29Corner3Sound p hp)


private def minor310Cell11Weight30Corner0 : MinorBoxPowers := ⟨⟨(3448939848952,3453608137922),(3448939848952,3453608137922)⟩,⟨(7052432127019,7055562170623),(7052432127019,7055562170623)⟩,⟨(13687716518280,13693184228624),(13687716518280,13693184228624)⟩,⟨(5971698773925,5982435700854),(5971698773925,5982435700854)⟩,⟨(44179686038374,44195460670691),(44220446080890,44236245069039)⟩⟩
private theorem minor310Cell11Weight30Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (285936647/2500000000 : ℝ)≤minorWeight p (8557/12000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (8557/12000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((285936647/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight30Corner0.range
    (RatInterval.point (8557/12000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight30Corner1 : MinorBoxPowers := ⟨⟨(3448939848952,3453608137922),(3448939848952,3453608137922)⟩,⟨(13687716518280,13693184228624),(13687716518280,13693184228624)⟩,⟨(13687716518280,13693184228624),(13687716518280,13693184228624)⟩,⟨(7606501293028,7613755621662),(7606501293028,7613755621662)⟩,⟨(66418304348135,66448528904098),(66474863808030,66505127704735)⟩⟩
private theorem minor310Cell11Weight30Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (285936647/2500000000 : ℝ)≤minorWeight p (8557/12000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (8557/12000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((285936647/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight30Corner1.range
    (RatInterval.point (8557/12000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight30Corner2 : MinorBoxPowers := ⟨⟨(8863946985628,8865305322813),(8863946985628,8865305322813)⟩,⟨(7052432127019,7055562170623),(7052432127019,7055562170623)⟩,⟨(13687716518280,13693184228624),(13687716518280,13693184228624)⟩,⟨(8425461993358,8430493137035),(8425461993358,8430493137035)⟩,⟨(62055823243770,62083049089594),(62090928998253,62118178687692)⟩⟩
private theorem minor310Cell11Weight30Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (285936647/2500000000 : ℝ)≤minorWeight p (11549/12000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (11549/12000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((285936647/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight30Corner2.range
    (RatInterval.point (11549/12000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight30Corner3 : MinorBoxPowers := ⟨⟨(8863946985628,8865305322813),(8863946985628,8865305322813)⟩,⟨(13687716518280,13693184228624),(13687716518280,13693184228624)⟩,⟨(13687716518280,13693184228624),(13687716518280,13693184228624)⟩,⟨(10729361371372,10732002730393),(10729361371372,10732002730393)⟩,⟨(87197702630579,87243089338490),(87247461222001,87292885795508)⟩⟩
private theorem minor310Cell11Weight30Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (285936647/2500000000 : ℝ)≤minorWeight p (11549/12000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (11549/12000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((285936647/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight30Corner3.range
    (RatInterval.point (11549/12000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight30 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(8557/12000:ℚ), (11549/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (285936647/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight30Corner0Sound p hp) (minor310Cell11Weight30Corner1Sound p hp) (minor310Cell11Weight30Corner2Sound p hp) (minor310Cell11Weight30Corner3Sound p hp)


private def minor310Cell11Weight31Corner0 : MinorBoxPowers := ⟨⟨(7052432127019,7055562170623),(7052432127019,7055562170623)⟩,⟨(7052432127019,7055562170623),(7052432127019,7055562170623)⟩,⟨(8863946985628,8865305322813),(8863946985628,8865305322813)⟩,⟨(7751498888324,7758381028617),(7751498888324,7758381028617)⟩,⟨(40495903817383,40509515640812),(40518497954505,40532122804927)⟩⟩
private theorem minor310Cell11Weight31Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (287914831/2000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (11549/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (11549/12000:ℚ))
  have h0 : (((287914831/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (11549/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight31Corner1 : MinorBoxPowers := ⟨⟨(7052432127019,7055562170623),(7052432127019,7055562170623)⟩,⟨(13687716518280,13693184228624),(13687716518280,13693184228624)⟩,⟨(8863946985628,8865305322813),(8863946985628,8865305322813)⟩,⟨(9873536584663,9873974435395),(9873536584663,9873974435395)⟩,⟨(62055823243770,62083049089594),(62090928998253,62118178687692)⟩⟩
private theorem minor310Cell11Weight31Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (287914831/2000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (11549/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (11549/12000:ℚ))
  have h0 : (((287914831/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (11549/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight31Corner2 : MinorBoxPowers := ⟨⟨(13687716518280,13693184228624),(13687716518280,13693184228624)⟩,⟨(7052432127019,7055562170623),(7052432127019,7055562170623)⟩,⟨(8863946985628,8865305322813),(8863946985628,8865305322813)⟩,⟨(9873536584663,9873974435395),(9873536584663,9873974435395)⟩,⟨(62055823243770,62083049089594),(62090928998253,62118178687692)⟩⟩
private theorem minor310Cell11Weight31Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (287914831/2000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (11549/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (11549/12000:ℚ))
  have h0 : (((287914831/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (11549/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight31Corner3 : MinorBoxPowers := ⟨⟨(13687716518280,13693184228624),(13687716518280,13693184228624)⟩,⟨(13687716518280,13693184228624),(13687716518280,13693184228624)⟩,⟨(8863946985628,8865305322813),(8863946985628,8865305322813)⟩,⟨(12566458232871,12576499860632),(12566458232871,12576499860632)⟩,⟨(87197702630579,87243089338490),(87247461222001,87292885795508)⟩⟩
private theorem minor310Cell11Weight31Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (287914831/2000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (11549/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (11549/12000:ℚ))
  have h0 : (((287914831/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (11549/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight31 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(8557/12000:ℚ), (11549/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (287914831/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(8557/12000:ℚ), (11549/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight31Corner0Sound p hp) (minor310Cell11Weight31Corner1Sound p hp) (minor310Cell11Weight31Corner2Sound p hp) (minor310Cell11Weight31Corner3Sound p hp)


private theorem minor310Cell11Weight32First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (4703/12000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (4703/12000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (4703/12000 : ℝ)
  have h2 : (⟨(4703/12000:ℚ), (4703/12000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4703/12000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (526018593389/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (4703/12000:ℚ) (524051381896,526018593389)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(3898072809417/625000000000:ℚ), (62514583422889/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62369164950672,62514583422889)) (right:=powerIntervalFromScaled (179/100:ℚ) (62369164950672,62514583422889)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3898072809417/625000000000:ℚ), (31520301008139/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(4459395293973/625000000000:ℚ), (1130790798667/156250000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(65506422737/1250000000000:ℚ), (526018593389/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4703/12000:ℚ) (524051381896,526018593389)) (right:=powerIntervalFromScaled (4703/12000:ℚ) (524051381896,526018593389)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2171668926577/10000000000000:ℚ), (1090962562689/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(6916839957819/1000000000000:ℚ), (70198942188111/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (6916839957819/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight32Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((4703/12000 : ℝ)^p+(179/100 : ℝ)^p) (4703/12000 : ℝ) := by
  let v0 : ℝ := (4703/12000 : ℝ)
  have h0 : (⟨(4703/12000:ℚ), (4703/12000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4703/12000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(65506422737/1250000000000:ℚ), (526018593389/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4703/12000:ℚ) (524051381896,526018593389)) (right:=powerIntervalFromScaled (4703/12000:ℚ) (524051381896,526018593389)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(3898072809417/625000000000:ℚ), (62514583422889/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62369164950672,62514583422889)) (right:=powerIntervalFromScaled (179/100:ℚ) (62369164950672,62514583422889)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(7861652041571/1250000000000:ℚ), (31520301008139/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(71949839484457/10000000000000:ℚ), (1130790798667/156250000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2171668926577/10000000000000:ℚ), (1090962562689/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(69767914359079/10000000000000:ℚ), (70198942188111/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (69767914359079/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell11Weight32Data : MinorBoxPowers := ⟨⟨(524051381896,526018593389),(524051381896,526018593389)⟩,⟨(524051381896,526018593389),(524051381896,526018593389)⟩,⟨(62369164950672,62514583422889),(62369164950672,62514583422889)⟩,⟨(1164053149655,1172808920010),(1164053149655,1172808920010)⟩,⟨(223490973830138,223657878026348),(224376953037651,224544732359492)⟩⟩

private theorem minor310Cell11Weight32 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (4703/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (4703/12000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(6559599/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (4703/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (4703/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight32First p hp y hy)
  have boundY : minorWeight p (4703/12000 : ℝ) y (179/100 : ℝ)≤minorWeight p (4703/12000 : ℝ) (4703/12000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (4703/12000 : ℝ) y,minorWeight_swap p (4703/12000 : ℝ) (4703/12000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(4703/12000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell11Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (4703/12000:ℚ)) (RatInterval.point_contains (4703/12000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell11Weight32Data.range (RatInterval.point (4703/12000:ℚ)) (RatInterval.point (4703/12000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((6559599/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell11Weight33First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (4703/12000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (4703/12000 : ℝ)
  have h2 : (⟨(4703/12000:ℚ), (4703/12000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4703/12000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(3898072809417/625000000000:ℚ), (60689964282351/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62369164950672,62514583422889)) (right:=powerIntervalFromScaled (221/100:ℚ) (120995525045679,121379928564702)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3898072809417/625000000000:ℚ), (3793122767647/312500000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(4459395293973/625000000000:ℚ), (139344157992281/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(65506422737/1250000000000:ℚ), (526018593389/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4703/12000:ℚ) (524051381896,526018593389)) (right:=powerIntervalFromScaled (4703/12000:ℚ) (524051381896,526018593389)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2171668926577/10000000000000:ℚ), (1090962562689/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(6916839957819/1000000000000:ℚ), (17146561133213/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (6916839957819/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight33Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((4703/12000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (4703/12000 : ℝ)
  have h0 : (⟨(4703/12000:ℚ), (4703/12000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4703/12000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(65506422737/1250000000000:ℚ), (526018593389/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4703/12000:ℚ) (524051381896,526018593389)) (right:=powerIntervalFromScaled (4703/12000:ℚ) (524051381896,526018593389)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(65506422737/1250000000000:ℚ), (526018593391/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(599514780889/10000000000000:ℚ), (603869345213/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(3898072809417/625000000000:ℚ), (62514583422889/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62369164950672,62514583422889)) (right:=powerIntervalFromScaled (179/100:ℚ) (62369164950672,62514583422889)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(1009600857639/39062500000:ℚ), (253232902381/9765625000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-51742195451451/2000000000000:ℚ), (-257853950210371/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-257853950210371/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell11Weight33Data : MinorBoxPowers := ⟨⟨(524051381896,526018593389),(524051381896,526018593389)⟩,⟨(62369164950672,62514583422889),(62369164950672,62514583422889)⟩,⟨(0,2),(0,2)⟩,⟨(6656741381978,6666187081597),(6656741381978,6666187081597)⟩,⟨(220393491985731,220557343307073),(221262864610658,221427571734045)⟩⟩

private theorem minor310Cell11Weight33 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (4703/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (4703/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(302467511/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (4703/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight33First p hp y hy)
  have boundY : minorWeight p (4703/12000 : ℝ) y (0 : ℝ)≤minorWeight p (4703/12000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (4703/12000 : ℝ) y,minorWeight_swap p (4703/12000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(4703/12000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell11Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (4703/12000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell11Weight33Data.range (RatInterval.point (4703/12000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((302467511/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell11Weight34Corner0 : MinorBoxPowers := ⟨⟨(5511519450867,5515693150775),(5511519450867,5515693150775)⟩,⟨(5511519450867,5515693150775),(5511519450867,5515693150775)⟩,⟨(35548504040147,35605912469284),(35548504040147,35605912469284)⟩,⟨(6475834564743,6485646169022),(6475834564743,6485646169022)⟩,⟨(132964190098080,133046885813517),(133280102175530,133363070416827)⟩⟩
private theorem minor310Cell11Weight34Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (207293541/5000000000 : ℝ)≤minorWeight p (9931/12000 : ℝ) (9931/12000 : ℝ) (17963/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (9931/12000:ℚ))
    (RatInterval.point_contains (9931/12000:ℚ)) (RatInterval.point_contains (17963/12000:ℚ))
  have h0 : (((207293541/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight34Corner0.range
    (RatInterval.point (9931/12000:ℚ)) (RatInterval.point (9931/12000:ℚ))
    (RatInterval.point (17963/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight34Corner1 : MinorBoxPowers := ⟨⟨(5511519450867,5515693150775),(5511519450867,5515693150775)⟩,⟨(35548504040147,35605912469284),(35548504040147,35605912469284)⟩,⟨(35548504040147,35605912469284),(35548504040147,35605912469284)⟩,⟨(12776229589238,12787179008212),(12776229589238,12787179008212)⟩,⟨(307111165094469,307363990733051),(307913895669397,308167575444665)⟩⟩
private theorem minor310Cell11Weight34Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (207293541/5000000000 : ℝ)≤minorWeight p (9931/12000 : ℝ) (17963/12000 : ℝ) (17963/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (9931/12000:ℚ))
    (RatInterval.point_contains (17963/12000:ℚ)) (RatInterval.point_contains (17963/12000:ℚ))
  have h0 : (((207293541/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight34Corner1.range
    (RatInterval.point (9931/12000:ℚ)) (RatInterval.point (17963/12000:ℚ))
    (RatInterval.point (17963/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight34Corner2 : MinorBoxPowers := ⟨⟨(35548504040147,35605912469284),(35548504040147,35605912469284)⟩,⟨(5511519450867,5515693150775),(5511519450867,5515693150775)⟩,⟨(35548504040147,35605912469284),(35548504040147,35605912469284)⟩,⟨(12776229589238,12787179008212),(12776229589238,12787179008212)⟩,⟨(307111165094469,307363990733051),(307913895669397,308167575444665)⟩⟩
private theorem minor310Cell11Weight34Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (207293541/5000000000 : ℝ)≤minorWeight p (17963/12000 : ℝ) (9931/12000 : ℝ) (17963/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (17963/12000:ℚ))
    (RatInterval.point_contains (9931/12000:ℚ)) (RatInterval.point_contains (17963/12000:ℚ))
  have h0 : (((207293541/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight34Corner2.range
    (RatInterval.point (17963/12000:ℚ)) (RatInterval.point (9931/12000:ℚ))
    (RatInterval.point (17963/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight34Corner3 : MinorBoxPowers := ⟨⟨(35548504040147,35605912469284),(35548504040147,35605912469284)⟩,⟨(35548504040147,35605912469284),(35548504040147,35605912469284)⟩,⟨(35548504040147,35605912469284),(35548504040147,35605912469284)⟩,⟨(25168200401780,25249555922604),(25168200401780,25249555922604)⟩,⟨(535712055939290,536224759619595),(537167963146082,537682410852384)⟩⟩
private theorem minor310Cell11Weight34Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (207293541/5000000000 : ℝ)≤minorWeight p (17963/12000 : ℝ) (17963/12000 : ℝ) (17963/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (17963/12000:ℚ))
    (RatInterval.point_contains (17963/12000:ℚ)) (RatInterval.point_contains (17963/12000:ℚ))
  have h0 : (((207293541/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight34Corner3.range
    (RatInterval.point (17963/12000:ℚ)) (RatInterval.point (17963/12000:ℚ))
    (RatInterval.point (17963/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight34 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(9931/12000:ℚ), (17963/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(9931/12000:ℚ), (17963/12000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(9931/12000:ℚ), (17963/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (207293541/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(9931/12000:ℚ), (17963/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight34Corner0Sound p hp) (minor310Cell11Weight34Corner1Sound p hp) (minor310Cell11Weight34Corner2Sound p hp) (minor310Cell11Weight34Corner3Sound p hp)


private def minor310Cell11Weight35Corner0 : MinorBoxPowers := ⟨⟨(3201489659726,3206126301314),(3201489659726,3206126301314)⟩,⟨(6687001982086,6690422144471),(6687001982086,6690422144471)⟩,⟨(14280435870633,14286910870222),(14280435870633,14286910870222)⟩,⟨(5700066190799,5711241063844),(5700066190799,5711241063844)⟩,⟨(44117770413642,44133508066083),(44162394940512,44178159243406)⟩⟩
private theorem minor310Cell11Weight35Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1074792689/10000000000 : ℝ)≤minorWeight p (8357/12000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (8357/12000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1074792689/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight35Corner0.range
    (RatInterval.point (8357/12000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight35Corner1 : MinorBoxPowers := ⟨⟨(3201489659726,3206126301314),(3201489659726,3206126301314)⟩,⟨(14280435870633,14286910870222),(14280435870633,14286910870222)⟩,⟨(14280435870633,14286910870222),(14280435870633,14286910870222)⟩,⟨(7518238198656,7525714394192),(7518238198656,7525714394192)⟩,⟨(69852844446287,69885478588307),(69917909095511,69950589283608)⟩⟩
private theorem minor310Cell11Weight35Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1074792689/10000000000 : ℝ)≤minorWeight p (8357/12000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (8357/12000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1074792689/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight35Corner1.range
    (RatInterval.point (8357/12000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight35Corner2 : MinorBoxPowers := ⟨⟨(9356216929068,9357008068803),(9356216929068,9357008068803)⟩,⟨(6687001982086,6690422144471),(6687001982086,6690422144471)⟩,⟨(14280435870633,14286910870222),(14280435870633,14286910870222)⟩,⟨(8428049443125,8433073109592),(8428049443125,8433073109592)⟩,⟨(64613710732578,64642686211349),(64652013632828,64681015498835)⟩⟩
private theorem minor310Cell11Weight35Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1074792689/10000000000 : ℝ)≤minorWeight p (11749/12000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (11749/12000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1074792689/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight35Corner2.range
    (RatInterval.point (11749/12000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight35Corner3 : MinorBoxPowers := ⟨⟨(9356216929068,9357008068803),(9356216929068,9357008068803)⟩,⟨(14280435870633,14286910870222),(14280435870633,14286910870222)⟩,⟨(14280435870633,14286910870222),(14280435870633,14286910870222)⟩,⟨(11112278220909,11116376747653),(11112278220909,11116376747653)⟩,⟨(94094047206557,94144745380005),(94151407645059,94202150519205)⟩⟩
private theorem minor310Cell11Weight35Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1074792689/10000000000 : ℝ)≤minorWeight p (11749/12000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (11749/12000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1074792689/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight35Corner3.range
    (RatInterval.point (11749/12000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight35 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(8357/12000:ℚ), (11749/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1074792689/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight35Corner0Sound p hp) (minor310Cell11Weight35Corner1Sound p hp) (minor310Cell11Weight35Corner2Sound p hp) (minor310Cell11Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell11Weight36Corner0 : MinorBoxPowers := ⟨⟨(6687001982086,6690422144471),(6687001982086,6690422144471)⟩,⟨(6687001982086,6690422144471),(6687001982086,6690422144471)⟩,⟨(9356216929068,9357008068803),(9356216929068,9357008068803)⟩,⟨(7456451807204,7464081174685),(7456451807204,7464081174685)⟩,⟨(39790899583953,39804106457851),(39813371836716,39826591572461)⟩⟩
private theorem minor310Cell11Weight36Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (343945813/2500000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (11749/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (11749/12000:ℚ))
  have h0 : (((343945813/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (11749/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight36Corner1 : MinorBoxPowers := ⟨⟨(6687001982086,6690422144471),(6687001982086,6690422144471)⟩,⟨(14280435870633,14286910870222),(14280435870633,14286910870222)⟩,⟨(9356216929068,9357008068803),(9356216929068,9357008068803)⟩,⟨(9834864881718,9835435504790),(9834864881718,9835435504790)⟩,⟨(64613710732578,64642686211349),(64652013632828,64681015498835)⟩⟩
private theorem minor310Cell11Weight36Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (343945813/2500000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (11749/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (11749/12000:ℚ))
  have h0 : (((343945813/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (11749/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight36Corner2 : MinorBoxPowers := ⟨⟨(14280435870633,14286910870222),(14280435870633,14286910870222)⟩,⟨(6687001982086,6690422144471),(6687001982086,6690422144471)⟩,⟨(9356216929068,9357008068803),(9356216929068,9357008068803)⟩,⟨(9834864881718,9835435504790),(9834864881718,9835435504790)⟩,⟨(64613710732578,64642686211349),(64652013632828,64681015498835)⟩⟩
private theorem minor310Cell11Weight36Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (343945813/2500000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (11749/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (11749/12000:ℚ))
  have h0 : (((343945813/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (11749/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight36Corner3 : MinorBoxPowers := ⟨⟨(14280435870633,14286910870222),(14280435870633,14286910870222)⟩,⟨(14280435870633,14286910870222),(14280435870633,14286910870222)⟩,⟨(9356216929068,9357008068803),(9356216929068,9357008068803)⟩,⟨(12960174106486,12971929510525),(12960174106486,12971929510525)⟩,⟨(94094047206557,94144745380005),(94151407645059,94202150519205)⟩⟩
private theorem minor310Cell11Weight36Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (343945813/2500000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (11749/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (11749/12000:ℚ))
  have h0 : (((343945813/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (11749/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight36 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(8357/12000:ℚ), (11749/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (343945813/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(8357/12000:ℚ), (11749/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight36Corner0Sound p hp) (minor310Cell11Weight36Corner1Sound p hp) (minor310Cell11Weight36Corner2Sound p hp) (minor310Cell11Weight36Corner3Sound p hp)


private theorem minor310Cell11Weight37First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (5083/12000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (5083/12000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (5083/12000 : ℝ)
  have h2 : (⟨(5083/12000:ℚ), (5083/12000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5083/12000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (167894239647/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (5083/12000:ℚ) (669273366554,671576958588)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(29570715431831/5000000000000:ℚ), (59275316051123/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59141430863662,59275316051123)) (right:=powerIntervalFromScaled (44/25:ℚ) (59141430863662,59275316051123)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(29570715431831/5000000000000:ℚ), (59946893009711/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(67657796908029/10000000000000:ℚ), (68819033175149/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(334636683277/5000000000000:ℚ), (167894239647/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5083/12000:ℚ) (669273366554,671576958588)) (right:=powerIntervalFromScaled (5083/12000:ℚ) (669273366554,671576958588)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2773468830999/10000000000000:ℚ), (87053163257/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(12974419136761/2000000000000:ℚ), (1320911286883/200000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (12974419136761/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight37Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((5083/12000 : ℝ)^p+(44/25 : ℝ)^p) (5083/12000 : ℝ) := by
  let v0 : ℝ := (5083/12000 : ℝ)
  have h0 : (⟨(5083/12000:ℚ), (5083/12000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5083/12000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(334636683277/5000000000000:ℚ), (167894239647/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5083/12000:ℚ) (669273366554,671576958588)) (right:=powerIntervalFromScaled (5083/12000:ℚ) (669273366554,671576958588)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(29570715431831/5000000000000:ℚ), (59275316051123/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59141430863662,59275316051123)) (right:=powerIntervalFromScaled (44/25:ℚ) (59141430863662,59275316051123)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(7476338028777/1250000000000:ℚ), (59946893009711/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(68423445639367/10000000000000:ℚ), (68819033175149/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2773468830999/10000000000000:ℚ), (87053163257/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(65637744415143/10000000000000:ℚ), (1320911286883/200000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (65637744415143/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell11Weight37Data : MinorBoxPowers := ⟨⟨(669273366554,671576958588),(669273366554,671576958588)⟩,⟨(669273366554,671576958588),(669273366554,671576958588)⟩,⟨(59141430863662,59275316051123),(59141430863662,59275316051123)⟩,⟨(1391398820771,1400993499001),(1391398820771,1400993499001)⟩,⟨(206356920353809,206507070728005),(207152312044623,207303232796522)⟩⟩

private theorem minor310Cell11Weight37 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (5083/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (5083/12000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(67891763/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (5083/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (5083/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight37First p hp y hy)
  have boundY : minorWeight p (5083/12000 : ℝ) y (44/25 : ℝ)≤minorWeight p (5083/12000 : ℝ) (5083/12000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (5083/12000 : ℝ) y,minorWeight_swap p (5083/12000 : ℝ) (5083/12000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(5083/12000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell11Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (5083/12000:ℚ)) (RatInterval.point_contains (5083/12000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell11Weight37Data.range (RatInterval.point (5083/12000:ℚ)) (RatInterval.point (5083/12000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((67891763/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell11Weight38First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (5083/12000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (5083/12000 : ℝ)
  have h2 : (⟨(5083/12000:ℚ), (5083/12000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5083/12000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(29570715431831/5000000000000:ℚ), (3957589848817/312500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59141430863662,59275316051123)) (right:=powerIntervalFromScaled (56/25:ℚ) (126234995716105,126642875162144)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(29570715431831/5000000000000:ℚ), (63321437581073/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(67657796908029/10000000000000:ℚ), (2271656573221/156250000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(334636683277/5000000000000:ℚ), (167894239647/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5083/12000:ℚ) (669273366554,671576958588)) (right:=powerIntervalFromScaled (5083/12000:ℚ) (669273366554,671576958588)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2773468830999/10000000000000:ℚ), (87053163257/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(12974419136761/2000000000000:ℚ), (28522510371029/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (12974419136761/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight38Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((5083/12000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (5083/12000 : ℝ)
  have h0 : (⟨(5083/12000:ℚ), (5083/12000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5083/12000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(334636683277/5000000000000:ℚ), (167894239647/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5083/12000:ℚ) (669273366554,671576958588)) (right:=powerIntervalFromScaled (5083/12000:ℚ) (669273366554,671576958588)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(334636683277/5000000000000:ℚ), (67157695859/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(765648731337/10000000000000:ℚ), (385485174231/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(29570715431831/5000000000000:ℚ), (59275316051123/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59141430863662,59275316051123)) (right:=powerIntervalFromScaled (44/25:ℚ) (59141430863662,59275316051123)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(49016417899803/2000000000000:ℚ), (245874010980059/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-122554181124361/5000000000000:ℚ), (-244311119150553/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-244311119150553/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell11Weight38Data : MinorBoxPowers := ⟨⟨(669273366554,671576958588),(669273366554,671576958588)⟩,⟨(59141430863662,59275316051123),(59141430863662,59275316051123)⟩,⟨(0,2),(0,2)⟩,⟨(7137964079649,7146354436044),(7137964079649,7146354436044)⟩,⟨(202530645413552,202677100200652),(203306890802441,203454093926688)⟩⟩

private theorem minor310Cell11Weight38 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (5083/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (5083/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(352852993/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (5083/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight38First p hp y hy)
  have boundY : minorWeight p (5083/12000 : ℝ) y (0 : ℝ)≤minorWeight p (5083/12000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (5083/12000 : ℝ) y,minorWeight_swap p (5083/12000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(5083/12000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell11Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (5083/12000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell11Weight38Data.range (RatInterval.point (5083/12000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((352852993/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell11Weight39Corner0 : MinorBoxPowers := ⟨⟨(4591129785328,4595673335907),(4591129785328,4595673335907)⟩,⟨(4591129785328,4595673335907),(4591129785328,4595673335907)⟩,⟨(39150613653565,39218654862560),(39150613653565,39218654862560)⟩,⟨(5667876419231,5679100247389),(5667876419231,5679100247389)⟩,⟨(141530749805665,141620898121972),(141910822892112,142001304804956)⟩⟩
private theorem minor310Cell11Weight39Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (43978247/1250000000 : ℝ)≤minorWeight p (9371/12000 : ℝ) (9371/12000 : ℝ) (18523/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (9371/12000:ℚ))
    (RatInterval.point_contains (9371/12000:ℚ)) (RatInterval.point_contains (18523/12000:ℚ))
  have h0 : (((43978247/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight39Corner0.range
    (RatInterval.point (9371/12000:ℚ)) (RatInterval.point (9371/12000:ℚ))
    (RatInterval.point (18523/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight39Corner1 : MinorBoxPowers := ⟨⟨(4591129785328,4595673335907),(4591129785328,4595673335907)⟩,⟨(39150613653565,39218654862560),(39150613653565,39218654862560)⟩,⟨(39150613653565,39218654862560),(39150613653565,39218654862560)⟩,⟨(12382780647214,12392037495850),(12382780647214,12392037495850)⟩,⟨(350655458710475,350955313269733),(351656591415171,351957543179222)⟩⟩
private theorem minor310Cell11Weight39Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (43978247/1250000000 : ℝ)≤minorWeight p (9371/12000 : ℝ) (18523/12000 : ℝ) (18523/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (9371/12000:ℚ))
    (RatInterval.point_contains (18523/12000:ℚ)) (RatInterval.point_contains (18523/12000:ℚ))
  have h0 : (((43978247/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight39Corner1.range
    (RatInterval.point (9371/12000:ℚ)) (RatInterval.point (18523/12000:ℚ))
    (RatInterval.point (18523/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight39Corner2 : MinorBoxPowers := ⟨⟨(39150613653565,39218654862560),(39150613653565,39218654862560)⟩,⟨(4591129785328,4595673335907),(4591129785328,4595673335907)⟩,⟨(39150613653565,39218654862560),(39150613653565,39218654862560)⟩,⟨(12382780647214,12392037495850),(12382780647214,12392037495850)⟩,⟨(350655458710475,350955313269733),(351656591415171,351957543179222)⟩⟩
private theorem minor310Cell11Weight39Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (43978247/1250000000 : ℝ)≤minorWeight p (18523/12000 : ℝ) (9371/12000 : ℝ) (18523/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (18523/12000:ℚ))
    (RatInterval.point_contains (9371/12000:ℚ)) (RatInterval.point_contains (18523/12000:ℚ))
  have h0 : (((43978247/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight39Corner2.range
    (RatInterval.point (18523/12000:ℚ)) (RatInterval.point (9371/12000:ℚ))
    (RatInterval.point (18523/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight39Corner3 : MinorBoxPowers := ⟨⟨(39150613653565,39218654862560),(39150613653565,39218654862560)⟩,⟨(39150613653565,39218654862560),(39150613653565,39218654862560)⟩,⟨(39150613653565,39218654862560),(39150613653565,39218654862560)⟩,⟨(26999568572077,27093497094864),(26999568572077,27093497094864)⟩,⟨(630134781210375,630762456398516),(631977813902602,632607768878919)⟩⟩
private theorem minor310Cell11Weight39Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (43978247/1250000000 : ℝ)≤minorWeight p (18523/12000 : ℝ) (18523/12000 : ℝ) (18523/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (18523/12000:ℚ))
    (RatInterval.point_contains (18523/12000:ℚ)) (RatInterval.point_contains (18523/12000:ℚ))
  have h0 : (((43978247/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight39Corner3.range
    (RatInterval.point (18523/12000:ℚ)) (RatInterval.point (18523/12000:ℚ))
    (RatInterval.point (18523/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight39 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(9371/12000:ℚ), (18523/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(9371/12000:ℚ), (18523/12000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(9371/12000:ℚ), (18523/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (43978247/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(9371/12000:ℚ), (18523/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight39Corner0Sound p hp) (minor310Cell11Weight39Corner1Sound p hp) (minor310Cell11Weight39Corner2Sound p hp) (minor310Cell11Weight39Corner3Sound p hp)


private def minor310Cell11Weight40Corner0 : MinorBoxPowers := ⟨⟨(2966438389220,2971022466662),(2966438389220,2971022466662)⟩,⟨(6334709539348,6338385390001),(6334709539348,6338385390001)⟩,⟨(14890421405359,14897965770071),(14890421405359,14897965770071)⟩,⟨(5435398518092,5446956793206),(5435398518092,5446956793206)⟩,⟨(44187307283260,44203086468904),(44235871254567,44251679462261)⟩⟩
private theorem minor310Cell11Weight40Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1008171609/10000000000 : ℝ)≤minorWeight p (2719/4000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (2719/4000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1008171609/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight40Corner0.range
    (RatInterval.point (2719/4000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight40Corner1 : MinorBoxPowers := ⟨⟨(2966438389220,2971022466662),(2966438389220,2971022466662)⟩,⟨(14890421405359,14897965770071),(14890421405359,14897965770071)⟩,⟨(14890421405359,14897965770071),(14890421405359,14897965770071)⟩,⟨(7424584413424,7432292087303),(7424584413424,7432292087303)⟩,⟨(73534422514133,73569684616603),(73608738050784,73644053664719)⟩⟩
private theorem minor310Cell11Weight40Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1008171609/10000000000 : ℝ)≤minorWeight p (2719/4000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (2719/4000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1008171609/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight40Corner1.range
    (RatInterval.point (2719/4000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight40Corner2 : MinorBoxPowers := ⟨⟨(9866819691433,9866987786255),(9866819691433,9866987786255)⟩,⟨(6334709539348,6338385390001),(6334709539348,6338385390001)⟩,⟨(14890421405359,14897965770071),(14890421405359,14897965770071)⟩,⟨(8425022183873,8430054598236),(8425022183873,8430054598236)⟩,⟨(67390905564791,67421808231935),(67432427324664,67463359016832)⟩⟩
private theorem minor310Cell11Weight40Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1008171609/10000000000 : ℝ)≤minorWeight p (3983/4000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (3983/4000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1008171609/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight40Corner2.range
    (RatInterval.point (3983/4000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight40Corner3 : MinorBoxPowers := ⟨⟨(9866819691433,9866987786255),(9866819691433,9866987786255)⟩,⟨(14890421405359,14897965770071),(14890421405359,14897965770071)⟩,⟨(14890421405359,14897965770071),(14890421405359,14897965770071)⟩,⟨(11502684978910,11508316856793),(11502684978910,11508316856793)⟩,⟨(101429061239979,101485542046903),(101494717304504,101551250462352)⟩⟩
private theorem minor310Cell11Weight40Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1008171609/10000000000 : ℝ)≤minorWeight p (3983/4000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (3983/4000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1008171609/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight40Corner3.range
    (RatInterval.point (3983/4000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight40 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2719/4000:ℚ), (3983/4000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1008171609/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight40Corner0Sound p hp) (minor310Cell11Weight40Corner1Sound p hp) (minor310Cell11Weight40Corner2Sound p hp) (minor310Cell11Weight40Corner3Sound p hp)


private def minor310Cell11Weight41Corner0 : MinorBoxPowers := ⟨⟨(6334709539348,6338385390001),(6334709539348,6338385390001)⟩,⟨(6334709539348,6338385390001),(6334709539348,6338385390001)⟩,⟨(9866819691433,9866987786255),(9866819691433,9866987786255)⟩,⟨(7167851227509,7176172238889),(7167851227509,7176172238889)⟩,⟨(39221412346461,39234294301208),(39243426712065,39256321190283)⟩⟩
private theorem minor310Cell11Weight41Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1644581/12500000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (3983/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (3983/4000:ℚ))
  have h0 : (((1644581/12500000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (3983/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight41Corner1 : MinorBoxPowers := ⟨⟨(6334709539348,6338385390001),(6334709539348,6338385390001)⟩,⟨(14890421405359,14897965770071),(14890421405359,14897965770071)⟩,⟨(9866819691433,9866987786255),(9866819691433,9866987786255)⟩,⟨(9791060641527,9791781020687),(9791060641527,9791781020687)⟩,⟨(67390905564791,67421808231935),(67432427324664,67463359016832)⟩⟩
private theorem minor310Cell11Weight41Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1644581/12500000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (3983/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (3983/4000:ℚ))
  have h0 : (((1644581/12500000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (3983/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight41Corner2 : MinorBoxPowers := ⟨⟨(14890421405359,14897965770071),(14890421405359,14897965770071)⟩,⟨(6334709539348,6338385390001),(6334709539348,6338385390001)⟩,⟨(9866819691433,9866987786255),(9866819691433,9866987786255)⟩,⟨(9791060641527,9791781020687),(9791060641527,9791781020687)⟩,⟨(67390905564791,67421808231935),(67432427324664,67463359016832)⟩⟩
private theorem minor310Cell11Weight41Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1644581/12500000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (3983/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (3983/4000:ℚ))
  have h0 : (((1644581/12500000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (3983/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight41Corner3 : MinorBoxPowers := ⟨⟨(14890421405359,14897965770071),(14890421405359,14897965770071)⟩,⟨(14890421405359,14897965770071),(14890421405359,14897965770071)⟩,⟨(9866819691433,9866987786255),(9866819691433,9866987786255)⟩,⟨(13360740568277,13374282674586),(13360740568277,13374282674586)⟩,⟨(101429061239979,101485542046903),(101494717304504,101551250462352)⟩⟩
private theorem minor310Cell11Weight41Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1644581/12500000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (3983/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (3983/4000:ℚ))
  have h0 : (((1644581/12500000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (3983/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight41 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(2719/4000:ℚ), (3983/4000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1644581/12500000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(2719/4000:ℚ), (3983/4000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight41Corner0Sound p hp) (minor310Cell11Weight41Corner1Sound p hp) (minor310Cell11Weight41Corner2Sound p hp) (minor310Cell11Weight41Corner3Sound p hp)


private theorem minor310Cell11Weight42First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (1821/4000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (1821/4000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (1821/4000 : ℝ)
  have h2 : (⟨(1821/4000:ℚ), (1821/4000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1821/4000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (842437822369/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (1821/4000:ℚ) (839790305124,842437822369)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(5602952597539/1000000000000:ℚ), (2246100186857/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56029525975390,56152504671425)) (right:=powerIntervalFromScaled (173/100:ℚ) (56029525975390,56152504671425)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(5602952597539/1000000000000:ℚ), (28497471246897/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(32048888857923/5000000000000:ℚ), (16357548495719/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(209947576281/2500000000000:ℚ), (842437822369/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1821/4000:ℚ) (839790305124,842437822369)) (right:=powerIntervalFromScaled (1821/4000:ℚ) (839790305124,842437822369)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3480091024433/10000000000000:ℚ), (3494432087187/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(60603345628659/10000000000000:ℚ), (61950102958443/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (60603345628659/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight42Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((1821/4000 : ℝ)^p+(173/100 : ℝ)^p) (1821/4000 : ℝ) := by
  let v0 : ℝ := (1821/4000 : ℝ)
  have h0 : (⟨(1821/4000:ℚ), (1821/4000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1821/4000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(209947576281/2500000000000:ℚ), (842437822369/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1821/4000:ℚ) (839790305124,842437822369)) (right:=powerIntervalFromScaled (1821/4000:ℚ) (839790305124,842437822369)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(5602952597539/1000000000000:ℚ), (2246100186857/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56029525975390,56152504671425)) (right:=powerIntervalFromScaled (173/100:ℚ) (56029525975390,56152504671425)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(28434658140257/5000000000000:ℚ), (28497471246897/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(16264624456227/2500000000000:ℚ), (16357548495719/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(3480091024433/10000000000000:ℚ), (3494432087187/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(61564065737721/10000000000000:ℚ), (61950102958443/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (61564065737721/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell11Weight42Data : MinorBoxPowers := ⟨⟨(839790305124,842437822369),(839790305124,842437822369)⟩,⟨(839790305124,842437822369),(839790305124,842437822369)⟩,⟨(56029525975390,56152504671425),(56029525975390,56152504671425)⟩,⟨(1641881825150,1652250514659),(1641881825150,1652250514659)⟩,⟨(190705244255081,190840388941645),(191418744069376,191554566271131)⟩⟩

private theorem minor310Cell11Weight42 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (1821/4000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (1821/4000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(43319483/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (1821/4000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (1821/4000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight42First p hp y hy)
  have boundY : minorWeight p (1821/4000 : ℝ) y (173/100 : ℝ)≤minorWeight p (1821/4000 : ℝ) (1821/4000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (1821/4000 : ℝ) y,minorWeight_swap p (1821/4000 : ℝ) (1821/4000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(1821/4000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell11Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (1821/4000:ℚ)) (RatInterval.point_contains (1821/4000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell11Weight42Data.range (RatInterval.point (1821/4000:ℚ)) (RatInterval.point (1821/4000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((43319483/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell11Weight43First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (1821/4000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (1821/4000 : ℝ)
  have h2 : (⟨(1821/4000:ℚ), (1821/4000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1821/4000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(5602952597539/1000000000000:ℚ), (5282376956999/400000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56029525975390,56152504671425)) (right:=powerIntervalFromScaled (227/100:ℚ) (131627094533024,132059423924975)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(5602952597539/1000000000000:ℚ), (132059423924977/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(32048888857923/5000000000000:ℚ), (75802109332937/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(209947576281/2500000000000:ℚ), (842437822369/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1821/4000:ℚ) (839790305124,842437822369)) (right:=powerIntervalFromScaled (1821/4000:ℚ) (839790305124,842437822369)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3480091024433/10000000000000:ℚ), (3494432087187/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(60603345628659/10000000000000:ℚ), (148124127641441/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (60603345628659/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight43Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((1821/4000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (1821/4000 : ℝ)
  have h0 : (⟨(1821/4000:ℚ), (1821/4000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1821/4000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(209947576281/2500000000000:ℚ), (842437822369/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1821/4000:ℚ) (839790305124,842437822369)) (right:=powerIntervalFromScaled (1821/4000:ℚ) (839790305124,842437822369)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(209947576281/2500000000000:ℚ), (842437822371/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(960720109061/10000000000000:ℚ), (483559310041/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(5602952597539/1000000000000:ℚ), (2246100186857/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56029525975390,56152504671425)) (right:=powerIntervalFromScaled (173/100:ℚ) (56029525975390,56152504671425)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(7255823613813/312500000000:ℚ), (232920589377071/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-23195986926801/1000000000000:ℚ), (-115609618510967/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-115609618510967/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell11Weight43Data : MinorBoxPowers := ⟨⟨(839790305124,842437822369),(839790305124,842437822369)⟩,⟨(56029525975390,56152504671425),(56029525975390,56152504671425)⟩,⟨(0,2),(0,2)⟩,⟨(7602350248067,7609615091273),(7602350248067,7609615091273)⟩,⟨(186060792565324,186191542839756),(186752612308986,186884015407495)⟩⟩

private theorem minor310Cell11Weight43 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (1821/4000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (1821/4000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(204492709/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (1821/4000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight43First p hp y hy)
  have boundY : minorWeight p (1821/4000 : ℝ) y (0 : ℝ)≤minorWeight p (1821/4000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (1821/4000 : ℝ) y,minorWeight_swap p (1821/4000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(1821/4000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell11Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (1821/4000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell11Weight43Data.range (RatInterval.point (1821/4000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((204492709/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell11Weight44Corner0 : MinorBoxPowers := ⟨⟨(3781610289252,3786285821286),(3781610289252,3786285821286)⟩,⟨(3781610289252,3786285821286),(3781610289252,3786285821286)⟩,⟨(42993938506476,43073790614150),(42993938506476,43073790614150)⟩,⟨(4920142951925,4932316870076),(4920142951925,4932316870076)⟩,⟨(152656702422526,152756715106918),(153110000175184,153210418992055)⟩⟩
private theorem minor310Cell11Weight44Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (296606423/10000000000 : ℝ)≤minorWeight p (2937/4000 : ℝ) (2937/4000 : ℝ) (6361/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (2937/4000:ℚ))
    (RatInterval.point_contains (2937/4000:ℚ)) (RatInterval.point_contains (6361/4000:ℚ))
  have h0 : (((296606423/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight44Corner0.range
    (RatInterval.point (2937/4000:ℚ)) (RatInterval.point (2937/4000:ℚ))
    (RatInterval.point (6361/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight44Corner1 : MinorBoxPowers := ⟨⟨(3781610289252,3786285821286),(3781610289252,3786285821286)⟩,⟨(42993938506476,43073790614150),(42993938506476,43073790614150)⟩,⟨(42993938506476,43073790614150),(42993938506476,43073790614150)⟩,⟨(11939933478718,11947337841184),(11939933478718,11947337841184)⟩,⟨(400958562146449,401314358994199),(402194222128184,402551413094619)⟩⟩
private theorem minor310Cell11Weight44Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (296606423/10000000000 : ℝ)≤minorWeight p (2937/4000 : ℝ) (6361/4000 : ℝ) (6361/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (2937/4000:ℚ))
    (RatInterval.point_contains (6361/4000:ℚ)) (RatInterval.point_contains (6361/4000:ℚ))
  have h0 : (((296606423/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight44Corner1.range
    (RatInterval.point (2937/4000:ℚ)) (RatInterval.point (6361/4000:ℚ))
    (RatInterval.point (6361/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight44Corner2 : MinorBoxPowers := ⟨⟨(42993938506476,43073790614150),(42993938506476,43073790614150)⟩,⟨(3781610289252,3786285821286),(3781610289252,3786285821286)⟩,⟨(42993938506476,43073790614150),(42993938506476,43073790614150)⟩,⟨(11939933478718,11947337841184),(11939933478718,11947337841184)⟩,⟨(400958562146449,401314358994199),(402194222128184,402551413094619)⟩⟩
private theorem minor310Cell11Weight44Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (296606423/10000000000 : ℝ)≤minorWeight p (6361/4000 : ℝ) (2937/4000 : ℝ) (6361/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (6361/4000:ℚ))
    (RatInterval.point_contains (2937/4000:ℚ)) (RatInterval.point_contains (6361/4000:ℚ))
  have h0 : (((296606423/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight44Corner2.range
    (RatInterval.point (6361/4000:ℚ)) (RatInterval.point (2937/4000:ℚ))
    (RatInterval.point (6361/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight44Corner3 : MinorBoxPowers := ⟨⟨(42993938506476,43073790614150),(42993938506476,43073790614150)⟩,⟨(42993938506476,43073790614150),(42993938506476,43073790614150)⟩,⟨(42993938506476,43073790614150),(42993938506476,43073790614150)⟩,⟨(28903660334799,29011124856739),(28903660334799,29011124856739)⟩,⟨(737624686100341,738387375998477),(739930362693979,740695992085453)⟩⟩
private theorem minor310Cell11Weight44Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (296606423/10000000000 : ℝ)≤minorWeight p (6361/4000 : ℝ) (6361/4000 : ℝ) (6361/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (6361/4000:ℚ))
    (RatInterval.point_contains (6361/4000:ℚ)) (RatInterval.point_contains (6361/4000:ℚ))
  have h0 : (((296606423/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight44Corner3.range
    (RatInterval.point (6361/4000:ℚ)) (RatInterval.point (6361/4000:ℚ))
    (RatInterval.point (6361/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight44 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2937/4000:ℚ), (6361/4000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(2937/4000:ℚ), (6361/4000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(2937/4000:ℚ), (6361/4000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (296606423/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(2937/4000:ℚ), (6361/4000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight44Corner0Sound p hp) (minor310Cell11Weight44Corner1Sound p hp) (minor310Cell11Weight44Corner2Sound p hp) (minor310Cell11Weight44Corner3Sound p hp)


private def minor310Cell11Weight45Corner0 : MinorBoxPowers := ⟨⟨(2743446002143,2747958338658),(2743446002143,2747958338658)⟩,⟨(5995298045568,5999196710329),(5995298045568,5999196710329)⟩,⟨(15517937918033,15526615612013),(15517937918033,15526615612013)⟩,⟨(5177655123600,5189543673233),(5177655123600,5189543673233)⟩,⟨(44387526575004,44403425495060),(44440134559871,44456064976426)⟩⟩
private theorem minor310Cell11Weight45Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (236014643/2500000000 : ℝ)≤minorWeight p (7957/12000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (7957/12000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((236014643/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight45Corner0.range
    (RatInterval.point (7957/12000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight45Corner1 : MinorBoxPowers := ⟨⟨(2743446002143,2747958338658),(2743446002143,2747958338658)⟩,⟨(15517937918033,15526615612013),(15517937918033,15526615612013)⟩,⟨(15517937918033,15526615612013),(15517937918033,15526615612013)⟩,⟨(7325568155968,7333516095566),(7325568155968,7333516095566)⟩,⟨(77473982953896,77512106222745),(77558357860528,77596542943821)⟩⟩
private theorem minor310Cell11Weight45Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (236014643/2500000000 : ℝ)≤minorWeight p (7957/12000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (7957/12000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((236014643/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight45Corner1.range
    (RatInterval.point (7957/12000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight45Corner2 : MinorBoxPowers := ⟨⟨(10395600832541,10396113980885),(10395600832541,10396113980885)⟩,⟨(5995298045568,5999196710329),(5995298045568,5999196710329)⟩,⟨(15517937918033,15526615612013),(15517937918033,15526615612013)⟩,⟨(8416380995963,8421438360044),(8416380995963,8421438360044)⟩,⟨(70395503330057,70428521955110),(70444079904457,70477132996005)⟩⟩
private theorem minor310Cell11Weight45Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (236014643/2500000000 : ℝ)≤minorWeight p (12149/12000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (12149/12000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((236014643/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight45Corner2.range
    (RatInterval.point (12149/12000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight45Corner3 : MinorBoxPowers := ⟨⟨(10395600832541,10396113980885),(10395600832541,10396113980885)⟩,⟨(15517937918033,15526615612013),(15517937918033,15526615612013)⟩,⟨(15517937918033,15526615612013),(15517937918033,15526615612013)⟩,⟨(11900613550999,11907856189863),(11900613550999,11907856189863)⟩,⟨(109221695093674,109284458969883),(109300934323230,109363762792158)⟩⟩
private theorem minor310Cell11Weight45Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (236014643/2500000000 : ℝ)≤minorWeight p (12149/12000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (12149/12000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((236014643/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight45Corner3.range
    (RatInterval.point (12149/12000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight45 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(7957/12000:ℚ), (12149/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (236014643/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight45Corner0Sound p hp) (minor310Cell11Weight45Corner1Sound p hp) (minor310Cell11Weight45Corner2Sound p hp) (minor310Cell11Weight45Corner3Sound p hp)


private def minor310Cell11Weight46Corner0 : MinorBoxPowers := ⟨⟨(5995298045568,5999196710329),(5995298045568,5999196710329)⟩,⟨(5995298045568,5999196710329),(5995298045568,5999196710329)⟩,⟨(10395600832541,10396113980885),(10395600832541,10396113980885)⟩,⟨(6885664425513,6894622654271),(6885664425513,6894622654271)⟩,⟨(38783209297928,38795842589246),(38807428135630,38820075139255)⟩⟩
private theorem minor310Cell11Weight46Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1258934729/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (12149/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (12149/12000:ℚ))
  have h0 : (((1258934729/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (12149/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight46Corner1 : MinorBoxPowers := ⟨⟨(5995298045568,5999196710329),(5995298045568,5999196710329)⟩,⟨(15517937918033,15526615612013),(15517937918033,15526615612013)⟩,⟨(10395600832541,10396113980885),(10395600832541,10396113980885)⟩,⟨(9742132846644,9743019693377),(9742132846644,9743019693377)⟩,⟨(70395503330057,70428521955110),(70444079904457,70477132996005)⟩⟩
private theorem minor310Cell11Weight46Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1258934729/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (12149/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (12149/12000:ℚ))
  have h0 : (((1258934729/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (12149/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight46Corner2 : MinorBoxPowers := ⟨⟨(15517937918033,15526615612013),(15517937918033,15526615612013)⟩,⟨(5995298045568,5999196710329),(5995298045568,5999196710329)⟩,⟨(10395600832541,10396113980885),(10395600832541,10396113980885)⟩,⟨(9742132846644,9743019693377),(9742132846644,9743019693377)⟩,⟨(70395503330057,70428521955110),(70444079904457,70477132996005)⟩⟩
private theorem minor310Cell11Weight46Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1258934729/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (12149/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (12149/12000:ℚ))
  have h0 : (((1258934729/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (12149/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight46Corner3 : MinorBoxPowers := ⟨⟨(15517937918033,15526615612013),(15517937918033,15526615612013)⟩,⟨(15517937918033,15526615612013),(15517937918033,15526615612013)⟩,⟨(10395600832541,10396113980885),(10395600832541,10396113980885)⟩,⟨(13768183917464,13783586671756),(13768183917464,13783586671756)⟩,⟨(109221695093674,109284458969883),(109300934323230,109363762792158)⟩⟩
private theorem minor310Cell11Weight46Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1258934729/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (12149/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (12149/12000:ℚ))
  have h0 : (((1258934729/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (12149/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight46 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(7957/12000:ℚ), (12149/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1258934729/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(7957/12000:ℚ), (12149/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight46Corner0Sound p hp) (minor310Cell11Weight46Corner1Sound p hp) (minor310Cell11Weight46Corner2Sound p hp) (minor310Cell11Weight46Corner3Sound p hp)


private theorem minor310Cell11Weight47First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (5843/12000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (5843/12000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (5843/12000 : ℝ)
  have h2 : (⟨(5843/12000:ℚ), (5843/12000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5843/12000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (520388143819/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (5843/12000:ℚ) (1037784565989,1040776287638)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(26515597208961/5000000000000:ℚ), (26571936678331/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53031194417922,53143873356662)) (right:=powerIntervalFromScaled (17/10:ℚ) (53031194417922,53143873356662)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(26515597208961/5000000000000:ℚ), (541846496443/100000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(30333843207051/5000000000000:ℚ), (62203977791657/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1037784565989/10000000000000:ℚ), (520388143819/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5843/12000:ℚ) (1037784565989,1040776287638)) (right:=powerIntervalFromScaled (5843/12000:ℚ) (1037784565989,1040776287638)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2150289620729/5000000000000:ℚ), (4317140041123/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(56350546372979/10000000000000:ℚ), (57903398550199/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (56350546372979/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight47Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((5843/12000 : ℝ)^p+(17/10 : ℝ)^p) (5843/12000 : ℝ) := by
  let v0 : ℝ := (5843/12000 : ℝ)
  have h0 : (⟨(5843/12000:ℚ), (5843/12000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5843/12000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1037784565989/10000000000000:ℚ), (520388143819/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5843/12000:ℚ) (1037784565989,1040776287638)) (right:=powerIntervalFromScaled (5843/12000:ℚ) (1037784565989,1040776287638)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(26515597208961/5000000000000:ℚ), (26571936678331/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53031194417922,53143873356662)) (right:=powerIntervalFromScaled (17/10:ℚ) (53031194417922,53143873356662)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(54068978983911/10000000000000:ℚ), (541846496443/100000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(30927455978797/5000000000000:ℚ), (62203977791657/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2150289620729/5000000000000:ℚ), (4317140041123/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(57537771916471/10000000000000:ℚ), (57903398550199/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (57537771916471/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell11Weight47Data : MinorBoxPowers := ⟨⟨(1037784565989,1040776287638),(1037784565989,1040776287638)⟩,⟨(1037784565989,1040776287638),(1037784565989,1040776287638)⟩,⟨(53031194417922,53143873356662),(53031194417922,53143873356662)⟩,⟨(1916001541027,1927064348809),(1916001541027,1927064348809)⟩,⟨(176464607490393,176586367340836),(177104185250989,177226540475390)⟩⟩

private theorem minor310Cell11Weight47 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (5843/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (5843/12000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(21840803/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (5843/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (5843/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight47First p hp y hy)
  have boundY : minorWeight p (5843/12000 : ℝ) y (17/10 : ℝ)≤minorWeight p (5843/12000 : ℝ) (5843/12000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (5843/12000 : ℝ) y,minorWeight_swap p (5843/12000 : ℝ) (5843/12000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(5843/12000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell11Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (5843/12000:ℚ)) (RatInterval.point_contains (5843/12000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell11Weight47Data.range (RatInterval.point (5843/12000:ℚ)) (RatInterval.point (5843/12000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((21840803/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell11Weight48First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (5843/12000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (5843/12000 : ℝ)
  have h2 : (⟨(5843/12000:ℚ), (5843/12000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5843/12000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(26515597208961/5000000000000:ℚ), (68815969403893/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53031194417922,53143873356662)) (right:=powerIntervalFromScaled (23/10:ℚ) (137174162214060,137631938807786)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(26515597208961/5000000000000:ℚ), (34407984701947/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(30333843207051/5000000000000:ℚ), (158001465751341/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1037784565989/10000000000000:ℚ), (520388143819/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5843/12000:ℚ) (1037784565989,1040776287638)) (right:=powerIntervalFromScaled (5843/12000:ℚ) (1037784565989,1040776287638)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2150289620729/5000000000000:ℚ), (4317140041123/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(56350546372979/10000000000000:ℚ), (153700886509883/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (56350546372979/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight48Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((5843/12000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (5843/12000 : ℝ)
  have h0 : (⟨(5843/12000:ℚ), (5843/12000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5843/12000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1037784565989/10000000000000:ℚ), (520388143819/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5843/12000:ℚ) (1037784565989,1040776287638)) (right:=powerIntervalFromScaled (5843/12000:ℚ) (1037784565989,1040776287638)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1037784565989/10000000000000:ℚ), (26019407191/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1187225543491/10000000000000:ℚ), (1194811178211/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(26515597208961/5000000000000:ℚ), (26571936678331/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53031194417922,53143873356662)) (right:=powerIntervalFromScaled (17/10:ℚ) (53031194417922,53143873356662)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(54940317416967/2500000000000:ℚ), (110220393341717/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-219253561139943/10000000000000:ℚ), (-218566458489657/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-218566458489657/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell11Weight48Data : MinorBoxPowers := ⟨⟨(1037784565989,1040776287638),(1037784565989,1040776287638)⟩,⟨(53031194417922,53143873356662),(53031194417922,53143873356662)⟩,⟨(0,2),(0,2)⟩,⟨(8049210568828,8055299169461),(8049210568828,8055299169461)⟩,⟨(170911123635166,171027737484519),(171526542617644,171643724617107)⟩⟩

private theorem minor310Cell11Weight48 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (5843/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (5843/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(471315091/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (5843/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight48First p hp y hy)
  have boundY : minorWeight p (5843/12000 : ℝ) y (0 : ℝ)≤minorWeight p (5843/12000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (5843/12000 : ℝ) y,minorWeight_swap p (5843/12000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(5843/12000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell11Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (5843/12000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell11Weight48Data.range (RatInterval.point (5843/12000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((471315091/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell11Weight49Corner0 : MinorBoxPowers := ⟨⟨(3075389828704,3080001105042),(3075389828704,3080001105042)⟩,⟨(3075389828704,3080001105042),(3075389828704,3080001105042)⟩,⟨(47086839139444,47179750973750),(47086839139444,47179750973750)⟩,⟨(4231545188908,4244244361477),(4231545188908,4244244361477)⟩,⟨(166514354258493,166626924665584),(167052002075134,167165065440502)⟩⟩
private theorem minor310Cell11Weight49Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (248519247/10000000000 : ℝ)≤minorWeight p (8251/12000 : ℝ) (8251/12000 : ℝ) (19643/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (8251/12000:ℚ))
    (RatInterval.point_contains (8251/12000:ℚ)) (RatInterval.point_contains (19643/12000:ℚ))
  have h0 : (((248519247/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight49Corner0.range
    (RatInterval.point (8251/12000:ℚ)) (RatInterval.point (8251/12000:ℚ))
    (RatInterval.point (19643/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight49Corner1 : MinorBoxPowers := ⟨⟨(3075389828704,3080001105042),(3075389828704,3080001105042)⟩,⟨(47086839139444,47179750973750),(47086839139444,47179750973750)⟩,⟨(47086839139444,47179750973750),(47086839139444,47179750973750)⟩,⟨(11448447237507,11453863274109),(11448447237507,11453863274109)⟩,⟨(458730871262980,459152783981610),(460242753238888,460666420715865)⟩⟩
private theorem minor310Cell11Weight49Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (248519247/10000000000 : ℝ)≤minorWeight p (8251/12000 : ℝ) (19643/12000 : ℝ) (19643/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (8251/12000:ℚ))
    (RatInterval.point_contains (19643/12000:ℚ)) (RatInterval.point_contains (19643/12000:ℚ))
  have h0 : (((248519247/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight49Corner1.range
    (RatInterval.point (8251/12000:ℚ)) (RatInterval.point (19643/12000:ℚ))
    (RatInterval.point (19643/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight49Corner2 : MinorBoxPowers := ⟨⟨(47086839139444,47179750973750),(47086839139444,47179750973750)⟩,⟨(3075389828704,3080001105042),(3075389828704,3080001105042)⟩,⟨(47086839139444,47179750973750),(47086839139444,47179750973750)⟩,⟨(11448447237507,11453863274109),(11448447237507,11453863274109)⟩,⟨(458730871262980,459152783981610),(460242753238888,460666420715865)⟩⟩
private theorem minor310Cell11Weight49Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (248519247/10000000000 : ℝ)≤minorWeight p (19643/12000 : ℝ) (8251/12000 : ℝ) (19643/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (19643/12000:ℚ))
    (RatInterval.point_contains (8251/12000:ℚ)) (RatInterval.point_contains (19643/12000:ℚ))
  have h0 : (((248519247/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight49Corner2.range
    (RatInterval.point (19643/12000:ℚ)) (RatInterval.point (8251/12000:ℚ))
    (RatInterval.point (19643/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight49Corner3 : MinorBoxPowers := ⟨⟨(47086839139444,47179750973750),(47086839139444,47179750973750)⟩,⟨(47086839139444,47179750973750),(47086839139444,47179750973750)⟩,⟨(47086839139444,47179750973750),(47086839139444,47179750973750)⟩,⟨(30881102261613,31003091789211),(30881102261613,31003091789211)⟩,⟨(859525747052104,860446102131060),(862380255471868,863304354855618)⟩⟩
private theorem minor310Cell11Weight49Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (248519247/10000000000 : ℝ)≤minorWeight p (19643/12000 : ℝ) (19643/12000 : ℝ) (19643/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (19643/12000:ℚ))
    (RatInterval.point_contains (19643/12000:ℚ)) (RatInterval.point_contains (19643/12000:ℚ))
  have h0 : (((248519247/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight49Corner3.range
    (RatInterval.point (19643/12000:ℚ)) (RatInterval.point (19643/12000:ℚ))
    (RatInterval.point (19643/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight49 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(8251/12000:ℚ), (19643/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(8251/12000:ℚ), (19643/12000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(8251/12000:ℚ), (19643/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (248519247/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(8251/12000:ℚ), (19643/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight49Corner0Sound p hp) (minor310Cell11Weight49Corner1Sound p hp) (minor310Cell11Weight49Corner2Sound p hp) (minor310Cell11Weight49Corner3Sound p hp)


private def minor310Cell11Weight50Corner0 : MinorBoxPowers := ⟨⟨(2532173695102,2536596814523),(2532173695102,2536596814523)⟩,⟨(5668511405674,5672601545090),(5668511405674,5672601545090)⟩,⟨(16163250708659,16173127602046),(16163250708659,16173127602046)⟩,⟨(4926794818099,4938961944748),(4926794818099,4938961944748)⟩,⟨(44718128425473,44734225525670),(44774914540068,44791045740109)⟩⟩
private theorem minor310Cell11Weight50Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (882579439/10000000000 : ℝ)≤minorWeight p (7757/12000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (7757/12000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((882579439/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight50Corner0.range
    (RatInterval.point (7757/12000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight50Corner1 : MinorBoxPowers := ⟨⟨(2532173695102,2536596814523),(2532173695102,2536596814523)⟩,⟨(16163250708659,16173127602046),(16163250708659,16173127602046)⟩,⟨(16163250708659,16173127602046),(16163250708659,16173127602046)⟩,⟨(7221219802472,7229415910306),(7221219802472,7229415910306)⟩,⟨(81682875236341,81724108465003),(81778183917165,81819488183864)⟩⟩
private theorem minor310Cell11Weight50Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (882579439/10000000000 : ℝ)≤minorWeight p (7757/12000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (7757/12000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((882579439/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight50Corner1.range
    (RatInterval.point (7757/12000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight50Corner2 : MinorBoxPowers := ⟨⟨(10943204425058,10944459395341),(10943204425058,10944459395341)⟩,⟨(5668511405674,5672601545090),(5668511405674,5672601545090)⟩,⟨(16163250708659,16173127602046),(16163250708659,16173127602046)⟩,⟨(8402128109019,8407226558122),(8402128109019,8407226558122)⟩,⟨(73639014729082,73674352149142),(73696547486906,73731926351941)⟩⟩
private theorem minor310Cell11Weight50Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (882579439/10000000000 : ℝ)≤minorWeight p (12349/12000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (12349/12000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((882579439/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight50Corner2.range
    (RatInterval.point (12349/12000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight50Corner3 : MinorBoxPowers := ⟨⟨(10943204425058,10944459395341),(10943204425058,10944459395341)⟩,⟨(16163250708659,16173127602046),(16163250708659,16173127602046)⟩,⟨(16163250708659,16173127602046),(16163250708659,16173127602046)⟩,⟨(12306095515772,12315027543034),(12306095515772,12315027543034)⟩,⟨(117494977718289,117564558449578),(117590943524518,117660604169527)⟩⟩
private theorem minor310Cell11Weight50Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (882579439/10000000000 : ℝ)≤minorWeight p (12349/12000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (12349/12000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((882579439/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight50Corner3.range
    (RatInterval.point (12349/12000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight50 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(7757/12000:ℚ), (12349/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (882579439/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight50Corner0Sound p hp) (minor310Cell11Weight50Corner1Sound p hp) (minor310Cell11Weight50Corner2Sound p hp) (minor310Cell11Weight50Corner3Sound p hp)


private def minor310Cell11Weight51Corner0 : MinorBoxPowers := ⟨⟨(5668511405674,5672601545090),(5668511405674,5672601545090)⟩,⟨(5668511405674,5672601545090),(5668511405674,5672601545090)⟩,⟨(10943204425058,10944459395341),(10943204425058,10944459395341)⟩,⟨(6609858275484,6619400461648),(6609858275484,6619400461648)⟩,⟨(38474924507233,38487383571281),(38502332873069,38514807402982)⟩⟩
private theorem minor310Cell11Weight51Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (602688143/5000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (12349/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (12349/12000:ℚ))
  have h0 : (((602688143/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (12349/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight51Corner1 : MinorBoxPowers := ⟨⟨(5668511405674,5672601545090),(5668511405674,5672601545090)⟩,⟨(16163250708659,16173127602046),(16163250708659,16173127602046)⟩,⟨(10943204425058,10944459395341),(10943204425058,10944459395341)⟩,⟨(9688091595597,9689161315571),(9688091595597,9689161315571)⟩,⟨(73639014729082,73674352149142),(73696547486906,73731926351941)⟩⟩
private theorem minor310Cell11Weight51Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (602688143/5000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (12349/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (12349/12000:ℚ))
  have h0 : (((602688143/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (12349/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight51Corner2 : MinorBoxPowers := ⟨⟨(16163250708659,16173127602046),(16163250708659,16173127602046)⟩,⟨(5668511405674,5672601545090),(5668511405674,5672601545090)⟩,⟨(10943204425058,10944459395341),(10943204425058,10944459395341)⟩,⟨(9688091595597,9689161315571),(9688091595597,9689161315571)⟩,⟨(73639014729082,73674352149142),(73696547486906,73731926351941)⟩⟩
private theorem minor310Cell11Weight51Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (602688143/5000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (12349/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (12349/12000:ℚ))
  have h0 : (((602688143/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (12349/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight51Corner3 : MinorBoxPowers := ⟨⟨(16163250708659,16173127602046),(16163250708659,16173127602046)⟩,⟨(16163250708659,16173127602046),(16163250708659,16173127602046)⟩,⟨(10943204425058,10944459395341),(10943204425058,10944459395341)⟩,⟨(14182530206939,14199868567957),(14182530206939,14199868567957)⟩,⟨(117494977718289,117564558449578),(117590943524518,117660604169527)⟩⟩
private theorem minor310Cell11Weight51Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (602688143/5000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (12349/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (12349/12000:ℚ))
  have h0 : (((602688143/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (12349/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight51 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(7757/12000:ℚ), (12349/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (602688143/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(7757/12000:ℚ), (12349/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight51Corner0Sound p hp) (minor310Cell11Weight51Corner1Sound p hp) (minor310Cell11Weight51Corner2Sound p hp) (minor310Cell11Weight51Corner3Sound p hp)


private theorem minor310Cell11Weight52First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (6223/12000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (6223/12000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (6223/12000 : ℝ)
  have h2 : (⟨(6223/12000:ℚ), (6223/12000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6223/12000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1268789385427/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (6223/12000:ℚ) (1265461133100,1268789385427)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(12536046487487/2500000000000:ℚ), (50247152013839/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50144185949948,50247152013839)) (right:=powerIntervalFromScaled (167/100:ℚ) (50144185949948,50247152013839)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12536046487487/2500000000000:ℚ), (25757970699633/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(2868247436337/500000000000:ℚ), (29570150363179/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(12654611331/100000000000:ℚ), (1268789385427/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6223/12000:ℚ) (1265461133100,1268789385427)) (right:=powerIntervalFromScaled (6223/12000:ℚ) (1265461133100,1268789385427)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2622035467783/5000000000000:ℚ), (82233412043/156250000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(13025502588997/2500000000000:ℚ), (6737028723849/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (13025502588997/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight52Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((6223/12000 : ℝ)^p+(167/100 : ℝ)^p) (6223/12000 : ℝ) := by
  let v0 : ℝ := (6223/12000 : ℝ)
  have h0 : (⟨(6223/12000:ℚ), (6223/12000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6223/12000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(12654611331/100000000000:ℚ), (1268789385427/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6223/12000:ℚ) (1265461133100,1268789385427)) (right:=powerIntervalFromScaled (6223/12000:ℚ) (1265461133100,1268789385427)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(12536046487487/2500000000000:ℚ), (50247152013839/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50144185949948,50247152013839)) (right:=powerIntervalFromScaled (167/100:ℚ) (50144185949948,50247152013839)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(6426205885381/1250000000000:ℚ), (25757970699633/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(29406318131503/5000000000000:ℚ), (29570150363179/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2622035467783/5000000000000:ℚ), (82233412043/156250000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(26774848946127/5000000000000:ℚ), (6737028723849/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (26774848946127/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell11Weight52Data : MinorBoxPowers := ⟨⟨(1265461133100,1268789385427),(1265461133100,1268789385427)⟩,⟨(1265461133100,1268789385427),(1265461133100,1268789385427)⟩,⟨(50144185949948,50247152013839),(50144185949948,50247152013839)⟩,⟨(2214233423745,2225895921373),(2214233423745,2225895921373)⟩,⟨(163565838516841,163675712949725),(164138771789190,164249169089851)⟩⟩

private theorem minor310Cell11Weight52 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (6223/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (6223/12000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(217737/16000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (6223/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (6223/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight52First p hp y hy)
  have boundY : minorWeight p (6223/12000 : ℝ) y (167/100 : ℝ)≤minorWeight p (6223/12000 : ℝ) (6223/12000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (6223/12000 : ℝ) y,minorWeight_swap p (6223/12000 : ℝ) (6223/12000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(6223/12000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell11Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (6223/12000:ℚ)) (RatInterval.point_contains (6223/12000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell11Weight52Data.range (RatInterval.point (6223/12000:ℚ)) (RatInterval.point (6223/12000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((217737/16000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell11Weight53First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (6223/12000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (6223/12000 : ℝ)
  have h2 : (⟨(6223/12000:ℚ), (6223/12000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6223/12000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(12536046487487/2500000000000:ℚ), (17920348549213/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50144185949948,50247152013839)) (right:=powerIntervalFromScaled (233/100:ℚ) (142878543935892,143362788393704)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12536046487487/2500000000000:ℚ), (71681394196853/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(2868247436337/500000000000:ℚ), (6583219243039/400000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(12654611331/100000000000:ℚ), (1268789385427/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6223/12000:ℚ) (1265461133100,1268789385427)) (right:=powerIntervalFromScaled (6223/12000:ℚ) (1265461133100,1268789385427)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2622035467783/5000000000000:ℚ), (82233412043/156250000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(13025502588997/2500000000000:ℚ), (159336410140409/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (13025502588997/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight53Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((6223/12000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (6223/12000 : ℝ)
  have h0 : (⟨(6223/12000:ℚ), (6223/12000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6223/12000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(12654611331/100000000000:ℚ), (1268789385427/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6223/12000:ℚ) (1265461133100,1268789385427)) (right:=powerIntervalFromScaled (6223/12000:ℚ) (1265461133100,1268789385427)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(12654611331/100000000000:ℚ), (1268789385429/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(723843768133/5000000000000:ℚ), (1456570214473/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(12536046487487/2500000000000:ℚ), (50247152013839/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50144185949948,50247152013839)) (right:=powerIntervalFromScaled (167/100:ℚ) (50144185949948,50247152013839)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(25974688322073/1250000000000:ℚ), (41685037310681/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-206977499017139/10000000000000:ℚ), (-206340936362111/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-206340936362111/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell11Weight53Data : MinorBoxPowers := ⟨⟨(1265461133100,1268789385427),(1265461133100,1268789385427)⟩,⟨(50144185949948,50247152013839),(50144185949948,50247152013839)⟩,⟨(0,2),(0,2)⟩,⟨(8477937487366,8482816448844),(8477937487366,8482816448844)⟩,⟨(157010976269234,157114903410574),(157557375825158,157661796242930)⟩⟩

private theorem minor310Cell11Weight53 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (6223/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (6223/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(540269009/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (6223/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight53First p hp y hy)
  have boundY : minorWeight p (6223/12000 : ℝ) y (0 : ℝ)≤minorWeight p (6223/12000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (6223/12000 : ℝ) y,minorWeight_swap p (6223/12000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(6223/12000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell11Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (6223/12000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell11Weight53Data.range (RatInterval.point (6223/12000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((540269009/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell11Weight54Corner0 : MinorBoxPowers := ⟨⟨(2464968237876,2469358364690),(2464968237876,2469358364690)⟩,⟨(2464968237876,2469358364690),(2464968237876,2469358364690)⟩,⟨(51437711506435,51545003898120),(51437711506435,51545003898120)⟩,⟨(3600944219248,3613782258408),(3600944219248,3613782258408)⟩,⟨(183308510423042,183436669702177),(183943835883565,184072592380419)⟩⟩
private theorem minor310Cell11Weight54Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (19562631/1000000000 : ℝ)≤minorWeight p (7691/12000 : ℝ) (7691/12000 : ℝ) (20203/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (7691/12000:ℚ))
    (RatInterval.point_contains (7691/12000:ℚ)) (RatInterval.point_contains (20203/12000:ℚ))
  have h0 : (((19562631/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight54Corner0.range
    (RatInterval.point (7691/12000:ℚ)) (RatInterval.point (7691/12000:ℚ))
    (RatInterval.point (20203/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight54Corner1 : MinorBoxPowers := ⟨⟨(2464968237876,2469358364690),(2464968237876,2469358364690)⟩,⟨(51437711506435,51545003898120),(51437711506435,51545003898120)⟩,⟨(51437711506435,51545003898120),(51437711506435,51545003898120)⟩,⟨(10909212299734,10912532199811),(10909212299734,10912532199811)⟩,⟨(524731353494966,525230934278673),(526567270296251,527069041342894)⟩⟩
private theorem minor310Cell11Weight54Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (19562631/1000000000 : ℝ)≤minorWeight p (7691/12000 : ℝ) (20203/12000 : ℝ) (20203/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (7691/12000:ℚ))
    (RatInterval.point_contains (20203/12000:ℚ)) (RatInterval.point_contains (20203/12000:ℚ))
  have h0 : (((19562631/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight54Corner1.range
    (RatInterval.point (7691/12000:ℚ)) (RatInterval.point (20203/12000:ℚ))
    (RatInterval.point (20203/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight54Corner2 : MinorBoxPowers := ⟨⟨(51437711506435,51545003898120),(51437711506435,51545003898120)⟩,⟨(2464968237876,2469358364690),(2464968237876,2469358364690)⟩,⟨(51437711506435,51545003898120),(51437711506435,51545003898120)⟩,⟨(10909212299734,10912532199811),(10909212299734,10912532199811)⟩,⟨(524731353494966,525230934278673),(526567270296251,527069041342894)⟩⟩
private theorem minor310Cell11Weight54Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (19562631/1000000000 : ℝ)≤minorWeight p (20203/12000 : ℝ) (7691/12000 : ℝ) (20203/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (20203/12000:ℚ))
    (RatInterval.point_contains (7691/12000:ℚ)) (RatInterval.point_contains (20203/12000:ℚ))
  have h0 : (((19562631/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight54Corner2.range
    (RatInterval.point (20203/12000:ℚ)) (RatInterval.point (7691/12000:ℚ))
    (RatInterval.point (20203/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight54Corner3 : MinorBoxPowers := ⟨⟨(51437711506435,51545003898120),(51437711506435,51545003898120)⟩,⟨(51437711506435,51545003898120),(51437711506435,51545003898120)⟩,⟨(51437711506435,51545003898120),(51437711506435,51545003898120)⟩,⟨(32932507962772,33070037123955),(32932507962772,33070037123955)⟩,⟨(997275256940545,998378769631476),(1000776481280675,1001884711886879)⟩⟩
private theorem minor310Cell11Weight54Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (19562631/1000000000 : ℝ)≤minorWeight p (20203/12000 : ℝ) (20203/12000 : ℝ) (20203/12000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (20203/12000:ℚ))
    (RatInterval.point_contains (20203/12000:ℚ)) (RatInterval.point_contains (20203/12000:ℚ))
  have h0 : (((19562631/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight54Corner3.range
    (RatInterval.point (20203/12000:ℚ)) (RatInterval.point (20203/12000:ℚ))
    (RatInterval.point (20203/12000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight54 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(7691/12000:ℚ), (20203/12000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(7691/12000:ℚ), (20203/12000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(7691/12000:ℚ), (20203/12000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (19562631/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(7691/12000:ℚ), (20203/12000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight54Corner0Sound p hp) (minor310Cell11Weight54Corner1Sound p hp) (minor310Cell11Weight54Corner2Sound p hp) (minor310Cell11Weight54Corner3Sound p hp)


private def minor310Cell11Weight55Corner0 : MinorBoxPowers := ⟨⟨(2332283922943,2336602009630),(2332283922943,2336602009630)⟩,⟨(5354094192642,5358345980038),(5354094192642,5358345980038)⟩,⟨(16826625576041,16837769462520),(16826625576041,16837769462520)⟩,⟨(4682775837428,4695171287545),(4682775837428,4695171287545)⟩,⟨(45179269326941,45195643839832),(45240397317663,45256808689072)⟩⟩
private theorem minor310Cell11Weight55Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (823816367/10000000000 : ℝ)≤minorWeight p (2519/4000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (2519/4000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((823816367/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight55Corner0.range
    (RatInterval.point (2519/4000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight55Corner1 : MinorBoxPowers := ⟨⟨(2332283922943,2336602009630),(2332283922943,2336602009630)⟩,⟨(16826625576041,16837769462520),(16826625576041,16837769462520)⟩,⟨(16826625576041,16837769462520),(16826625576041,16837769462520)⟩,⟨(7111571988327,7120023218781),(7111571988327,7120023218781)⟩,⟨(86172847571816,86217455903552),(86280033591774,86324723194518)⟩⟩
private theorem minor310Cell11Weight55Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (823816367/10000000000 : ℝ)≤minorWeight p (2519/4000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (2519/4000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((823816367/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight55Corner1.range
    (RatInterval.point (2519/4000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight55Corner2 : MinorBoxPowers := ⟨⟨(11510156629072,11512216409997),(11510156629072,11512216409997)⟩,⟨(5354094192642,5358345980038),(5354094192642,5358345980038)⟩,⟨(16826625576041,16837769462520),(16826625576041,16837769462520)⟩,⟨(8382267207453,8387422766993),(8382267207453,8387422766993)⟩,⟨(77133103118111,77170976878005),(77200330358368,77238253297001)⟩⟩
private theorem minor310Cell11Weight55Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (823816367/10000000000 : ℝ)≤minorWeight p (4183/4000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (4183/4000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((823816367/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight55Corner2.range
    (RatInterval.point (4183/4000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight55Corner3 : MinorBoxPowers := ⟨⟨(11510156629072,11512216409997),(11510156629072,11512216409997)⟩,⟨(16826625576041,16837769462520),(16826625576041,16837769462520)⟩,⟨(16826625576041,16837769462520),(16826625576041,16837769462520)⟩,⟨(12719162132620,12729863384609),(12719162132620,12729863384609)⟩,⟨(126272249345386,126349215273479),(126386765109567,126463828383862)⟩⟩
private theorem minor310Cell11Weight55Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (823816367/10000000000 : ℝ)≤minorWeight p (4183/4000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (4183/4000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((823816367/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight55Corner3.range
    (RatInterval.point (4183/4000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight55 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2519/4000:ℚ), (4183/4000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (823816367/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight55Corner0Sound p hp) (minor310Cell11Weight55Corner1Sound p hp) (minor310Cell11Weight55Corner2Sound p hp) (minor310Cell11Weight55Corner3Sound p hp)


private def minor310Cell11Weight56Corner0 : MinorBoxPowers := ⟨⟨(5354094192642,5358345980038),(5354094192642,5358345980038)⟩,⟨(5354094192642,5358345980038),(5354094192642,5358345980038)⟩,⟨(11510156629072,11512216409997),(11510156629072,11512216409997)⟩,⟨(6340399237518,6350473297676),(6340399237518,6350473297676)⟩,⟨(38295359640216,38307717496510),(38325987429671,38338362534346)⟩⟩
private theorem minor310Cell11Weight56Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1154781207/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (4183/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (4183/4000:ℚ))
  have h0 : (((1154781207/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (4183/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight56Corner1 : MinorBoxPowers := ⟨⟨(5354094192642,5358345980038),(5354094192642,5358345980038)⟩,⟨(16826625576041,16837769462520),(16826625576041,16837769462520)⟩,⟨(11510156629072,11512216409997),(11510156629072,11512216409997)⟩,⟨(9628948123450,9630216782430),(9628948123450,9630216782430)⟩,⟨(77133103118111,77170976878005),(77200330358368,77238253297001)⟩⟩
private theorem minor310Cell11Weight56Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1154781207/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (4183/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (4183/4000:ℚ))
  have h0 : (((1154781207/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (4183/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight56Corner2 : MinorBoxPowers := ⟨⟨(16826625576041,16837769462520),(16826625576041,16837769462520)⟩,⟨(5354094192642,5358345980038),(5354094192642,5358345980038)⟩,⟨(11510156629072,11512216409997),(11510156629072,11512216409997)⟩,⟨(9628948123450,9630216782430),(9628948123450,9630216782430)⟩,⟨(77133103118111,77170976878005),(77200330358368,77238253297001)⟩⟩
private theorem minor310Cell11Weight56Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1154781207/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (4183/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (4183/4000:ℚ))
  have h0 : (((1154781207/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (4183/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight56Corner3 : MinorBoxPowers := ⟨⟨(16826625576041,16837769462520),(16826625576041,16837769462520)⟩,⟨(16826625576041,16837769462520),(16826625576041,16837769462520)⟩,⟨(11510156629072,11512216409997),(11510156629072,11512216409997)⟩,⟨(14603805248740,14623155181692),(14603805248740,14623155181692)⟩,⟨(126272249345386,126349215273479),(126386765109567,126463828383862)⟩⟩
private theorem minor310Cell11Weight56Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (1154781207/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (4183/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (4183/4000:ℚ))
  have h0 : (((1154781207/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (4183/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight56 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(2519/4000:ℚ), (4183/4000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1154781207/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(2519/4000:ℚ), (4183/4000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight56Corner0Sound p hp) (minor310Cell11Weight56Corner1Sound p hp) (minor310Cell11Weight56Corner2Sound p hp) (minor310Cell11Weight56Corner3Sound p hp)


private theorem minor310Cell11Weight57First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (2201/4000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (2201/4000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (2201/4000 : ℝ)
  have h2 : (⟨(2201/4000:ℚ), (2201/4000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2201/4000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (76434742247/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (2201/4000:ℚ) (1525046343224,1528694844940)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(5920782005211/1250000000000:ℚ), (1186501911793/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47366256041688,47460076471720)) (right:=powerIntervalFromScaled (41/25:ℚ) (47366256041688,47460076471720)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(5920782005211/1250000000000:ℚ), (2449438565833/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(54186996911691/10000000000000:ℚ), (28119554735763/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(190630792903/1250000000000:ℚ), (76434742247/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2201/4000:ℚ) (1525046343224,1528694844940)) (right:=powerIntervalFromScaled (2201/4000:ℚ) (1525046343224,1528694844940)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(78997400579/125000000000:ℚ), (1585256554203/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(47845970694879/10000000000000:ℚ), (24959658712603/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (47845970694879/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight57Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((2201/4000 : ℝ)^p+(41/25 : ℝ)^p) (2201/4000 : ℝ) := by
  let v0 : ℝ := (2201/4000 : ℝ)
  have h0 : (⟨(2201/4000:ℚ), (2201/4000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2201/4000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(190630792903/1250000000000:ℚ), (76434742247/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2201/4000:ℚ) (1525046343224,1528694844940)) (right:=powerIntervalFromScaled (2201/4000:ℚ) (1525046343224,1528694844940)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(5920782005211/1250000000000:ℚ), (1186501911793/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47366256041688,47460076471720)) (right:=powerIntervalFromScaled (41/25:ℚ) (47366256041688,47460076471720)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3055706399057/625000000000:ℚ), (2449438565833/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(55931649928339/10000000000000:ℚ), (28119554735763/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(78997400579/125000000000:ℚ), (1585256554203/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(49590623711527/10000000000000:ℚ), (24959658712603/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (49590623711527/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell11Weight57Data : MinorBoxPowers := ⟨⟨(1525046343224,1528694844940),(1525046343224,1528694844940)⟩,⟨(1525046343224,1528694844940),(1525046343224,1528694844940)⟩,⟨(47366256041688,47460076471720),(47366256041688,47460076471720)⟩,⟨(2537031605856,2549185251686),(2537031605856,2549185251686)⟩,⟨(151942265359104,152041638600603),(152455172784240,152555005011891)⟩⟩

private theorem minor310Cell11Weight57 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (2201/4000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (2201/4000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(83886641/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (2201/4000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (2201/4000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight57First p hp y hy)
  have boundY : minorWeight p (2201/4000 : ℝ) y (41/25 : ℝ)≤minorWeight p (2201/4000 : ℝ) (2201/4000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (2201/4000 : ℝ) y,minorWeight_swap p (2201/4000 : ℝ) (2201/4000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(2201/4000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell11Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (2201/4000:ℚ)) (RatInterval.point_contains (2201/4000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell11Weight57Data.range (RatInterval.point (2201/4000:ℚ)) (RatInterval.point (2201/4000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((83886641/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell11Weight58First (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (2201/4000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (2201/4000 : ℝ)
  have h2 : (⟨(2201/4000:ℚ), (2201/4000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2201/4000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(5920782005211/1250000000000:ℚ), (149254345842899/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47366256041688,47460076471720)) (right:=powerIntervalFromScaled (59/25:ℚ) (148742589284417,149254345842899)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(5920782005211/1250000000000:ℚ), (149254345842901/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(54186996911691/10000000000000:ℚ), (171343989027651/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(190630792903/1250000000000:ℚ), (76434742247/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2201/4000:ℚ) (1525046343224,1528694844940)) (right:=powerIntervalFromScaled (2201/4000:ℚ) (1525046343224,1528694844940)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(78997400579/125000000000:ℚ), (1585256554203/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(47845970694879/10000000000000:ℚ), (165024196981331/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (47845970694879/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell11Weight58Second (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((2201/4000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (2201/4000 : ℝ)
  have h0 : (⟨(2201/4000:ℚ), (2201/4000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2201/4000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(143/125:ℚ), (287/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(518/125:ℚ), (1037/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(190630792903/1250000000000:ℚ), (76434742247/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2201/4000:ℚ) (1525046343224,1528694844940)) (right:=powerIntervalFromScaled (2201/4000:ℚ) (1525046343224,1528694844940)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(190630792903/1250000000000:ℚ), (764347422471/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(218081627081/1250000000000:ℚ), (877470840997/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(5920782005211/1250000000000:ℚ), (1186501911793/250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47366256041688,47460076471720)) (right:=powerIntervalFromScaled (41/25:ℚ) (47366256041688,47460076471720)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(39257153007351/2000000000000:ℚ), (39372879440939/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-195119744188047/10000000000000:ℚ), (-194530823354761/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-194530823354761/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell11Weight58Data : MinorBoxPowers := ⟨⟨(1525046343224,1528694844940),(1525046343224,1528694844940)⟩,⟨(47366256041688,47460076471720),(47366256041688,47460076471720)⟩,⟨(0,2),(0,2)⟩,⟨(8887992436668,8891643887353),(8887992436668,8891643887353)⟩,⟨(144291903878623,144384481251327),(144776054529818,144869059138357)⟩⟩

private theorem minor310Cell11Weight58 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (2201/4000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (2201/4000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(9628533/156250000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (2201/4000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell11Weight58First p hp y hy)
  have boundY : minorWeight p (2201/4000 : ℝ) y (0 : ℝ)≤minorWeight p (2201/4000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (2201/4000 : ℝ) y,minorWeight_swap p (2201/4000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(2201/4000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell11Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell11Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (2201/4000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell11Weight58Data.range (RatInterval.point (2201/4000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((9628533/156250000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell11Weight59Corner0 : MinorBoxPowers := ⟨⟨(1942920414031,1946969439163),(1942920414031,1946969439163)⟩,⟨(1942920414031,1946969439163),(1942920414031,1946969439163)⟩,⟨(56054986108368,56178053157124),(56054986108368,56178053157124)⟩,⟨(3027145258132,3039775481014),(3027145258132,3039775481014)⟩,⟨(203272289934197,203419459686377),(204020987617627,204168879794458)⟩⟩
private theorem minor310Cell11Weight59Corner0Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (148266731/10000000000 : ℝ)≤minorWeight p (2377/4000 : ℝ) (2377/4000 : ℝ) (6921/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (2377/4000:ℚ))
    (RatInterval.point_contains (2377/4000:ℚ)) (RatInterval.point_contains (6921/4000:ℚ))
  have h0 : (((148266731/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight59Corner0.range
    (RatInterval.point (2377/4000:ℚ)) (RatInterval.point (2377/4000:ℚ))
    (RatInterval.point (6921/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight59Corner1 : MinorBoxPowers := ⟨⟨(1942920414031,1946969439163),(1942920414031,1946969439163)⟩,⟨(56054986108368,56178053157124),(56054986108368,56178053157124)⟩,⟨(56054986108368,56178053157124),(56054986108368,56178053157124)⟩,⟨(10323270024350,10324418479097),(10323270024350,10324418479097)⟩,⟨(599767416551184,600357717637501),(601981877923051,602574892135815)⟩⟩
private theorem minor310Cell11Weight59Corner1Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (148266731/10000000000 : ℝ)≤minorWeight p (2377/4000 : ℝ) (6921/4000 : ℝ) (6921/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (2377/4000:ℚ))
    (RatInterval.point_contains (6921/4000:ℚ)) (RatInterval.point_contains (6921/4000:ℚ))
  have h0 : (((148266731/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight59Corner1.range
    (RatInterval.point (2377/4000:ℚ)) (RatInterval.point (6921/4000:ℚ))
    (RatInterval.point (6921/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight59Corner2 : MinorBoxPowers := ⟨⟨(56054986108368,56178053157124),(56054986108368,56178053157124)⟩,⟨(1942920414031,1946969439163),(1942920414031,1946969439163)⟩,⟨(56054986108368,56178053157124),(56054986108368,56178053157124)⟩,⟨(10323270024350,10324418479097),(10323270024350,10324418479097)⟩,⟨(599767416551184,600357717637501),(601981877923051,602574892135815)⟩⟩
private theorem minor310Cell11Weight59Corner2Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (148266731/10000000000 : ℝ)≤minorWeight p (6921/4000 : ℝ) (2377/4000 : ℝ) (6921/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (6921/4000:ℚ))
    (RatInterval.point_contains (2377/4000:ℚ)) (RatInterval.point_contains (6921/4000:ℚ))
  have h0 : (((148266731/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight59Corner2.range
    (RatInterval.point (6921/4000:ℚ)) (RatInterval.point (2377/4000:ℚ))
    (RatInterval.point (6921/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell11Weight59Corner3 : MinorBoxPowers := ⟨⟨(56054986108368,56178053157124),(56054986108368,56178053157124)⟩,⟨(56054986108368,56178053157124),(56054986108368,56178053157124)⟩,⟨(56054986108368,56178053157124),(56054986108368,56178053157124)⟩,⟨(35058478713751,35212587385782),(35058478713751,35212587385782)⟩,⟨(1152407366665203,1153722618525485),(1156665971862573,1157987110458202)⟩⟩
private theorem minor310Cell11Weight59Corner3Sound (p : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p) :
    (148266731/10000000000 : ℝ)≤minorWeight p (6921/4000 : ℝ) (6921/4000 : ℝ) (6921/4000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell11Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (6921/4000:ℚ))
    (RatInterval.point_contains (6921/4000:ℚ)) (RatInterval.point_contains (6921/4000:ℚ))
  have h0 : (((148266731/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell11Weight59Corner3.range
    (RatInterval.point (6921/4000:ℚ)) (RatInterval.point (6921/4000:ℚ))
    (RatInterval.point (6921/4000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell11Weight59 (p x y z : ℝ) (hp : (⟨(393/125:ℚ), (787/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2377/4000:ℚ), (6921/4000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(2377/4000:ℚ), (6921/4000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(2377/4000:ℚ), (6921/4000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (148266731/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(393/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(2377/4000:ℚ), (6921/4000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell11Weight59Corner0Sound p hp) (minor310Cell11Weight59Corner1Sound p hp) (minor310Cell11Weight59Corner2Sound p hp) (minor310Cell11Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((9757/12000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((10349/12000 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1589165867/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((9757/12000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((10349/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1917176307/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((1471/12000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((2423/12000 : ℚ) : ℝ))) (hy : (((1471/12000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((2423/12000 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(7111669/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((1471/12000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((2423/12000 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((1471/12000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((2423/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(1471/12000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(96420479/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((13291/12000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((14603/12000 : ℚ) : ℝ))) (hy : (((13291/12000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((14603/12000 : ℚ) : ℝ))) (hz : (((13291/12000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((14603/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (872682329/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((9557/12000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((10549/12000 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (756636559/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((9557/12000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((10549/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (182442993/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((1091/12000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((2803/12000 : ℚ) : ℝ))) (hy : (((1091/12000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((2803/12000 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(10745651/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((1091/12000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((2803/12000 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((1091/12000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((2803/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(1091/12000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(60650629/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((12731/12000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((15163/12000 : ℚ) : ℝ))) (hy : (((12731/12000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((15163/12000 : ℚ) : ℝ))) (hz : (((12731/12000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((15163/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (194821237/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((3119/4000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((3583/4000 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (179670531/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((3119/4000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((3583/4000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (347498881/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((237/4000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1061/4000 : ℚ) : ℝ))) (hy : (((237/4000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((1061/4000 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(15570263/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((237/4000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1061/4000 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((237/4000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1061/4000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(237/4000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(149480109/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((4057/4000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((5241/4000 : ℚ) : ℝ))) (hy : (((4057/4000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((5241/4000 : ℚ) : ℝ))) (hz : (((4057/4000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((5241/4000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (698746181/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((9157/12000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((10949/12000 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (170250029/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((9157/12000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((10949/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1655927003/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((331/12000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((3563/12000 : ℚ) : ℝ))) (hy : (((331/12000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((3563/12000 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(21840559/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((331/12000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((3563/12000 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((331/12000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((3563/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(331/12000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(90648493/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((11611/12000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((16283/12000 : ℚ) : ℝ))) (hy : (((11611/12000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((16283/12000 : ℚ) : ℝ))) (hz : (((11611/12000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((16283/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (125785571/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((8957/12000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((11149/12000 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (643836279/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((8957/12000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((11149/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (197415553/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((3943/12000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((3943/12000 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(29850701/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((3943/12000 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((3943/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(108563247/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((11051/12000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((16843/12000 : ℚ) : ℝ))) (hy : (((11051/12000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((16843/12000 : ℚ) : ℝ))) (hz : (((11051/12000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((16843/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (562653723/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((2919/4000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((3783/4000 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1214803223/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((2919/4000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((3783/4000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (3768297/25000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1441/4000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((1441/4000 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(798731/200000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1441/4000 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1441/4000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(257374011/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((3497/4000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((5801/4000 : ℚ) : ℝ))) (hy : (((3497/4000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((5801/4000 : ℚ) : ℝ))) (hz : (((3497/4000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((5801/4000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (48498953/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((8557/12000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((11549/12000 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (285936647/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((8557/12000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((11549/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (287914831/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((4703/12000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((4703/12000 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(6559599/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((4703/12000 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((4703/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(302467511/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((9931/12000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((17963/12000 : ℚ) : ℝ))) (hy : (((9931/12000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((17963/12000 : ℚ) : ℝ))) (hz : (((9931/12000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((17963/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (207293541/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((8357/12000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((11749/12000 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1074792689/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((8357/12000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((11749/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (343945813/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((5083/12000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((5083/12000 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(67891763/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((5083/12000 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((5083/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(352852993/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((9371/12000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((18523/12000 : ℚ) : ℝ))) (hy : (((9371/12000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((18523/12000 : ℚ) : ℝ))) (hz : (((9371/12000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((18523/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (43978247/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((2719/4000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((3983/4000 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1008171609/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((2719/4000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((3983/4000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1644581/12500000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1821/4000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((1821/4000 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(43319483/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1821/4000 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1821/4000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(204492709/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((2937/4000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((6361/4000 : ℚ) : ℝ))) (hy : (((2937/4000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((6361/4000 : ℚ) : ℝ))) (hz : (((2937/4000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((6361/4000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (296606423/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((7957/12000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((12149/12000 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (236014643/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((7957/12000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((12149/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1258934729/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((5843/12000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((5843/12000 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(21840803/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((5843/12000 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((5843/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(471315091/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((8251/12000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((19643/12000 : ℚ) : ℝ))) (hy : (((8251/12000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((19643/12000 : ℚ) : ℝ))) (hz : (((8251/12000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((19643/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (248519247/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((7757/12000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((12349/12000 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (882579439/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((7757/12000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((12349/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (602688143/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((6223/12000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((6223/12000 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(217737/16000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((6223/12000 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((6223/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(540269009/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((7691/12000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((20203/12000 : ℚ) : ℝ))) (hy : (((7691/12000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((20203/12000 : ℚ) : ℝ))) (hz : (((7691/12000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((20203/12000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (19562631/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((2519/4000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((4183/4000 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (823816367/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((2519/4000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((4183/4000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1154781207/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((2201/4000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((2201/4000 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(83886641/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((2201/4000 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((2201/4000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(9628533/156250000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((393/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((787/250 : ℚ) : ℝ)))
    (hx : (((2377/4000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((6921/4000 : ℚ) : ℝ))) (hy : (((2377/4000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((6921/4000 : ℚ) : ℝ))) (hz : (((2377/4000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((6921/4000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (148266731/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell11Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell11Weight59⟩

#print axioms solution
