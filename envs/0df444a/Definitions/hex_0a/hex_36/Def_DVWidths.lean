-- Prove2me | Definitions.hex_0a.hex_36.Def_DVWidths
-- name    : DVWidths
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T02:36:31.966101+00:00
-- url     : https://prove2.me/theorems/0a36b4b3-c021-5d8c-ad50-fcf0394928de
-- title:
--   Widths and error budgets for a family of masks
-- statement:
--   The prime fixes a shortfall, a starting half-width and the admissible range of even widths. The estimates compare rounding, omission and tilting errors with the available entropy budget.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include CapacityGap.CatalogueSharpParameters, CapacityGap.CatalogueSharpWidths, CapacityGap.QualitativeParameters, CapacityGap.SMContactRates.

import Definitions.hex_c2.hex_7a.Def_ECBase03
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

section

/- CapacityGap.CatalogueSharpParameters -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

/-- Shortfall s_p in bits per good coordinate. -/
def sharpShortfall (p : ℕ) : ℝ := (Real.sqrt p * (10^6*Real.log p)^8)⁻¹

/-- Half the least even width at least (128 ln(p)/s_p)². -/
def sharpHalfWidth (p : ℕ) : ℕ := ⌈(128*Real.log p/sharpShortfall p)^2/2⌉₊

end Nonadditivity.DeterministicCatalogue

end
end

section

/- CapacityGap.CatalogueSharpWidths -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

/-- The defining lower bound on the square root of the selected width. -/
theorem sharp_width_lower {p b : ℕ} (hb : 2*sharpHalfWidth p ≤ b) :
    128*Real.log p / sharpShortfall p ≤ Real.sqrt b := by
  apply Real.le_sqrt_of_sq_le
  have h := Nat.le_ceil ((128*Real.log p/sharpShortfall p)^2/2)
  have h' : 2*(sharpHalfWidth p:ℝ) ≤ b := by exact_mod_cast hb
  dsimp only [sharpHalfWidth] at h'
  linarith only [h,h']

end Nonadditivity.DeterministicCatalogue

end
end

section

/- CapacityGap.QualitativeParameters -/
noncomputable section
namespace Nonadditivity.QualitativeParameters


structure Bounds (p : ℕ) where
  root : ℝ
  k : ℝ
  u : ℝ
  l : ℝ
  theta : ℝ
  L : ℝ
  root_eq : root=Nat.sqrt p
  k_eq : k=(p:ℝ)-1
  u_eq : u=((p:ℝ)-root)/(root*((p:ℝ)-1))
  l_eq : l=((p:ℝ)-root)/((p:ℝ)+root^2-2*root)
  theta_eq : theta=Real.log ((p:ℝ)/root)
  L_eq : L=Real.log (p:ℝ)
  kpos : 0<k
  root_pos : 0<root
  u_pos : 0<u
  u_lt_one : u<1
  contact : l=u*(1+k*u)/(1+k*u^2)
  ratio : 1+k*u=(p:ℝ)/root
  retention_lo : 0.49≤l
  retention_hi : l≤0.51
  rate : L/2≤theta
  log_root : Real.log root ≤ L/2
  moment_weight : k*u^2 ≤ 1.02

end Nonadditivity.QualitativeParameters

end
end

section

/- CapacityGap.SMContactRates -/
namespace Nonadditivity.SMContactRates

/-- With the manuscript's interval size, the retention probability is at least one half. -/
theorem retention_half {p : ℕ} (hp : 1 < p) :
    let k : ℝ := Nat.sqrt p
    1/2 ≤ (p-k)/(p+k^2-2*k) := by
  intro k
  have primeSize : (1:ℝ) < p := by exact_mod_cast hp
  have square : k^2 ≤ p := by dsimp only [k]; exact_mod_cast Nat.sqrt_le' p
  have denominator : 0 < (p:ℝ)+k^2-2*k := by nlinarith only [primeSize, sq_nonneg (k-1)]
  apply (le_div_iff₀ denominator).mpr
  linarith only [square]

end Nonadditivity.SMContactRates

end

section

/- CapacityGap.QualitativeWideParameters -/
noncomputable section
namespace Nonadditivity.QualitativeParameters

/-- The inequalities defining Bounds already follow once the interval contains
at least 1000 elements. The exponential estimate gives this at log p ≥ 336. -/
theorem wide_bounds (p : ℕ) (big : 336 ≤ Real.log (p:ℝ)) : Nonempty (Bounds p) := by
  let P : ℝ := p
  let h : ℝ := Nat.sqrt p
  let k := P-1
  let u := (P-h)/(h*(P-1))
  let l := (P-h)/(P+h^2-2*h)
  have ppos : 0<P := by
    dsimp [P]; by_contra! z
    have eq := le_antisymm z (Nat.cast_nonneg p (α:=ℝ))
    simp [eq] at big
    norm_num at big
  change 336 ≤ Real.log P at big
  have pbig : 10^8 ≤ P := by
    have logpos : 0 ≤ Real.log P := by linarith only [big]
    have expo := Real.pow_div_factorial_le_exp (Real.log P) logpos 5
    rw [Real.exp_log ppos] at expo
    norm_num [Nat.factorial] at expo
    nlinarith only [expo, pow_le_pow_left₀ (by norm_num : 0 ≤ (336:ℝ)) big 5]
  have upper : h^2 ≤ P := by dsimp [h,P]; exact_mod_cast Nat.sqrt_le' p
  have lower : P < (h+1)^2 := by dsimp [h,P]; exact_mod_cast Nat.lt_succ_sqrt' p
  have hn : 0≤h := Nat.cast_nonneg _
  have hlarge : 1000≤h := by
    by_contra! hh
    nlinarith only [pbig,lower,mul_pos (by linarith : 0<1000-h) (by linarith : 0<1002+h)]
  have hpos : 0<h := by linarith
  have kpos : 0<k := by dsimp [k]; linarith
  have hlt : h<P := by nlinarith only [upper,mul_pos hpos (by linarith : 0<h-1)]
  have denom : 0 < P+h^2-2*h := by nlinarith only [hlt,mul_pos hpos (by linarith : 0<h-1)]
  have du : 0<h*(P-1) := mul_pos hpos kpos
  have hu : 0<u := div_pos (sub_pos.mpr hlt) du
  have hu1 : u<1 := by apply (div_lt_one du).mpr; nlinarith only [mul_pos ppos (by linarith : 0<h-1)]
  have c : l=u*(1+k*u)/(1+k*u^2) := by
    apply (eq_div_iff (show 1+k*u^2≠0 from (by positivity : 0<1+k*u^2).ne')).2
    dsimp only [l]
    rw [div_mul_eq_mul_div,div_eq_iff denom.ne']
    dsimp only [u,k]
    field_simp [hpos.ne', show P - 1 ≠ 0 from kpos.ne']
    ring
  have ratio : 1+k*u=P/h := by
    have eq : u*(h*k)=P-h := div_mul_cancel₀ _ du.ne'
    apply (eq_div_iff hpos.ne').2
    nlinarith only [eq]
  have hl : 0.49≤l := by apply (le_div_iff₀ denom).mpr; nlinarith only [upper,hlt]
  have hhigh : l≤0.51 := by
    apply (div_le_iff₀ denom).mpr
    nlinarith only [lower,hlarge,mul_nonneg (by linarith : 0≤h-1000) hpos.le]
  have log := Real.log_le_log (pow_pos hpos 2) upper
  rw [Real.log_pow] at log
  norm_num at log
  have θ : Real.log P/2 ≤ Real.log (P/h) := by rw [Real.log_div ppos.ne' hpos.ne']; linarith
  have small : k*u^2 ≤ 1.02 := by
    have first : u≤1/h := by
      apply (div_le_div_iff₀ du hpos).mpr
      nlinarith only [mul_nonneg hpos.le (by linarith : 0≤h-1)]
    have sq := pow_le_pow_left₀ hu.le first 2
    have second : k*(1/h)^2 ≤ 1.02 := by
      rw [div_pow,one_pow,← mul_div_assoc, mul_one]
      apply (div_le_iff₀ (pow_pos hpos 2)).mpr
      dsimp [k]
      nlinarith only [lower,mul_nonneg (by linarith : 0≤h-1000) hpos.le,hlarge]
    exact (mul_le_mul_of_nonneg_left sq kpos.le).trans second

  refine ⟨⟨h,k,u,l,Real.log (P/h),Real.log P,rfl,rfl,rfl,rfl,rfl,rfl,kpos,hpos,hu,hu1,c,ratio,hl,
    hhigh,θ,by linarith only [log],small⟩⟩

/-- The floor of the square root changes the retention and Bell slope by the
small relative errors used in the finite entropy calculation. -/
theorem wide_channel_parameters {p : ℕ} [Fact p.Prime] (Q : Bounds p) (big : 336 ≤ Q.L) :
    1/2 ≤ Q.l ∧ Q.l ≤ 0.5001 ∧ Q.theta ≤ 0.501*Q.L ∧ 0.999*Real.sqrt p ≤ Q.root := by
  let P : ℝ := p
  let h := Q.root
  have hp : 0 < P := by dsimp [P]; exact_mod_cast (Fact.out : p.Prime).pos
  have hl : 336 ≤ Real.log P := Q.L_eq ▸ big
  have h0 : 0 ≤ Real.log P := by linarith
  have expo := Real.pow_div_factorial_le_exp (Real.log P) h0 6
  rw [Real.exp_log hp] at expo
  norm_num [Nat.factorial] at expo
  have mass : 10^10 ≤ P := by nlinarith only [expo,pow_le_pow_left₀ (by norm_num : 0≤(336:ℝ)) hl 6]
  have floorU : h^2 ≤ P := by dsimp [h,P]; rw [Q.root_eq]; exact_mod_cast Nat.sqrt_le' p
  have floorL : P < (h+1)^2 := by dsimp [h,P]; rw [Q.root_eq]; exact_mod_cast Nat.lt_succ_sqrt' p
  have hp' : 0 < h := Q.root_pos
  have hsize : 10000 ≤ h := by
    by_contra! small
    nlinarith only [mass,floorL,mul_pos (by linarith : 0<10000-h) (by linarith : 0<10002+h)]
  have den : 0 < P+h^2-2*h := by nlinarith only [floorU,mul_pos hp' (by linarith : 0<h-2)]
  have retention : Q.l ≤ 0.5001 := by
    rw [Q.l_eq]; apply (div_le_iff₀ den).mpr
    change P-h ≤ 0.5001*(P+h^2-2*h)
    nlinarith only [floorL,mul_nonneg (by linarith : 0≤h-10000) hp'.le,hsize]
  have close : 0.999*Real.sqrt P ≤ h := by
    have r : Real.sqrt P ≤ h+1 := Real.sqrt_le_iff.mpr ⟨by linarith,floorL.le⟩
    linarith only [r,hsize]
  have rootPos := Real.sqrt_pos.mpr hp
  have logs := Real.log_le_log (mul_pos (by norm_num) rootPos) close
  rw [Real.log_mul (by norm_num) rootPos.ne',Real.log_sqrt hp.le] at logs
  have lowLog := Real.log_le_sub_one_of_pos (by norm_num : 0<(0.999:ℝ)⁻¹)
  rw [Real.log_inv] at lowLog
  refine ⟨?_,retention,?_,close⟩
  · rw [Q.l_eq,Q.root_eq]; exact SMContactRates.retention_half (Fact.out : p.Prime).one_lt
  · rw [Q.theta_eq,Q.L_eq,Real.log_div hp.ne' hp'.ne']
    change Real.log P-Real.log h ≤ 0.501*Real.log P
    linarith only [lowLog,logs,hl]

theorem retention_current {p : ℕ} [Fact p.Prime] (Q : Bounds p) (big : 336 ≤ Q.L) :
    0.4999 ≤ 1-Q.l := by linarith only [(wide_channel_parameters Q big).2.1]

theorem theta_current {p : ℕ} [Fact p.Prime] (Q : Bounds p) (big : 336 ≤ Q.L) :
    Q.theta ≤ 0.501*Q.L := (wide_channel_parameters Q big).2.2.1

end Nonadditivity.QualitativeParameters

end
end

section

/- CapacityGap.CatalogueWideWidths -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

/-- Powers of ℓ grow at most as exp((ℓ−336)/2) after normalization
at the endpoint. This avoids estimating the derivative of a logarithm. -/
private theorem monomial {ℓ c : ℝ} (n : ℕ) (degree : (n:ℝ) ≤ 168) (hℓ : 336 ≤ ℓ)
    (base : c*336^n ≤ Real.exp 168) : c*ℓ^n ≤ Real.exp (ℓ/2) := by
  let a := (ℓ-336)/336
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have r : ℓ/336 ≤ Real.exp a := by
    calc
      _ = a+1 := by dsimp [a]; ring
      _ ≤ _ := Real.add_one_le_exp a
  have gr := pow_le_pow_left₀ (by positivity : 0 ≤ ℓ/336) r n
  rw [←Real.exp_nat_mul] at gr
  have growth : (ℓ/336)^n ≤ Real.exp ((ℓ-336)/2) := by
    apply gr.trans (Real.exp_le_exp.mpr ?_)
    have h := mul_le_mul_of_nonneg_right degree ha
    dsimp only [a] at h ⊢
    linarith only [h]
  calc
    c*ℓ^n = (c*336^n)*(ℓ/336)^n := by rw [div_pow]; field_simp
    _ ≤ Real.exp 168 * Real.exp ((ℓ-336)/2) :=
      mul_le_mul base growth (pow_nonneg (by positivity) _) (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

private theorem exp168 : (2.718:ℝ)^168 ≤ Real.exp 168 := by
  have h := pow_le_pow_left₀ (by norm_num : 0≤(2.718:ℝ))
    (show 2.718 ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 168
  rw [←Real.exp_nat_mul] at h
  simpa only [mul_one,Nat.cast_ofNat] using h

/-- Comparison with the exponential at the true endpoint ℓ=336. -/
theorem wide_sqrt_dominates_log {p : ℝ} (hp : 0 < p) (big : 336 ≤ Real.log p) :
    (Real.log p)^20 ≤ Real.sqrt p := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, mul_one_div]
  simpa only [one_mul] using monomial (c:=1) 20 (by norm_num) big
    ((by norm_num : (1:ℝ)*336^20 ≤ 2.718^168).trans exp168)

private theorem width_monomial {p : ℝ} (hp : 0 < p) (big : 336 ≤ Real.log p) :
    128*Real.log p*(10^6*Real.log p)^8 ≤ Real.sqrt p := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, mul_one_div]
  have h := monomial (ℓ:=Real.log p) (c:=128*(10^6:ℝ)^8) 9 (by norm_num) big
    ((by norm_num : 128*(10^6:ℝ)^8*336^9 ≤ 2.718^168).trans exp168)
  convert h using 1; ring

/-- The quantitative comparison in S4 yields a margin of 128 ln p/p. -/
theorem wide_shortfall_scale {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    128*Real.log (p:ℝ)/(p:ℝ) ≤ sharpShortfall p := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have lp : 0 < Real.log (p:ℝ) := by linarith
  have root := Real.sqrt_pos.mpr hp
  have den : 0 < Real.sqrt p * (10^6*Real.log p)^8 := by positivity
  rw [sharpShortfall,←one_div,div_le_div_iff₀ hp den,one_mul]
  have h := mul_le_mul_of_nonneg_right (width_monomial hp big) root.le
  rw [Real.mul_self_sqrt hp.le] at h
  convert h using 1; ring

theorem wide_double_shortfall {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    2/(p:ℝ) ≤ sharpShortfall p := (div_le_div_of_nonneg_right
      (by linarith only [big]) (Nat.cast_nonneg _)).trans (wide_shortfall_scale big)

theorem wide_shortfall_pos {p : ℕ} (big : 336 ≤ Real.log (p:ℝ)) : 0 < sharpShortfall p := by
  have logPos : 0 < Real.log (p:ℝ) := by linarith
  have hp := (Real.log_pos_iff (Nat.cast_nonneg p)).mp logPos
  dsimp only [sharpShortfall]
  positivity

/-- The formula with a ceiling makes the first eligible block width even. -/
theorem wide_width_range {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    2*sharpHalfWidth p ≤ p^2+1 ∧ (p:ℝ)⁻¹ ≤ sharpShortfall p := by
  let ℓ := Real.log (p:ℝ)
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hl : 336 ≤ ℓ := big
  have pos : 0 < ℓ := by linarith
  have scale : 128*ℓ*(10^6*ℓ)^8 ≤ Real.sqrt p := width_monomial hp big
  have rootPos := Real.sqrt_pos.mpr hp
  have length : 128*ℓ/sharpShortfall p ≤ p := by
    rw [sharpShortfall, div_eq_mul_inv, inv_inv]
    change 128*ℓ*(Real.sqrt p * (10^6*ℓ)^8) ≤ p
    calc
      _ = (128*ℓ*(10^6*ℓ)^8)*Real.sqrt p := by ring
      _ ≤ Real.sqrt p*Real.sqrt p := mul_le_mul_of_nonneg_right scale rootPos.le
      _ = p := Real.mul_self_sqrt hp.le
  have p3 : 3 ≤ p := by
    exact_mod_cast (show 3 ≤ (p:ℝ) by linarith only [big,Real.log_le_sub_one_of_pos hp])
  have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have even : 2*((p^2+1)/2) = p^2+1 := by obtain ⟨a,ha⟩ := odd.pow (n:=2); omega
  have evR : 2*(((p^2+1)/2:ℕ):ℝ) = (p:ℝ)^2+1 := by exact_mod_cast even
  have slpos := wide_shortfall_pos big
  constructor
  · rw [←even]
    apply Nat.mul_le_mul_left
    apply Nat.ceil_le.mpr
    have sq := pow_le_pow_left₀ (by positivity : 0 ≤ 128*ℓ/sharpShortfall p) length 2
    change (128*ℓ/sharpShortfall p)^2/2 ≤ _
    linarith only [sq,evR]
  · apply inv_anti₀ (mul_pos rootPos (by positivity))
    have factor := le_mul_of_one_le_left (pow_nonneg (show 0 ≤ 10^6*ℓ by positivity) 8)
      (show 1 ≤ 128*ℓ by linarith only [hl])
    change Real.sqrt p * (10^6*ℓ)^8 ≤ p
    exact (mul_le_mul_of_nonneg_left (factor.trans scale) rootPos.le).trans_eq (Real.mul_self_sqrt hp.le)

/-- The square-root and polynomial bounds used in the error estimates hold
uniformly over all the selected block widths. -/
theorem wide_width_scale {p b : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (hb : 2*sharpHalfWidth p ≤ b) :
    (p:ℝ)*(Real.log p)^18 ≤ b ∧ p ≤ b ∧ 400 ≤ b := by
  let ℓ := Real.log (p:ℝ)
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hℓ : 1 ≤ ℓ := by dsimp [ℓ]; linarith
  have w := sharp_width_lower hb
  have ident : 128*ℓ/sharpShortfall p = (Real.sqrt p*ℓ^9) * (128*(10^6:ℝ)^8) := by
    rw [sharpShortfall,div_eq_mul_inv,inv_inv]; dsimp [ℓ]; ring
  rw [ident] at w
  have root : Real.sqrt p*ℓ^9 ≤ Real.sqrt b :=
    (le_mul_of_one_le_right (by positivity) (by norm_num)).trans w
  have bound := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt p*ℓ^9) root 2
  rw [mul_pow,Real.sq_sqrt hp.le,←pow_mul,Real.sq_sqrt (Nat.cast_nonneg b)] at bound
  have pb : p ≤ b := by
    exact_mod_cast (le_mul_of_one_le_right hp.le (one_le_pow₀ hℓ (n:=18))).trans bound
  refine ⟨bound,pb,le_trans ?_ pb⟩
  have sq := Real.pow_div_factorial_le_exp (Real.log (p:ℝ)) (by linarith only [big]) 2
  rw [Real.exp_log hp] at sq
  exact_mod_cast (show 400 ≤ (p:ℝ) by
    norm_num [Nat.factorial] at sq
    nlinarith only [sq, pow_le_pow_left₀ (by norm_num : 0≤(336:ℝ)) big 2])

end Nonadditivity.DeterministicCatalogue

end
end

section

/- CapacityGap.QueryRejectionBound -/
namespace Nonadditivity.DeterministicCatalogue

/-- Round the rejection cost at the largest allowed restoration probability.
Raising the base-two exponential to the 56th power makes the check rational. -/
theorem query_rejection_cost {t W e : ℝ} (ht : t ≤ 15/336) (hW : 0 ≤ t*W)
    (scale : t*W ≤ 0.501*15/Real.log 2) (noise : e ≤ 0.000028) :
    1.07*t*W*((1-(2:ℝ)^(-6*t)+e)/2) ≤ 0.985 := by
  have floor : (0.8305:ℝ) ≤ (2:ℝ)^(-15/56:ℝ) := by
    apply le_of_not_gt
    intro h
    have smaller := pow_lt_pow_left₀ h (Real.rpow_nonneg (by norm_num) _) (by decide : 56 ≠ 0)
    rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)] at smaller
    norm_num at smaller
  have f := floor.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : -(15:ℝ)/56 ≤ -6*t))
  have upper := mul_le_mul_of_nonneg_left (by linarith only [noise,f] :
      (1-(2:ℝ)^(-6*t)+e)/2 ≤ 0.084764) (show 0 ≤ 1.07*(t*W) by positivity)
  rw [mul_assoc (1.07:ℝ) t W]
  refine upper.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left scale (by norm_num))
      (by norm_num : (0:ℝ)≤0.084764)).trans ?_)
  rw [mul_div_assoc',div_mul_eq_mul_div,div_le_iff₀ (Real.log_pos one_lt_two)]
  linarith only [Real.log_two_gt_d9]

end Nonadditivity.DeterministicCatalogue

end

section

/- CapacityGap.CatalogueTrialBudget -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

variable {p m : ℕ} [Fact p.Prime]

private theorem inverse_bounds (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L)
    (width : 2*sharpHalfWidth p ≤ m) :
    let v := Q.L⁻¹
    1/Real.sqrt (p:ℝ) ≤ v^4 ∧ 1/Real.sqrt (m:ℝ) ≤ v^4 ∧
    sharpShortfall p ≤ v^4 ∧ ((10^6*Q.L)^4)⁻¹ ≤ v^4 := by
  intro v
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have lp : 1 ≤ Q.L := by linarith only [big]
  have bigp : 336 ≤ Real.log (p:ℝ) := Q.L_eq ▸ big
  have scale := wide_sqrt_dominates_log hp bigp
  rw [←Q.L_eq] at scale
  have base := (pow_le_pow_right₀ lp (by decide : 4≤20)).trans scale
  have inv : 1/Real.sqrt (p:ℝ) ≤ v^4 := by
    rw [one_div,show v^4=(Q.L^4)⁻¹ by simp [v]]
    exact inv_anti₀ (pow_pos (by linarith) _) base
  have pm := (wide_width_scale bigp width).2.1
  refine ⟨inv, (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp)
    (Real.sqrt_le_sqrt (by exact_mod_cast pm))).trans inv, ?_, ?_⟩
  · apply le_trans _ inv
    rw [sharpShortfall,one_div,←Q.L_eq]
    exact inv_anti₀ (Real.sqrt_pos.mpr hp) (le_mul_of_one_le_right (Real.sqrt_nonneg _)
      (one_le_pow₀ (show (1:ℝ) ≤ 10^6*Q.L by linarith only [lp])))
  · rw [show v^4=(Q.L^4)⁻¹ by simp [v]]
    exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) (by linarith only [lp]) _)

/-- The scalar budgets for an actual completed mask, in the order used by
the word, translated-query, and retained-register estimates in Lemma S17. -/
theorem current_trial_budget (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L)
    (width : 2*sharpHalfWidth p ≤ m) :
    let t := 15/Q.L
    let r := 1/Real.sqrt (m:ℝ)
    let θ := (1-Q.l)*t
    let x := ((10^6*Q.L)^4)⁻¹
    let W := Q.theta/Real.log 2
    let ellB := Q.L/Real.log 2
    let s := sharpShortfall p
    0.47 < (1-t)*(1-Q.l-r) ∧
    5.40 ≤ θ*(W-2*x)-r*ellB ∧
    0 < θ-t*r ∧
    (11.68*θ^2+s+2*θ*x+(ellB+t*W)*r)/(θ-t*r) ≤ 6*t ∧
    Real.logb 2 2.03 + r*ellB+2*s ≤ 1.03 ∧
    1.07*t*W*((1-(2:ℝ)^(-6*t)+27/10^6+5/Real.sqrt p)/2) ≤ 0.985 := by
  intro t r θ x W ellB s
  let v := Q.L⁻¹
  have lp : 0 < Q.L := by linarith only [big]
  have vp : 0 < v := inv_pos.mpr lp
  have tiny : v ≤ 1/336 := by
    dsimp [v]; rw [inv_le_comm₀ lp (by norm_num)]; norm_num; linarith only [big]
  have one : v ≤ 1 := by linarith
  have shrink {a b : ℕ} (h : a≤b) : v^b ≤ v^a := pow_le_pow_of_le_one vp.le one h
  have v4 := (shrink (by decide : 1≤4)).trans_eq (pow_one _)
  have v2 := (shrink (by decide : 1≤2)).trans_eq (pow_one _)
  obtain ⟨rp,rm,sp,xp⟩ := inverse_bounds Q big width
  change 1 / Real.sqrt p ≤ v^4 at rp
  change r ≤ v^4 at rm
  change s ≤ v^4 at sp
  change x ≤ v^4 at xp
  have r0 : 0 ≤ r := by dsimp [r]; positivity
  have x0 : 0 ≤ x := by dsimp [x]; positivity
  have lo := (SMContactRates.retention_half (p:=p) (Fact.out : p.Prime).one_lt)
  dsimp only at lo
  rw [←Q.root_eq,←Q.l_eq] at lo
  have hh := QualitativeParameters.retention_current Q big
  have half : 1-Q.l ≤ 0.5 := by linarith only [lo]
  have tl : t*Q.L = 15 := div_mul_cancel₀ 15 lp.ne'
  have tv : t = 15*v := by rfl
  have tp : 0 < t := div_pos (by norm_num) lp
  have ts : t ≤ 15/336 := by rw [tv]; linarith only [tiny]
  have θlo : 0.4999*t ≤ θ := mul_le_mul_of_nonneg_right hh tp.le
  have θhi : θ ≤ 0.5*t := mul_le_mul_of_nonneg_right half tp.le
  have θp : 0 ≤ θ := (by positivity : (0:ℝ)≤0.4999*t).trans θlo
  let L₂ := Real.log 2
  have l2lo : 0.69 < L₂ := by dsimp [L₂]; linarith only [Real.log_two_gt_d9]
  have l2hi : L₂ < 0.6932 := by dsimp [L₂]; linarith only [Real.log_two_lt_d9]
  have l2p : 0 < L₂ := by linarith
  have ell : 0 ≤ ellB := div_nonneg lp.le l2p.le
  have win : 0 ≤ W := div_nonneg (by linarith only [lp,Q.rate]) l2p.le
  have Wle : W ≤ ellB := by
    apply div_le_div_of_nonneg_right _ l2p.le
    rw [Q.theta_eq,Q.L_eq]
    have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
    have k1 : 1 ≤ Q.root := by rw [Q.root_eq]; exact_mod_cast Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
    exact Real.log_le_log (div_pos pp Q.root_pos) (div_le_self pp.le k1)
  have unit : v*Q.L = 1 := inv_mul_cancel₀ lp.ne'
  have rL : r*Q.L ≤ v^3 := by
    calc
      _ ≤ v^4*Q.L := mul_le_mul_of_nonneg_right rm lp.le
      _ = v^3 := by calc
        _ = v^3*(v*Q.L) := by ring
        _ = _ := by rw [unit,mul_one]
  have rB : r*ellB ≤ 2*v^3 := by
    change r*(Q.L/L₂) ≤ _
    rw [← mul_div_assoc,div_le_iff₀ l2p]
    nlinarith only [rL,mul_nonneg (by positivity : 0 ≤ v^3) (show 0 ≤ 2*L₂-1 by linarith)]
  have sumR : (ellB+t*W)*r ≤ 4*v^3 := by
    have tw := (mul_le_mul_of_nonneg_right (show t≤1 by linarith) win).trans_eq (one_mul _)
    nlinarith only [rB,mul_le_mul_of_nonneg_right (tw.trans Wle) r0]
  have prodθ : 3.74925/L₂ ≤ θ*W := by
    change 3.74925/L₂ ≤ θ*(Q.theta/L₂)
    rw [←mul_div_assoc,div_le_div_iff_of_pos_right l2p]
    have rate := mul_le_mul θlo Q.rate (by linarith : 0 ≤ Q.L/2) θp
    nlinarith only [rate,tl]
  have den : 0.499*t < θ-t*r := by
    have vv := mul_le_mul tiny tiny vp.le (by norm_num)
    have rb := rm.trans (shrink (by decide : 2≤4))
    nlinarith only [θlo,tp,mul_lt_mul_of_pos_left (show r < 0.0008 by nlinarith only [vv, rb]) tp]
  have costX : 2*θ*x ≤ 2*v^3 := by
    have oneθ : θ ≤ 1 := by linarith only [θhi,ts]
    nlinarith only [mul_le_mul_of_nonneg_right oneθ x0,xp.trans (shrink (by decide : 3≤4))]
  have normθ := pow_le_pow_left₀ θp θhi 2
  have origin : 0.47 < (1-t)*(1-Q.l-r) := by
    have a : 0.496 ≤ 1-Q.l-r := by linarith only [hh,(rm.trans v4).trans tiny]
    have q := mul_le_mul (b:=1-t) (d:=1-Q.l-r) (show 0.954≤1-t by linarith) a
      (by norm_num : (0:ℝ)≤0.496) (by linarith : 0 ≤ 1-t)
    linarith only [q]
  refine ⟨origin, ?_, lt_trans (by positivity) den, (div_le_iff₀ (lt_trans (by positivity) den)).mpr ?_,
    ?_, ?_⟩
  · have base : 5.408 ≤ 3.74925/L₂ := (le_div_iff₀ l2p).mpr (by linarith only [l2hi])
    have vv := mul_le_mul tiny tiny vp.le (by norm_num)
    nlinarith only [base.trans prodθ,costX,rB,shrink (by decide : 2≤3),vv]
  · have small := sp.trans (shrink (by decide : 3≤4))
    have d := mul_le_mul_of_nonneg_left den.le (show 0≤6*t by positivity)
    have cubic := mul_le_mul_of_nonneg_right tiny (sq_nonneg v)
    rw [tv] at normθ d sumR ⊢
    nlinarith only [d,normθ,small,costX,sumR,cubic,sq_nonneg v]
  · have logbound : Real.logb 2 2.03 ≤ 1.022 := by
      rw [Real.logb,show (2.03:ℝ)=2*1.015 by norm_num,Real.log_mul (by norm_num) (by norm_num),
        div_le_iff₀ (Real.log_pos one_lt_two)]
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.015),Real.log_two_gt_d9]
    have vv := mul_le_mul tiny tiny vp.le (by norm_num)
    nlinarith only [logbound,rB,shrink (by decide : 2≤3),sp.trans (shrink (by decide : 2≤4)),vv]
  · have vv := mul_le_mul tiny tiny vp.le (by norm_num)
    have vsmall : v^2 ≤ 0.00001 := by nlinarith only [vv]
    have vfour := mul_le_mul vsmall vsmall (sq_nonneg v) (by norm_num)
    have Wcurrent := div_le_div_of_nonneg_right (QualitativeParameters.theta_current Q big) l2p.le
    have factor := mul_le_mul_of_nonneg_left Wcurrent tp.le
    have scale : t*W ≤ 0.501*15/Real.log 2 := factor.trans_eq (by
      dsimp only [L₂]; rw [←mul_div_assoc]; congr 1; linarith only [tl])
    have bound := query_rejection_cost ts (mul_nonneg tp.le win) scale
      (e:=27/10^6+5/Real.sqrt p) (by
        nlinarith only [rp,vfour,show 5/Real.sqrt (p:ℝ)=5*(1/Real.sqrt p) by ring])
    convert bound using 1
    ring

/-- At c=p the cost of translating the test is logarithmic in p. The
hypothesis is the Gibbs estimate averaged under the normalized query law. -/
theorem current_translated_error (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L)
    {meanD old err : ℝ} (hD : meanD ≤ Q.theta/Real.log 2 + 6*(15/Q.L))
    (ho : old ≤ 13/(10^6*Q.L))
    (shift : Real.exp (-Real.log 2*meanD-2*Real.log (1+p)*old) -
      (1+2*(p:ℝ))/(p:ℝ)^2 ≤ (Q.root/p)*(1-err)) :
    err ≤ 1-(2:ℝ)^(-6*(15/Q.L))+27/10^6+5/Real.sqrt p := by
  let t := 15/Q.L
  let accept := (2:ℝ)^(-6*t)
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have lp : 0 < Q.L := by linarith only [big]
  have l2 := Real.log_pos one_lt_two
  have logBound : Real.log (1+(p:ℝ)) ≤ Q.L+1 := by
    calc
      _ ≤ Real.log (2*(p:ℝ)) := Real.log_le_log (by positivity) (by linarith only [p1])
      _ ≤ _ := by rw [Real.log_mul (by norm_num) pp.ne',←Q.L_eq]; linarith only [Real.log_two_lt_d9]
  have cost : 2*Real.log (1+(p:ℝ))*old ≤ 27/10^6 := by
    apply (mul_le_mul_of_nonneg_left ho (mul_nonneg (by norm_num)
      (Real.log_nonneg (by linarith only [p1])))).trans
    rw [mul_div_assoc',div_le_iff₀ (by positivity : 0 < (10^6:ℝ)*Q.L)]
    linarith only [logBound,big]
  have atMost : accept ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-6:ℝ)≤0) (div_nonneg (by norm_num) lp.le))
  have damp : accept-27/10^6 ≤ accept*Real.exp (-(27/10^6)) := by
    have z := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(27/10^6))) (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) (-6*t))
    dsimp only [accept] at *
    linarith only [z,atMost]
  have expBound : Real.exp (-Q.theta)*(accept-27/10^6) ≤
      Real.exp (-Real.log 2*meanD - 2*Real.log (1+(p:ℝ))*old) := by
    apply (mul_le_mul_of_nonneg_left damp (Real.exp_pos _).le).trans
    rw [show accept = Real.exp (Real.log 2*(-6*t)) from Real.rpow_def_of_pos (by norm_num) _,
      ←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    have mean := mul_le_mul_of_nonneg_left hD l2.le
    rw [mul_add,show Real.log 2*(Q.theta/Real.log 2)=Q.theta by field_simp] at mean
    dsimp only [t]; linarith only [mean,cost,show Real.log 2 * (-6*(15/Q.L)) = -(Real.log 2*(6*(15/Q.L))) by ring]
  have ratio : Real.exp (-Q.theta)=Q.root/(p:ℝ) := by
    rw [Q.theta_eq,Real.exp_neg,Real.exp_log (div_pos pp Q.root_pos),inv_div]
  rw [ratio] at expBound
  have lower := (sub_le_sub_right expBound _).trans shift
  have rootEq : Real.sqrt p < Q.root+1 := by
    apply (Real.sqrt_lt (Nat.cast_nonneg p) (by linarith only [Q.root_pos])).mpr
    rw [Q.root_eq]; exact_mod_cast Nat.lt_succ_sqrt' p
  have ppBig : 100 ≤ (p:ℝ) := by
    rw [Q.L_eq] at big; linarith only [big,Real.log_le_sub_one_of_pos pp]
  have rootBig : 10 ≤ Real.sqrt (p:ℝ) := Real.le_sqrt_of_sq_le (by linarith only [ppBig])
  have charge : (1+2*(p:ℝ))/(p:ℝ)^2 ≤ (Q.root/p)*(5/Real.sqrt p) := by
    have rp := Real.sqrt_pos.mpr pp
    have three : (1+2*(p:ℝ))/(p:ℝ)^2 ≤ 3/(p:ℝ) := by
      rw [div_le_div_iff₀ (pow_pos pp 2) pp]
      nlinarith only [mul_nonneg pp.le (sub_nonneg.mpr p1)]
    apply three.trans
    rw [div_mul_div_comm,div_le_div_iff₀ pp (mul_pos pp rp)]
    nlinarith only [mul_lt_mul_of_pos_left rootEq pp,
      mul_le_mul_of_nonneg_left rootBig pp.le,pp]
  apply (mul_le_mul_iff_of_pos_left (div_pos Q.root_pos pp)).mp
  change Q.root/(p:ℝ)*err ≤ Q.root/p*(1-accept+27/10^6+5/Real.sqrt p)
  nlinarith only [lower,charge]

end Nonadditivity.DeterministicCatalogue

end
end

section

/- CapacityGap.SMFiniteBinOffset -/
noncomputable section
namespace Nonadditivity.SMFiniteBin

open MeasureTheory Set

/-- Rounding up precisely when the fractional part crosses the shared offset
makes the rounded coordinate unbiased on the unit interval. -/
def binIndex (u x : ℝ) : ℤ := ⌊x⌋ + if u ≤ Int.fract x then 1 else 0

theorem binIndex_endpoints {u : ℝ} (hu : u ∈ Set.Ioc 0 1) (x : ℝ) :
    (binIndex u x : ℝ) - 1 + u ≤ x ∧ x ≤ (binIndex u x : ℝ) + u := by
  have hx := Int.floor_add_fract x
  have h₀ := Int.fract_nonneg x
  have h₁ := Int.fract_lt_one x
  have ⟨hu₀, hu₁⟩ := hu
  unfold binIndex
  split_ifs <;> push_cast <;> constructor <;> linarith

private theorem index_mono (u : ℝ) {x y : ℝ} (h : x ≤ y) :
    binIndex u x ≤ binIndex u y := by
  have hf := Int.floor_mono h
  by_cases eq : ⌊x⌋ = ⌊y⌋
  · have frac : Int.fract x ≤ Int.fract y := by
      have e := congrArg (fun z : ℤ => (z:ℝ)) eq
      linarith only [h, e, Int.floor_add_fract x, Int.floor_add_fract y]
    unfold binIndex
    rw [eq]
    split_ifs <;> first | omega | exact False.elim (by order)
  · unfold binIndex
    split_ifs <;> omega

private abbrev unitI := Set.Ioc (0 : ℝ) 1
private abbrev unitMeasure := (volume : Measure ℝ).restrict unitI

private theorem index_integrable (x : ℝ) :
    Integrable (fun u => (binIndex u x : ℝ)) unitMeasure := by
  classical
  haveI : IsFiniteMeasure unitMeasure := by
    constructor
    simp [Measure.restrict_apply, Real.volume_Ioc]
  have h : Integrable (fun u : ℝ => if u ≤ Int.fract x then (1:ℝ) else 0) unitMeasure :=
    Integrable.piecewise measurableSet_Iic (integrable_const (1:ℝ)).integrableOn (integrable_const (0:ℝ)).integrableOn
  convert! (integrable_const (⌊x⌋ : ℝ)).add h using 1
  ext u
  simp only [Pi.add_apply, binIndex, Int.cast_add]
  split_ifs <;> simp

private theorem integral_index (x : ℝ) : ∫ u, (binIndex u x : ℝ) ∂unitMeasure = x := by
  let A := Set.Ioc (0 : ℝ) (Int.fract x)
  have hA : MeasurableSet A := measurableSet_Ioc
  haveI : IsFiniteMeasure unitMeasure := by
    constructor
    simp [Measure.restrict_apply, Real.volume_Ioc]
  have sub : A ⊆ unitI := Set.Ioc_subset_Ioc_right (Int.fract_lt_one x).le
  have ident : (fun u => (binIndex u x : ℝ)) =ᵐ[unitMeasure]
      fun u => (⌊x⌋:ℝ) + A.indicator (fun _ => (1:ℝ)) u := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with u hu
    have hu₀ : 0 < u := hu.1
    simp only [binIndex, Int.cast_add, A, Set.indicator, Set.mem_Ioc, hu₀, true_and]
    split_ifs <;> simp
  rw [integral_congr_ae ident, integral_add (integrable_const _) ((integrable_const 1).indicator hA),
    integral_const, integral_indicator hA, setIntegral_const]
  simp [Measure.real, Measure.restrict_apply, hA, Real.volume_Ioc,
    inter_eq_left.mpr sub, A, Int.fract_nonneg, Int.floor_add_fract]

private def miss (x y u : ℝ) : ℝ := if binIndex u x = binIndex u y then 0 else 1

private theorem miss_integrable (x y : ℝ) : Integrable (miss x y) unitMeasure := by
  classical
  haveI : IsFiniteMeasure unitMeasure := by
    constructor
    simp [Measure.restrict_apply, Real.volume_Ioc]
  have mi (x : ℝ) : Measurable (fun u => binIndex u x) :=
    measurable_const.add (measurable_const.ite measurableSet_Iic measurable_const)
  let A := {u : ℝ | binIndex u x = binIndex u y}
  have hA : MeasurableSet A := measurableSet_eq_fun (mi x) (mi y)
  have h := Integrable.piecewise hA (integrable_const (μ:=unitMeasure) (0:ℝ)).integrableOn
    (integrable_const (1:ℝ)).integrableOn
  apply h.congr (Filter.Eventually.of_forall fun u => ?_)
  by_cases e : binIndex u x = binIndex u y <;> simp [miss, A, e, Set.piecewise]

private theorem miss_mean_le {x y : ℝ} : ∫ u, miss x y u ∂unitMeasure ≤ min |x-y| 1 := by
  have one : (∫ _u, (1:ℝ) ∂unitMeasure) = 1 := by
    simp [Measure.real, Measure.restrict_apply, Real.volume_Ioc]
  have ordered (x y : ℝ) (h : x ≤ y) : ∫ u, miss x y u ∂unitMeasure ≤ y-x := by
    have point (u : ℝ) : miss x y u ≤ (binIndex u y : ℝ) - (binIndex u x : ℝ) := by
      have mono := index_mono u h
      unfold miss
      split_ifs with eq
      · rw [eq, sub_self]
      · exact_mod_cast (by omega : 1 ≤ binIndex u y - binIndex u x)
    have bound := integral_mono (miss_integrable x y) ((index_integrable y).sub (index_integrable x)) point
    simp only [Pi.sub_apply] at bound
    rwa [integral_sub (index_integrable y) (index_integrable x), integral_index, integral_index] at bound
  refine le_min ?_ ((integral_mono (miss_integrable x y) (integrable_const 1) (fun _ => by unfold miss; split_ifs <;> norm_num)).trans_eq one)
  rcases le_total x y with h|h
  · simpa only [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] using ordered x y h
  · have flip : miss x y = miss y x := by funext u; simp [miss, eq_comm]
    simpa only [flip, abs_of_nonneg (sub_nonneg.mpr h)] using ordered y x h

/-- The common offset cuts pairs of positive weight with total probability
at most their mean clipped distance, without a discretization error. -/
theorem exists_bin_offset {I : Type*} [Fintype I] (w x y : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ u ∈ Set.Ioc (0 : ℝ) 1,
      (∑ i, w i * (if binIndex u (x i) = binIndex u (y i) then 0 else 1)) ≤
        ∑ i, w i * min |x i-y i| 1 := by
  let f := fun u => ∑ i, w i * miss (x i) (y i) u
  have hi (i : I) : Integrable (fun u => w i * miss (x i) (y i) u) unitMeasure :=
    (miss_integrable _ _).const_mul _
  have vol : volume unitI = 1 := by simp [Real.volume_Ioc]
  obtain ⟨u, hu, h⟩ := exists_le_setAverage (μ:=volume) (s:=unitI) (f:=f)
    (by simp [vol]) (by simp [vol]) (integrable_finsetSum _ (fun i _ => hi i))
  refine ⟨u, hu, h.trans ?_⟩
  rw [average_eq, Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter, vol]
  simp only [ENNReal.toReal_one, inv_one, one_smul, f, integral_finsetSum _ (fun i _ => hi i),
    integral_const_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left miss_mean_le (hw i)

end Nonadditivity.SMFiniteBin

end
end

section

/- CapacityGap.Tilt -/
namespace Nonadditivity.Tilt

open Finset

/-- Finite relative-entropy change of measure (strictly positive laws). -/
theorem changeOfMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    (μ ν F : ι → ℝ) (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i)
    (hF : ∀ i, 0 < F i) (h1 : ∑ i, μ i = 1) :
    ∑ i, μ i * Real.log (F i) ≤
      (∑ i, μ i * Real.log (μ i / ν i)) + Real.log (∑ i, ν i * F i) := by
  classical
  let Z := ∑ i, ν i * F i
  have hZ : 0 < Z := Finset.sum_pos (fun i _ => mul_pos (hν i) (hF i)) Finset.univ_nonempty
  have each (i : ι) : μ i * Real.log (F i) ≤
      μ i * Real.log (μ i / ν i) + μ i * Real.log Z + (ν i * F i)/Z - μ i := by
    have hp := Real.log_le_sub_one_of_pos
      (div_pos (mul_pos (hν i) (hF i)) (mul_pos (hμ i) hZ))
    rw [Real.log_div (mul_pos (hν i) (hF i)).ne' (mul_pos (hμ i) hZ).ne',
        Real.log_mul (hν i).ne' (hF i).ne', Real.log_mul (hμ i).ne' hZ.ne'] at hp
    have hp' := mul_le_mul_of_nonneg_left hp (hμ i).le
    have cancel : μ i * ((ν i * F i)/(μ i * Z)) = (ν i * F i)/Z := by
      field_simp [(hμ i).ne', hZ.ne']
    simp only [mul_sub, cancel, mul_one] at hp'
    rw [Real.log_div (hμ i).ne' (hν i).ne']
    linarith only [hp']
  have sumle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_div, h1, one_mul] at sumle
  change _ ≤ _ + _ + Z / Z - 1 at sumle
  rw [div_self hZ.ne', add_sub_cancel_right] at sumle
  exact sumle

/-- With independent retention, a fixed Weyl label survives with probability
\(w^{|\mathrm{supp}|}\). The identity itself is a polynomial identity. -/
theorem supportSurvival {m : ℕ} (w : ℝ) (S : Finset (Fin m)) :
    (∑ b : Fin m → Bool, (∏ i, if b i then w else 1-w) *
      (if ∀ j ∈ S, b j = true then (1 : ℝ) else 0)) = w ^ S.card := by
  classical
  let g (i : Fin m) (bit : Bool) : ℝ :=
    (if bit then w else 1-w) * (if i ∈ S then (if bit then 1 else 0) else 1)
  have form (b : Fin m → Bool) :
      (∏ i, g i (b i)) = (∏ i, if b i then w else 1-w) *
        (if ∀ j ∈ S, b j = true then (1 : ℝ) else 0) := by
    unfold g
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases h : ∀ j ∈ S, b j = true
    · rw [if_pos h]
      exact Finset.prod_eq_one (by intro i _; by_cases hi : i ∈ S <;> simp [hi, h])
    · rw [if_neg h]
      push Not at h
      obtain ⟨j, hj, hb⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hb])
  simp_rw [← form]
  rw [← Fintype.prod_sum]
  have row (i : Fin m) : (∑ bit, g i bit) = if i ∈ S then w else 1 := by
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S <;> simp [g, hi]
  simp_rw [row]
  simp

/-- The change from masks to weight moments used in the all-length converse. -/
theorem averagedMaskedScore {m : ℕ} {V : Type*} [Fintype V]
    (w : ℝ) (support : V → Finset (Fin m)) (a : V → ℝ) :
    (∑ b : Fin m → Bool, (∏ i, if b i then w else 1-w) *
      (∑ v, (if ∀ i ∈ support v, b i = true then (1:ℝ) else 0) * a v)) =
    ∑ v, w ^ (support v).card * a v := by
  classical
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_mul, supportSurvival]

/-- The probability of a mask under independent retention. -/
noncomputable def maskMass {m : ℕ} (q : ℝ) (b : Fin m → Bool) : ℝ :=
  ∏ i, if b i then q else 1-q

private theorem mass_pos {m : ℕ} {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (b : Fin m → Bool) : 0 < maskMass q b :=
  Finset.prod_pos (fun i _ => by cases b i <;> simp [hq, sub_pos.mpr hq'])

private theorem mass_sum {m : ℕ} (q : ℝ) : ∑ b : Fin m → Bool, maskMass q b = 1 := by
  simpa [maskMass] using supportSurvival q (∅ : Finset (Fin m))

private theorem mass_at {m : ℕ} (q : ℝ) (i : Fin m) :
    (∑ b : Fin m → Bool, maskMass q b * (if b i then (1:ℝ) else 0)) = q := by
  simpa [maskMass] using supportSurvival q ({i} : Finset (Fin m))

/-- The relative entropy of two product mask laws is the number of sites
times the binary relative entropy. -/
theorem maskRelativeEntropy {m : ℕ} {v w : ℝ} (hv : 0 < v) (hv' : v < 1)
    (hw : 0 < w) (hw' : w < 1) :
    (∑ b : Fin m → Bool, maskMass v b * Real.log (maskMass v b / maskMass w b)) =
      (m:ℝ) * (v * Real.log (v/w) + (1-v) * Real.log ((1-v)/(1-w))) := by
  let a := Real.log (v/w)
  let c := Real.log ((1-v)/(1-w))
  have split (b : Fin m → Bool) : Real.log (maskMass v b / maskMass w b) =
      ∑ i, ((if b i then (1:ℝ) else 0) * (a-c) + c) := by
    unfold maskMass
    rw [← Finset.prod_div_distrib, Real.log_prod]
    · apply Finset.sum_congr rfl
      intro i _
      cases b i <;> simp [a, c]
    · intro i _
      cases b i <;> simp [hv.ne', hw.ne', (sub_pos.mpr hv').ne', (sub_pos.mpr hw').ne']
  simp_rw [split, Finset.mul_sum]
  rw [Finset.sum_comm]
  have fixed (i : Fin m) :
      (∑ b : Fin m → Bool, maskMass v b * ((if b i then (1:ℝ) else 0) * (a-c) + c)) =
        v * a + (1-v) * c := by
    simp_rw [mul_add, ← mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, mass_at, mass_sum]
    ring
  simp_rw [fixed]
  simp [a, c, mul_add]

/-- Bounding a radial Weyl moment bounds the mask-averaged entropy deficit.
The caller supplies the pointwise entropy-versus-purity bound. -/
theorem entropyDeficitFromMoment {m : ℕ} {V : Type*} [Fintype V]
    (support : V → Finset (Fin m)) (a : V → ℝ) (f : (Fin m → Bool) → ℝ)
    {v w R : ℝ} (hv : 0 < v) (hv' : v < 1) (hw : 0 < w) (hw' : w < 1)
    (hpos : ∀ b : Fin m → Bool, 0 < ∑ x,
      (if ∀ i ∈ support x, b i = true then (1:ℝ) else 0) * a x)
    (hdef : ∀ b : Fin m → Bool, f b ≤ Real.log (∑ x,
      (if ∀ i ∈ support x, b i = true then (1:ℝ) else 0) * a x))
    (hmoment : (∑ x, w ^ (support x).card * a x) ≤ Real.exp R) :
    (∑ b : Fin m → Bool, maskMass v b * f b) ≤
      (m:ℝ) * (v * Real.log (v/w) + (1-v) * Real.log ((1-v)/(1-w))) + R := by
  let F (b : Fin m → Bool) := ∑ x, (if ∀ i ∈ support x, b i = true then (1:ℝ) else 0) * a x
  have bound := changeOfMeasure (maskMass v) (maskMass w) F (mass_pos hv hv')
    (mass_pos hw hw') hpos (mass_sum v)
  rw [maskRelativeEntropy hv hv' hw hw'] at bound
  have heq : (∑ b : Fin m → Bool, maskMass w b * F b) = ∑ x, w ^ (support x).card * a x :=
    averagedMaskedScore w support a
  have hZ : 0 < ∑ b : Fin m → Bool, maskMass w b * F b :=
    Finset.sum_pos (fun b _ => mul_pos (mass_pos hw hw' b) (hpos b)) Finset.univ_nonempty
  have hlog := Real.log_le_log hZ (heq.le.trans hmoment)
  rw [Real.log_exp] at hlog
  exact (Finset.sum_le_sum (s := Finset.univ) (fun b _ =>
    mul_le_mul_of_nonneg_left (hdef b) (mass_pos hv hv' b).le)).trans
    (bound.trans (add_le_add_right hlog _))

end Nonadditivity.Tilt

end

section

/- CapacityGap.SMFiniteOmittedLaw -/
noncomputable section
namespace Nonadditivity.SMFiniteBin

/-- Sampling a Bernoulli mask and a uniform coordinate, conditional on that
coordinate being omitted. Retained pairs have zero probability. -/
def omittedWeight {m : ℕ} (l : ℝ) (j : (Fin m → Bool) × Fin m) : ℝ :=
  (if j.1 j.2 then 0 else Tilt.maskMass l j.1) / ((m:ℝ)*(1-l))

end Nonadditivity.SMFiniteBin

end
end

section

/- CapacityGap.SMFiniteTiltDefs -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt

/-- Contribution of one omitted coordinate to the tilted purity, in bits. -/
def gain (p η c g : ℝ) : ℝ :=
  Real.logb 2 (1-η) + (g/p)*Real.logb 2 ((1-η+η*p*c)/(1-η))

end Nonadditivity.SMFiniteTilt

end
end


