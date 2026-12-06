-- Prove2me | Definitions.hex_1a.hex_3b.Def_RNotes_PartI_Chapter15_Entry_15_9_1_EvenEta
-- name    : RNotes_PartI_Chapter15_Entry_15_9_1_EvenEta
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:38:53.569458+00:00
-- url     : https://prove2.me/theorems/1a3b1103-19ad-58c6-8553-cce1a0a434ba
-- title:
--   Lost Notebook formalization support module PartI.Chapter15.Entry_15_9_1_EvenEta
-- statement:
--   Support module `RNotes.PartI.Chapter15.Entry_15_9_1_EvenEta` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 47 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter15.Entry_15_9_1_EvenEta of the rnote repository at 10f18208.

import Definitions.hex_0a.hex_4e.Def_RNotes_PartIII_Chapter06_EtaQuotientModularity
import Definitions.hex_12.hex_63.Def_RNotes_PartIII_Chapter06_EtaSTTransform

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
The specialized multiplier for the two level-35 weight-two forms.
The residue characters use only finite kernel checks.
No call to etaQuotient_slash_invariant is made.

The character of eta^2 is the product of a character modulo 3 and
one modulo 4. Both finite homomorphism checks are kernel computations.
The dilation matrices at level 35 conjugate the residue matrix by
diag(d,1), for d = 1,5,7,35, and d^2 = 1 mod 12.
-/

namespace RNotes.PartI.Chapter15.Entry1591EvenEta

open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open RNotes.PartIII.Chapter06.EtaQuotientModularity
open scoped MatrixGroups ModularForm BigOperators

def c3raw (a b c d : ZMod 3) : ZMod 3 :=
  if c = 0 then a*b else c*(a+d)

def c4raw (a b c d : ZMod 4) : ZMod 4 :=
  if c = 1 ∨ c = 3 then
    c*(a+d)+(if c=3 then 2 else 0)+1
  else a*(b-c)+(if a=3 then 2 else 0)

def c3 (g : SL(2, ZMod 3)) : ZMod 3 :=
  c3raw (g 0 0) (g 0 1) (g 1 0) (g 1 1)

def c4 (g : SL(2, ZMod 4)) : ZMod 4 :=
  c4raw (g 0 0) (g 0 1) (g 1 0) (g 1 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_mul : ∀ g h : SL(2,ZMod 3), c3 (g*h) = c3 g+c3 h := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_mul : ∀ g h : SL(2,ZMod 4), c4 (g*h) = c4 g+c4 h := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_scale : ∀ (g : SL(2,ZMod 3)) (u : ZMod 3), u*u=1 →
    c3raw (g 0 0) (u*g 0 1) (u*g 1 0) (g 1 1) = u*c3 g := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_scale : ∀ (g : SL(2,ZMod 4)) (u : ZMod 4), u*u=1 →
    c4raw (g 0 0) (u*g 0 1) (u*g 1 0) (g 1 1) = u*c4 g := by
  decide +kernel

def red3 : SL(2,ℤ) →* SL(2,ZMod 3) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3))

def red4 : SL(2,ℤ) →* SL(2,ZMod 4) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 4))

def e3 (g : SL(2,ℤ)) : ZMod 3 := c3 (red3 g)
def e4 (g : SL(2,ℤ)) : ZMod 4 := c4 (red4 g)

theorem e3_mul (g h : SL(2,ℤ)) : e3 (g*h) = e3 g+e3 h := by
  unfold e3
  rw [map_mul,c3_mul]

theorem e4_mul (g h : SL(2,ℤ)) : e4 (g*h) = e4 g+e4 h := by
  unfold e4
  rw [map_mul,c4_mul]

noncomputable def z3 : ℂ := Complex.exp (2*(Real.pi : ℂ)*Complex.I/3)
noncomputable def z4 : ℂ := -Complex.I

theorem z3_cube : z3^3=1 := by
  unfold z3
  rw [← Complex.exp_nat_mul]
  rw [show ((3 : ℕ) : ℂ)*(2*(Real.pi : ℂ)*Complex.I/3) =
    2*(Real.pi : ℂ)*Complex.I by norm_num <;> ring]
  exact Complex.exp_two_pi_mul_I

theorem z4_fourth : z4^4=1 := by
  unfold z4
  calc
    (-Complex.I)^4 = (Complex.I*Complex.I)*(Complex.I*Complex.I) := by ring
    _ = 1 := by rw [Complex.I_mul_I]; norm_num

/-- Exponentiating a residue by a root of the corresponding order. -/
noncomputable def phase {n : ℕ} (z : ℂ) (a : ZMod n) : ℂ := z^a.val

private theorem phase_add {n : ℕ} [NeZero n] {z : ℂ} (hz : z^n=1)
    (a b : ZMod n) : phase z (a+b) = phase z a*phase z b := by
  unfold phase
  rw [ZMod.val_add, ← pow_add]
  calc
    z^((a.val+b.val)%n) =
        z^((a.val+b.val)%n+n*((a.val+b.val)/n)) := by
      rw [pow_add,pow_mul,hz,one_pow,mul_one]
    _ = z^(a.val+b.val) := by rw [Nat.mod_add_div]

private theorem phase_nat_mul {n : ℕ} [NeZero n] {z : ℂ} (hz : z^n=1)
    (m : ℕ) (a : ZMod n) : phase z ((m : ZMod n)*a) = (phase z a)^m := by
  induction m with
  | zero => simp [phase]
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,phase_add hz,ih,pow_succ]

noncomputable def chi (g : SL(2,ℤ)) : ℂ :=
  phase z3 (e3 g)*phase z4 (e4 g)

theorem chi_mul (g h : SL(2,ℤ)) : chi (g*h) = chi g*chi h := by
  unfold chi
  rw [e3_mul,e4_mul,phase_add z3_cube,phase_add z4_fourth]
  ring

theorem chi_one : chi 1=1 := by
  have h3 : e3 1=0 := by decide
  have h4 : e4 1=0 := by decide
  simp [chi,h3,h4,phase]

theorem chi_S : chi ModularGroup.S = -Complex.I := by
  have h3 : e3 ModularGroup.S=0 := by decide
  have h4 : e4 ModularGroup.S=1 := by decide
  unfold chi
  rw [h3,h4]
  change z3^0*z4^1 = -Complex.I
  simp only [pow_zero,pow_one,one_mul,z4]

theorem chi_T : chi ModularGroup.T =
    Complex.exp ((Real.pi : ℂ)*Complex.I/6) := by
  have h3 : e3 ModularGroup.T=1 := by decide
  have h4 : e4 ModularGroup.T=1 := by decide
  unfold chi
  rw [h3,h4]
  change z3^1*z4^1 = _
  rw [pow_one,pow_one,z3,z4,← Complex.exp_neg_pi_div_two_mul_I,
    ← Complex.exp_add]
  congr 1
  ring

theorem chi_pow12 (g : SL(2,ℤ)) : chi g^12=1 := by
  have h3 : (z3^(e3 g).val)^12=1 := by
    calc
      _ = (z3^3)^(4*(e3 g).val) := by
        simp only [← pow_mul]
        congr 1 <;> ring
      _ = 1 := by rw [z3_cube,one_pow]
  have h4 : (z4^(e4 g).val)^12=1 := by
    calc
      _ = (z4^4)^(3*(e4 g).val) := by
        simp only [← pow_mul]
        congr 1 <;> ring
      _ = 1 := by rw [z4_fourth,one_pow]
  unfold chi phase
  rw [mul_pow,h3,h4,mul_one]

noncomputable def etaSq (τ : ℍ) : ℂ := ModularForm.eta (τ : ℂ)^2

private theorem etaSq_S : (etaSq ∣[(1 : ℤ)] ModularGroup.S) =
    chi ModularGroup.S • etaSq := by
  ext τ
  rw [ModularForm.SL_slash_apply,ModularGroup.denom_S,chi_S]
  have h := RNotes.PartIII.Chapter06.EtaSTTransform.eta_S τ.2
  change ModularForm.eta (-1/(τ : ℂ)) =
    RNotes.PartIII.Chapter06.EtaSPhase.sFactor (τ : ℂ) *
      ModularForm.eta (τ : ℂ) at h
  have hm : ((ModularGroup.S • τ : ℍ) : ℂ) = -1/(τ : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [ModularGroup.S,neg_div]
  simp only [etaSq,Pi.smul_apply,smul_eq_mul,hm,h,mul_pow,
    RNotes.PartIII.Chapter06.EtaSPhase.sFactor_sq]
  rw [_root_.zpow_neg,_root_.zpow_one]
  have hn : (τ : ℂ) ≠ 0 := by
    intro hn
    have hi := congrArg Complex.im hn
    simp at hi
    exact τ.im_pos.ne' hi
  field_simp [hn] <;> ring

private theorem etaSq_T : (etaSq ∣[(1 : ℤ)] ModularGroup.T) =
    chi ModularGroup.T • etaSq := by
  ext τ
  rw [ModularForm.SL_slash_apply,chi_T]
  have hm : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ)+1 := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [ModularGroup.T]
  have hd : UpperHalfPlane.denom (ModularGroup.T : GL (Fin 2) ℝ) τ=1 := by
    rw [ModularGroup.denom_apply]
    simp [ModularGroup.T]
  have hp : Complex.exp ((Real.pi : ℂ)*Complex.I/12)^2 =
      Complex.exp ((Real.pi : ℂ)*Complex.I/6) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    norm_num <;> ring
  simp only [etaSq,Pi.smul_apply,smul_eq_mul,hm,hd,_root_.one_zpow,mul_one,
    RNotes.PartIII.Chapter06.EtaSTTransform.eta_T,mul_pow,hp]

theorem etaSq_slash (g : SL(2,ℤ)) :
    (etaSq ∣[(1 : ℤ)] g) = chi g • etaSq := by
  have hg : g ∈ Subgroup.closure ({ModularGroup.S,ModularGroup.T} : Set SL(2,ℤ)) := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hg using Subgroup.closure_induction with
  | one => simp [chi_one]
  | mem x hx =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact etaSq_S
    · exact etaSq_T
  | mul x y _ _ hx hy =>
    rw [SlashAction.slash_mul,hx,ModularForm.SL_smul_slash,hy,chi_mul,smul_smul]
  | inv x _ hx =>
    have h := congrArg (fun f : ℍ → ℂ => f ∣[(1 : ℤ)] x⁻¹) hx
    rw [← SlashAction.slash_mul,mul_inv_cancel,SlashAction.slash_one,
      ModularForm.SL_smul_slash] at h
    have hc : chi x⁻¹*chi x=1 := by
      rw [← chi_mul,inv_mul_cancel,chi_one]
    calc
      etaSq ∣[(1 : ℤ)] x⁻¹ =
        (chi x⁻¹*chi x) • (etaSq ∣[(1 : ℤ)] x⁻¹) := by rw [hc,one_smul]
      _ = chi x⁻¹ • etaSq := by rw [← smul_smul,← h]

theorem etaSq_transform (g : SL(2,ℤ)) (τ : ℍ) :
    ModularForm.eta ((g • τ : ℍ) : ℂ)^2 =
      chi g * (((g 1 0 : ℤ) : ℂ)*(τ : ℂ)+((g 1 1 : ℤ) : ℂ)) *
        ModularForm.eta (τ : ℂ)^2 := by
  have h := congrFun (etaSq_slash g) τ
  rw [ModularForm.SL_slash_apply] at h
  have hn := UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) τ
  change etaSq (g • τ) * (UpperHalfPlane.denom (g : GL (Fin 2) ℝ) τ)^(-(1 : ℤ)) =
    chi g * etaSq τ at h
  rw [_root_.zpow_neg,_root_.zpow_one] at h
  have h' := (div_eq_iff hn).mp
    (show etaSq (g • τ) / UpperHalfPlane.denom (g : GL (Fin 2) ℝ) τ =
        chi g*etaSq τ by simpa only [div_eq_mul_inv] using h)
  rw [ModularGroup.denom_apply] at h'
  unfold etaSq at h'
  linear_combination h'

/-! Dilation by a divisor of 35. -/

def scaled (g : SL(2,ℤ)) (d : ℕ) (m : ℤ)
    (hm : g 1 0 = (d : ℤ)*m) : SL(2,ℤ) :=
  ⟨!![g 0 0,(d : ℤ)*g 0 1;m,g 1 1],by
    have h := g.property
    rw [Matrix.det_fin_two] at h
    rw [Matrix.det_fin_two_of]
    change g 0 0*g 1 1-((d : ℤ)*g 0 1)*m=1
    rw [hm] at h
    linear_combination h⟩

private theorem scaled_e3 (g : SL(2,ℤ)) (d : ℕ) (m : ℤ)
    (hm : g 1 0 = (d : ℤ)*m) (hd : (d : ZMod 3)*(d : ZMod 3)=1) :
    e3 (scaled g d m hm)=(d : ZMod 3)*e3 g := by
  have h := c3_scale (red3 g) (d : ZMod 3) hd
  have hc : (m : ZMod 3) = (d : ZMod 3)*(g 1 0 : ZMod 3) := by
    rw [hm,Int.cast_mul,Int.cast_natCast,← mul_assoc,hd,one_mul]
  change c3raw (g 0 0 : ZMod 3) (((d : ℤ)*g 0 1 : ℤ) : ZMod 3)
    (m : ZMod 3) (g 1 1 : ZMod 3) = (d : ZMod 3)*c3 (red3 g)
  rw [Int.cast_mul,Int.cast_natCast,hc]
  exact h

private theorem scaled_e4 (g : SL(2,ℤ)) (d : ℕ) (m : ℤ)
    (hm : g 1 0 = (d : ℤ)*m) (hd : (d : ZMod 4)*(d : ZMod 4)=1) :
    e4 (scaled g d m hm)=(d : ZMod 4)*e4 g := by
  have h := c4_scale (red4 g) (d : ZMod 4) hd
  have hc : (m : ZMod 4) = (d : ZMod 4)*(g 1 0 : ZMod 4) := by
    rw [hm,Int.cast_mul,Int.cast_natCast,← mul_assoc,hd,one_mul]
  change c4raw (g 0 0 : ZMod 4) (((d : ℤ)*g 0 1 : ℤ) : ZMod 4)
    (m : ZMod 4) (g 1 1 : ZMod 4) = (d : ZMod 4)*c4 (red4 g)
  rw [Int.cast_mul,Int.cast_natCast,hc]
  exact h

private theorem chi_scaled (g : SL(2,ℤ)) (d : ℕ) (m : ℤ)
    (hm : g 1 0 = (d : ℤ)*m)
    (hd3 : (d : ZMod 3)*(d : ZMod 3)=1)
    (hd4 : (d : ZMod 4)*(d : ZMod 4)=1) :
    chi (scaled g d m hm) = chi g^d := by
  unfold chi
  rw [scaled_e3 g d m hm hd3,scaled_e4 g d m hm hd4,
    phase_nat_mul z3_cube,phase_nat_mul z4_fourth,mul_pow]

noncomputable def dilate (d : ℕ) (hd : 0 < d) (τ : ℍ) : ℍ :=
  ⟨(d : ℂ)*(τ : ℂ),by
    simpa [Complex.mul_im] using mul_pos (show 0 < (d : ℝ) by exact_mod_cast hd) τ.im_pos⟩

private theorem etaSq_dilate (g : SL(2,ℤ)) (τ : ℍ) (d : ℕ)
    (hd : 0 < d) (hmul : (d : ℤ) ∣ g 1 0)
    (hd3 : (d : ZMod 3)*(d : ZMod 3)=1)
    (hd4 : (d : ZMod 4)*(d : ZMod 4)=1) :
    ModularForm.eta ((d : ℂ)*((g • τ : ℍ) : ℂ))^2 =
      chi g^d * (((g 1 0 : ℤ) : ℂ)*(τ : ℂ)+((g 1 1 : ℤ) : ℂ)) *
        ModularForm.eta ((d : ℂ)*(τ : ℂ))^2 := by
  obtain ⟨m,hm⟩ := hmul
  have hmc : (g 1 0 : ℂ) = (d : ℂ)*(m : ℂ) := by exact_mod_cast hm
  let gd := scaled g d m hm
  let τd := dilate d hd τ
  have h := etaSq_transform gd τd
  have hs : chi gd = chi g^d := chi_scaled g d m hm hd3 hd4
  have hmob : ((gd • τd : ℍ) : ℂ) = (d : ℂ)*((g • τ : ℍ) : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply,
      UpperHalfPlane.coe_specialLinearGroup_apply]
    change (((g 0 0 : ℤ) : ℂ)*((d : ℂ)*(τ : ℂ))+
      (((d : ℤ)*g 0 1 : ℤ) : ℂ)) /
      ((m : ℂ)*((d : ℂ)*(τ : ℂ))+ (g 1 1 : ℂ)) =
      (d : ℂ)*(((g 0 0 : ℂ)*(τ : ℂ)+(g 0 1 : ℂ))/
      ((g 1 0 : ℂ)*(τ : ℂ)+(g 1 1 : ℂ)))
    push_cast
    rw [hmc,show (m : ℂ)*((d : ℂ)*(τ : ℂ)) =
      (d : ℂ)*(m : ℂ)*(τ : ℂ) by ring]
    rw [← mul_div_assoc]
    congr 1
    ring
  rw [hmob,hs] at h
  change ModularForm.eta ((d : ℂ)*((g • τ : ℍ) : ℂ))^2 =
    chi g^d * ((m : ℂ)*((d : ℂ)*(τ : ℂ))+(g 1 1 : ℂ)) *
      ModularForm.eta ((d : ℂ)*(τ : ℂ))^2 at h
  rw [h,hmc]
  ring

private theorem gamma35_dvd (g : SL(2,ℤ)) (hg : g ∈ CongruenceSubgroup.Gamma0 35) :
    (35 : ℤ) ∣ g 1 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd (g 1 0) 35).1
    (CongruenceSubgroup.Gamma0_mem.1 hg)

noncomputable def evenMonomial (a b c d : ℕ) (τ : ℍ) : ℂ :=
  ModularForm.eta (τ : ℂ)^(2*a) *
  ModularForm.eta (5*(τ : ℂ))^(2*b) *
  ModularForm.eta (7*(τ : ℂ))^(2*c) *
  ModularForm.eta (35*(τ : ℂ))^(2*d)

theorem evenMonomial_transform (a b c d : ℕ)
    (hw : a+b+c+d=2) (hc : 12 ∣ a+5*b+7*c+35*d)
    (g : SL(2,ℤ)) (hg : g ∈ CongruenceSubgroup.Gamma0 35) (τ : ℍ) :
    evenMonomial a b c d (g • τ) =
      (((g 1 0 : ℤ) : ℂ)*(τ : ℂ)+((g 1 1 : ℤ) : ℂ))^2 *
        evenMonomial a b c d τ := by
  have h35 := gamma35_dvd g hg
  have h1 := etaSq_dilate g τ 1 (by decide) (one_dvd _) (by decide) (by decide)
  have h5 := etaSq_dilate g τ 5 (by decide)
    (dvd_trans (by decide : (5 : ℤ) ∣ 35) h35) (by decide) (by decide)
  have h7 := etaSq_dilate g τ 7 (by decide)
    (dvd_trans (by decide : (7 : ℤ) ∣ 35) h35) (by decide) (by decide)
  have h35' := etaSq_dilate g τ 35 (by decide) h35 (by decide) (by decide)
  simp only [Nat.cast_one,one_mul,pow_one] at h1
  simp only [Nat.cast_ofNat] at h5 h7 h35'
  have hphase : chi g^(a+5*b+7*c+35*d)=1 := by
    obtain ⟨k,hk⟩ := hc
    rw [hk,pow_mul,chi_pow12,one_pow]
  simp only [evenMonomial,pow_mul]
  -- Use the same action normal form in the goal and in the dilation identities.
  simp only [ModularGroup.sl_moeb] at h1 h5 h7 h35' ⊢
  rw [h1,h5,h7,h35']
  let J : ℂ := (g 1 0 : ℂ)*(τ : ℂ)+(g 1 1 : ℂ)
  let A : ℂ := ModularForm.eta (τ : ℂ)^2
  let B : ℂ := ModularForm.eta (5*(τ : ℂ))^2
  let C : ℂ := ModularForm.eta (7*(τ : ℂ))^2
  let D : ℂ := ModularForm.eta (35*(τ : ℂ))^2
  change (chi g*J*A)^a*(chi g^5*J*B)^b*(chi g^7*J*C)^c*
    (chi g^35*J*D)^d = J^2*(A^a*B^b*C^c*D^d)
  calc
    _ = (chi g^(a+5*b+7*c+35*d))*(J^(a+b+c+d))*
      (A^a*B^b*C^c*D^d) := by
      simp only [pow_add,pow_mul,mul_pow]
      ring
    _ = _ := by rw [hphase,hw,one_mul]

def er (a b c d : ℕ) (n : ℕ) : ℤ :=
  if n=1 then (2*a : ℕ) else if n=5 then (2*b : ℕ) else
  if n=7 then (2*c : ℕ) else if n=35 then (2*d : ℕ) else 0

private theorem divs35 : (35 : ℕ).divisors={1,5,7,35} := by
  ext n
  by_cases hn : n ≤ 35
  · interval_cases n <;> norm_num [Nat.mem_divisors]
  · have hx : n ∉ (35 : ℕ).divisors := fun h => hn (Nat.divisor_le h)
    simp only [hx,Finset.mem_insert,Finset.mem_singleton,false_iff]
    omega

private theorem er_weight (a b c d : ℕ) (hw : a+b+c+d=2) :
    etaQuotientWeight 35 (er a b c d) = (2 : ℚ) := by
  have hwi : (a : ℚ)+b+c+d=2 := by exact_mod_cast hw
  norm_num [etaQuotientWeight,divs35,er,Finset.sum_insert]
  linarith

private theorem er_value (a b c d : ℕ) (τ : ℍ) :
    etaQuotientH 35 (er a b c d) τ = evenMonomial a b c d τ := by
  unfold etaQuotientH etaQuotient evenMonomial
  rw [divs35]
  have hp (x : ℂ) (n : ℕ) : x^((2 : ℤ)*(n : ℤ))=x^(2*n) := by
    have hn : ((2*n : ℕ) : ℤ) = 2*(n : ℤ) := by push_cast <;> rfl
    rw [← hn,_root_.zpow_natCast]
  norm_num [er,Finset.prod_insert,_root_.zpow_natCast] <;>
    simp only [hp,mul_assoc]

/-- Actual bundled weight-two form, using the already proved cusp bound
and the specialized even multiplier above, not the general criterion. -/
noncomputable def evenModularForm (a b c d : ℕ)
    (hw : a+b+c+d=2) (hc : 12 ∣ a+5*b+7*c+35*d) :
    ModularForm (Gamma0Real 35) 2 :=
  { toSlashInvariantForm :=
      { toFun := etaQuotientH 35 (er a b c d)
        slash_action_eq' := by
          intro g hg
          rcases hg with ⟨γ,hγ,rfl⟩
          ext τ
          change ((etaQuotientH 35 (er a b c d)) ∣[(2 : ℤ)] γ) τ =
            etaQuotientH 35 (er a b c d) τ
          apply (ModularForm.slash_action_eq'_iff _ _ γ τ).2
          rw [er_value,er_value,evenMonomial_transform a b c d hw hc γ hγ τ]
          norm_num [zpow_natCast] }
    holo' := etaQuotient_holo _ _
    bdd_at_cusps' := fun h =>
      etaQuotient_bdd_at_cusps 35 (er a b c d) 2 (by decide)
        (by simpa using er_weight a b c d hw)
        (fun n hn => etaQuotientCuspOrder_nonneg_of_nonneg 35 n _
          (fun e he => by unfold er; split_ifs <;> positivity)) h }

theorem evenModularForm_apply (a b c d : ℕ) (hw : a+b+c+d=2)
    (hc : 12 ∣ a+5*b+7*c+35*d) (τ : ℍ) :
    evenModularForm a b c d hw hc τ = evenMonomial a b c d τ :=
  er_value a b c d τ

end RNotes.PartI.Chapter15.Entry1591EvenEta


