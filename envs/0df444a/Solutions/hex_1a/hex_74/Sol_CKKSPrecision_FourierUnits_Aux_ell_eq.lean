-- Prove2me | solution 1 for CKKSPrecision.FourierUnits.Aux.ell_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:26:26.637803+00:00
-- url     : https://prove2.me/submissions/fc0a8eb6-423d-4a44-94f7-6330821a4bfa

import Definitions.hex_45.hex_3d.Def_CKKSPrecision_FourierUnits_fourier_construction
set_option autoImplicit false
open CKKSPrecision.FourierUnits

theorem powerAut_zeta_ell (m : ℕ+) (a : ℕ) (h : Nat.Coprime a (m : ℕ)) :
    powerAut m a (zeta m) = zeta m ^ a := by
  unfold powerAut
  rw [dif_pos h]
  set σ := (IsCyclotomicExtension.autEquivPow (K m)
      (Polynomial.cyclotomic.irreducible_rat m.pos)).symm (ZMod.unitOfCoprime a h)
  have hσ : IsCyclotomicExtension.autEquivPow (K m)
      (Polynomial.cyclotomic.irreducible_rat m.pos) σ = ZMod.unitOfCoprime a h := MulEquiv.apply_symm_apply _ _
  have hs := (IsCyclotomicExtension.zeta_spec (m : ℕ) ℚ (K m)).autToPow_spec ℚ σ
  rw [IsCyclotomicExtension.autEquivPow_apply] at hσ
  have hv : ((IsPrimitiveRoot.autToPow ℚ (IsCyclotomicExtension.zeta_spec (m : ℕ) ℚ (K m)) σ : (ZMod (m:ℕ))ˣ) : ZMod (m:ℕ)) = (a : ZMod (m : ℕ)) := by
    rw [← ZMod.coe_unitOfCoprime a h, ← hσ]; rfl
  unfold zeta
  rw [← hs, hv, ZMod.val_natCast]
  exact (pow_eq_pow_mod a (IsCyclotomicExtension.zeta_spec (m : ℕ) ℚ (K m)).pow_eq_one).symm

theorem baseEmbedding_zeta_ell (m : ℕ+) :
    baseEmbedding m (zeta m) = Complex.exp (2 * Real.pi * Complex.I / (m : ℕ)) := by
  unfold baseEmbedding zeta
  set e := (IsCyclotomicExtension.zeta_spec (m : ℕ) ℚ (K m)).embeddingsEquivPrimitiveRoots
    ℂ (Polynomial.cyclotomic.irreducible_rat m.pos)
  set x : primitiveRoots (m : ℕ) ℂ := ⟨Complex.exp (2 * Real.pi * Complex.I / (m : ℕ)),
        ((mem_primitiveRoots m.pos).mpr
          (Complex.isPrimitiveRoot_exp (m : ℕ) (Nat.ne_of_gt m.pos)))⟩
  have := IsPrimitiveRoot.embeddingsEquivPrimitiveRoots_apply_coe
    (IsCyclotomicExtension.zeta_spec (m : ℕ) ℚ (K m)) ℂ
    (Polynomial.cyclotomic.irreducible_rat m.pos) (e.symm x)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

theorem slots_zeta_ell (r : ℕ+) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q) (j : Fin (r : ℕ)) :
    slots r j (zeta (conductor r)) =
      Complex.exp (2 * Real.pi * Complex.I / ((4 * (r : ℕ) : ℕ) : ℂ)) ^ (5 ^ j.val) := by
  obtain ⟨q, hq⟩ := hp
  have hc : Nat.Coprime (5 ^ j.val) ((conductor r : ℕ)) := by
    have : ((conductor r : ℕ)) = 2 ^ (q + 2) := by
      show 4 * (r : ℕ) = _; rw [hq]; ring
    rw [this]
    exact Nat.Coprime.pow _ _ (by norm_num)
  unfold slots embedding
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, powerAut_zeta_ell _ _ hc, map_pow,
    baseEmbedding_zeta_ell]
  rfl

theorem norm_w_pow_ell (n k : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) ^ k‖ = 1 := by
  rw [norm_pow]
  have : (2 * Real.pi * Complex.I / (n : ℂ)) = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I, one_pow]

theorem one_sub_ne_ell (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q) (i : ℕ) :
    1 - Complex.exp (2 * Real.pi * Complex.I / ((4 * (r : ℕ) : ℕ) : ℂ)) ^ (5 ^ i) ≠ 0 := by
  obtain ⟨q, hq⟩ := hp
  have hpr := Complex.isPrimitiveRoot_exp (4 * (r : ℕ)) (by omega)
  have hc : Nat.Coprime (5 ^ i) (4 * (r : ℕ)) := by
    have : 4 * (r : ℕ) = 2 ^ (q + 2) := by rw [hq]; ring
    rw [this]
    exact Nat.Coprime.pow _ _ (by norm_num)
  have h2 := (hpr.pow_of_coprime _ hc).ne_one (by omega)
  intro h; exact h2 (sub_eq_zero.mp h).symm

theorem solution (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q) (j : Fin (r : ℕ)) :
    ell r j =
      (Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I / ((4 * (r : ℕ) : ℕ) : ℂ)) ^ (5 ^ (j.val + 1))‖ -
        Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I / ((4 * (r : ℕ) : ℕ) : ℂ)) ^ (5 ^ j.val)‖) /
        Real.log 2 := by
  unfold ell slotLog Log initialUnit c
  set w := Complex.exp (2 * Real.pi * Complex.I / ((4 * (r : ℕ) : ℕ) : ℂ))
  congr 1
  rw [map_mul, map_zpow₀, map_div₀, map_sub, map_sub, map_one, map_pow, slots_zeta_ell r hp j,
    norm_mul, norm_div, norm_zpow, norm_w_pow_ell, one_zpow, one_mul, ← pow_mul,
    ← pow_succ]
  exact Real.log_div (norm_ne_zero_iff.mpr (one_sub_ne_ell r hr hp _))
    (norm_ne_zero_iff.mpr (one_sub_ne_ell r hr hp _))
