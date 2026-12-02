-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.Data.log_gaussAbs_sub_of_fraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:08:32.122493+00:00
-- url     : https://prove2.me/submissions/e454ca45-3d0a-4c1f-a80c-6b81fb58b182

import Definitions.hex_c3.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscBDefs
import Definitions.hex_ab.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAD
import Definitions.hex_c6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_OpIsDVR
import Definitions.hex_4a.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HHINDA
import Definitions.hex_e7.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HintIntOfBounds
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_85.hex_81.Def_ReciprocityTheory_SemistableReduction_AeBlockSphereEvalNeZero
import Definitions.hex_c7.hex_77.Def_ReciprocityTheory_SemistableReduction_GaussAbsMulOfMonomialOrder
import Definitions.hex_02.hex_9e.Def_ReciprocityTheory_SemistableReduction_LagrangeIdealLiftsFact
import Definitions.hex_9f.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_LogHeightDivMultihomogeneous
import Theorems.hex_8e.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_T0_uniformizer_abs_eq_inv_norm
import Theorems.hex_d6.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_gOrd_eq
import Theorems.hex_47.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_T0_HeightMultiplicativity_gaussAbs_C
import Theorems.hex_89.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_T0_HeightMultiplicativity_gaussAbs_prim
import Theorems.hex_c5.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_succ
import Theorems.hex_0a.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_zero
import Theorems.hex_b2.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_succ
import Theorems.hex_94.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_zero
import Theorems.hex_2a.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_T0_OpToKT_injective
import Theorems.hex_cd.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_T0_Op_isDVR
import Theorems.hex_73.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_T0_algK_unif
import Theorems.hex_62.hex_69.Thm_ReciprocityTheory_ChartRestriction_G_T0_isFractionRing_Op
import Theorems.hex_1b.hex_92.Thm_ReciprocityTheory_ChartRestriction_G_T0_unifOp_irreducible
import Theorems.hex_54.hex_68.Thm_ReciprocityTheory_MultiplicativeHeights_gauss_abs_mul
import Theorems.hex_56.hex_1c.Thm_ReciprocityTheory_MultiplicativeHeights_gauss_abs_pos_of_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.Closed MeasureTheory IsDedekindDomain
  ReciprocityTheory.ChartRestriction.G.T0.HeightMultiplicativity
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
  [∀ c, Algebra (𝓞 K) (A c)]
open ReciprocityTheory.ChartRestriction.G.T0.Data
variable (d : Data K ι Ω WT A)
namespace ReciprocityTheory.ChartRestriction.G.T0.Data
theorem _root_.solution (la : HeightOneSpectrum (𝓞 K)) (a b : KTp K d.D d.N) (ha : a ≠ 0) (hb : b ≠ 0)
    (q : KTf K d.D d.N)
    (hq : algebraMap (KTp K d.D d.N) (KTf K d.D d.N) a = q * algebraMap (KTp K d.D d.N) (KTf K d.D d.N) b) :
    Real.log (gaussAbs (FinitePlace.mk la) a) - Real.log (gaussAbs (FinitePlace.mk la) b) =
      -((d.gOrd la q : ℝ) * logNorm la) := by
  classical
  let _ := algOpKT (K := K) d.D d.N la
  have := isFractionRing_Op (K := K) d.D d.N la
  have := Op_isDVR (K := K) d.D d.N la
  have hinj := IsFractionRing.injective (KTp K d.D d.N) (KTf K d.D d.N)
  have hq0 : q ≠ 0 := by
    rintro rfl; rw [zero_mul] at hq; exact ha (hinj (by rw [hq, map_zero]))
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := Op d.D d.N la) q
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hx0 : x ≠ 0 := by rintro rfl; simp at hq0
  obtain ⟨n1, u1, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0
    (unifOp_irreducible d.D d.N la)
  obtain ⟨n2, u2, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy0
    (unifOp_irreducible d.D d.N la)
  set π := algebraMap K (KTf K d.D d.N) ((Data.unif la : 𝓞 K) : K) with hπdef
  have hπ : OpToKT d.D d.N la (unifOp d.D d.N la) = π := (algK_unif d.D d.N la).symm
  have hπ0 : π ≠ 0 := by
    rw [← hπ]
    exact (map_ne_zero_iff _ (OpToKT_injective d.D d.N la)).mpr (unifOp_irreducible d.D d.N la).ne_zero
  have hE : ∀ z : Op d.D d.N la, algebraMap (Op d.D d.N la) (KTf K d.D d.N) z = OpToKT d.D d.N la z :=
    fun _ => rfl
  have hU : ∀ u : (Op d.D d.N la)ˣ, OpToKT d.D d.N la (u : Op d.D d.N la) ≠ 0 := fun u =>
    (map_ne_zero_iff _ (OpToKT_injective d.D d.N la)).mpr u.ne_zero

  have hg : d.gOrd la (algebraMap (Op d.D d.N la) (KTf K d.D d.N) (↑u1 * unifOp d.D d.N la ^ n1) /
      algebraMap (Op d.D d.N la) (KTf K d.D d.N) (↑u2 * unifOp d.D d.N la ^ n2)) = (n1 : ℤ) - n2 := by
    refine d.gOrd_eq la (u := ((u1 * u2⁻¹ : (Op d.D d.N la)ˣ) : Op d.D d.N la)) (Units.isUnit _) ?_
    rw [hE, hE, map_mul, map_mul, map_pow, map_pow, hπ, Units.val_mul, map_mul,
      map_units_inv (OpToKT d.D d.N la) u2, zpow_sub₀ hπ0, zpow_natCast, zpow_natCast]
    have := hU u2
    field_simp
  rw [hg]

  obtain ⟨⟨x1, s1⟩, hu1⟩ := IsLocalization.mk'_surjective (laT d.D d.N la).primeCompl (u1 : Op d.D d.N la)
  obtain ⟨⟨x2, s2⟩, hu2⟩ := IsLocalization.mk'_surjective (laT d.D d.N la).primeCompl (u2 : Op d.D d.N la)
  dsimp only at hu1 hu2
  have hx1 : x1 ∈ (laT d.D d.N la).primeCompl :=
    (IsLocalization.AtPrime.isUnit_mk'_iff (Op d.D d.N la) (laT d.D d.N la) x1 s1).1 (hu1 ▸ u1.isUnit)
  have hx2 : x2 ∈ (laT d.D d.N la).primeCompl :=
    (IsLocalization.AtPrime.isUnit_mk'_iff (Op d.D d.N la) (laT d.D d.N la) x2 s2).1 (hu2 ▸ u2.isUnit)
  set g := (algebraMap (KTp K d.D d.N) (KTf K d.D d.N)).comp (OTtoKT K d.D d.N) with hgdef
  have hs1 : g x1 = g s1 * OpToKT d.D d.N la (u1 : Op d.D d.N la) := by
    rw [← hu1]; exact (IsLocalization.lift_mk'_spec _ _ _ _).1 rfl
  have hs2 : g x2 = g s2 * OpToKT d.D d.N la (u2 : Op d.D d.N la) := by
    rw [← hu2]; exact (IsLocalization.lift_mk'_spec _ _ _ _).1 rfl
  have hX : x2 * (s1 : OT K d.D d.N) ∈ (laT d.D d.N la).primeCompl :=
    (laT d.D d.N la).primeCompl.mul_mem hx2 s1.2
  have hY : x1 * (s2 : OT K d.D d.N) ∈ (laT d.D d.N la).primeCompl :=
    (laT d.D d.N la).primeCompl.mul_mem hx1 s2.2
  have hπC : π = algebraMap (KTp K d.D d.N) (KTf K d.D d.N) (C ((Data.unif la : 𝓞 K) : K)) := by
    rw [hπdef, IsScalarTower.algebraMap_apply K (KTp K d.D d.N) (KTf K d.D d.N), MvPolynomial.algebraMap_eq]

  have hpoly : a * OTtoKT K d.D d.N (x2 * (s1 : OT K d.D d.N)) * C (((Data.unif la : 𝓞 K) : K) ^ n2) =
      C (((Data.unif la : 𝓞 K) : K) ^ n1) * OTtoKT K d.D d.N (x1 * (s2 : OT K d.D d.N)) * b := by
    apply hinj
    have hs1' : algebraMap (KTp K d.D d.N) (KTf K d.D d.N) (OTtoKT K d.D d.N x1) =
        algebraMap (KTp K d.D d.N) (KTf K d.D d.N) (OTtoKT K d.D d.N (s1 : OT K d.D d.N)) *
          OpToKT d.D d.N la (u1 : Op d.D d.N la) := hs1
    have hs2' : algebraMap (KTp K d.D d.N) (KTf K d.D d.N) (OTtoKT K d.D d.N x2) =
        algebraMap (KTp K d.D d.N) (KTf K d.D d.N) (OTtoKT K d.D d.N (s2 : OT K d.D d.N)) *
          OpToKT d.D d.N la (u2 : Op d.D d.N la) := hs2
    have e3 : ∀ m : ℕ, algebraMap (KTp K d.D d.N) (KTf K d.D d.N) (C (((Data.unif la : 𝓞 K) : K) ^ m)) = π ^ m := by
      intro m; rw [hπC, MvPolynomial.C_pow, map_pow]
    simp only [map_mul, e3]
    rw [hq, hs1', hs2']
    simp only [hE, map_mul, map_pow, hπ]
    have := hU u2
    have := hπ0
    field_simp

  set w := FinitePlace.mk la
  have hXn : gaussAbs w (OTtoKT K d.D d.N (x2 * (s1 : OT K d.D d.N))) = 1 := gaussAbs_prim la _ hX
  have hYn : gaussAbs w (OTtoKT K d.D d.N (x1 * (s2 : OT K d.D d.N))) = 1 := gaussAbs_prim la _ hY
  have hX0 : OTtoKT K d.D d.N (x2 * (s1 : OT K d.D d.N)) ≠ 0 := by intro h0; rw [h0] at hXn; simp [gaussAbs] at hXn
  have hY0 : OTtoKT K d.D d.N (x1 * (s2 : OT K d.D d.N)) ≠ 0 := by intro h0; rw [h0] at hYn; simp [gaussAbs] at hYn
  have hN : (0 : ℝ) < ((Ideal.absNorm la.asIdeal : ℕ) : ℝ) := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm la
    exact_mod_cast (zero_lt_one.trans this)
  have hϖ0 : ((Data.unif la : 𝓞 K) : K) ≠ 0 := by
    intro h0; have := uniformizer_abs_eq_inv_norm la; rw [h0, map_zero] at this; exact (inv_pos.2 hN).ne' this.symm
  have hC0 : ∀ m : ℕ, (C (((Data.unif la : 𝓞 K) : K) ^ m) : KTp K d.D d.N) ≠ 0 := fun m => by
    rw [Ne, C_eq_zero]; exact pow_ne_zero _ hϖ0
  have key := congrArg (gaussAbs w) hpoly
  rw [gauss_abs_mul w _ _ (mul_ne_zero ha hX0) (hC0 n2), gauss_abs_mul w _ _ ha hX0,
    gauss_abs_mul w _ _ (mul_ne_zero (hC0 n1) hY0) hb, gauss_abs_mul w _ _ (hC0 n1) hY0,
    gaussAbs_C, gaussAbs_C, map_pow, map_pow, uniformizer_abs_eq_inv_norm la, hXn, hYn, mul_one, mul_one] at key
  have hA' := gauss_abs_pos_of_ne_zero w a ha
  have hB' := gauss_abs_pos_of_ne_zero w b hb
  have hlogN : logNorm la = Real.log ((Ideal.absNorm la.asIdeal : ℕ) : ℝ) := rfl
  have hl := congrArg Real.log key
  rw [Real.log_mul hA'.ne' (pow_ne_zero _ (inv_pos.2 hN).ne'),
    Real.log_mul (pow_ne_zero _ (inv_pos.2 hN).ne') hB'.ne', Real.log_pow, Real.log_pow, Real.log_inv] at hl
  rw [hlogN]
  push_cast
  linarith
end ReciprocityTheory.ChartRestriction.G.T0.Data
