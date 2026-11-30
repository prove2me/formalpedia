-- Prove2me | solution 1 for GlobalTheory.Dict.RootsMove.exists_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:18:29.601045+00:00
-- url     : https://prove2.me/submissions/56b44114-31ec-4986-95a5-3f5a1496d7fd

import Mathlib
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
import Definitions.hex_fe.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RootsLevelPointsSameVacuumTranslates
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict GlobalTheory.Phase GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
namespace GlobalTheory.Dict.RootsMove
section Abstract
variable {R Q : Type} [CommRing R] [AddCommGroup Q] [Module R Q] {n : ℕ}
private theorem inv_lemma' {R Q : Type} [CommRing R] [AddCommGroup Q] [Module R Q] {M k : ℕ}
    (hM : ∀ x : Q, (M : R) • x = 0) (hk : k.Coprime M) :
    ∃ c : R, ∀ x : Q, (c * k) • x = x := by
  refine ⟨(Nat.gcdA k M : R), fun x => ?_⟩
  have h := Nat.gcd_eq_gcd_ab k M
  rw [hk.gcd_eq_one] at h
  have h2 : ((1 : ℤ) : R) = ((k * Nat.gcdA k M + M * Nat.gcdB k M : ℤ) : R) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : R)) h
  push_cast at h2
  have h3 : (Nat.gcdA k M : R) * k = 1 - (M : R) * Nat.gcdB k M := by linear_combination -h2
  rw [h3, sub_smul, one_smul, mul_smul, hM, sub_zero]
private theorem sum_smul_sum_smul_eq_mul_apply {R Q : Type} [CommRing R] [AddCommGroup Q] [Module R Q] {n : ℕ}
    (c d : Matrix (Fin n) (Fin n) R) (q : Fin n → Q) (i : Fin n) :
    ∑ j, c i j • ∑ l, d j l • q l = ∑ l, (c * d) i l • q l := by
  simp only [Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm
private theorem sum_smul_one_apply_smul {R Q : Type} [CommRing R] [AddCommGroup Q] [Module R Q] {n : ℕ}
    (m : R) (q : Fin n → Q) (i : Fin n) :
    ∑ l, (m • (1 : Matrix (Fin n) (Fin n) R)) i l • q l = m • q i := by
  simp [Matrix.one_apply]
end Abstract
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n g : ℕ} {H : Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {X : Data E r} {L : Lt E r}
end GlobalTheory.Dict.RootsMove
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict GlobalTheory.Phase GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.RootsMove
variable {R Q : Type} [CommRing R] [AddCommGroup Q] [Module R Q] {n : ℕ}
namespace GlobalTheory.Dict.RootsMove
theorem _root_.solution {M k m : ℕ} (hM : ∀ x : Q, (M : R) • x = 0) (hk : k.Coprime M) (hm : m.Coprime M)
    (a b : Matrix (Fin n) (Fin n) R) (hab : a * b = (m : R) • 1) (hba : b * a = (m : R) • 1) :
    ∃ e : (Fin n → Q) ≃ (Fin n → Q), ∀ q i, (k : R) • e q i = ∑ j, a i j • q j := by
  obtain ⟨ck, hck⟩ := inv_lemma' hM hk
  obtain ⟨cm, hcm⟩ := inv_lemma' hM hm
  have hfix : ∀ x : Q, ck • (cm * k) • (m : R) • x = x := fun x => by
    rw [smul_smul, smul_smul, show ck * (cm * k) * m = (ck * k) * (cm * m) by ring, mul_smul, hcm, hck]
  refine ⟨{ toFun := fun q i => ck • ∑ j, a i j • q j
            invFun := fun q i => (cm * k) • ∑ j, b i j • q j
            left_inv := ?_
            right_inv := ?_ }, fun q i => ?_⟩
  · intro q
    funext i
    show (cm * k) • ∑ j, b i j • (ck • ∑ l, a j l • q l) = q i
    have e1 : ∑ j, b i j • (ck • ∑ l, a j l • q l) = ck • ∑ j, b i j • ∑ l, a j l • q l := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    rw [e1, sum_smul_sum_smul_eq_mul_apply, hba, sum_smul_one_apply_smul, smul_comm, hfix]
  · intro q
    funext i
    show ck • ∑ j, a i j • ((cm * k) • ∑ l, b j l • q l) = q i
    have e1 : ∑ j, a i j • ((cm * k) • ∑ l, b j l • q l) = (cm * k) • ∑ j, a i j • ∑ l, b j l • q l := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    rw [e1, sum_smul_sum_smul_eq_mul_apply, hab, sum_smul_one_apply_smul, hfix]
  · show (k : R) • ck • ∑ j, a i j • q j = _
    rw [smul_smul, mul_comm, hck]
end GlobalTheory.Dict.RootsMove
