-- Prove2me | solution 1 for PositivityTheory.HtPt.Ci.isFunctionField_of_dim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:45:22.737739+00:00
-- url     : https://prove2.me/submissions/f118e524-c9cf-4931-919a-67ae14ee46bf

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_28.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsCurveOfFunctionField
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_c1.hex_5a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiField
import Theorems.hex_47.hex_4c.Thm_PositivityTheory_HtPt_Ci_cone_homog
import Theorems.hex_85.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_isFunctionField_of_fg_trdeg
import Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_01.hex_17.Thm_ReciprocityTheory_CA_exists_dim_trdeg_field
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Pic.deg_mk
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci
open MvPolynomial PositivityTheory.HtPt.Gf
variable {B : Type} [Fintype B] {J : B → Type} [∀ k, Fintype (J k)] {K : Type} [Field K]
namespace PositivityTheory.HtPt.Ci
theorem _root_.solution {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] {w : (Σ k, J k) → K} {c : ∀ k, J k}
    (hc : ∀ k, w ⟨k, c k⟩ = 1) (hb : Birational w) {W : Ideal (MRing J)} (hW : mCoordIdeal w = W)
    (hp : (p : MRing J) ∈ W) (hdim : ringKrullDim (MRing J ⧸ W) = ((1 + Fintype.card B : ℕ) : WithBot ℕ∞)) :
    GroundTheory.FunctionField.IsFunctionField (ZMod p) K := by
  refine GlobalTheory.CompanionTheory.Ar.Flat.isFunctionField_of_fg_trdeg ?_ ?_
  · refine IntermediateField.fg_def.2 ⟨Set.range w, Set.finite_range w, top_le_iff.1 fun s _ => ?_⟩
    have key : ∀ f : MRing J, aeval w f ∈ IntermediateField.adjoin (ZMod p) (Set.range w) := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C a => simp
      | add f g hf hg => rw [map_add]; exact add_mem hf hg
      | mul_X f q hf => rw [map_mul, aeval_X]; exact mul_mem hf (IntermediateField.subset_adjoin _ _ ⟨q, rfl⟩)
    obtain ⟨d, g, h, -, -, h0, h1⟩ := hb s
    rw [← div_eq_iff h0] at h1
    exact h1 ▸ div_mem (key g) (key h)
  · have hker : RingHom.ker (mConeMap w).toRingHom = W := hW
    have hprime : W.IsPrime := hker ▸ RingHom.ker_isPrime _
    have hchar : CharP (MRing J ⧸ W) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
      rw [← map_natCast (Ideal.Quotient.mk W), Ideal.Quotient.eq_zero_iff_mem]; exact hp)
    let _ := ZMod.algebra (MRing J ⧸ W) p
    have : IsScalarTower ℤ (ZMod p) (MRing J ⧸ W) := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
    have : Algebra.FiniteType (ZMod p) (MRing J ⧸ W) :=
      Algebra.FiniteType.of_restrictScalars_finiteType ℤ (ZMod p) _
    obtain ⟨n, h1, h2⟩ := ReciprocityTheory.CA.exists_dim_trdeg_field (K := ZMod p) (A := MRing J ⧸ W)
    have hn : n = 1 + Fintype.card B := by
      rw [hdim] at h1
      exact_mod_cast h1.symm
    let μ : MRing J ⧸ W →+* MvPolynomial B K :=
      Ideal.Quotient.lift W (mConeMap w).toRingHom fun a ha => (hker.ge ha :)
    have hμ : Function.Injective μ := RingHom.lift_injective_of_ker_le_ideal W _ hker.le
    let _ := μ.toAlgebra
    have hμ' : ∀ f, algebraMap (MRing J ⧸ W) (MvPolynomial B K) (Ideal.Quotient.mk W f) = mConeMap w f :=
      fun f => rfl
    have : FaithfulSMul (MRing J ⧸ W) (MvPolynomial B K) := (faithfulSMul_iff_algebraMap_injective _ _).2 hμ
    have : IsScalarTower (ZMod p) (MRing J ⧸ W) (MvPolynomial B K) :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
    have hX : ∀ k, IsAlgebraic (MRing J ⧸ W) (X k : MvPolynomial B K) := fun k => by
      have := isAlgebraic_algebraMap (A := MvPolynomial B K) (Ideal.Quotient.mk W (X ⟨k, c k⟩))
      rw [hμ'] at this
      simpa [mConeMap, hc] using this
    have : Algebra.IsAlgebraic (MRing J ⧸ W) (MvPolynomial B K) := ⟨fun f => by
      induction f using MvPolynomial.induction_on with
      | C s =>
        obtain ⟨d, g, h, hg, hh, h0, h1⟩ := hb s
        refine IsAlgebraic.of_smul (y := Ideal.Quotient.mk W h) (mem_nonZeroDivisors_of_ne_zero fun e => ?_) ?_
        · have h3 := hμ' h
          rw [e, map_zero, cone_homog w hh] at h3
          exact mul_ne_zero (mt C_eq_zero.1 h0)
            (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (X_ne_zero k)) h3.symm
        · have h3 := isAlgebraic_algebraMap (A := MvPolynomial B K) (Ideal.Quotient.mk W g)
          rw [hμ', cone_homog w hg, h1, map_mul, mul_assoc, mul_comm, ← cone_homog w hh] at h3
          rwa [Algebra.smul_def, hμ']
      | add f g hf hg => exact hf.add hg
      | mul_X f k hf => exact hf.mul (hX k)⟩
    have e1 := trdeg_add_eq (ZMod p) (MRing J ⧸ W) (A := MvPolynomial B K)
    have e2 := trdeg_add_eq (ZMod p) K (A := MvPolynomial B K)
    rw [h2, trdeg_eq_zero, add_zero, hn] at e1
    rw [MvPolynomial.trdeg_of_isDomain, ← e1, Cardinal.lift_id, Cardinal.mk_fintype, Nat.cast_add, Nat.cast_one] at e2
    exact (Cardinal.add_nat_inj _).1 e2
end PositivityTheory.HtPt.Ci
