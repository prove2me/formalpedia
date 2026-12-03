-- Prove2me | Definitions.hex_50.hex_84.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XFlArith
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_XFlArith
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T22:59:03.911229+00:00
-- url     : https://prove2.me/theorems/50846b42-eb76-563e-a54c-6e6a21b1e5f8
-- title:
--   XFl Arith
-- statement:
--   Definitions and structural lemmas for XFl Arith, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XFlArith.lean

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_00.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagArithVar
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b


set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
namespace PositivityTheory.Xgp.fl_arith
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter GroundTheory.Heights₂.Heights.CoordinateConeArithVar FlagArithVar
variable {Ψ : Type} [DecidableEq Ψ] {N : ℕ}
def r0 (q₀ : FlBlock Ψ N) : Fin N := ⟨q₀.2, by have := q₀.2.2; omega⟩
def r1 (q₀ : FlBlock Ψ N) : Fin N := ⟨q₀.2 + 1, by have := q₀.2.2; omega⟩
def sub (q₀ : FlBlock Ψ N) (c : ℚ) : MvPolynomial (Ψ × Fin N × Fin N) ℚ →ₐ[ℚ] MvPolynomial (Ψ × Fin N × Fin N) ℚ :=
  aeval fun x => X x + if x.1 = q₀.1 ∧ x.2.1 = r0 q₀ then C c * X (x.1, r1 q₀, x.2.2) else 0
theorem flag_row_one_ne_zero (q₀ : FlBlock Ψ N) : r1 q₀ ≠ r0 q₀ := fun h => by
  have := congrArg Fin.val h
  simp [r0, r1] at this
theorem sub_sub (q₀ : FlBlock Ψ N) (c : ℚ) (p) : sub q₀ (-c) (sub q₀ c p) = p := by
  have : (sub q₀ (-c)).comp (sub q₀ c) = AlgHom.id ℚ _ := by
    refine MvPolynomial.algHom_ext fun x => ?_
    by_cases h : x.1 = q₀.1 ∧ x.2.1 = r0 q₀
    · simp [sub, h, flag_row_one_ne_zero]
    · simp [sub, h]
  exact congrArg (fun φ => φ p) this
theorem sub_inj (q₀ : FlBlock Ψ N) (c : ℚ) : Function.Injective (sub q₀ c) :=
  Function.LeftInverse.injective (sub_sub q₀ c)
def subF (q₀ : FlBlock Ψ N) (c : ℚ) : ΩFl Ψ N →+* ΩFl Ψ N :=
  IsFractionRing.lift (g := (algebraMap _ (ΩFl Ψ N)).comp (sub q₀ c).toRingHom)
    ((IsFractionRing.injective _ _).comp (sub_inj q₀ c))
def yP (p : Σ q : FlBlock Ψ N, FlIdx Ψ N q) : MvPolynomial (Ψ × Fin N × Fin N) ℚ :=
  Matrix.det (Matrix.of fun a b : Fin ((p.1.2 : ℕ) + 1) => X (p.1.1, Fin.castLE (step_le p.1.2) a, p.2.1 b))
def nextIdx (q₀ : FlBlock Ψ N) : FlIdx Ψ N q₀ :=
  ⟨fun b => if (b : ℕ) = q₀.2 then r1 q₀ else Fin.castLE (step_le q₀.2) b, fun a b hab => by
    have h1 := a.2
    have h2 := b.2
    rw [Fin.lt_def] at hab ⊢
    dsimp only
    split_ifs <;> simp [r1] <;> omega⟩
def ev1 : MvPolynomial (Ψ × Fin N × Fin N) ℚ →+* ℚ := eval fun x => if x.2.1 = x.2.2 then 1 else 0
end PositivityTheory.Xgp.fl_arith
end


