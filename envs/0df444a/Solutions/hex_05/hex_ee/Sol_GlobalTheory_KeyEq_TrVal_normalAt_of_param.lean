-- Prove2me | solution 1 for GlobalTheory.KeyEq.TrVal.normalAt_of_param
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:01:05.864128+00:00
-- url     : https://prove2.me/submissions/7e9982d6-3f1a-467a-8450-c0f402474a0b

import Mathlib
import Definitions.hex_1b.hex_02.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_SameObj
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_db.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalAtScale
import Definitions.hex_7a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DetNeZeroOfNormalAt
import Definitions.hex_de.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaNormalFormTranslateHalfPeriodStatement
import Definitions.hex_25.hex_76.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyNormalFormDetRatioTwoTorsionTranslate
import Theorems.hex_e8.hex_e8.Thm_GlobalTheory_KeyPow_smul_one_row
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory.KeyEq
noncomputable section
open GlobalTheory GlobalTheory.KeyEq GlobalTheory.KeyEq.TrVal
namespace GlobalTheory.KeyEq.TrVal
theorem _root_.solution (y : KeyIn ℂ) {g : ℕ} (h : y.P.g = g) (u : HolUnif y.P.A y.P.L g)
    {τ : Matrix (Fin g) (Fin g) ℂ} {a b : Fin g → ℂ} {c : ℂ} (h₁ : τ.IsSymm) (h₂ : (τ.map Complex.im).PosDef)
    (h₃ : ∀ z, z ∈ u.Λ ↔ ∃ m n : Fin g → ℤ, z = (fun i => (m i : ℂ)) + τ.mulVec (fun i => (n i : ℂ)))
    (h₄ : u.IsRig y.rig) (h₅ : u.IsFn y.th (fun z => c * thetaChar τ a b z))
    (h₆ : ∀ i : Fin g, u.IsDiff (Pi.single i (2 * Real.pi * Complex.I)⁻¹) (y.v (i.cast h.symm))) :
    NormalAt y (τ.submatrix (Fin.cast h) (Fin.cast h)) 1 (fun i => a (i.cast h)) (fun i => b (i.cast h)) c := by
  subst h
  exact ⟨u, h₁, h₂, h₃, h₄, h₅, fun i => by rw [smul_one_row]; exact h₆ i⟩
end GlobalTheory.KeyEq.TrVal
