-- Prove2me | Definitions.hex_21.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartDerivativeInjective
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartDerivativeInjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:04:40.687825+00:00
-- url     : https://prove2.me/theorems/212429e6-fad5-5629-953f-8ac030ad980d
-- title:
--   Chart Derivative Injective
-- statement:
--   Definitions and structural lemmas for Chart Derivative Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartDerivativeInjective.lean

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_71.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvaluationHolomorphicOnFramesStatement
import Definitions.hex_43.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MatrixFamilyCriticalRowsStatement
import Definitions.hex_4d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodTransformationUnitaryStatement
import Definitions.hex_9d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeBasisDeterminantUnitStatement
import Definitions.hex_1f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameMoebiusRowRelationStatement
import Definitions.hex_25.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformizedFamilyChartIndexStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
namespace GlobalTheory.ShFam.Imm
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up
section Frames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {j : ℕ} (hj : j ≤ r) (ψ : X.Ψ)
def wv (v : Fin r → E) : Fin j ⊕ Fin (r - j) → ℂ :=
  fun m => ((mat (x0F X) ψ)⁻¹.mulVec (Data.emb ψ.1 v)) ((idx hj).symm m)
def wm (c : Fin r → Fin r → E) : Matrix (Fin j ⊕ Fin (r - j)) (Fin r) ℂ :=
  Matrix.of fun m l => wv X hj ψ (c l) m
end Frames
section Periods
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {r : ℕ} (X : Data E r) {j : ℕ} (hj : j ≤ r)
  (hp : X.p0 = r - j) (ψ : X.Ψ) (Dd : Datum H) (φ : Dd.La ≃ₗ[𝓞 E] X.Λ) {g : ℕ} (ty : Fin g → (E →+* ℂ))
  (ρ : Fin j → Fin g)
end Periods
section Inverse
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {j : ℕ} (hj : j ≤ r) (ψ : X.Ψ)
def wi (c : Fin r → Fin r → E) : Matrix (Fin r) (Fin j ⊕ Fin (r - j)) ℂ :=
  (((mat (x0F X) ψ)⁻¹ * Matrix.of fun m l => ψ.1 (c l m))⁻¹).submatrix id (idx hj).symm
end Inverse
section Main
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} (s : FinalTheorems S κ) (L : CmList A) (k : s.Comp)
end Main
end GlobalTheory.ShFam.Imm


