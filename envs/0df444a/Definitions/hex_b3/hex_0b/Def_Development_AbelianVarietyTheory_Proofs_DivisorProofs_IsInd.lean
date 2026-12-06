-- Prove2me | Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:28:15.434379+00:00
-- url     : https://prove2.me/theorems/b30b53c1-935b-5330-b7fa-4b75ed337902
-- title:
--   Is Ind
-- statement:
--   Definitions and structural lemmas for Is Ind, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsInd.lean

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
namespace GlobalTheory.ThK.CuspTransfer
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def emb (hσ : ∀ x, σ (σ x) = x) {n n₁ : ℕ} (W : Spc F E n) (W₁ : Spc F E n₁) {c : E} (hc : c ≠ 0)
    (M : UA σ W₁.J → UA σ W.J) (y : GAd σ (c • W₁.J.map σ)) : GAd σ (c • W.J.map σ) :=
  GlobalTheory.ThK.SquareIntegrability.toGAd hσ W.J hc (M ((GlobalTheory.ThK.SquareIntegrability.toGAd hσ W₁.J hc).symm y))
def IsInd (hσ : ∀ x, σ (σ x) = x) {n n₁ r : ℕ} (W : Spc F E n) (W₁ : Spc F E n₁) (H : Plane E n n₁) {c : E} (hc : c ≠ 0)
    (X : Matrix (Fin n) (Fin (r + 1)) E) (M : UA σ W₁.J → UA σ W.J) (χ : Chr F E) (Kc : Set (GAd σ (c • W.J.map σ)))
    {d : ℕ} (ψs : Fin d → GAd σ (c • W₁.J.map σ) → ℂ) (a : Fin d → GAd σ (c • W.J.map σ) → ℂ)
    (Ψ : GAd σ (c • W.J.map σ) → ℂ) : Prop :=
  (∀ g, ∃ u ∈ GlobalTheory.StdPar.unip σ (c • W.J.map σ) X {0}, ∃ t m y, ∃ k ∈ Kc, IsLevi (W₁ := W₁) H t 1 m ∧
    g = u * GlobalTheory.ThK.SquareIntegrability.toGAd hσ W.J hc m * emb hσ W W₁ hc M y * k) ∧
  ∀ u ∈ GlobalTheory.StdPar.unip σ (c • W.J.map σ) X {0}, ∀ t m y, ∀ k ∈ Kc, IsLevi (W₁ := W₁) H t 1 m →
    Ψ (u * GlobalTheory.ThK.SquareIntegrability.toGAd hσ W.J hc m * emb hσ W W₁ hc M y * k) = (χ t : ℂ) * ∑ i, ψs i y * a i k
end GlobalTheory.ThK.CuspTransfer
end


