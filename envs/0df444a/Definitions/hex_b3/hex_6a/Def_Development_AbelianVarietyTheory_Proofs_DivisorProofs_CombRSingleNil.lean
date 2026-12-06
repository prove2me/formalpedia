-- Prove2me | Definitions.hex_b3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombRSingleNil
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombRSingleNil
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T22:34:34.888127+00:00
-- url     : https://prove2.me/theorems/b36adcf1-7382-55ee-a8e3-1a44207ad1a0
-- title:
--   Comb RSingle Nil
-- statement:
--   Definitions and structural lemmas for Comb RSingle Nil, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CombRSingleNil.lean

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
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
noncomputable section
namespace GlobalTheory.ThK.FiniteLevelDerivatives
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
def derR (om : Rep σ X W) (γ : ℝ → UA σ W.J) (Φ : (Fin n × Fin d → AF F) → ℂ) : (Fin n × Fin d → AF F) → ℂ :=
  fun y => deriv (fun t => om (1, γ t) Φ y) 0
def derL (om : Rep σ X W) (γ : ℝ → UA σ X.J) (Φ : (Fin n × Fin d → AF F) → ℂ) : (Fin n × Fin d → AF F) → ℂ :=
  fun y => deriv (fun t => om (γ t, 1) Φ y) 0
def combR (om : Rep σ X W) (z : List (ℝ → UA σ W.J) →₀ ℂ) (Φ : (Fin n × Fin d → AF F) → ℂ) :
    (Fin n × Fin d → AF F) → ℂ :=
  z.sum fun l c => c • l.foldr (derR om) Φ
def combL (om : Rep σ X W) (z : List (ℝ → UA σ X.J) →₀ ℂ) (Φ : (Fin n × Fin d → AF F) → ℂ) :
    (Fin n × Fin d → AF F) → ℂ :=
  z.sum fun l c => c • l.foldr (derL om) Φ
def back (hσ : ∀ x, σ (σ x) = x) {m : ℕ} (J : Matrix (Fin m) (Fin m) E) {c : E} (hc : c ≠ 0)
    (γ : ℝ → GAd σ (c • J.map σ)) : ℝ → UA σ J :=
  fun t => (toGAd hσ J hc).symm (γ t)
end GlobalTheory.ThK.FiniteLevelDerivatives
end


