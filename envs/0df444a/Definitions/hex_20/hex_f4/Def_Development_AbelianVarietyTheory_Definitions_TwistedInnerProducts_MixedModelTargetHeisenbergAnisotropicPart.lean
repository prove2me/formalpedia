-- Prove2me | Definitions.hex_20.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MixedModelTargetHeisenbergAnisotropicPart
-- name    : Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MixedModelTargetHeisenbergAnisotropicPart
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:24:57.808795+00:00
-- url     : https://prove2.me/theorems/20f411cf-e17d-51b7-a4b9-af784a0f1065
-- title:
--   Mixed Model Target Heisenberg Anisotropic Part
-- statement:
--   Definitions and structural lemmas for Mixed Model Target Heisenberg Anisotropic Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/MixedModelTargetHeisenbergAnisotropicPart.lean

import Mathlib
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Theorems.hex_d1.hex_4f.Thm_GlobalTheory_DualPairCheck_cA_incA
import Theorems.hex_2c.hex_eb.Thm_GlobalTheory_DualPairCheck_star_purely_imaginary_eq_neg
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.adj_one
attribute [local simp] GlobalTheory.MixModel.adj_smul


set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.MixModel.Check
open GlobalTheory.OrientedHeis HypDec
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
section Source
variable {S S₀ T : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (μ : Measure (Mx D T.rank ρ)) (𝓕 : Set (Mx D T.rank ρ))
variable {μ 𝓕}
end Source
section Target
variable {S T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (μ : Measure (Mx D ρ S.rank)) (𝓕 : Set (Mx D ρ S.rank))
variable {μ 𝓕}
end Target
def xiSkew (D : D7) (ρ : ℕ) : skewA D ρ :=
  ⟨incA D D.host.xi0 • (1 : Mx D ρ ρ), by
    rw [mem_skewA, adj_smul, adj_one, GlobalTheory.DualPairCheck.cA_incA, GlobalTheory.DualPairCheck.star_purely_imaginary_eq_neg, map_neg, neg_smul]⟩
end GlobalTheory.MixModel.Check
end


