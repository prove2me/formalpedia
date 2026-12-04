-- Prove2me | solution 1 for GlobalTheory.Proof.level_eq_parahoric_category.cbe_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:30:03.830973+00:00
-- url     : https://prove2.me/submissions/e2017887-afa3-4445-8691-d4e9e771b858

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelEqParahoricCategory

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.QNormal
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.level_eq_parahoric_category
namespace GlobalTheory.Proof.level_eq_parahoric_category
theorem _root_.solution {k : Type} [CommRing k] {n c : ℕ} (J : Subgroup ((Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k)))
    {ρ h r : (Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k)} (hρ : ρ ∈ Loc.R1 k n c) (hr : r ∈ Loc.Cbe J (ρ * h)) :
    ρ⁻¹ * r * ρ ∈ Loc.Cbe J h := by
  have hr1 : r ∈ Loc.R1 k n c := hr.1
  refine ⟨(mul_mem (mul_mem (inv_mem hρ) hr1) hρ : ρ⁻¹ * r * ρ ∈ Loc.R1 k n c), ?_⟩
  have h2 : (ρ * h)⁻¹ * r * (ρ * h)⁻¹⁻¹ ∈ J := hr.2
  show h⁻¹ * (ρ⁻¹ * r * ρ) * h⁻¹⁻¹ ∈ J
  convert h2 using 1
  group
end GlobalTheory.Proof.level_eq_parahoric_category
