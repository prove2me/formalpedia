-- Prove2me | solution 1 for GlobalTheory.XiOver.norm_iota_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:34:23.565724+00:00
-- url     : https://prove2.me/submissions/3e74543a-1e5b-4a88-b8f8-d1e6f9160e90

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_0a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockCharIntegral
import Definitions.hex_2b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowLeSpan
import Definitions.hex_28.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormEqOneOfCompact
import Theorems.hex_9e.hex_dc.Thm_GlobalTheory_XiOver_norm_iota_le_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.XiOver
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.RowTie GlobalTheory.SplitRead
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N) (i : N.Loc)
namespace GlobalTheory.XiOver
theorem _root_.solution {c : N.O i} (hc : IsUnit c) : ‖iotaOQ N A i c‖ = 1 := by
  obtain ⟨u, rfl⟩ := hc
  have h1 := norm_iota_le_one N A i (u : N.O i)
  have h2 := norm_iota_le_one N A i ((u⁻¹ : (N.O i)ˣ) : N.O i)
  have h3 : ‖iotaOQ N A i (u : N.O i)‖ * ‖iotaOQ N A i ((u⁻¹ : (N.O i)ˣ) : N.O i)‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  nlinarith [norm_nonneg (iotaOQ N A i (u : N.O i)), norm_nonneg (iotaOQ N A i ((u⁻¹ : (N.O i)ˣ) : N.O i))]
end GlobalTheory.XiOver
