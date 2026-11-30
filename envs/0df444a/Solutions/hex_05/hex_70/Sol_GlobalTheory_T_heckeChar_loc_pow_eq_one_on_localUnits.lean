-- Prove2me | solution 1 for GlobalTheory.T.heckeChar_loc_pow_eq_one_on_localUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:03:29.912818+00:00
-- url     : https://prove2.me/submissions/5eb70c9b-a3d1-4080-818f-c4fe7abf4d7a

import Mathlib
import Definitions.hex_af.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCharLocPowEqOneOnLocalUnits
import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_0a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCharLocPowEqOneOnLocalUnitsStatement
import Theorems.hex_96.hex_4a.Thm_GlobalTheory_LocUnitPow_loc_pow_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] (χ : Formalism.L2.Host.HChar L) (v : HeightOneSpectrum (𝓞 L)) (x : (v.adicCompletion L)ˣ), Formalism.L2.Host.IsUnitAt v x → ∃ m : ℕ, 0 < m ∧ χ.loc v x ^ m = 1 := by
  first | exact @GlobalTheory.LocUnitPow.loc_pow_eq_one | exact GlobalTheory.LocUnitPow.loc_pow_eq_one | (intros; apply GlobalTheory.LocUnitPow.loc_pow_eq_one <;> assumption)
end _root_.GlobalTheory.T
