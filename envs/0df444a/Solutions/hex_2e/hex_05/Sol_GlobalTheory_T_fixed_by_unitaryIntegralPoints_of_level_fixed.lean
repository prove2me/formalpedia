-- Prove2me | solution 1 for GlobalTheory.T.fixed_by_unitaryIntegralPoints_of_level_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:10:38.052252+00:00
-- url     : https://prove2.me/submissions/9d014c77-43fd-456e-91c9-9f295d96da79

import Mathlib
import Definitions.hex_cf.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedByUnitaryIntegralPointsOfLevelFixed
import Mathlib
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProdRecSatakeLL
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnramifiedOfSphericalVectorDictionary
import Definitions.hex_61.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertHeckeOperatorIndepOfInertDatum
import Definitions.hex_29.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedByUnitaryIntegralPointsOfLevelFixedStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_dd.hex_9c.Thm_GlobalTheory_UnramDict_fixed_of_mem_KU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped TensorProduct
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (F : FinIso L n) (U : Submodule ℂ (UA L n → ℂ)), IsAutRepU U → ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))) (w : HeightOneSpectrum (𝓞 L)), NG.OverPl w v → ∀ U0 : Subgroup (GAf L n), (∀ κ, TrivOutside {v} κ → (κ ∈ U0 ↔ κ ∈ Umax L n)) → ∀ (σ : w.adicCompletion L →+* w.adicCompletion L) (b : GL (Fin n) (w.adicCompletion L)), b ∈ GlobalTheory.LFun.KGL w n → ∀ p : locU n w →* Formalism.UG.GU σ n, (∀ x, (p x).val = b⁻¹ * cLoc w x.val * b) → ∀ φ ∈ U, (∀ g, ∀ κ ∈ U0, φ (F.j (g * κ)) = φ (F.j g)) → ∀ x : locU n w, p x ∈ Formalism.UG.KU σ n → RU L n x.val φ = φ := by
  first | exact @GlobalTheory.UnramDict.fixed_of_mem_KU | exact GlobalTheory.UnramDict.fixed_of_mem_KU | (intros; apply GlobalTheory.UnramDict.fixed_of_mem_KU <;> assumption)
end _root_.GlobalTheory.T
