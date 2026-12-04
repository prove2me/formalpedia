-- Prove2me | solution 1 for GlobalTheory.T.residue_field_card_eq_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:32:59.804201+00:00
-- url     : https://prove2.me/submissions/a1105ec5-499e-4141-ba29-c04f70ea726d

import Mathlib
import Definitions.hex_6f.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueFieldCardEqNorm
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_68.hex_91.Def_GroundTheory_LocalFields_MainTheorem
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_2c.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueFieldCardEqNormStatement
import Theorems.hex_64.hex_8a.Thm_GlobalTheory_CompanionTheory_LocRes_natCard_residueField_eq_normV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)), Nat.card 𝓀[v.adicCompletion F] = normV v := by
  first | exact @GlobalTheory.CompanionTheory.LocRes.natCard_residueField_eq_normV | exact GlobalTheory.CompanionTheory.LocRes.natCard_residueField_eq_normV | (intros; apply GlobalTheory.CompanionTheory.LocRes.natCard_residueField_eq_normV <;> assumption)
end _root_.GlobalTheory.T
