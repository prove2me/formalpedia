-- Prove2me | Definitions.hex_1b.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningVanishingIdealSystem
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningVanishingIdealSystem
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:30:40.693322+00:00
-- url     : https://prove2.me/theorems/1b90285a-053b-5203-b249-16e75244d74a
-- title:
--   Thickening Vanishing Ideal System
-- statement:
--   Definitions and structural lemmas for Thickening Vanishing Ideal System, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThickeningVanishingIdealSystem.lean

import Mathlib
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_dd.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemVanishingIdealIffKillsForm
import Definitions.hex_7a.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartVanishingKillsFormMulPow
import Definitions.hex_85.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedImmersionPullbackKernelSup
import Definitions.hex_25.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningSectionHomogeneousForm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
open GlobalTheory.ProjSpace
namespace GlobalTheory.CompanionTheory.GE.Family
variable {R : Type} [CommRing R] {N : ℕ}
instance isClosedImmersion_thickι (I : Ideal R) (e : ℕ) : IsClosedImmersion (thickι R I N e) := by
  have : IsClosedImmersion (thick R I e) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  unfold thickι
  infer_instance
theorem thickMap_comp_thickι (I : Ideal R) (e : ℕ) :
    thickMap R I e (PO R N) ≫ thickι R I N (e + 1) = thickι R I N e := by
  exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
instance isClosedImmersion_thickMap (I : Ideal R) (e : ℕ) :
    IsClosedImmersion (thickMap R I e (PO R N)) := by
  have : IsClosedImmersion (thickMap R I e (PO R N) ≫ thickι R I N (e + 1)) := by
    rw [thickMap_comp_thickι]; infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion _ (thickι R I N (e + 1))
end GlobalTheory.CompanionTheory.GE.Family


