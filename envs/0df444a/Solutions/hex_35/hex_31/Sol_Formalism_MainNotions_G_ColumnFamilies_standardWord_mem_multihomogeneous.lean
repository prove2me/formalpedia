-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.standardWord_mem_multihomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:55:56.018979+00:00
-- url     : https://prove2.me/submissions/32ce3c73-d297-4416-8af5-31d3b012f710

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_f9.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleWordBasis
import Definitions.hex_bd.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GeneratedWeightLemmaOfReducibility
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_c1.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ContravariantOrthogonalityHolds
import Definitions.hex_7c.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorSelfAdjoint
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Theorems.hex_1a.hex_e2.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_pathProductDegrees
import Theorems.hex_40.hex_5b.Thm_Formalism_MainNotions_G_ColumnFamilies_iv_inj
import Theorems.hex_48.hex_d9.Thm_Formalism_MainNotions_G_ColumnFamilies_restPathTo
import Theorems.hex_39.hex_c6.Thm_Formalism_MainNotions_G_ColumnFamilies_restPol
import Theorems.hex_6b.hex_f1.Thm_Formalism_MainNotions_G_ColumnFamilies_restPsi
import Theorems.hex_fd.hex_64.Thm_Formalism_MainNotions_G_ColumnFamilies_restStd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (R : Type) [CommRing R] {n N : ℕ} {LL : Letters (Fin N)} {B : Fin N → ℕ} (P : PPath n N LL B)
    (I : ℤ → Finset (Fin n)) (hI : IsSt P.mu I) : Psi R P.mu I ∈ Pol R n B := by
  have hidx : Formalism.InvariantFactorPaths.GelfandTsetlinBases.IsIndex (pEnd P.mu) I := ((restStd n N P.mu I).1 hI).1
  have hidx' : Formalism.InvariantFactorPaths.GelfandTsetlinBases.IsIndex (ext P.mu N) I := by rw [ext_last]; exact hidx
  have h1 := restPsi R n N LL B P I hidx
  have h2 : Formalism.InvariantFactorPaths.GelfandTsetlinBases.psiPath R (isV LL) (ext P.mu) N I ∈ Formalism.InvariantFactorPaths.GelfandTsetlinBases.polB R n N (Bn B) := by
    rw [Formalism.InvariantFactorPaths.GelfandTsetlinBases.polB, Submodule.mem_iInf]
    intro j
    exact (Formalism.InvariantFactorPaths.GelfandTsetlinBases.pathProductDegrees R n N (isV LL) (Bn B) (ext P.mu) I (restPathTo n N LL B P) hidx').2 j
  rw [← h1, ← restPol R n N B] at h2
  obtain ⟨y, hy, hyx⟩ := h2
  have : y = Psi R P.mu I := rename_injective _ (iv_inj N n) hyx
  rw [← this]
  exact hy
end Formalism.MainNotions.G.ColumnFamilies
