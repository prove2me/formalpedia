-- Prove2me | solution 1 for GlobalTheory.CuspRep.det_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:17:47.31155+00:00
-- url     : https://prove2.me/submissions/7a1ed44a-8343-4f6d-924b-df2f5cf47047

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_92.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwConj
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfValuedEq
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open scoped ContDiff
open GlobalTheory GlobalTheory.CuspRep
variable {R S T : Type}
variable [CommRing R] [CommRing S] [CommRing T] {a : ℕ}
namespace GlobalTheory.CuspRep
theorem _root_.solution (p : S →+* T) (g : GL (Fin a) S) :
    ((GeneralLinearGroup.det (GeneralLinearGroup.map p g) : Tˣ) : T) = p (GeneralLinearGroup.det g : Sˣ) :=
  (RingHom.map_det p (g : Matrix (Fin a) (Fin a) S)).symm
end GlobalTheory.CuspRep
