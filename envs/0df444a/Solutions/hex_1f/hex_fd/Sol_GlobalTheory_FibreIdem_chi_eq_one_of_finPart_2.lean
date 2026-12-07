-- Prove2me | solution 2 for GlobalTheory.FibreIdem.chi_eq_one_of_finPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:21:43.769256+00:00
-- url     : https://prove2.me/submissions/7af3c21c-3787-499f-8838-a3f9d6e8763e

import Mathlib
import Definitions.hex_55.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatMMemOfLeHalf
import Definitions.hex_ac.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSecCharVal
import Definitions.hex_c7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsOrthogonalIdempotentSectionsPeriodSpacesStatement
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtDetRootCongOneOddEqOne
import Definitions.hex_cc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OpenKernelIdeleCharacterTrivialFinitePartOneStatement
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OnePlaceTwistTrivialOnCongruentUnitsStatement
import Definitions.hex_78.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFibreIdempotents
import Theorems.hex_7c.hex_90.Thm_GlobalTheory_T_openKernel_ideleCharacter_trivial_finitePart_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.L2.JoinChr Formalism.L2.Host
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Member GlobalTheory.CoverHalf Formalism.IndefR.FWT Formalism.L2.DIV
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.UnivCover
open GlobalTheory GlobalTheory.FibreIdem
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H}
namespace GlobalTheory.FibreIdem
theorem _root_.solution : ∀ (D : D7) {A : Type} [Group A] (χ : (AE D)ˣ →* A), IsOpen (χ.ker : Set (AE D)ˣ) → ∀ x : (AE D)ˣ, finPart D (x : AE D) = 1 → χ x = 1 := GlobalTheory.T.openKernel_ideleCharacter_trivial_finitePart_one
end GlobalTheory.FibreIdem
