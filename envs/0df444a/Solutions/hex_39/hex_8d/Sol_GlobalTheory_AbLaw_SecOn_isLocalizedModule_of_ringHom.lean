-- Prove2me | solution 1 for GlobalTheory.AbLaw.SecOn.isLocalizedModule_of_ringHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:48:25.146414+00:00
-- url     : https://prove2.me/submissions/e5947732-c067-4051-9f10-7f8afec24caa

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijectiveToPushforwardComp
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Theorems.hex_7c.hex_49.Thm_GlobalTheory_QCoh_Qcqs_isLocalizedModule_of_ringHom_of_qcqs
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
open GlobalTheory.AbLaw.SecOn
open GlobalTheory.LB
variable {M : LB X} {V W : X.Opens}
namespace GlobalTheory.AbLaw.SecOn
theorem _root_.solution (hM : M.IsLB) (hV : IsCompact (V : Set X))
    (hV' : IsQuasiSeparated (V : Set X)) {A : Type*} [CommRing A] (φ : A →+* Γ(X, V)) (a : A)
    (h : W ≤ V) (hW : W = X.basicOpen (φ a)) [Module A (SecOn M V)] [Module A (SecOn M W)]
    (hsV : ∀ (r : A) (s : SecOn M V), r • s = φ r • s)
    (hsW : ∀ (r : A) (s : SecOn M W), r • s = rs X h (φ r) • s)
    (l : SecOn M V →ₗ[A] SecOn M W) (hl : ∀ s, l s = restrict M h s) :
    IsLocalizedModule.Away a l :=
  haveI := isQuasicoherent_toMod hM
  QCoh.Qcqs.isLocalizedModule_of_ringHom_of_qcqs (toMod M) hV hV' φ a h hW hsV hsW l hl
end GlobalTheory.AbLaw.SecOn
