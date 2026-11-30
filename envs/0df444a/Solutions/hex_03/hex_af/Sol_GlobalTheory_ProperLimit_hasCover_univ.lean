-- Prove2me | solution 1 for GlobalTheory.ProperLimit.hasCover_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:05:36.714493+00:00
-- url     : https://prove2.me/submissions/b375ac46-a0ab-419f-8758-a8a30f7bd53e

import Mathlib
import Definitions.hex_d2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFgIsSeparated
import Definitions.hex_20.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfPowerSeriesArcsOverAlgClosed
import Definitions.hex_51.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversallyClosedOfIsClosedRange
import Theorems.hex_43.hex_d2.Thm_GlobalTheory_ProperLimit_HasCover_union
import Theorems.hex_60.hex_e0.Thm_GlobalTheory_ProperLimit_hasCover_affine
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b3.hex_84.Thm_GlobalTheory_powerSeriesPrimeX_asIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.powerSeriesPrimeX_asIdeal



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.ProperLimit
namespace GlobalTheory.ProperLimit
theorem _root_.solution {R : Type} [CommRing R] {X : Scheme.{0}} (p : X ⟶ Sp R) [IsSeparated p]
    [LocallyOfFiniteType p] [QuasiCompact p] : HasCover p Set.univ := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  refine compact_open_induction_on (P := fun S : X.Opens => HasCover p S) ⊤ isCompact_univ ?_ ?_
  · exact ⟨X, _, 𝟙 _, p, 𝟙 _, inferInstance, inferInstance, inferInstance, by simp, fun _ h => h.elim⟩
  · intro S _ W h
    have : IsAffine W.1 := W.2
    have := h.union (hasCover_affine p W.1.ι)
    rwa [Scheme.Opens.range_ι] at this
end GlobalTheory.ProperLimit
