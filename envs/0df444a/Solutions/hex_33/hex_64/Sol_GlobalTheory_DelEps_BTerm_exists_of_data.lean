-- Prove2me | solution 1 for GlobalTheory.DelEps.BTerm.exists_of_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:31:41.549946+00:00
-- url     : https://prove2.me/submissions/e82d5c7a-2f34-4476-a4fe-bedac5addec4

import Mathlib
import Definitions.hex_e0.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalConstantsExist_8420076794aca119
import Definitions.hex_4f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocalExtensionOfFiniteIndexWeilSubgroup
import Definitions.hex_88.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecTransportFieldIso
import Definitions.hex_8b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinExistsHolds
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Definitions.hex_5b.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsLocExtFinrankEq
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_66.hex_cd.Thm_GlobalTheory_LocLanglands_EpsUnique_exists_addChar
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_6e.hex_2e.Thm_GlobalTheory_localArtinExists_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DelEps
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}
variable {K : Type} [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω] {v : HeightOneSpectrum (𝓞 K)}
attribute [instance] LocExt.fld LocExt.nf LocExt.alg LocExt.cl LocExt.algK LocExt.tow
variable {h : IsPlaceOver A v} {ψ : AddChar (v.adicCompletion K) Circle}
namespace GlobalTheory.DelEps
namespace BTerm
theorem _root_.solution (hc : Continuous ψ) (h1 : ψ ≠ 1) (E : LocExt h)
    (χ : (E.v'.adicCompletion E.L)ˣ →* ℂˣ) (hχ : IsSmoothChar χ) (n : ℤ) :
    ∃ t : BTerm h ψ, t.E = E ∧ HEq t.χ χ ∧ t.n = n ∧ t.ψ' ≠ 1 := by
  obtain ⟨ψ', c, n1, tr⟩ := EpsUnique.exists_addChar E.L E.h' E.loc hc h1
  obtain ⟨a, ha⟩ := GlobalTheory.localArtinExists_holds E.L Ω A E.v' E.h'
  exact ⟨⟨E, ψ', c, tr, a, ha, χ, hχ, n⟩, rfl, HEq.rfl, rfl, n1⟩
end BTerm
end GlobalTheory.DelEps
