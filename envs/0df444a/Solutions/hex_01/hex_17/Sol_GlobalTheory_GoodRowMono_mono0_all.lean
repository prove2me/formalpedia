-- Prove2me | solution 1 for GlobalTheory.GoodRowMono.mono0_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:11:59.968077+00:00
-- url     : https://prove2.me/submissions/b58ae0c9-f284-4c7a-9634-17eee407d5bc

import Mathlib
import Definitions.hex_30.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAttachedHodge
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_3b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeneralAdmissibleOfIrreducibilityStmt
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_51.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoMonodromyOfInertiaSeparableCharpoly
import Definitions.hex_e2.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyTrivialEverywhere
import Theorems.hex_47.hex_95.Thm_GlobalTheory_GoodRowMono_mono0_of_separable
import Theorems.hex_e4.hex_32.Thm_GlobalTheory_GoodRowMono_separable_fixed
import Theorems.hex_9c.hex_1d.Thm_GlobalTheory_GoodRowMono_separable_conj
import Theorems.hex_82.hex_1c.Thm_GlobalTheory_TypePlaceCover_place_cover
import Theorems.hex_cb.hex_3d.Thm_GlobalTheory_WeilDeligne_WD_unr_mono0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial Formalism.L2.Host GlobalTheory.Pst GlobalTheory.GalOfCusp GlobalTheory.TripleLocal GlobalTheory.TypeLeaf
noncomputable section
open GlobalTheory GlobalTheory.GoodRowMono
variable (D : D7)
variable {D}
namespace GlobalTheory.GoodRowMono
theorem _root_.solution : ∀ (D : D7) (T : GlobalTheory.RowTie.WDTie D.nd D.naut), FrobDense D → GalHodge D T →
    ∀ (σ : D.what₂.FT) (π : D.naut.CG D.R.r), D.nd.goodRow σ → D.naut.csd π → D.naut.ralg π →
    (∀ w, (∀ k, w ∉ placesOver D.host.E (D.host.g k)) → D.naut.unr (D.naut.locG π w)) →
    (∀ k v, D.nd.lab k σ v = D.naut.items₂ k (D.naut.plGw k v) (D.naut.locG π (D.naut.plGw k v))) →
    ∀ w, D.naut.mono0 (D.naut.locG π w) := by
  intro D T hD hG σ π hg hc hra hunr hlab w
  by_cases hw : ∀ k, w ∉ placesOver D.host.E (D.host.g k)
  · exact D.naut.unr_mono0 _ (hunr w hw)
  push Not at hw
  obtain ⟨k, hk⟩ := hw
  obtain ⟨v, rfl | hv⟩ := GlobalTheory.TypePlaceCover.place_cover D k w hk
  · exact mono0_of_separable D T _ (D.ntypes.tg_mem k v) (separable_fixed hg hlab k v)
  · obtain ⟨s, hs, hsp⟩ := separable_conj T hD hG hg hc hra hlab k v hv
    exact mono0_of_separable D T _ hs hsp
end GlobalTheory.GoodRowMono
