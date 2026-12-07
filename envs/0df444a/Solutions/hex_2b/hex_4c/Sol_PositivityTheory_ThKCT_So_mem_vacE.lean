-- Prove2me | solution 1 for PositivityTheory.ThKCT.So.mem_vacE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:27:37.507482+00:00
-- url     : https://prove2.me/submissions/6f930252-e5d8-42f3-aed0-1cf60f7312fa

import Definitions.hex_96.hex_b3.Def_Development_WeilBound_ThetaLifts_SmallCones_KFinAn
import Definitions.hex_58.hex_7f.Def_Development_WeilBound_ThetaLifts_SmallCones_ExpAlg
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_5b.hex_30.Def_Development_WeilBound_ThetaLifts_SmallCones_KFinArch
import Theorems.hex_47.hex_73.Thm_PositivityTheory_ThKCT_So_dopL_ph
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_87.hex_a9.Thm_GlobalTheory_Phase_IsMu_ph
import Theorems.hex_08.hex_7c.Thm_PositivityTheory_ThKCT_So_mem_vacs
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.So
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory.ThKOwn.KPol GlobalTheory.CompanionTheory.AgreeO.Sys.HeisD PositivityTheory.ThKG.Tow.Levi
open scoped TensorProduct Classical Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
variable (M : Model σ X W) {ψ : AddChar (AF F) ℂ}
namespace PositivityTheory.ThKCT.So
theorem _root_.solution {τ : ∀ w : InfinitePlace F, EmbOver E w} {ε : InfinitePlace F → ℤˣ} {f : SInf F (Fin n × Fin d)} :
    f ∈ vacE M τ ε ↔ ∀ u u', Rel (X := X) (W := W) τ ε u u' →
      dop (aOf M u') (lOf M u') f = Complex.I • dop (aOf M u) (lOf M u) f := by
  rw [vacE, mem_vacs]
  constructor
  · intro h u u' hu
    rw [← dopL_ph, ← dopL_ph]
    exact h (ph M u, ph M u') ⟨u, u', hu, rfl⟩
  · rintro h _ ⟨u, u', hu, rfl⟩
    rw [dopL_ph, dopL_ph]
    exact h u u' hu
end PositivityTheory.ThKCT.So
