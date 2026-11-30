-- Prove2me | solution 1 for GlobalTheory.NonDegSquare.van_h
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:06:45.279228+00:00
-- url     : https://prove2.me/submissions/cafd2e93-0952-40bf-b605-a7119ee13497

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquar
import Definitions.hex_bc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateFormalBiextensionSquare
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_64.hex_df.Thm_GlobalTheory_RowLawSquare_h_axes
import Theorems.hex_65.hex_62.Thm_GlobalTheory_RowLawSquare_zc2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MvPowerSeries Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowLawSquare ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.NonDegSquare
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd) {σ τ : Type}
namespace GlobalTheory.NonDegSquare
theorem _root_.solution {T : Set τ} {a b : Fin dd → MvPowerSeries τ C} (ha : Zc a) (hb : Zc b) (hT : ∀ i, Van T (a i)) :
    Van T (sb ![a, b] Y.h) := by
  refine Van.subst {s : Fin 2 × Fin dd | s.1 = 0} (fun s => zc2 ha hb s.1 s.2) ?_ (h_axes Y 0)
  rintro ⟨j, i⟩ hs
  obtain rfl : j = 0 := hs
  exact hT i
end GlobalTheory.NonDegSquare
