-- Prove2me | solution 2 for GlobalTheory.T.exists_finitePlace_valuation_comp_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T13:11:59.325427+00:00
-- url     : https://prove2.me/submissions/dbe209b8-5236-4cd2-9aa6-582fd1a2d595

import Mathlib
import Definitions.hex_ce.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinitePlaceValuationCompRingEquiv
import Mathlib
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_0f.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinitePlaceValuationCompRingEquivStatement
import Theorems.hex_ac.hex_46.Thm_GlobalTheory_PlaceTransport_exists_place_valuation_comp_equiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (e : K ≃+* L) (la : HeightOneSpectrum (𝓞 L)), ∃ la' : HeightOneSpectrum (𝓞 K), ∀ y : K, la'.valuation K y = la.valuation L (e y) := by
  first
  | exact (fun K L Field K NumberField K Field L NumberField L e la => (GlobalTheory.PlaceTransport.exists_place_valuation_comp_equiv K L _ K _ K _ L _ L e la))
  | (intros; exact (fun K L Field K NumberField K Field L NumberField L e la => (GlobalTheory.PlaceTransport.exists_place_valuation_comp_equiv K L _ K _ K _ L _ L e la)))
  | (apply GlobalTheory.PlaceTransport.exists_place_valuation_comp_equiv <;> first | assumption | infer_instance)
