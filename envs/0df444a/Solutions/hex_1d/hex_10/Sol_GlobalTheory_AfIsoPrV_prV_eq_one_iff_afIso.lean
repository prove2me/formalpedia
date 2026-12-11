-- Prove2me | solution 1 for GlobalTheory.AfIsoPrV.prV_eq_one_iff_afIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:54:08.490391+00:00
-- url     : https://prove2.me/submissions/1c0e431f-ecd1-4c14-9a36-b5c8f68c80fd

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_db.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteAdeleFieldIdentificationEqBaseChangeRingEq
import Definitions.hex_3a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceComponentEqOneIffComponentsOverEqOne
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f0.hex_f3.Thm_GlobalTheory_AdeleBaseChange_exists_toAd
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_49.hex_6e.Thm_GlobalTheory_AdeleBaseChange_map_mem_int
import Theorems.hex_fc.hex_8e.Thm_GlobalTheory_AdeleBaseChange_map_surjective
import Theorems.hex_c9.hex_70.Thm_GlobalTheory_AdeleBaseChange_map_tmul_one
import Theorems.hex_d9.hex_3c.Thm_GlobalTheory_AdeleBaseChange_mem_int_of_map
import Theorems.hex_86.hex_b6.Thm_GlobalTheory_AdeleBaseChange_prV_eq_one_iff
import Theorems.hex_d7.hex_79.Thm_GlobalTheory_isAdIso_eq_afIso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV
open scoped TensorProduct
open GlobalTheory GlobalTheory.AfIsoPrV
namespace GlobalTheory.AfIsoPrV
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : HeightOneSpectrum (𝓞 F)) (z : AfE F E), Formalism.UG.prV (E := E) v z = 1 ↔ ∀ P : HeightOneSpectrum (𝓞 E), P.under (𝓞 F) = v → GlobalTheory.Mem.Col2.afIso F E z P = 1 := by
  intro F E _ _ _ _ _ v z
  obtain ⟨ι, hι⟩ := GlobalTheory.AdeleBaseChange.exists_toAd F E
  let ι' : AfE F E ≃+* FiniteAdeleRing (𝓞 E) E :=
    RingEquiv.ofBijective ι ⟨GlobalTheory.AdeleBaseChange.map_injective hι, GlobalTheory.AdeleBaseChange.map_surjective hι⟩
  have hiso : GlobalTheory.TwU.IsAdIso ι' :=
    ⟨GlobalTheory.AdeleBaseChange.map_tmul_one hι,
      fun y => ⟨fun hy => GlobalTheory.AdeleBaseChange.map_mem_int hι hy,
        fun hy => GlobalTheory.AdeleBaseChange.mem_int_of_map hι hy⟩⟩
  have he : ι z = GlobalTheory.Mem.Col2.afIso F E z := GlobalTheory.isAdIso_eq_afIso F E ι' hiso z
  rw [GlobalTheory.AdeleBaseChange.prV_eq_one_iff hι, he]
end GlobalTheory.AfIsoPrV
