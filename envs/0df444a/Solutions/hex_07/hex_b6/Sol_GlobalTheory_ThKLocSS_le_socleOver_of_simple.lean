-- Prove2me | solution 1 for GlobalTheory.ThKLocSS.le_socleOver_of_simple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:03:01.175683+00:00
-- url     : https://prove2.me/submissions/b9f64897-1d98-4da8-be97-4883c2a5150e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThKLocSS
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.ThKLocSS
theorem _root_.solution (T : Set (Module.End ℂ V)) {N D S : Submodule ℂ V} (hSD : S ≤ D)
    (hS : IsSimpleOver T N S) : S ≤ socleOver T N D :=
  le_sup_of_le_right (le_sSup ⟨hSD, hS⟩)
end GlobalTheory.ThKLocSS
