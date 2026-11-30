-- Prove2me | solution 1 for GlobalTheory.T.exists_etale_quasiSection_of_smooth_scheme_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:39:22.19024+00:00
-- url     : https://prove2.me/submissions/c5a9cc83-caef-4b87-993b-3bb35258401a

import Mathlib
import Definitions.hex_27.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleQuasiSectionOfSmoothSchemeHom
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_3d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleQuasiSectionOfSmoothSchemeHomStatement
import Theorems.hex_6f.hex_4d.Thm_GlobalTheory_exists_etale_quasiSection_of_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Y X : Scheme.{0}} (f : Y ⟶ X) [Smooth f] (x : X), x ∈ Set.range f → ∃ (V : Scheme.{0}) (s : V ⟶ Y), Etale (s ≫ f) ∧ x ∈ Set.range (s ≫ f) := by
  first | exact @GlobalTheory.exists_etale_quasiSection_of_smooth | exact GlobalTheory.exists_etale_quasiSection_of_smooth | (intros; apply GlobalTheory.exists_etale_quasiSection_of_smooth <;> assumption)
end _root_.GlobalTheory.T
