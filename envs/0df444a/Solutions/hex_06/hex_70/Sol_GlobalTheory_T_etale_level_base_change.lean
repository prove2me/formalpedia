-- Prove2me | solution 1 for GlobalTheory.T.etale_level_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T23:28:06.793519+00:00
-- url     : https://prove2.me/submissions/66a06d6b-87de-48b4-9342-288f500133a7

import Mathlib
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLevelPullback
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_57.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLevelBaseChange
import Theorems.hex_64.hex_73.Thm_GlobalTheory_UPel_HT_EtLev_isEtLevOver_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N : ℕ) (S : Scheme.{0}) (s : S ⟶ Sp R) (o : Obj b N s) (w0 : Ideal (𝓞 D.F)) (r : ℕ) (T T' : Over S) (l : D.La → (T ⟶ o.A)) (f : T' ⟶ T), IsEtLevOver o w0 r l → IsEtLevOver o w0 r (fun y => f ≫ l y) := by
  first | (exact @GlobalTheory.UPel.HT.EtLev.isEtLevOver_pull) | (exact GlobalTheory.UPel.HT.EtLev.isEtLevOver_pull) | (intros; apply GlobalTheory.UPel.HT.EtLev.isEtLevOver_pull  <;> assumption)
end _root_.GlobalTheory.T
