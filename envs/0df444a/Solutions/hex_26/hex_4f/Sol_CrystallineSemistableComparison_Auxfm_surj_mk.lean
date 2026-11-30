-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfm.surj_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:48:20.771345+00:00
-- url     : https://prove2.me/submissions/fe435a10-9518-46eb-a87f-9c3cd2b2b578

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_dd.hex_9c.Thm_CrystallineSemistableComparison_P_mapH_cls


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfm
variable {R : Type} [CommRing R]
namespace CrystallineSemistableComparison.Auxfm
theorem _root_.solution {K : Cx.{w} R} {L : Cx.{w'} R} (φ : Cx.Hom K L (RingHom.id R)) (s : R) (n : ℕ)
    (h : ∀ y : L.X n, L.d n y = 0 → ∃ x, K.d n x = 0 ∧ φ.f n x - s • y ∈ L.B n) : SurjUpTo s (φ.mapH n) := by
  intro c
  obtain ⟨y, hy, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj L n).1 c
  obtain ⟨x, hx, hm⟩ := h y hy
  have hb : L.d n (φ.f n x) = 0 := by rw [φ.comm, hx, map_zero]
  have hsy : L.d n (s • y) = 0 := by rw [map_smul, hy, smul_zero]
  refine ⟨K.cls x hx, ?_⟩
  rw [CrystallineSemistableComparison.P.mapH_cls φ n x hx hb, ← (CrystallineSemistableComparison.P.cls_surj L n).2.2.2.2 s y hy hsy]
  exact ((CrystallineSemistableComparison.P.cls_surj L n).2.2.1 _ _ hb hsy).2 hm
end CrystallineSemistableComparison.Auxfm
