-- Prove2me | solution 1 for GlobalTheory.ParAtCompare.typings_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:18:52.482697+00:00
-- url     : https://prove2.me/submissions/ca71761a-d62b-47f9-b941-7663c4cf1293

import Mathlib
import Definitions.hex_84.hex_a8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreAt
import Definitions.hex_5f.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfLevelCoefficients
import Definitions.hex_2a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalfOfPrimesIffLevelPb
import Theorems.hex_f3.hex_0a.Thm_GlobalTheory_ParAtCompare_parAt_levelAt
import Theorems.hex_df.hex_51.Thm_GlobalTheory_ParAtCompare_parAt_eq
import Theorems.hex_bc.hex_e8.Thm_GlobalTheory_ParAtCompare_levelPb_iff
import Theorems.hex_37.hex_47.Thm_GlobalTheory_ParAtCompare_halfOfPrimes_iff_levelPb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ParAtCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke
namespace GlobalTheory.ParAtCompare
theorem _root_.solution (D : D7) :
    (∀ l : {l : Level (hostOfRecord D) // l.M = D.host.g 0 * D.host.g 1 ∧ l.A = 1}, (levelEquivHalf D l).1 = l.1.Mb) ∧
    (∀ (hF : OFull D) (hz : OZeta D) (hN : N1ab)
      (l : {l : Level (hostOfRecord D) // l.M = D.host.g 0 * D.host.g 1 ∧ l.A = 1}),
      Formalism.L2.Pj.parAt D hF hz hN l.1 l.2 =
        HalfLevelCoefficients.parAt D hF hz hN (levelEquivHalf D l).1 (levelEquivHalf D l).2) ∧
    (∀ (hF : OFull D) (hz : OZeta D) (hN : N1ab) (Mb : {Mb : Ideal (𝓞 D.host.E) // HalfLevelCoefficients.IsHalf D Mb}),
      Formalism.L2.Pj.parAt D hF hz hN ((levelEquivHalf D).symm Mb).1 ((levelEquivHalf D).symm Mb).2 =
        HalfLevelCoefficients.parAt D hF hz hN Mb.1 Mb.2) ∧
    (∀ pb, LevelPb D pb ↔ HalfLevelCoefficients.IsHalf D (HalfLevelCoefficients.halfOf D pb)) ∧
    (HalfLevelCoefficients.HalfOfPrimes D ↔ ∀ pb, HalfLevelCoefficients.PrimesOver D pb → LevelPb D pb) :=
  ⟨fun _ => rfl, fun hF hz hN l => parAt_eq D hF hz hN l.1 l.2,
    fun hF hz hN Mb => parAt_levelAt D hF hz hN Mb.1 Mb.2, levelPb_iff D, halfOfPrimes_iff_levelPb D⟩
end GlobalTheory.ParAtCompare
