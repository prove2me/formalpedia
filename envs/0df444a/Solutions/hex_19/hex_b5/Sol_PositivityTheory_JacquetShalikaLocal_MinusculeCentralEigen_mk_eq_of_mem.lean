-- Prove2me | solution 1 for PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen.mk_eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:57:40.450942+00:00
-- url     : https://prove2.me/submissions/d5a62f05-2a18-4710-856a-cd034bfc8469

import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_a7.hex_ad.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_MinusculeCentralEigen
import Theorems.hex_7b.hex_38.Thm_PositivityTheory_JacquetShalikaLocal_MinusculeCentralEigen_gMat_univ
import Theorems.hex_5f.hex_24.Thm_GroundTheory_Automorphic_Spherical_exists_gMat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical HeckeAlgebra
open scoped ValuativeRel Pointwise
open PositivityTheory PositivityTheory.JacquetShalikaLocal
open PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen
theorem _root_.solution {x : GL (Fin n) F} (hx : x ∈ minusculeSet F n n) :
    (QuotientGroup.mk x : GL (Fin n) F ⧸ integralGL F n) = QuotientGroup.mk (torusPow F n (fun _ => 1)) := by
  obtain ⟨S, hS, c, hc⟩ := exists_gMat hx
  have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by rw [hS, Fintype.card_fin])
  subst hSu
  rw [← hc, gMat_univ]
end PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen
