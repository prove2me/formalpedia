-- Prove2me | solution 1 for LateralTheory.E.SpecAICPf.stalk_aic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:35:24.695137+00:00
-- url     : https://prove2.me/submissions/66c0347c-e917-402a-83a1-52dae4836066

import Definitions.hex_57.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_FibreEqvPf
import Definitions.hex_32.hex_ee.Def_Development_EtaleCohomology_EtaleSheaves_SpecAICPf
import Theorems.hex_90.hex_88.Thm_LateralTheory_E_SpecAICPf_aic_localization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.SpecAICPf
open CategoryTheory AlgebraicGeometry
namespace LateralTheory.E.SpecAICPf
theorem _root_.solution (B : CommRingCat.{0}) (hA : AIC B) (x : Spec B) : AIC ((Spec B).presheaf.stalk x) := by
  have : x.asIdeal.IsPrime := x.isPrime
  let _ : Algebra B ((Spec B).presheaf.stalk x) := StructureSheaf.stalkAlgebra B x
  have : IsLocalization.AtPrime ((Spec B).presheaf.stalk x) x.asIdeal := StructureSheaf.IsLocalization.to_stalk B x
  exact aic_localization x.asIdeal.primeCompl hA
end LateralTheory.E.SpecAICPf
