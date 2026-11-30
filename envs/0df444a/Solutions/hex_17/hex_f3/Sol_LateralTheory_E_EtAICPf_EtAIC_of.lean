-- Prove2me | solution 1 for LateralTheory.E.EtAICPf.EtAIC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:53:43.573634+00:00
-- url     : https://prove2.me/submissions/9788de2c-bebe-4c3e-bc32-5857be84e13c

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_b2.hex_c0.Def_Development_EtaleCohomology_EtaleSheaves_EtAICPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.EtAICPf
namespace LateralTheory.E.EtAICPf
theorem _root_.solution (hS : Split) (hD : DomOpen) : LateralTheory.E.t_E1Cut.EtAIC := by
  intro T C _ _ _ _ _ hT
  obtain ⟨n, e, he, hdom⟩ := hS T C hT
  refine ⟨n, e, he, fun j => ?_⟩
  have : Algebra.Etale C (Localization.Away (e j)) := inferInstance
  have : Algebra.Etale T (Localization.Away (e j)) := Algebra.Etale.comp T C _
  have h := hD T (Localization.Away (e j)) hT
  rwa [IsScalarTower.algebraMap_eq T C (Localization.Away (e j))] at h
end LateralTheory.E.EtAICPf
