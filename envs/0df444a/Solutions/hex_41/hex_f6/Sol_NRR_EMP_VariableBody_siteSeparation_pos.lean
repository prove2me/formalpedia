-- Prove2me | solution 1 for NRR.EMP.VariableBody.siteSeparation_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:51:50.159141+00:00
-- url     : https://prove2.me/submissions/83931d35-7eee-4b83-a760-90821bd3d2da

import Mathlib
import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily

set_option autoImplicit true
open NRR NRR.Geometry
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
namespace NRR.EMP.VariableBody
theorem _root_.solution (sites : SiteFamily X n) : 0 < siteSeparation sites :=
  (exists_uniformSiteSeparation sites).choose_spec.1
end NRR.EMP.VariableBody
