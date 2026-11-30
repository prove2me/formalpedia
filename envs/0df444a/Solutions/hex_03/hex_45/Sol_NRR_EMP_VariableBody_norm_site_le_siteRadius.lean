-- Prove2me | solution 1 for NRR.EMP.VariableBody.norm_site_le_siteRadius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:50:05.997955+00:00
-- url     : https://prove2.me/submissions/e0647d4a-e7ca-4c55-aad6-e85d94094d62

import Mathlib
import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily

set_option autoImplicit true
open NRR NRR.Geometry
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (sites : SiteFamily X n) (x : X) (i : Fin n) :
    ‖(sites x).pts i‖ ≤ siteRadius sites :=
  (exists_siteRadius sites).choose_spec.2 x i
end NRR.EMP.VariableBody
