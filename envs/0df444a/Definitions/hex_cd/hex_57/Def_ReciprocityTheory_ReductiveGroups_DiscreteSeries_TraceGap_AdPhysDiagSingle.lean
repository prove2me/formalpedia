-- Prove2me | Definitions.hex_cd.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysDiagSingle
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysDiagSingle
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:43:14.804687+00:00
-- url     : https://prove2.me/theorems/cd57a4a4-ca54-55b0-ba48-81b64a8eff0d
-- title:
--   Ad Phys Diag Single
-- statement:
--   Definitions and structural lemmas for Ad Phys Diag Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdPhysDiagSingle.lean

import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
def adPoly (ε : Fin n → Bool) (x y : Fin n × Fin n) : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ :=
  if IsPhys ε x then
    (if IsPhys ε y then MvPolynomial.X (Sum.inl (x.1, y.1)) * MvPolynomial.X (Sum.inr (x.2, y.2)) else 0)
  else if x = y then 1 else 0
end ReciprocityTheory.ChartRestriction.DS.TRGap


