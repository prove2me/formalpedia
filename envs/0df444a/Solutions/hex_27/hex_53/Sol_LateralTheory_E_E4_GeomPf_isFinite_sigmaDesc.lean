-- Prove2me | solution 1 for LateralTheory.E.E4.GeomPf.isFinite_sigmaDesc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:23:26.182488+00:00
-- url     : https://prove2.me/submissions/4fd70913-33b3-4070-8cfa-e3baa86176eb

import Definitions.hex_d2.hex_3e.Def_Development_EtaleCohomology_EtaleSheaves_LeafCompPf
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_10.hex_b1.Def_Development_EtaleCohomology_EtaleSheaves_LeafCompGeomPf
import Theorems.hex_4c.hex_63.Thm_LateralTheory_E_E4_GeomPf_sigma_empty_isEmpty
import Theorems.hex_e3.hex_c8.Thm_LateralTheory_E_E4_GeomPf_desc_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Topology TopologicalSpace
open LateralTheory LateralTheory.E LateralTheory.E.E4 LateralTheory.E.E4.GeomPf
namespace LateralTheory.E.E4.GeomPf
theorem _root_.solution : ∀ (n : ℕ) (Z : Fin n → Scheme.{0}) {X : Scheme.{0}} (ι : ∀ j, Z j ⟶ X),
    (∀ j, IsFinite (ι j)) → IsFinite (Sigma.desc ι)
  | 0, Z, X, ι, _ => by
    have := sigma_empty_isEmpty Z
    infer_instance
  | n + 1, Z, X, ι, h => by
    have := solution n (fun i => Z i.succ) (fun i => ι i.succ) (fun i => h _)
    have := h 0
    rw [desc_split]
    infer_instance
end LateralTheory.E.E4.GeomPf
