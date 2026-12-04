-- Prove2me | solution 1 for GlobalTheory.Proof.ColumnStabilizerTrivial.finrank_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:29:25.30991+00:00
-- url     : https://prove2.me/submissions/f0f53f7b-be1c-49a3-8fdf-803fd220d38a

import Mathlib
import Definitions.hex_99.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ConjugacyRepresentativeSystems
import Definitions.hex_b6.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnStabilizerTrivial
import Theorems.hex_6b.hex_cb.Thm_Formalism_FrobeniusOrbits_Galois_finrank_cmField
import Theorems.hex_cc.hex_c9.Thm_Formalism_FrobeniusOrbits_finrank_cmField
import Theorems.hex_ba.hex_17.Thm_Formalism_HC_HostAx_finrank_cmField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col GlobalTheory.IndefiniteRowSideFullHecke.ConjugacyRepresentativeSystems
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ColumnStabilizerTrivial
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Proof.ColumnStabilizerTrivial
theorem _root_.solution (D : D7) : Module.finrank ℚ D.host.E = 2 * D.R.f := by
  rw [D.host.finrank_cmField]
  unfold Ranks.f Ranks.n
  ring
end GlobalTheory.Proof.ColumnStabilizerTrivial
