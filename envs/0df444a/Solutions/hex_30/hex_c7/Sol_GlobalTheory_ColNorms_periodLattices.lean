-- Prove2me | solution 1 for GlobalTheory.ColNorms.periodLattices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:17:04.982012+00:00
-- url     : https://prove2.me/submissions/891bd873-b433-4261-a59a-2438317fd6ce

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_d5.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopPlaceLogTheta
import Definitions.hex_2e.hex_4f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ExistsIntegralMulOrderElement
import Definitions.hex_6c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyPeriodLatticePropertiesHold
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_96.hex_0c.Thm_Formalism_L2_Ker_KS_Lat_delta_ne
import Theorems.hex_a5.hex_50.Thm_Formalism_L2_Ker_Seam_admissible_of_selfDual_lattices
import Theorems.hex_bc.hex_ab.Thm_Formalism_L2_Ker_aa_fg
import Theorems.hex_cf.hex_99.Thm_Formalism_L2_Ker_e_fixed_ambOf
import Theorems.hex_fd.hex_2e.Thm_Formalism_L2_Ker_laFacts_ambOf
import Theorems.hex_07.hex_4c.Thm_Formalism_L2_Ker_nonempty_tau


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColNorms
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
namespace GlobalTheory.ColNorms
theorem _root_.solution : PeriodLattices := by
  intro D X s cc δ B χ cD _hX hok _h1 _h2 hcc hδ _hχ _hdg _hY a b S ha hb hconj hU
  exact ⟨KS.Lat.delta_ne hcc hδ, nonempty_tau s, hconj, hU, aa_fg s cc,
    fun N N' hN hN' => ⟨e_fixed_ambOf s B χ cD N N' hok hcc hδ (s.admissible_of_selfDual_lattices hok ha hb hN hN'),
      laFacts_ambOf s B χ cD N N' hok hcc hδ (s.admissible_of_selfDual_lattices hok ha hb hN hN')⟩⟩
end GlobalTheory.ColNorms
