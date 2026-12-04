-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.nA_le_nM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:28:07.876925+00:00
-- url     : https://prove2.me/submissions/c7fbc649-95ec-47f7-af4e-8b16e66af108

import Definitions.hex_52.hex_71.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellP
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_92.hex_14.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_NontrivialLocalCharacter_ExistsPsiVNeOne
import Definitions.hex_64.hex_13.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalInvariantNeighborhoods_MeasurePreservingOfAddEquiv
import Definitions.hex_76.hex_58.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalInvariantNeighborhoods_NhdsInv
import Definitions.hex_c1.hex_9d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalInvariantNeighborhoods_SmallSub
import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (v : HeightOneSpectrum (𝓞 F))
variable {v}
variable {p q : ℕ}
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
theorem _root_.solution (x : Fin p → Fin q → Fv F v ⊗[F] E) (i : Fin p) (j : Fin q) : nA v (x i j) ≤ nM v x := by
  have h1 : ‖crdM v p q x i‖ ≤ ‖crdM v p q x‖ := norm_le_pi_norm _ i
  have h2 : ‖crdM v p q x i j‖ ≤ ‖crdM v p q x i‖ := norm_le_pi_norm _ j
  exact h2.trans h1
end PositivityTheory.SiegelWeilFormula.SwLocFin
