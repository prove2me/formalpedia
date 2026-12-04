-- Prove2me | solution 1 for Formalism.L2.KerInert.IntTens.locBasis_bB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:03:04.417134+00:00
-- url     : https://prove2.me/submissions/db534453-0e65-4191-a25b-cb9d3bab758c

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_be.hex_0c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsIntTens
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_c7.hex_63.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KerJet
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Theorems.hex_7c.hex_5d.Thm_Formalism_L2_KerInert_IntTens_linInd_bB
import Theorems.hex_dc.hex_cf.Thm_Formalism_L2_KerInert_IntTens_mem_bB
import Theorems.hex_f4.hex_2e.Thm_Formalism_L2_KerInert_IntTens_span_bB
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.IntTens
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
variable {D : D7} {N N' n n' m m' : ℕ} (eR : Fin N' ≃ Fin n' × Fin m') (eC : Fin N ≃ Fin n × Fin m)
namespace Formalism.L2.KerInert.IntTens
theorem _root_.solution {r : ℕ} (p : ℕ) (b : Fin r → Matrix (Fin m') (Fin m) D.host.E)
    (hb : LocBasis D p (YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D m) (Formalism.MainNotions.StandardLatticesGL3.stdL D m')) b) :
    LocBasis D p (YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D N) (Formalism.MainNotions.StandardLatticesGL3.stdL D N'))
      (bB (D := D) (n' := n') (n := n) eR eC b) :=
  ⟨linInd_bB eR eC b hb.1, mem_bB eR eC p b hb.2.1, span_bB eR eC p b hb.2.2⟩
end Formalism.L2.KerInert.IntTens
