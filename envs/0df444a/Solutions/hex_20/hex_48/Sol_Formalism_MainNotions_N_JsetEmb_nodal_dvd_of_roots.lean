-- Prove2me | solution 1 for Formalism.MainNotions.N.JsetEmb.nodal_dvd_of_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:39:35.432702+00:00
-- url     : https://prove2.me/submissions/4f6228ef-3a3e-4aa9-b5b2-f60068567bc6

import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ee.hex_85.Def_Lemmata_GeneralBFactUpperForm_Imports
import Definitions.hex_4a.hex_75.Def_Lemmata_GeneralBFactUpperVariant_Imports
import Definitions.hex_5e.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JsetEmb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.JsetEmb
open Formalism.WeaklyAdmissibleFiltrations Module Polynomial TensorProduct
variable {Qp K LL M : Type*} [Field Qp] [Field K] [Field LL] [Algebra Qp K] [Algebra Qp LL]
  [AddCommGroup M] [Module LL M]
namespace Formalism.MainNotions.N.JsetEmb
theorem _root_.solution {ι : Type*} [Fintype ι] {v : ι → LL} (hv : Function.Injective v)
    {P : LL[X]} (hP : ∀ i, P.eval (v i) = 0) : Lagrange.nodal Finset.univ v ∣ P := by
  rw [Lagrange.nodal_eq]
  refine Finset.prod_dvd_of_coprime ?_ fun i _ => dvd_iff_isRoot.2 (hP i)
  exact (pairwise_coprime_X_sub_C hv).set_pairwise _
end Formalism.MainNotions.N.JsetEmb
