-- Prove2me | solution 1 for GlobalTheory.EtaleExact.sep_RW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:57:05.824778+00:00
-- url     : https://prove2.me/submissions/40248d0a-71b3-4486-8692-6d7fde00594a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Theorems.hex_8e.hex_52.Thm_GlobalTheory_EtaleExact_free_OL
import Theorems.hex_c4.hex_66.Thm_GlobalTheory_EtaleExact_sep_WCb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtaleExact
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.EtaleExact
theorem _root_.solution (LL : FinExt l) (x : RW LL) (hx : ∀ k : ℕ, (l : RW LL) ^ k ∣ x) : x = 0 := by
  classical
  haveI := free_OL LL
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := WCb l)
    (Module.Free.chooseBasis ℤ_[l] ↥(OL LL))
  apply e.injective
  rw [map_zero]
  ext i : 1
  refine sep_WCb _ fun k => ?_
  obtain ⟨y, hy⟩ := hx k
  refine ⟨e y i, ?_⟩
  rw [hy, ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_pow]
end GlobalTheory.EtaleExact
