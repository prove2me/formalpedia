-- Prove2me | solution 1 for Formalism.L2.Col.mtWt_isDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:43:23.25826+00:00
-- url     : https://prove2.me/submissions/81225216-8c83-4d53-9512-c683f73b112e

import Mathlib
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_0f.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_IncludeInjective
import Definitions.hex_33.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_AlgDualCore
import Definitions.hex_34.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinBranching_ExtremalFactsProofA
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_da.hex_52.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AlgWtDualUniq
import Definitions.hex_47.hex_41.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AlgWtHwUnq
import Definitions.hex_18.hex_d1.Def_Formalism_LocalToGlobal_Columns_MtAdWt
import Theorems.hex_31.hex_61.Thm_Formalism_L2_Col_mtwHw_ne
import Theorems.hex_5f.hex_fe.Thm_Formalism_L2_DIV_pairBK_apply
import Theorems.hex_54.hex_19.Thm_Formalism_L2_DIV_pairingBInvariantK_holds
import Theorems.hex_37.hex_cb.Thm_Formalism_L2_DIV_pairingBNondegenerate_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
namespace Formalism.L2.Col
theorem _root_.solution (emb : ι → L →+* ℂ) (lam : ι → DomWeight n) (h : TenIrr emb lam) (h' : TenIrr (mtwConj emb) lam) :
    (mtWt emb lam h).IsDual (tenWt emb lam h') := by
  refine ⟨pairBK lam, ?_, fun γ x y => ?_⟩
  · intro h0
    apply mtwHw_ne lam
    exact (pairingBNondegenerate_holds ℂ ι n lam).1 (mtwHw lam) fun y => by rw [h0]; rfl
  · show pairBK lam (mtRep emb lam γ x) (tenRep emb lam γ y) = pairBK lam x y
    exact (pairBK_apply lam _ _).trans ((pairingBInvariantK_holds ℂ ι n lam (mtwEmb emb (mtwRat γ)) (x : VV ℂ lam).1
      (y : VV ℂ lam).1).trans (pairBK_apply lam x y).symm)
end Formalism.L2.Col
