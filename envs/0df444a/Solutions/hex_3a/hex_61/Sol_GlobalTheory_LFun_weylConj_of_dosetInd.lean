-- Prove2me | solution 1 for GlobalTheory.LFun.weylConj_of_dosetInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:59:46.855183+00:00
-- url     : https://prove2.me/submissions/b739ca16-d121-45ae-af07-706d99791564

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_6e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeylConjugateOfUnitarySatakeDiagDoubleCosets
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitarySatakeWeylInvariantStatement
import Definitions.hex_bc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BcParamEqOfSatUEq
import Theorems.hex_73.hex_ee.Thm_GlobalTheory_LFun_Orbit_weylConjugate_of_unitarySatake_diagDoubleCosets
import Theorems.hex_46.hex_0e.Thm_GlobalTheory_LGrp_bcParam_of_weylConj
import Theorems.hex_39.hex_6f.Thm_GlobalTheory_T_unitarySatake_weylInvariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU GlobalTheory.LFun.Orbit
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (WeylConjU bcParam bcParam_of_weylConj)
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n q : ℕ} {ϖ ϖ' : L}
variable [CompleteSpace L] {V : Type} [AddCommGroup V] [Module ℂ V] {α β : Fin (n / 2) → ℂˣ}
namespace GlobalTheory.LFun
theorem _root_.solution (hU : IsUnramInv ϖ σ q)
    (h : ∀ (d : Fin n → ℤ) (t : GU σ n), Antitone d → t.1.1 = Matrix.diagonal (fun i => ϖ ^ d i) →
      SatU ϖ q (dosetInd ℂ (KU σ n) t) (fun i => (α i : ℂ)) = SatU ϖ q (dosetInd ℂ (KU σ n) t) fun i => (β i : ℂ)) :
    WeylConjU α β := weylConjugate_of_unitarySatake_diagDoubleCosets GlobalTheory.T.unitarySatake_weylInvariant hU h
end GlobalTheory.LFun
