-- Prove2me | solution 1 for GlobalTheory.MomT.ThShape.coc_int_twO
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:40:43.879468+00:00
-- url     : https://prove2.me/submissions/f119b868-6e93-4147-a58a-7f8cdcb24633

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_c5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSum
import Definitions.hex_75.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShape
import Theorems.hex_55.hex_d1.Thm_GlobalTheory_MomT_ThShape_mem_twO
import Theorems.hex_a7.hex_e5.Thm_GlobalTheory_T_heisenbergCocycleForm_integral_selfDual
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.ThShape
variable {X : Fields} (A : Amb X) {a b : ℕ}
variable {S : Finset (HeightOneSpectrum (𝓞 X.E))} {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)}
theorem solution (hX : X.Ok) (hδ : A.δ ≠ 0) (hL : LaFacts (X.embC A.σ₀) A.δ A.d A.sc A.AA N N') {c : ℕ} (hc : 0 < c)
    {e : HeightOneSpectrum (𝓞 X.E) → ℤ} (he : ∀ Q, e (conjPrime₂ Q) = -e Q) {x y : HomE X.E a b}
    (hx : x ∈ twist₂ (per A N N') c e) (hy : y ∈ twist₂ (per A N N') c e) : ∃ n : ℤ, coc A x y = n := by
  refine (GlobalTheory.T.heisenbergCocycleForm_integral_selfDual X A a b N N' hX hδ hL).2.2 x y fun Q => ⟨(c : X.E) ^ e Q, zpow_ne_zero _ (Nat.cast_ne_zero.2 hc.ne'),
    (mem_twO _ _ _ _).1 hx Q, ?_⟩
  have := (mem_twO _ _ _ _).1 hy (conjPrime₂ Q)
  rwa [he, zpow_neg, inv_inv, ← star_natCast (R := X.E) c, ← star_zpow₀] at this
