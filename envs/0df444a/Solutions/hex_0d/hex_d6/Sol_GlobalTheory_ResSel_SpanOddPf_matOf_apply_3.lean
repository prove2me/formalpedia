-- Prove2me | solution 3 for GlobalTheory.ResSel.SpanOddPf.matOf_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:49:41.129269+00:00
-- url     : https://prove2.me/submissions/00ec0b50-aa5a-464c-9a90-9de9c7a77127

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_cc.hex_27.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_SkolemNoether
import Definitions.hex_6b.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_UnramifiedNoJump
import Definitions.hex_c0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleFormsSpanOddResidueChar
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ResSel GlobalTheory.ResSel.SpanOddPf
open Matrix
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedNoJump (conjHom conjElt_apply conj_conj conj_symm)
theorem solution {Γ O : Type} [Group Γ] [CommRing O] {r : ℕ} (ρ : Γ →* GL (Fin r) O) (K : Type) [Field K] [Algebra O K]
    (g : Γ) : matOf ρ K g = (ρ g : Matrix (Fin r) (Fin r) O).map (algebraMap O K) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold map; try unfold algebraMap; first | rfl | simp_all | ring | omega | grind | aesop)
