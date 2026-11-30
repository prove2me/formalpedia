-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.continuous_kummerRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:32:31.61029+00:00
-- url     : https://prove2.me/submissions/f0e28828-c9a7-49e4-9022-c42c03bdc36f

import Mathlib
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_01.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationApplyOfWild
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dc.hex_97.Thm_GlobalTheory_WeilDeligne_continuous_kummer
import Theorems.hex_74.hex_03.Thm_ReciprocityTheory_Gal_continuous_cycZ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.WeilDeligne
theorem _root_.solution (a : Eˣ) :
    Continuous fun σ : G E Ω => (kummerRep l a σ : Matrix (Fin 2) (Fin 2) (Qbar l)) := by
  have h1 : Continuous fun x : ℤ_[l] => algebraMap ℚ_[l] (Qbar l) (x : ℚ_[l]) :=
    (continuous_algebraMap _ _).comp continuous_subtype_val
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact h1.comp (Units.continuous_val.comp (continuous_cycZ E Ω l))
  · exact h1.comp (continuous_kummer l a)
  · exact continuous_const
  · exact continuous_const
end GlobalTheory.WeilDeligne
