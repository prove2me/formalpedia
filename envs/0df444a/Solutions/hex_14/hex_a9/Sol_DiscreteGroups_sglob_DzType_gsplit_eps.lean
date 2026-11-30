-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.gsplit_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:21:00.163246+00:00
-- url     : https://prove2.me/submissions/b79ddeb3-0548-4fca-aeb3-7f6bf236fabc

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_9b.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalSplit
import Theorems.hex_20.hex_37.Thm_DiscreteGroups_sglob_DzType_gsplit_lpChar_lpSum
import Theorems.hex_0b.hex_54.Thm_DiscreteGroups_sglob_DzType_gsplit_diag_succ
import Theorems.hex_61.hex_bc.Thm_DiscreteGroups_sglob_DzType_epsilon_eq_one_of_dim_zero
import Theorems.hex_e6.hex_5c.Thm_DiscreteGroups_sglob_DzType_lpChar_diag_dim_zero
import Theorems.hex_b2.hex_4b.Thm_GlobalTheory_LocLanglands_lpChar_lpOfChar
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands TensorProduct Module
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution {ε : EpsFamily A} (hε : IsDeligneEps ε) (ψ : AddChar (w.adicCompletion E) Circle)
    (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) (x : WD h) :
    ∀ (n : ℕ) (c : Fin n → ℂˣ), ε E w h ψ (x.lpChar (WD.mk (WDRep.diag h c))) =
      ∏ j, ε E w h ψ (x.lpTwist (unrChar h (c j)) (isSmooth_unrChar h (c j)))
  | 0, c => by
    rw [Fin.prod_univ_zero]
    exact epsilon_eq_one_of_dim_zero hε ψ hψ hψ1 _ (lpChar_diag_dim_zero x c)
  | n + 1, c => by
    rw [gsplit_diag_succ, gsplit_lpChar_lpSum, hε.add E w h ψ hψ hψ1, lpChar_lpOfChar,
      solution hε ψ hψ hψ1 x n, Fin.prod_univ_succ]
end DiscreteGroups.sglob.DzType
