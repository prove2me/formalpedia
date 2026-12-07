-- Prove2me | solution 2 for GlobalTheory.TopSteps.FinSummandDim.fSummand_of_codim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:58:23.14323+00:00
-- url     : https://prove2.me/submissions/c7c0951a-cc20-4d13-b156-5632b90cea43

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_eb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStableLatticeModIrreducibleEqBot
import Definitions.hex_a2.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveMaxUnramifiedSubfieldAlgebraMap
import Theorems.hex_57.hex_ed.Thm_GlobalTheory_TopSteps_FinSummandDim_tw_crysWith
import Theorems.hex_6e.hex_b4.Thm_GlobalTheory_TopSteps_FinSummandDim_bijective_maxUnramifiedSubfield_algebraMap
import Theorems.hex_4a.hex_12.Thm_GlobalTheory_TopSteps_FinSummandDim_fSummand_of_dim
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_42.hex_5d.Thm_GlobalTheory_TopSteps_FinSummand_codim_fil_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.FinSummandDim
open Module TensorProduct
open GlobalTheory.AdmLoc GlobalTheory.TopSteps GlobalTheory.TopSteps.FinSummand Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (S : TopSit P)
namespace GlobalTheory.TopSteps.FinSummandDim
theorem _root_.solution (hC : S.CrysCalc) (hV : S.Vanish) (hH : S.FreeH)
    (hD : Module.Finite ↥S.LL.1 ↥(DdR (P.PD S.K) (tw S hC).ρ))
    (hd : (finrank ↥S.LL.1 (FiniteCohomology (P.PD S.K) (tw S hC).ρ) : ℤ) = (finrank ↥S.LL.1 ↥(H0V (tw S hC).ρ) : ℤ) +
      ((finrank ↥S.LL.1 ↥(DdR (P.PD S.K) (tw S hC).ρ) : ℤ) -
        finrank ↥S.LL.1 ↥(DdR (P.PD S.K) (tw S hC).ρ ⊓
          FilV (P.PD S.K) (LL := ↥S.LL.1) (V := (tw S hC).V) 0))) : S.FSummand := by
  obtain ⟨⟨-, -, hn, hemb, -⟩, -⟩ := S.hyp
  exact fSummand_of_dim S hC hV hH (hd.trans (congrArg _
    (codim_fil_zero (P.PD S.K) S.emb hemb (bijective_maxUnramifiedSubfield_algebraMap S) hn _ (tw_crysWith S hC).2)))
end GlobalTheory.TopSteps.FinSummandDim
