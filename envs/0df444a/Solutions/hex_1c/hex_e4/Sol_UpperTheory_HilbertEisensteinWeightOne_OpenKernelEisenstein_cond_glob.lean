-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.OpenKernelEisenstein.cond_glob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T17:26:11.171016+00:00
-- url     : https://prove2.me/submissions/1af430a3-d37f-47bf-a524-c9e996f3f1ca

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_c2.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_LibOpenLevel
import Definitions.hex_d9.hex_c0.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_OpenKernelHolds
import Theorems.hex_c6.hex_42.Thm_UpperTheory_HilbertEisensteinWeightOne_OpenKernelEisenstein_cond_mul
import Theorems.hex_8b.hex_7b.Thm_UpperTheory_HilbertEisensteinWeightOne_OpenKernelEisenstein_pLoc_vecMul
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_d3.hex_f5.Thm_UpperTheory_HilbertEisensteinWeightOne_LibOpenLevel_mem_Kc
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory.HilbertEisensteinWeightOne.LibOpenLevel
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.OpenKernelEisenstein
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace UpperTheory.HilbertEisensteinWeightOne.OpenKernelEisenstein
theorem _root_.solution {c : HeightOneSpectrum (𝓞 F) → ℕ} {k : GL (Fin 2) (Af F)} (hk : k ∈ Kc F c) {x : Fin 2 → Ad F}
    (hx : ∀ w, Valued.v (pLoc F w (pFin F (x 0))) ≤ WithZero.exp (-(c w : ℤ)) ∧
        Valued.v (pLoc F w (pFin F (x 1)) - 1) ≤ WithZero.exp (-(c w : ℤ))) :
    ∀ w, Valued.v (pLoc F w (pFin F ((x ᵥ* (finGL F 2 k : Matrix (Fin 2) (Fin 2) (Ad F))) 0))) ≤ WithZero.exp (-(c w : ℤ)) ∧
        Valued.v (pLoc F w (pFin F ((x ᵥ* (finGL F 2 k : Matrix (Fin 2) (Fin 2) (Ad F))) 1)) - 1) ≤
          WithZero.exp (-(c w : ℤ)) := fun w => by
  have := cond_mul (mem_Kc.1 hk w) (a := fun i => pLoc F w (pFin F (x i))) (hx w)
  rw [pLoc_vecMul, pLoc_vecMul]
  exact this
end UpperTheory.HilbertEisensteinWeightOne.OpenKernelEisenstein
