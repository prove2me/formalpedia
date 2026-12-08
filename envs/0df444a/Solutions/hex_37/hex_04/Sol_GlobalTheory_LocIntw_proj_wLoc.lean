-- Prove2me | solution 1 for GlobalTheory.LocIntw.proj_wLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:57:46.114377+00:00
-- url     : https://prove2.me/submissions/e101e084-3bdd-42df-9e5c-a7a2d1abdbe8

import Mathlib
import Definitions.hex_e3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedHermN
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
import Theorems.hex_7f.hex_12.Thm_GlobalTheory_LocIntw_mapH_wLoc
import Theorems.hex_f2.hex_c4.Thm_GlobalTheory_SW_TensVac_Good_proj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.LocIntw
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (Q : Matrix (Fin (n + n)) (Fin (n + n)) E)
variable {σ Q}
omit [NumberField E]
namespace GlobalTheory.LocIntw
theorem _root_.solution (hQ : Q = StdUnn.blk4 0 1 (-1) 0) (v : HeightOneSpectrum (𝓞 F)) :
    proj σ Q v (wLoc _ σ hQ) = wLoc _ σ hQ := mapH_wLoc _ σ hQ _
end GlobalTheory.LocIntw
