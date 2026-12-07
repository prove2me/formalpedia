-- Prove2me | solution 1 for GlobalTheory.HermAnisConstTerm.mat_cz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:43:54.91959+00:00
-- url     : https://prove2.me/submissions/9f6da564-d343-4058-9908-912e2a1a1226

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Definitions.hex_88.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergMatrixPreservesForm
import Definitions.hex_1e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCentralUnipotentTranslate
import Definitions.hex_aa.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentTransvectionUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.HermAnisConstTerm
open GlobalTheory.UnipMass
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.HermAnisConstTerm
theorem _root_.solution (hσ : ∀ a, σ (σ a) = a) (hJ : ∀ i j, σ (J j i) = J i j) (x : Fin n → AE F E)
    (hxx : hA σ J x x = 0) (c : AE F E) (hc : cA σ c = -c) : mat (cz hσ hJ x hxx c hc) = nmat σ J x 0 c := rfl
end GlobalTheory.HermAnisConstTerm
