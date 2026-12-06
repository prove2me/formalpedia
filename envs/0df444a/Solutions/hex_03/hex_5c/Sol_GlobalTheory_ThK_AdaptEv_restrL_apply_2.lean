-- Prove2me | solution 2 for GlobalTheory.ThK.AdaptEv.restrL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:37:20.450786+00:00
-- url     : https://prove2.me/submissions/ab0dcded-2248-4c33-9829-0f0a4ff81f8d

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.AdaptEv
namespace GlobalTheory.ThK.AdaptEv
theorem _root_.solution {κ ι κ₁ R : Type} [Zero R] (eq : κ ≃ ι ⊕ κ₁) (Φ : (κ → R) → ℂ) (y : κ₁ → R) :
    restrL eq Φ y = Φ (ext0 eq y) := rfl
end GlobalTheory.ThK.AdaptEv
