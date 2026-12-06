-- Prove2me | solution 1 for GlobalTheory.DoublingEv.PartLTame.reindexFun_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:40:41.57308+00:00
-- url     : https://prove2.me/submissions/430ab6c9-314d-4f4d-9876-647f542392dd

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMapApply
import Definitions.hex_bd.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartRightStatement
import Definitions.hex_f4.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartLeft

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DoublingEv
noncomputable section
open GlobalTheory GlobalTheory.DoublingEv GlobalTheory.DoublingEv.PartLTame
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.DoublingEv.PartLTame
theorem _root_.solution {R : Type} {ι ι' : Type} (e : ι ≃ ι') (Φ : (ι → R) → ℂ) (y : ι' → R) :
    reindexFun e Φ y = Φ (y ∘ e) := rfl
end GlobalTheory.DoublingEv.PartLTame
