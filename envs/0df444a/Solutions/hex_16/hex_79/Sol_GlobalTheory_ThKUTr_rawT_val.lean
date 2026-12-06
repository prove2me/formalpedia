-- Prove2me | solution 1 for GlobalTheory.ThKUTr.rawT_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:03:04.402076+00:00
-- url     : https://prove2.me/submissions/6e04883b-2378-4e4f-9091-0cab1a505c6d

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_83.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranspAlt
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThKUTr
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThKUTr
theorem _root_.solution (Φ : AE F E ≃+* (InfinitePlace F → ℂ) × (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) {n : ℕ}
    (ε : InfinitePlace F → Fin n → Bool) (P : InfinitePlace F → (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (H : Subgroup (GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))) (x : (∀ v : InfinitePlace F, Formalism.REAL.UJ (ε v)) × H) :
    ((rawT Φ ε P H x : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E)) =
      glueM Φ n (fun v => (P v : Matrix (Fin n) (Fin n) ℂ) * Formalism.MainNotions.S.uMat (x.1 v) * ((P v)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ),
        ((x.2 : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) : Matrix (Fin n) (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))) :=
  rfl
end GlobalTheory.ThKUTr
