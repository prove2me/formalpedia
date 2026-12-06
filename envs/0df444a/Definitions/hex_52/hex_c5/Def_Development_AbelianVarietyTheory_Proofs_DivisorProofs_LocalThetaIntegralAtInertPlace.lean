-- Prove2me | Definitions.hex_52.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaIntegralAtInertPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaIntegralAtInertPlace
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:38:25.329881+00:00
-- url     : https://prove2.me/theorems/52c5bc90-7e5e-5132-9971-432fd4befcc3
-- title:
--   Local Theta Integral At Inert Place
-- statement:
--   Definitions and structural lemmas for Local Theta Integral At Inert Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalThetaIntegralAtInertPlace.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_d0.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntSmulMemOfIsLattice
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerSide
import Theorems.hex_69.hex_a1.Thm_GlobalTheory_QuadSymbol_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.IntegralDetModule
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def bas (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) :
    Module.Basis (Σ _ : Fin n, Fin (Module.finrank F E)) (AF F) (Fin n → AE F E) :=
  Pi.basis fun _ => (Module.finBasis F E).baseChange (AF F)
def big {n : ℕ} (t : Matrix (Fin n) (Fin n) (AE F E)) :
    Matrix (Σ _ : Fin n, Fin (Module.finrank F E)) (Σ _ : Fin n, Fin (Module.finrank F E)) (AF F) :=
  LinearMap.toMatrix (bas F E n) (bas F E n) ((Matrix.toLin' t).restrictScalars (AF F))
end GlobalTheory.IntegralDetModule
end


