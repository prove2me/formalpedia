-- Prove2me | Definitions.hex_0c.hex_22.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtFin
-- name    : Development_WeilBound_ThetaLifts_LatticeBasics_HgtFin
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T17:35:46.376111+00:00
-- url     : https://prove2.me/theorems/0c22c9bb-7509-5c0b-838b-947ca73278c2
-- title:
--   Hgt Fin
-- statement:
--   Definitions and structural lemmas for Hgt Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HgtFin.lean

import Mathlib
import Definitions.hex_13.hex_15.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtWitt
import Definitions.hex_b8.hex_71.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasFrame
import Definitions.hex_d7.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_MemKFinOfFrameIntegral
import Definitions.hex_54.hex_75.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_HasSatOfFamily
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInert
import Definitions.hex_a4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntAddConjEqOneOfBaseGood
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.Dbl.Hgt
open scoped Matrix TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.Doubling GlobalTheory.CompanionTheory.IwaDbl
open PositivityTheory.ThKH.Iwas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {v : Pl F}
def LocInt (v : Pl F) (z : E) : Prop := ∃ s : 𝓞 F, s ∉ v.asIdeal ∧ ∃ o : 𝓞 E, algebraMap F E s * z = o
end GlobalTheory.ThK.Dbl.Hgt
end


