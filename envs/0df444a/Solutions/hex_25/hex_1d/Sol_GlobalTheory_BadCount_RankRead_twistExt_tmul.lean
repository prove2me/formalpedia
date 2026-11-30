-- Prove2me | solution 1 for GlobalTheory.BadCount.RankRead.twistExt_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:28:48.818493+00:00
-- url     : https://prove2.me/submissions/064a8dba-d1fc-4fe8-b1e2-c57d93f59aaf

import Mathlib
import Definitions.hex_bc.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_GramCEqTranspose
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_20.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIInfKerEqOfIsBaseChangeFamily
import Definitions.hex_b1.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableInfRestrictScalarsOfLeSpan
import Definitions.hex_d3.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIInfKerSemilinear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module
open scoped TensorProduct NumberField
open GlobalTheory GlobalTheory.BadCount GlobalTheory.BadCount.RankRead
namespace GlobalTheory.BadCount.RankRead
theorem _root_.solution {F M V Γ : Type} [Field F] [Field M] [Algebra F M] [AddCommGroup V] [Module F V] [Group Γ]
    (τ : Representation F Γ V) (χ : Γ →* Mˣ) (γ : Γ) (m : M) (v : V) :
    twistExt τ χ γ (m ⊗ₜ[F] v) = ((χ γ : Mˣ) : M) • (m ⊗ₜ[F] τ γ v) := rfl
end GlobalTheory.BadCount.RankRead
