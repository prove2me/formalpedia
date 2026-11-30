-- Prove2me | solution 1 for GlobalTheory.Mem.StabDet.isIntegral_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:15:58.459055+00:00
-- url     : https://prove2.me/submissions/e48abfb1-6e01-47e2-b6d6-4017a4bf86f3

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_31.hex_9c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_MuCardLeTwo
import Definitions.hex_f0.hex_87.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsIntegralDetOfIsIntegral
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryLatticeStabilizerDetRoot
import Theorems.hex_7c.hex_8e.Thm_UpperTheory_Reformulated_B_Ybf4_isIntegral_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.L2.DIV
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.StabDet
namespace GlobalTheory.Mem.StabDet
theorem _root_.solution {E : Type} [Field E] [NumberField E] {N : ℕ} (L : Submodule (𝓞 E) (Fin N → E))
    (hfg : L.FG) (hsp : Submodule.span E (L : Set (Fin N → E)) = ⊤) (γ : Matrix (Fin N) (Fin N) E)
    (hγ : ∀ v ∈ L, γ.mulVec v ∈ L) : IsIntegral ℤ γ.det :=
  _root_.UpperTheory.Reformulated.B.Ybf4.isIntegral_det L hfg hsp γ hγ
end GlobalTheory.Mem.StabDet
