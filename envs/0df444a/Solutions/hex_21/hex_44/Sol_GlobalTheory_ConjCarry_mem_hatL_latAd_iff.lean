-- Prove2me | solution 1 for GlobalTheory.ConjCarry.mem_hatL_latAd_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T22:51:28.765829+00:00
-- url     : https://prove2.me/submissions/7dd6c5ab-7178-4d61-825f-98bdaf42da7c

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_4b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompanionLatticeEqPointLatticeOverCompanionStatement
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_27.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepCoordsConjUnitaryAndCarriesCompanion
import Theorems.hex_25.hex_5a.Thm_Formalism_UG_P_integral_adele_approximation_holds
import Theorems.hex_cc.hex_32.Thm_Formalism_UG_P_span_recovery_of_integral_adelic_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.UG Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
open Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ConjCarry
namespace GlobalTheory.ConjCarry
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {N : ℕ}
    (x : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (Lb : Submodule (𝓞 E) (Fin N → E))
    (hfin : Module.Finite (𝓞 E) Lb) (hspan : Submodule.span E (Lb : Set (Fin N → E)) = ⊤)
    (u : Fin N → E ⊗[F] FiniteAdeleRing (𝓞 F) F) :
    u ∈ Formalism.L2.Herm.hatL (F := F) (latAd x Lb) ↔
      ((x⁻¹ : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) : Matrix (Fin N) (Fin N) _) *ᵥ u ∈ Formalism.L2.Herm.hatL (F := F) Lb := by
  have hrec := Formalism.UG.P.span_recovery_of_integral_adelic_approx Formalism.UG.P.integral_adele_approximation_holds F E (Fin N) Lb hfin hspan x u
  have hlat : latAd x Lb = Formalism.UG.CS.globLat x Lb := Submodule.span_eq (Formalism.UG.CS.globLat x Lb)
  rw [hlat]
  exact hrec
end GlobalTheory.ConjCarry
